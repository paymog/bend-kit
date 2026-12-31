// SQLite
// ======
// libsqlite3 loaded with dlopen. Databases and statements cross as ids, given out in turn from 1. After
// 2^32 - 1 the count starts over and skips the ids in use, so an id that was closed or finalized comes
// back when the count reaches it again.
// Every failure is a SQLite result code with a message, as sqlite/effs/sqlite.js answers.
// stmt.step.off runs on a helper thread of Bend's runtime, so the program's other IO goes on meanwhile.
// What that rests on is at stmt.step.off below.

#ifndef SQLITE_EFFS
#define SQLITE_EFFS

#if defined(CID(db.open)) || defined(CID(db.close)) || defined(CID(stmt.prepare)) || defined(CID(stmt.finalize)) \
  || defined(CID(stmt.bind.text)) || defined(CID(stmt.bind.int)) || defined(CID(stmt.bind.null))                 \
  || defined(CID(stmt.bind.blob)) || defined(CID(stmt.step)) || defined(CID(stmt.step.off))                       \
  || defined(CID(stmt.reset))                                                                                     \
  || defined(CID(stmt.column.kind)) || defined(CID(stmt.column.text)) || defined(CID(stmt.column.int))            \
  || defined(CID(stmt.column.blob))
#include <dlfcn.h>

// SQLite result codes this file answers with itself.
#define SQLITE_BUSY     5
#define SQLITE_NOMEM    7
#define SQLITE_CANTOPEN 14
#define SQLITE_MISMATCH 20
#define SQLITE_MISUSE   21
#define SQLITE_RANGE    25
#define SQLITE_ROW      100
#define SQLITE_DONE     101

static struct {
  int         state;
  int         (*open)(const char*, void**, int, const char*);
  int         (*close)(void*);
  const char* (*errmsg)(void*);
  const char* (*errstr)(int);
  int         (*prepare)(void*, const char*, int, void**, const char**);
  int         (*finalize)(void*);
  int         (*reset)(void*);
  int         (*step)(void*);
  int         (*bind_text)(void*, int, const char*, uint64_t, void (*)(void*), unsigned char);
  int         (*bind_int)(void*, int, int64_t);
  int         (*bind_null)(void*, int);
  int         (*bind_blob)(void*, int, const void*, uint64_t, void (*)(void*));
  int         (*bind_count)(void*);
  int         (*column_count)(void*);
  int         (*column_type)(void*, int);
  const void* (*column_text)(void*, int);
  const void* (*column_blob)(void*, int);
  int         (*column_bytes)(void*, int);
  int64_t     (*column_int)(void*, int);
  void*       (*db_mutex)(void*);
  void        (*mutex_enter)(void*);
  void        (*mutex_leave)(void*);
} sqlite_lib;

static bool sqlite_load(void) {
  if (sqlite_lib.state != 0) {
    return sqlite_lib.state > 0;
  }
  sqlite_lib.state  = -1;
  const char* paths[] = { "/usr/lib/libsqlite3.dylib", "/opt/homebrew/opt/sqlite/lib/libsqlite3.dylib",
    "libsqlite3.dylib", "libsqlite3.so.0" };
  const char* over = getenv("BEND_LIBSQLITE");
  void*       h    = over != NULL ? dlopen(over, RTLD_NOW | RTLD_LOCAL) : NULL;
  for (u64 i = 0; h == NULL && i < sizeof(paths) / sizeof(paths[0]); i += 1) {
    h = dlopen(paths[i], RTLD_NOW | RTLD_LOCAL);
  }
  if (h == NULL) {
    return false;
  }
  sqlite_lib.open         = dlsym(h, "sqlite3_open_v2");
  sqlite_lib.close        = dlsym(h, "sqlite3_close");
  sqlite_lib.errmsg       = dlsym(h, "sqlite3_errmsg");
  sqlite_lib.errstr       = dlsym(h, "sqlite3_errstr");
  sqlite_lib.prepare      = dlsym(h, "sqlite3_prepare_v2");
  sqlite_lib.finalize     = dlsym(h, "sqlite3_finalize");
  sqlite_lib.reset        = dlsym(h, "sqlite3_reset");
  sqlite_lib.step         = dlsym(h, "sqlite3_step");
  sqlite_lib.bind_text    = dlsym(h, "sqlite3_bind_text64");
  sqlite_lib.bind_int     = dlsym(h, "sqlite3_bind_int64");
  sqlite_lib.bind_null    = dlsym(h, "sqlite3_bind_null");
  sqlite_lib.bind_blob    = dlsym(h, "sqlite3_bind_blob64");
  sqlite_lib.bind_count   = dlsym(h, "sqlite3_bind_parameter_count");
  sqlite_lib.column_count = dlsym(h, "sqlite3_column_count");
  sqlite_lib.column_type  = dlsym(h, "sqlite3_column_type");
  sqlite_lib.column_text  = dlsym(h, "sqlite3_column_text");
  sqlite_lib.column_blob  = dlsym(h, "sqlite3_column_blob");
  sqlite_lib.column_bytes = dlsym(h, "sqlite3_column_bytes");
  sqlite_lib.column_int   = dlsym(h, "sqlite3_column_int64");
  sqlite_lib.db_mutex     = dlsym(h, "sqlite3_db_mutex");
  sqlite_lib.mutex_enter  = dlsym(h, "sqlite3_mutex_enter");
  sqlite_lib.mutex_leave  = dlsym(h, "sqlite3_mutex_leave");
  bool ok = sqlite_lib.open && sqlite_lib.close && sqlite_lib.errmsg && sqlite_lib.errstr && sqlite_lib.prepare
    && sqlite_lib.finalize && sqlite_lib.reset && sqlite_lib.step && sqlite_lib.bind_text && sqlite_lib.bind_int
    && sqlite_lib.bind_null && sqlite_lib.bind_blob && sqlite_lib.bind_count && sqlite_lib.column_count
    && sqlite_lib.column_type && sqlite_lib.column_text && sqlite_lib.column_blob && sqlite_lib.column_bytes
    && sqlite_lib.column_int && sqlite_lib.db_mutex && sqlite_lib.mutex_enter && sqlite_lib.mutex_leave;
  sqlite_lib.state = ok ? 1 : -1;
  return ok;
}

// SQLITE_TRANSIENT: SQLite copies the bound bytes before the call returns.
#define SQLITE_COPY ((void (*)(void*))(intptr_t)-1)

typedef struct { void* db; u32 live; } SqliteDb;
typedef struct { void* st; SqliteDb* db; bool row; } SqliteSt;

// Open-addressing hash table keyed by u32 id (id 0 is empty).
// Backward-shift deletion avoids tombstones; capacity scales with live handles (floor 64).
typedef struct { u32 id; void* ptr; } SqliteSlot;
typedef struct { SqliteSlot* at; u32 next; u32 len; u32 cap; } SqliteReg;
static SqliteReg sqlite_dbs;
static SqliteReg sqlite_sts;

static u32 sqlite_hash(u32 id, u32 mask) {
  return (id * 2654435761u) & mask;
}

static void sqlite_rehash(SqliteReg* r, u32 cap) {
  SqliteSlot* old     = r->at;
  u32         old_cap = r->cap;
  SqliteSlot* nw      = io_mem(calloc(cap, sizeof(SqliteSlot)));
  u32         mask    = cap - 1;
  for (u32 i = 0; i < old_cap; i += 1) {
    if (old[i].id != 0) {
      u32 j = sqlite_hash(old[i].id, mask);
      while (nw[j].id != 0) {
        j = (j + 1) & mask;
      }
      nw[j] = old[i];
    }
  }
  free(old);
  r->at  = nw;
  r->cap = cap;
}

// The slot of an id in use, or NULL.
static SqliteSlot* sqlite_find(SqliteReg* r, u32 id) {
  if (id == 0 || r->cap == 0) {
    return NULL;
  }
  u32 mask = r->cap - 1;
  u32 i    = sqlite_hash(id, mask);
  while (r->at[i].id != 0) {
    if (r->at[i].id == id) {
      return &r->at[i];
    }
    i = (i + 1) & mask;
  }
  return NULL;
}

// NULL for an id that is not in use, and for one that is hidden (sqlite_set).
static void* sqlite_get(SqliteReg* r, u32 id) {
  SqliteSlot* s = sqlite_find(r, id);
  return s == NULL ? NULL : s->ptr;
}

// Stores p under the next id in turn that is not in use. 0 when every id is in use.
static u32 sqlite_put(SqliteReg* r, void* p) {
  if (r->len == UINT32_MAX) {
    return 0;
  }
  if (r->cap == 0 || (r->len + 1) * 2 > r->cap) {
    u32 ncap = r->cap == 0 ? 64 : r->cap * 2;
    sqlite_rehash(r, ncap);
  }
  u32 id = r->next;
  while (id == 0 || sqlite_find(r, id) != NULL) {
    id += 1;  // UINT32_MAX + 1 is 0, which is no id
  }
  r->next  = id + 1;
  u32 mask = r->cap - 1;
  u32 i    = sqlite_hash(id, mask);
  while (r->at[i].id != 0) {
    i = (i + 1) & mask;
  }
  r->at[i] = (SqliteSlot){ id, p };
  r->len  += 1;
  return id;
}

// Puts p under an id in use. NULL hides it: get answers NULL, and the id stays taken.
static void sqlite_set(SqliteReg* r, u32 id, void* p) {
  sqlite_find(r, id)->ptr = p;
}

static void sqlite_del(SqliteReg* r, u32 id) {
  if (id == 0 || r->cap == 0) {
    return;
  }
  u32 mask = r->cap - 1;
  u32 i    = sqlite_hash(id, mask);
  while (r->at[i].id != 0 && r->at[i].id != id) {
    i = (i + 1) & mask;
  }
  if (r->at[i].id != id) {
    return;
  }
  u32 j = (i + 1) & mask;
  while (r->at[j].id != 0) {
    u32 k = sqlite_hash(r->at[j].id, mask);
    if (((i - k) & mask) < ((j - k) & mask)) {
      r->at[i] = r->at[j];
      i        = j;
    }
    j = (j + 1) & mask;
  }
  r->at[i] = (SqliteSlot){ 0, NULL };
  r->len  -= 1;
  if (r->cap > 64 && r->len * 8 < r->cap) {
    sqlite_rehash(r, r->cap / 2);
  }
}

static Term sqlite_unit(Env e) {
  return io_done(e, term_pak(CID(Unit), 0));
}

static Term sqlite_bad(Env e) {
  return io_fail(e, SQLITE_MISUSE, "bad handle");
}

static Term sqlite_nul(Env e) {
  return io_fail(e, SQLITE_MISUSE, "string contains NUL");
}

static Term sqlite_range(Env e) {
  return io_fail(e, SQLITE_RANGE, "index out of range");
}

// The connection's mutex, which FULLMUTEX gives every database. A step on a helper thread holds it.
// It is recursive, and NULL, for which both calls do nothing, in a SQLite built without threads.
static void sqlite_hold(void* db) {
  sqlite_lib.mutex_enter(sqlite_lib.db_mutex(db));
}

static void sqlite_release(void* db) {
  sqlite_lib.mutex_leave(sqlite_lib.db_mutex(db));
}

// The SQLite failure rc with the database's message, read under the mutex so that no helper frees
// the text meanwhile. A caller whose own call failed holds the mutex from that call on.
static Term sqlite_err(Env e, void* db, int rc) {
  sqlite_hold(db);
  Term r = io_fail(e, (u32)rc, sqlite_lib.errmsg(db));
  sqlite_release(db);
  return r;
}

// What a step's rc answers. says: its error text, if it is read already.
static Term sqlite_stepped(Env e, SqliteSt* s, int rc, const char* says) {
  s->row = rc == SQLITE_ROW;
  return rc == SQLITE_ROW ? io_done(e, term_pak(CID(True), 0))
    : rc == SQLITE_DONE   ? io_done(e, term_pak(CID(False), 0))
    : says != NULL        ? io_fail(e, (u32)rc, says)
                          : sqlite_err(e, s->db->db, rc);
}

static Term sqlite_bound(Env e, SqliteSt* s, int rc) {
  return rc == 0 ? sqlite_unit(e) : sqlite_err(e, s->db->db, rc);
}

// The statement for a bind at 1-based index i, or NULL with *r set. A bind ends the current row.
static SqliteSt* sqlite_bind_at(Env e, u32 id, u32 i, Term* r) {
  SqliteSt* s = sqlite_get(&sqlite_sts, id);
  if (s == NULL) {
    *r = sqlite_bad(e);
    return NULL;
  }
  if (i == 0 || i > (u32)sqlite_lib.bind_count(s->st)) {
    *r = sqlite_range(e);
    return NULL;
  }
  s->row = false;
  return s;
}

// The statement for a read of 0-based column i on the current row, or NULL with *r set.
static SqliteSt* sqlite_column_at(Env e, u32 id, u32 i, Term* r) {
  SqliteSt* s = sqlite_get(&sqlite_sts, id);
  *r          = s == NULL ? sqlite_bad(e)
       : !s->row          ? io_fail(e, SQLITE_MISUSE, "no current row")
       : i >= (u32)sqlite_lib.column_count(s->st) ? sqlite_range(e)
                                                  : 0;
  return *r == 0 ? s : NULL;
}

// The column of kind k, or NULL with *r set. Kinds: 1 integer, 2 float, 3 text, 4 blob, 5 null.
static SqliteSt* sqlite_column_of(Env e, u32 id, u32 i, int k, Term* r) {
  SqliteSt* s = sqlite_column_at(e, id, i, r);
  if (s != NULL && sqlite_lib.column_type(s->st, (int)i) != k) {
    *r = io_fail(e, SQLITE_MISMATCH, "column kind mismatch");
    return NULL;
  }
  return s;
}

#endif

#ifdef CID(db.open)

Term db_open_run(Env e, Term* f, IoWork* w) {
  u64   n    = 0;
  char* path = io_cstr(e, f[0], &n);
  if (!sqlite_load()) {
    free(path);
    return io_fail(e, SQLITE_CANTOPEN, "sqlite needs libsqlite3; set BEND_LIBSQLITE to its path");
  }
  if (io_nul(path, n)) {
    free(path);
    return sqlite_nul(e);
  }
  void* db = NULL;
  // SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE | SQLITE_OPEN_FULLMUTEX
  int   rc = sqlite_lib.open(path, &db, 0x2 | 0x4 | 0x10000, NULL);
  free(path);
  if (rc != 0) {
    Term r = db != NULL ? sqlite_err(e, db, rc) : io_fail(e, (u32)rc, sqlite_lib.errstr(rc));
    sqlite_lib.close(db);
    return r;
  }
  SqliteDb* d = io_mem(malloc(sizeof(SqliteDb)));
  *d          = (SqliteDb){ db, 0 };
  u32 id      = sqlite_put(&sqlite_dbs, d);
  if (id == 0) {
    sqlite_lib.close(db);
    free(d);
    return io_fail(e, SQLITE_NOMEM, "out of handles");
  }
  return io_done(e, (Term)id);
}

static void __attribute__((constructor)) db_open_use(void) {
  io_eff(CID(db.open), db_open_run);
}

#endif

#ifdef CID(db.close)

Term db_close_run(Env e, Term* f, IoWork* w) {
  u32       id = (u32)f[0];
  SqliteDb* d  = sqlite_get(&sqlite_dbs, id);
  if (d == NULL) {
    return sqlite_bad(e);
  }
  if (d->live != 0) {
    return io_fail(e, SQLITE_BUSY, "database has open statements");
  }
  int rc = sqlite_lib.close(d->db);
  if (rc != 0) {
    return sqlite_err(e, d->db, rc);
  }
  free(d);
  sqlite_del(&sqlite_dbs, id);
  return sqlite_unit(e);
}

static void __attribute__((constructor)) db_close_use(void) {
  io_eff(CID(db.close), db_close_run);
}

#endif

#ifdef CID(stmt.prepare)

// Exactly one statement: the text after it may only be ASCII whitespace.
Term stmt_prepare_run(Env e, Term* f, IoWork* w) {
  u64       n   = 0;
  char*     sql = io_cstr(e, f[1], &n);
  SqliteDb* d   = sqlite_get(&sqlite_dbs, (u32)f[0]);
  if (d == NULL || io_nul(sql, n)) {
    free(sql);
    return d == NULL ? sqlite_bad(e) : sqlite_nul(e);
  }
  void*       st   = NULL;
  const char* tail = NULL;
  sqlite_hold(d->db);
  int  rc  = sqlite_lib.prepare(d->db, sql, -1, &st, &tail);
  Term bad = rc != 0 ? sqlite_err(e, d->db, rc) : 0;
  sqlite_release(d->db);
  if (rc != 0) {
    free(sql);
    return bad;
  }
  while (st != NULL && tail != NULL && *tail != 0 && strchr(" \t\n\r\f", *tail) != NULL) {
    tail += 1;
  }
  bool more = st != NULL && tail != NULL && *tail != 0;
  free(sql);
  if (st == NULL || more) {
    sqlite_lib.finalize(st);
    return io_fail(e, SQLITE_MISUSE, st == NULL ? "SQL has no statement" : "SQL has more than one statement");
  }
  SqliteSt* s = io_mem(malloc(sizeof(SqliteSt)));
  *s          = (SqliteSt){ st, d, false };
  u32 id      = sqlite_put(&sqlite_sts, s);
  if (id == 0) {
    sqlite_lib.finalize(st);
    free(s);
    return io_fail(e, SQLITE_NOMEM, "out of handles");
  }
  d->live += 1;
  return io_done(e, (Term)id);
}

static void __attribute__((constructor)) stmt_prepare_use(void) {
  io_eff(CID(stmt.prepare), stmt_prepare_run);
}

#endif

#ifdef CID(stmt.finalize)

// The rc of sqlite3_finalize repeats the last step's failure, already answered; the statement goes either way.
Term stmt_finalize_run(Env e, Term* f, IoWork* w) {
  u32       id = (u32)f[0];
  SqliteSt* s  = sqlite_get(&sqlite_sts, id);
  if (s == NULL) {
    return sqlite_bad(e);
  }
  sqlite_lib.finalize(s->st);
  s->db->live -= 1;
  free(s);
  sqlite_del(&sqlite_sts, id);
  return sqlite_unit(e);
}

static void __attribute__((constructor)) stmt_finalize_use(void) {
  io_eff(CID(stmt.finalize), stmt_finalize_run);
}

#endif

#ifdef CID(stmt.bind.text)

Term stmt_bind_text_run(Env e, Term* f, IoWork* w) {
  u64       n    = 0;
  char*     text = io_cstr(e, f[2], &n);
  Term      r    = 0;
  SqliteSt* s    = sqlite_bind_at(e, (u32)f[0], (u32)f[1], &r);
  if (s != NULL) {
    sqlite_hold(s->db->db);
    r = io_nul(text, n) ? sqlite_nul(e)
      : sqlite_bound(e, s, sqlite_lib.bind_text(s->st, (int)(u32)f[1], text, n, SQLITE_COPY, 1));  // SQLITE_UTF8
    sqlite_release(s->db->db);
  }
  free(text);
  return r;
}

static void __attribute__((constructor)) stmt_bind_text_use(void) {
  io_eff(CID(stmt.bind.text), stmt_bind_text_run);
}

#endif

#ifdef CID(stmt.bind.int)

Term stmt_bind_int_run(Env e, Term* f, IoWork* w) {
  Term      r = 0;
  SqliteSt* s = sqlite_bind_at(e, (u32)f[0], (u32)f[1], &r);
  if (s != NULL) {
    sqlite_hold(s->db->db);
    r = sqlite_bound(e, s, sqlite_lib.bind_int(s->st, (int)(u32)f[1], (int64_t)(u32)f[2]));
    sqlite_release(s->db->db);
  }
  return r;
}

static void __attribute__((constructor)) stmt_bind_int_use(void) {
  io_eff(CID(stmt.bind.int), stmt_bind_int_run);
}

#endif

#ifdef CID(stmt.bind.null)

Term stmt_bind_null_run(Env e, Term* f, IoWork* w) {
  Term      r = 0;
  SqliteSt* s = sqlite_bind_at(e, (u32)f[0], (u32)f[1], &r);
  if (s != NULL) {
    sqlite_hold(s->db->db);
    r = sqlite_bound(e, s, sqlite_lib.bind_null(s->st, (int)(u32)f[1]));
    sqlite_release(s->db->db);
  }
  return r;
}

static void __attribute__((constructor)) stmt_bind_null_use(void) {
  io_eff(CID(stmt.bind.null), stmt_bind_null_run);
}

#endif

#ifdef CID(stmt.bind.blob)

// f is stmt, index, len, words: len octets packed little-endian, four to a word.
// Copy of wire_words_octets in wire/effs/wire.c; keep them in step.
Term stmt_bind_blob_run(Env e, Term* f, IoWork* w) {
  u64*  H   = e.mem;
  Term  a   = f[3];
  u64   n   = (u64)(u32)f[2];
  bool  bad = term_tag(a) != TAG_BUF || n > (4ull << blk_cls(a)) || n > 0x7fffffff;
  u64   len = bad ? 0 : n;
  char* buf = io_mem(malloc(len + 1));
  u64   l   = bad ? 0 : blk_loc(H, a);
  char* p   = buf;
  for (u64 i = 0; i < len / 4; i += 1, p += 4) {
    u32 x = (u32)blk_read(H, false, l, (u32)i);
    p[0]  = (char)x;
    p[1]  = (char)(x >> 8);
    p[2]  = (char)(x >> 16);
    p[3]  = (char)(x >> 24);
  }
  u32 last = len % 4 ? (u32)blk_read(H, false, l, (u32)(len / 4)) : 0;
  for (u64 j = 0; j < len % 4; j += 1) {
    p[j] = (char)(last >> (8 * j));
  }
  term_drop(e, a);
  Term      r = 0;
  SqliteSt* s = sqlite_bind_at(e, (u32)f[0], (u32)f[1], &r);
  if (s != NULL) {
    sqlite_hold(s->db->db);
    r = bad ? io_fail(e, SQLITE_MISUSE, "blob length exceeds words")
      : sqlite_bound(e, s, sqlite_lib.bind_blob(s->st, (int)(u32)f[1], buf, len, SQLITE_COPY));
    sqlite_release(s->db->db);
  }
  free(buf);
  return r;
}

static void __attribute__((constructor)) stmt_bind_blob_use(void) {
  io_eff(CID(stmt.bind.blob), stmt_bind_blob_run);
}

#endif

#ifdef CID(stmt.step)

// True: a row is ready. False: done. A failure keeps the statement for reset or finalize.
Term stmt_step_run(Env e, Term* f, IoWork* w) {
  SqliteSt* s = sqlite_get(&sqlite_sts, (u32)f[0]);
  if (s == NULL) {
    return sqlite_bad(e);
  }
  sqlite_hold(s->db->db);
  int  rc = sqlite_lib.step(s->st);
  Term r  = sqlite_stepped(e, s, rc, NULL);
  sqlite_release(s->db->db);
  return r;
}

static void __attribute__((constructor)) stmt_step_use(void) {
  io_eff(CID(stmt.step), stmt_step_run);
}

#endif

#ifdef CID(stmt.step.off)

// A step off the loop
// -------------------
// Trusted:
// - io_work, which Bend's guide documents for effects (call runs once on a helper thread, then pack
//   on the loop) but whose C names a release may change. The assert below fails such a build.
// - A helper touches nothing of Bend's: only the statement, SQLite and libc.
// - While a step runs, its statement is hidden from the registry: no effect can finalize, reset,
//   bind, read or step it, and its database can't close, as the statement still counts as open. A
//   program that ends meanwhile cuts the step off as a kill would, which SQLite's journal is for.
// - The step and the reading of its error text hold the connection's mutex. Whoever else uses that
//   connection waits for it, on the loop too: one connection is one query at a time.
_Static_assert(_Generic(&io_work, Term (*)(IoWork*, void (*)(IoWork*), Term (*)(Env, IoWork*)): 1, default: 0),
  "sqlite.c needs io_work as in bend 2.0.40");

// On a helper thread. data: the statement; then code: rc, text: the error text or NULL.
static void sqlite_step_call(IoWork* w) {
  SqliteSt* s = (SqliteSt*)w->data;
  sqlite_hold(s->db->db);
  int rc  = sqlite_lib.step(s->st);
  w->code = (u32)rc;
  w->text = rc == SQLITE_ROW || rc == SQLITE_DONE ? NULL : strdup(sqlite_lib.errmsg(s->db->db));
  sqlite_release(s->db->db);
}

// Back on the loop. hand: the statement's id.
static Term sqlite_step_pack(Env e, IoWork* w) {
  SqliteSt* s    = (SqliteSt*)w->data;
  char*     says = w->text;
  sqlite_set(&sqlite_sts, (u32)w->hand, s);
  w->data = NULL;
  w->text = NULL;
  Term r = sqlite_stepped(e, s, (int)w->code, says);
  free(says);
  return r;
}

// Answers as stmt.step. Without a mutex, in a SQLite built without threads, it steps on the loop.
Term stmt_step_off_run(Env e, Term* f, IoWork* w) {
  u32       id = (u32)f[0];
  SqliteSt* s  = sqlite_get(&sqlite_sts, id);
  if (s == NULL) {
    return sqlite_bad(e);
  }
  if (sqlite_lib.db_mutex(s->db->db) == NULL) {
    return sqlite_stepped(e, s, sqlite_lib.step(s->st), NULL);
  }
  sqlite_set(&sqlite_sts, id, NULL);
  w->data = (char*)s;
  w->hand = (intptr_t)id;
  return io_work(w, sqlite_step_call, sqlite_step_pack);
}

static void __attribute__((constructor)) stmt_step_off_use(void) {
  io_eff(CID(stmt.step.off), stmt_step_off_run);
}

#endif

#ifdef CID(stmt.reset)

// The rc of sqlite3_reset repeats the last step's failure, already answered; the reset happens either way.
Term stmt_reset_run(Env e, Term* f, IoWork* w) {
  SqliteSt* s = sqlite_get(&sqlite_sts, (u32)f[0]);
  if (s == NULL) {
    return sqlite_bad(e);
  }
  sqlite_lib.reset(s->st);
  s->row = false;
  return sqlite_unit(e);
}

static void __attribute__((constructor)) stmt_reset_use(void) {
  io_eff(CID(stmt.reset), stmt_reset_run);
}

#endif

#ifdef CID(stmt.column.kind)

Term stmt_column_kind_run(Env e, Term* f, IoWork* w) {
  Term      r = 0;
  SqliteSt* s = sqlite_column_at(e, (u32)f[0], (u32)f[1], &r);
  return s == NULL ? r : io_done(e, (Term)(u32)sqlite_lib.column_type(s->st, (int)(u32)f[1]));
}

static void __attribute__((constructor)) stmt_column_kind_use(void) {
  io_eff(CID(stmt.column.kind), stmt_column_kind_run);
}

#endif

#ifdef CID(stmt.column.text)

Term stmt_column_text_run(Env e, Term* f, IoWork* w) {
  Term      r = 0;
  int       i = (int)(u32)f[1];
  SqliteSt* s = sqlite_column_of(e, (u32)f[0], (u32)f[1], 3, &r);
  if (s == NULL) {
    return r;
  }
  const char* p = sqlite_lib.column_text(s->st, i);  // before column_bytes, as SQLite asks
  u64         n = (u64)sqlite_lib.column_bytes(s->st, i);
  return p == NULL ? sqlite_err(e, s->db->db, SQLITE_NOMEM) : io_done(e, io_str(e, p, n));
}

static void __attribute__((constructor)) stmt_column_text_use(void) {
  io_eff(CID(stmt.column.text), stmt_column_text_run);
}

#endif

#ifdef CID(stmt.column.int)

Term stmt_column_int_run(Env e, Term* f, IoWork* w) {
  Term      r = 0;
  SqliteSt* s = sqlite_column_of(e, (u32)f[0], (u32)f[1], 1, &r);
  if (s == NULL) {
    return r;
  }
  int64_t v = sqlite_lib.column_int(s->st, (int)(u32)f[1]);
  return v < 0 || v > UINT32_MAX ? io_fail(e, SQLITE_MISMATCH, "integer outside U32") : io_done(e, (Term)(u32)v);
}

static void __attribute__((constructor)) stmt_column_int_use(void) {
  io_eff(CID(stmt.column.int), stmt_column_int_run);
}

#endif

#ifdef CID(stmt.column.blob)

// The blob as (len, words). Copy of wire_words in wire/effs/wire.c; keep them in step.
Term stmt_column_blob_run(Env e, Term* f, IoWork* w) {
  Term      r = 0;
  int       i = (int)(u32)f[1];
  SqliteSt* s = sqlite_column_of(e, (u32)f[0], (u32)f[1], 4, &r);
  if (s == NULL) {
    return r;
  }
  const char* p    = sqlite_lib.column_blob(s->st, i);  // before column_bytes, as SQLite asks
  u64         n    = (u64)sqlite_lib.column_bytes(s->st, i);
  u64         wn   = (n + 3) / 4;
  u64         d    = 0;
  Term        zero = 0;
  if (p == NULL && n != 0) {
    return sqlite_err(e, s->db->db, SQLITE_NOMEM);
  }
  while ((1ull << d) < wn) {
    d += 1;
  }
  Term a = blk_new(e, false, d, 0, 1, &zero);
  u64  l = blk_loc(e.mem, a);
  for (u64 k = 0; k < n / 4; k += 1, p += 4) {
    blk_write(e.mem, false, l, (u32)k, (u32)(uint8_t)p[0] | (u32)(uint8_t)p[1] << 8 | (u32)(uint8_t)p[2] << 16 | (u32)(uint8_t)p[3] << 24);
  }
  if (n % 4) {
    u32 x = 0;
    for (u64 j = 0; j < n % 4; j += 1) {
      x |= (u32)(uint8_t)p[j] << (8 * j);
    }
    blk_write(e.mem, false, l, (u32)(n / 4), x);
  }
  return io_done(e, io_tup(e, (Term)n, a));
}

static void __attribute__((constructor)) stmt_column_blob_use(void) {
  io_eff(CID(stmt.column.blob), stmt_column_blob_run);
}

#endif

#endif
