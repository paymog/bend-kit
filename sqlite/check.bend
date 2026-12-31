import Base
import ./sqlite.bend as Sqlite

def require(ok: Bool, message: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      IO.die(Unit, 1, message)

def reject(r: Result<&1, &1, U32 & String, U32>, message: String) -> IO(Unit):
  match r:
    case Fail{e}:
      IO.pure(Unit, Unit{})
    case Done{v}:
      IO.die(Unit, 1, message)

def reject_unit(r: Result<&1, &1, U32 & String, Unit>, message: String) -> IO(Unit):
  match r:
    case Fail{e}:
      IO.pure(Unit, Unit{})
    case Done{v}:
      IO.die(Unit, 1, message)

def blob_word(pair: Array<U32> & U32, len: U32) -> Bool:
  (words, first) = pair
  U32.is_eq(len, 3) && U32.is_eq(first, 197121)

def blob_ok(blob: U32 & Array<U32>) -> Bool:
  (len, words) = blob
  blob_word(Array.get(U32, words, 0), len)

def blob_long.at(pair: Array<U32> & U32, w: U32) -> Bool:
  (words, got) = pair
  U32.is_eq(got, w)

def blob_long.next(pair: Array<U32> & U32) -> Bool:
  (words, first) = pair
  +a = U32.is_eq(first, 67305985)
  +b = blob_long.at(Array.get(U32, words, 1), 460293)
  a && b

def blob_long(blob: U32 & Array<U32>) -> Bool:
  (len, words) = blob
  +a = U32.is_eq(len, 7)
  +b = blob_long.next(Array.get(U32, words, 0))
  a && b

def churn(n: Nat) -> IO(Unit):
  match n:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+p:
      do IO<Unit>:
        +db : U32 <- IO.try(U32, Sqlite.db.open(":memory:"))
        +st : U32 <- IO.try(U32, Sqlite.stmt.prepare(db, "SELECT 1"))
        row : Bool <- IO.try(Bool, Sqlite.stmt.step(st))
        require(row, "churn SELECT missed row")
        IO.try(Unit, Sqlite.stmt.finalize(st))
        IO.try(Unit, Sqlite.db.close(db))
        stale : Result<&1, &1, U32 & String, U32> <- Sqlite.stmt.prepare(db, "SELECT 1")
        reject(stale, "churn closed database accepted a statement")
        churn(p)

# Runs a statement that returns no row.
def run(db: U32, sql: String) -> IO(Unit):
  do IO<Unit>:
    +st : U32 <- IO.try(U32, Sqlite.stmt.prepare(db, sql))
    held : Bool <- IO.try(Bool, Sqlite.stmt.step(st))
    require(Bool.not(held), "the statement returned a row")
    IO.try(Unit, Sqlite.stmt.finalize(st))

def transactions(n: Nat, +db: U32) -> IO(Unit):
  match n:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+p:
      do IO<Unit>:
        run(db, "BEGIN IMMEDIATE")
        run(db, "UPDATE moves SET x = x + 1")
        run(db, "COMMIT")
        transactions(p, db)

def ended(r: Maybe<&1, Unit>) -> IO(Unit):
  match r:
    case Some{u}:
      IO.pure(Unit, Unit{})
    case None{}:
      IO.die(Unit, 1, "a fiber ended early")

# stmt.step lets no other fiber run, so two fibers can each run whole transactions on one connection.
def whole_transactions(+db: U32) -> IO(Unit):
  do IO<Unit>:
    run(db, "CREATE TABLE moves (x INTEGER)")
    +a : Chan(Unit) <- IO.fork(Unit, transactions(3n, db))
    +b : Chan(Unit) <- IO.fork(Unit, transactions(3n, db))
    first : Maybe<&1, Unit> <- Chan.recv(Unit, a)
    ended(first)
    second : Maybe<&1, Unit> <- Chan.recv(Unit, b)
    ended(second)

def main() -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- IO.try(U32, Sqlite.db.open(":memory:"))
    +create : U32 <- IO.try(U32, Sqlite.stmt.prepare(db, "CREATE TABLE items (id INTEGER, name TEXT, data BLOB, optional TEXT)"))
    created : Bool <- IO.try(Bool, Sqlite.stmt.step(create))
    require(Bool.not(created), "CREATE returned a row")
    IO.try(Unit, Sqlite.stmt.finalize(create))
    +insert : U32 <- IO.try(U32, Sqlite.stmt.prepare(db, "INSERT INTO items VALUES (?, ?, ?, ?)"))
    IO.try(Unit, Sqlite.stmt.bind.int(insert, 1, 42))
    IO.try(Unit, Sqlite.stmt.bind.text(insert, 2, "café'; DROP TABLE items; --"))
    IO.try(Unit, Sqlite.stmt.bind.blob(insert, 3, 3, [197121 : U32*1n]))
    IO.try(Unit, Sqlite.stmt.bind.null(insert, 4))
    inserted : Bool <- IO.try(Bool, Sqlite.stmt.step(insert))
    require(Bool.not(inserted), "INSERT returned a row")
    IO.try(Unit, Sqlite.stmt.finalize(insert))
    +query : U32 <- IO.try(U32, Sqlite.stmt.prepare(db, "SELECT id, name, data, optional FROM items WHERE id = ?"))
    IO.try(Unit, Sqlite.stmt.bind.int(query, 1, 42))
    row : Bool <- IO.try(Bool, Sqlite.stmt.step(query))
    require(row, "SELECT missed inserted row")
    number : U32 <- IO.try(U32, Sqlite.stmt.column.int(query, 0))
    name : String <- IO.try(String, Sqlite.stmt.column.text(query, 1))
    blob : U32 & Array<U32> <- IO.try(U32 & Array<U32>, Sqlite.stmt.column.blob(query, 2))
    kind : U32 <- IO.try(U32, Sqlite.stmt.column.kind(query, 3))
    require(U32.is_eq(number, 42) && String.eq(name, "café'; DROP TABLE items; --") && blob_ok(blob) &&
      U32.is_eq(kind, 5), "selected columns differ")
    done : Bool <- IO.try(Bool, Sqlite.stmt.step(query))
    require(Bool.not(done), "SELECT returned extra rows")
    IO.try(Unit, Sqlite.stmt.reset(query))
    again : Bool <- IO.try(Bool, Sqlite.stmt.step(query))
    require(again, "reset lost bindings")
    busy : Result<&1, &1, U32 & String, Unit> <- Sqlite.db.close(db)
    reject_unit(busy, "closed a database with a live statement")
    IO.try(Unit, Sqlite.stmt.finalize(query))
    +long : U32 <- IO.try(U32, Sqlite.stmt.prepare(db, "SELECT hex(?1), ?1"))
    IO.try(Unit, Sqlite.stmt.bind.blob(long, 1, 7, Array.set(U32, [67305985 : U32*2n], 1, 460293)))
    held : Bool <- IO.try(Bool, Sqlite.stmt.step(long))
    require(held, "SELECT missed the long blob")
    hexed : String <- IO.try(String, Sqlite.stmt.column.text(long, 0))
    back : U32 & Array<U32> <- IO.try(U32 & Array<U32>, Sqlite.stmt.column.blob(long, 1))
    require(String.eq(hexed, "01020304050607") && blob_long(back), "a blob of seven octets differs")
    IO.try(Unit, Sqlite.stmt.finalize(long))
    +off : U32 <- IO.try(U32, Sqlite.stmt.prepare(db, "SELECT id FROM items"))
    found : Bool <- IO.try(Bool, Sqlite.stmt.step.off(off))
    require(found, "stmt.step.off missed the row")
    same : U32 <- IO.try(U32, Sqlite.stmt.column.int(off, 0))
    require(U32.is_eq(same, 42), "stmt.step.off read another row")
    more : Bool <- IO.try(Bool, Sqlite.stmt.step.off(off))
    require(Bool.not(more), "stmt.step.off returned extra rows")
    IO.try(Unit, Sqlite.stmt.finalize(off))
    whole_transactions(db)
    extra : Result<&1, &1, U32 & String, U32> <- Sqlite.stmt.prepare(db, "SELECT 1; SELECT 2")
    reject(extra, "multiple statements accepted")
    IO.try(Unit, Sqlite.db.close(db))
    stale : Result<&1, &1, U32 & String, U32> <- Sqlite.stmt.prepare(db, "SELECT 1")
    reject(stale, "closed database accepted a statement")
    churn(200n)
    IO.print("sqlite smoke ok")
