// Process
// =======
// spawn, run.raw, and run.bounded.raw: libc posix_spawnp through bun:ffi with
// CLOEXEC pipes and child FD isolation (addclosefrom_np(3) on Linux,
// POSIX_SPAWN_CLOEXEC_DEFAULT on macOS). run.raw and run.bounded.raw drive
// pipe IO, leader wait, and WNOHANG reap cooperatively through io_park_on so
// sibling Bend fibers stay responsive. Bun never allocates a pidfd or reaps.
// wait: WNOHANG waitpid on tracked pid (not Bun promises, which stall under io_run).

function process_einval() {
  return 22;
}

function process_words(b, n) {
  const w = Math.ceil(n / 4);
  let size = 1;
  while (size < w) {
    size *= 2;
  }
  const a = Array(size).fill(0);
  for (let i = 0; i < n; i += 1) {
    a[i >> 2] = (a[i >> 2] | (b[i] << (8 * (i & 3)))) >>> 0;
  }
  return io_tup(n, a);
}

// null when n runs past the words.
function process_words_octets(n, a) {
  n = Number(n);
  if (n > 4 * a.length) {
    return null;
  }
  const b = new Uint8Array(n);
  for (let i = 0; i < n; i += 1) {
    b[i] = (a[i >> 2] >>> (8 * (i & 3))) & 255;
  }
  return b;
}

function process_has_nul(s) {
  for (let i = 0; i < s.length; i += 1) {
    if (s.charCodeAt(i) === 0) {
      return true;
    }
  }
  return false;
}

function process_parse_env(xs) {
  const overlay = Object.create(null);
  for (let cur = xs; cur.$ === "Con"; cur = cur.tail) {
    const entry = cur.head;
    if (process_has_nul(entry)) {
      return null;
    }
    const eq = entry.indexOf("=");
    if (eq <= 0) {
      return null;
    }
    overlay[entry.slice(0, eq)] = entry.slice(eq + 1);
  }
  return overlay;
}

function process_env(xs) {
  const overlay = process_parse_env(xs);
  if (overlay === null) {
    return null;
  }
  return { ...process.env, ...overlay };
}

function process_argv(cmd, args) {
  if (process_has_nul(cmd)) {
    return null;
  }
  const argv = [cmd];
  for (let cur = args; cur.$ === "Con"; cur = cur.tail) {
    const a = cur.head;
    if (process_has_nul(a)) {
      return null;
    }
    argv.push(a);
  }
  return argv;
}

function process_result(code, out, err) {
  return io_tup(code >>> 0, io_tup(out, err));
}

function process_exit_status(st) {
  if ((st & 0x7f) !== 0) {
    return ((st & 0x7f) + 128) >>> 0;
  }
  return (st >> 8) >>> 0;
}

function process_exit_code(proc, code) {
  if (code !== null && code !== undefined) {
    return code >>> 0;
  }
  const signal = require("os").constants.signals[proc.signalCode];
  return signal === undefined ? 127 : (128 + signal) >>> 0;
}

function process_host_fail(e) {
  if (typeof e?.errno === "number") {
    return Math.abs(e.errno);
  }
  if (e?.code === "ENOENT") {
    return 2;
  }
  return process_einval();
}

const process_spawned = new Set();

function process_bounded_libc() {
  if (process_bounded_libc.lib === undefined) {
    const ffi = require("bun:ffi");
    const mac = process.platform === "darwin";
    const T = { i: "i32", h: "i16", p: "ptr", U: "u64", I: "i64" };
    const closeSym = mac
      ? " posix_spawn_file_actions_addclose:pi>i"
      : " posix_spawn_file_actions_addclosefrom_np:pi>i";
    process_bounded_libc.lib = ffi.dlopen(mac ? "libSystem.dylib" : "libc.so.6",
      Object.fromEntries(("posix_spawnp:pppppp>i posix_spawn_file_actions_init:p>i"
        + " posix_spawn_file_actions_destroy:p>i posix_spawn_file_actions_adddup2:pii>i"
        + closeSym + " posix_spawn_file_actions_addchdir_np:pp>i"
        + " posix_spawnattr_init:p>i posix_spawnattr_destroy:p>i posix_spawnattr_setflags:ph>i"
        + " posix_spawnattr_setpgroup:pi>i posix_spawnattr_setsigdefault:pp>i"
        + " posix_spawnattr_setsigmask:pp>i sigemptyset:p>i sigaddset:pi>i sigaction:ipp>i"
        + " pipe:p>i write:ipU>I waitid:iipi>i waitpid:ipi>i kill:ii>i").split(" ")
        .map((s) => {
          const [name, args, ret] = s.split(/[:>]/);
          return [name, { args: [...args].map((a) => T[a]), returns: T[ret] }];
        }))).symbols;
    process_bounded_libc.mac = mac;
  }
  return process_bounded_libc;
}

function process_cstr(s) {
  return Buffer.from(s + "\0", "utf8");
}

// A NULL-terminated char* array; keep holds the strings alive.
function process_cstr_array(xs, keep) {
  const { ptr } = require("bun:ffi");
  const arr = new BigUint64Array(xs.length + 1);
  xs.forEach((x, i) => {
    const b = process_cstr(x);
    keep.push(b);
    arr[i] = BigInt(ptr(b));
  });
  keep.push(arr);
  return arr;
}

// True when the kernel would reap our children by itself (SIGCHLD ignored or
// SA_NOCLDWAIT): a leader's pid could then be reused before the group kill.
function process_autoreaps(c) {
  const { ptr, read } = require("bun:ffi");
  const sa = new Uint8Array(256);
  if (c.lib.sigaction(c.mac ? 20 : 17, null, ptr(sa)) < 0) {
    return true;
  }
  const handler = read.u64(ptr(sa), 0);
  const flags = read.i32(ptr(sa), c.mac ? 12 : 136);
  return handler === 1n || (flags & (c.mac ? 0x20 : 2)) !== 0;
}

// 0 while the leader is our unreaped child (exited.v tells whether it has
// exited); else the errno, such as ECHILD once anything else reaped it.
function process_leader_held(c, pid, exited) {
  const { ptr, read } = require("bun:ffi");
  const sys = io_sys();
  const info = new Uint8Array(256);
  const flags = 4 | 1 | (c.mac ? 0x20 : 0x01000000);
  for (;;) {
    info.fill(0);
    // P_PID is 1 on both Linux and macOS; 0 is P_ALL, which ignores pid.
    if (c.lib.waitid(1, pid, ptr(info), flags) === 0) {
      exited.v = read.i32(ptr(info), c.mac ? 12 : 16) !== 0;
      return 0;
    }
    const code = sys.errno();
    if (code !== 4) {
      return code;
    }
  }
}

// Spawns argv with three CLOEXEC pipes and child FD isolation (fds >= 3
// closed in the child). When opts.group is true, starts a new process group.
// When opts.nonblock is true, sets O_NONBLOCK on the parent-side pipe fds.
function process_posix_spawn(c, argv, environment, cwd, opts) {
  const { ptr } = require("bun:ffi");
  const sys = io_sys();
  const fds = new Int32Array(6).fill(-1);
  const close_all = () => fds.forEach((fd) => fd >= 0 && sys.close(fd));
  for (let i = 0; i < 6; i += 2) {
    if (c.lib.pipe(ptr(fds.subarray(i, i + 2))) < 0) {
      const code = sys.errno();
      close_all();
      return { code };
    }
  }
  for (const fd of fds) {
    if (sys.fcntl(fd, 2, 1) < 0) {
      const code = sys.errno();
      close_all();
      return { code };
    }
  }
  if (opts.nonblock) {
    const nonblock = c.mac ? 0x4 : 0x800;
    for (const fd of [fds[1], fds[2], fds[4]]) {
      const fl = sys.fcntl(fd, 3, 0);
      if (fl < 0 || sys.fcntl(fd, 4, fl | nonblock) < 0) {
        const code = sys.errno();
        close_all();
        return { code };
      }
    }
  }
  const keep = [];
  const args = process_cstr_array(argv, keep);
  const envp = process_cstr_array(Object.entries(environment).map(([k, v]) => k + "=" + v), keep);
  const dir = process_cstr(cwd);
  keep.push(dir);
  const actions = new Uint8Array(256);
  const attrs = new Uint8Array(512);
  const defaults = new Uint8Array(128);
  const mask = new Uint8Array(128);
  const pid = new Int32Array(1);
  let rc = c.lib.posix_spawn_file_actions_init(ptr(actions));
  if (rc !== 0) {
    close_all();
    return { code: rc };
  }
  rc = c.lib.posix_spawn_file_actions_addchdir_np(ptr(actions), ptr(dir));
  rc = rc || c.lib.posix_spawn_file_actions_adddup2(ptr(actions), fds[0], 0);
  rc = rc || c.lib.posix_spawn_file_actions_adddup2(ptr(actions), fds[3], 1);
  rc = rc || c.lib.posix_spawn_file_actions_adddup2(ptr(actions), fds[5], 2);
  if (c.mac) {
    for (const fd of fds) {
      if (fd > 2) {
        rc = rc || c.lib.posix_spawn_file_actions_addclose(ptr(actions), fd);
      }
    }
  } else {
    rc = rc || c.lib.posix_spawn_file_actions_addclosefrom_np(ptr(actions), 3);
  }
  let attrs_ready = false;
  if (rc === 0) {
    rc = c.lib.posix_spawnattr_init(ptr(attrs));
    attrs_ready = rc === 0;
  }
  if (rc === 0) {
    c.lib.sigemptyset(ptr(defaults));
    c.lib.sigaddset(ptr(defaults), 13);
    c.lib.sigemptyset(ptr(mask));
    rc = c.lib.posix_spawnattr_setsigdefault(ptr(attrs), ptr(defaults));
    rc = rc || c.lib.posix_spawnattr_setsigmask(ptr(attrs), ptr(mask));
    let flags = 0x04 | 0x08;
    if (c.mac) {
      // POSIX_SPAWN_CLOEXEC_DEFAULT (Darwin <sys/spawn.h>): close all fds not
      // targeted by file_actions.
      flags |= 0x4000;
    }
    if (opts.group) {
      flags |= 0x02;
      rc = rc || c.lib.posix_spawnattr_setpgroup(ptr(attrs), 0);
    }
    rc = rc || c.lib.posix_spawnattr_setflags(ptr(attrs), flags);
  }
  if (rc === 0) {
    rc = c.lib.posix_spawnp(ptr(pid), ptr(keep[0]), ptr(actions), ptr(attrs), ptr(args), ptr(envp));
  }
  void keep.length;
  if (attrs_ready) {
    c.lib.posix_spawnattr_destroy(ptr(attrs));
  }
  c.lib.posix_spawn_file_actions_destroy(ptr(actions));
  for (const i of [0, 3, 5]) {
    sys.close(fds[i]);
    fds[i] = -1;
  }
  if (rc !== 0) {
    close_all();
    return { code: rc };
  }
  return { code: 0, pid: pid[0], in_w: fds[1], out_r: fds[2], err_r: fds[4] };
}

// Non-blocking cooperative three-pipe pump, leader-exit wait, and WNOHANG reap
// driven through io_park_on so sibling Bend fibers stay responsive.
function process_run_async(cmd, args, env, cwd, len, stdin, ms, max_out, bounded, k) {
  const argv = process_argv(cmd, args);
  if (argv === null || process_has_nul(cwd)) {
    return io_fail(process_einval());
  }
  const environment = process_env(env);
  if (environment === null) {
    return io_fail(process_einval());
  }
  const inb = process_words_octets(len, stdin);
  if (inb === null) {
    return io_fail(process_einval());
  }
  const echild = 10;
  let c;
  try {
    c = process_bounded_libc();
  } catch (e) {
    return io_fail(process_errno_named("ENOSYS"));
  }
  if (bounded && process_autoreaps(c)) {
    return io_fail(echild);
  }
  const ms_num = Number(ms);
  const limit = Number(max_out);
  const deadline = ms_num ? performance.now() + ms_num : 0;
  const job = process_posix_spawn(c, argv, environment, cwd, { group: bounded, nonblock: true });
  if (job.code) {
    return io_fail(job.code);
  }

  const { ptr } = require("bun:ffi");
  const sys = io_sys();
  const eagain = c.mac ? 35 : 11;
  const etimedout_code = etimedout();
  const fds = { in: inb.length ? job.in_w : -1, out: job.out_r, err: job.err_r };
  if (!inb.length) {
    sys.close(job.in_w);
  }
  const close = (name) => {
    if (fds[name] >= 0) {
      sys.close(fds[name]);
      fds[name] = -1;
    }
  };
  const close_all = () => {
    close("in");
    close("out");
    close("err");
  };
  const chunks = { out: [], err: [] };
  const lens = { out: 0, err: 0 };
  const buf = new Uint8Array(65536);
  const status = new Int32Array(1);
  const exited = { v: false };
  let written = 0;
  let failed = 0;
  let phase = "pump";
  let nap = 1;
  let tick = 0;

  const park_timer = (at) => {
    io_park_on(undefined, false, k, step, at);
    return undefined;
  };

  const step = () => {
    if (phase === "pump") {
      let progressed = false;
      let ops = 0;
      const max_ops = 32;
      while (fds.in >= 0 && !failed && ops < max_ops) {
        const r = Number(c.lib.write(fds.in, ptr(inb, written), inb.length - written));
        if (r < 0) {
          const code = sys.errno();
          if (code === 4) {
            continue;
          }
          if (code === eagain) {
            break;
          }
          if (code === 32) {
            close("in");
            progressed = true;
            break;
          }
          failed = code;
          break;
        }
        if (r === 0) {
          break;
        }
        written += r;
        progressed = true;
        ops += 1;
        if (written >= inb.length) {
          close("in");
        }
      }
      for (const n of ["out", "err"]) {
        while (fds[n] >= 0 && !failed && ops < max_ops) {
          const r = Number(sys.read(fds[n], ptr(buf), buf.length));
          if (r < 0) {
            const code = sys.errno();
            if (code === 4) {
              continue;
            }
            if (code === eagain) {
              break;
            }
            failed = code;
            break;
          }
          if (r === 0) {
            close(n);
            progressed = true;
            break;
          }
          if (limit && r > limit - lens[n]) {
            failed = 27;
            break;
          }
          chunks[n].push(Buffer.from(buf.subarray(0, r)));
          lens[n] += r;
          progressed = true;
          ops += 1;
        }
      }
      if (!failed && (fds.out >= 0 || fds.err >= 0) && deadline && performance.now() >= deadline) {
        failed = etimedout_code;
      }
      if (failed || (fds.out < 0 && fds.err < 0)) {
        close_all();
        nap = 1;
        phase = "wait_leader";
      } else {
        nap = progressed ? 1 : Math.min(nap * 2, 16);
        if (ops >= max_ops) {
          return park_timer(performance.now());
        }
        const open = ["in", "out", "err"].filter((n) => fds[n] >= 0);
        if (open.length === 1) {
          const only = open[0];
          io_park_on(fds[only], only === "in", k, step, deadline || undefined);
          return undefined;
        }
        // With 2-3 pipes open, io_park_on watches one fd and wakes on a timer
        // capped at 16 ms (4 ms while stdin is open) for the life of the child.
        const now = performance.now();
        const watch_in = fds.in >= 0 && (tick++ & 1) === 1;
        const watch_fd = watch_in ? fds.in : (fds.out >= 0 ? fds.out : fds.err);
        const cap = fds.in >= 0 ? Math.min(nap, 4) : nap;
        const next_at = deadline ? Math.min(deadline, now + cap) : now + cap;
        io_park_on(watch_fd, watch_in, k, step, next_at);
        return undefined;
      }
    }

    if (phase === "wait_leader") {
      if (!bounded) {
        if (failed) {
          c.lib.kill(job.pid, 9);
        }
        nap = 1;
        phase = "reap";
      } else {
        // If the leader was already reaped, do not signal the group: its ID may
        // have been reused. The caller must not reap the leader concurrently;
        // this ownership check and the group signal are not atomic.
        if (failed) {
          if (process_leader_held(c, job.pid, exited) !== 0) {
            return io_fail(echild);
          }
          c.lib.kill(-job.pid, 9);
          nap = 1;
          phase = "reap";
        } else {
          const r = process_leader_held(c, job.pid, exited);
          if (r !== 0) {
            return io_fail(echild);
          }
          if (exited.v) {
            c.lib.kill(-job.pid, 9);
            nap = 1;
            phase = "reap";
          } else if (deadline && performance.now() >= deadline) {
            failed = etimedout_code;
            c.lib.kill(-job.pid, 9);
            nap = 1;
            phase = "reap";
          } else {
            const now = performance.now();
            const next_at = deadline ? Math.min(deadline, now + nap) : now + nap;
            nap = Math.min(nap * 2, 16);
            return park_timer(next_at);
          }
        }
      }
    }

    for (;;) {
      status[0] = 0;
      const r = Number(c.lib.waitpid(job.pid, ptr(status), 1));
      if (r > 0) {
        if (failed) {
          return io_fail(failed);
        }
        const out = Buffer.concat(chunks.out);
        const err = Buffer.concat(chunks.err);
        return io_done(process_result(
          process_exit_status(status[0]),
          process_words(out, out.length),
          process_words(err, err.length),
        ));
      }
      if (r === 0) {
        const next_at = performance.now() + nap;
        nap = Math.min(nap * 2, 16);
        return park_timer(next_at);
      }
      const code = sys.errno();
      if (code === 4) {
        continue;
      }
      if (!failed) {
        failed = code;
      }
      return io_fail(failed);
    }
  };

  return step();
}

function run_raw(cmd, args, env, cwd, len, stdin, k) {
  return process_run_async(cmd, args, env, cwd, len, stdin, 0, 0, false, k);
}

// Like run_raw, in a new process group, with a deadline and a per-stream
// output cap. This call owns the group leader through cleanup and final reap.
function run_bounded_raw(cmd, args, env, cwd, len, stdin, ms, max_out, k) {
  return process_run_async(cmd, args, env, cwd, len, stdin, ms, max_out, true, k);
}

function process_errno_named(name) {
  const code = require("os").constants.errno[name];
  return typeof code === "number" ? code : process_einval();
}

function spawn(cmd, args, env, cwd) {
  const argv = process_argv(cmd, args);
  if (argv === null || process_has_nul(cwd)) {
    return io_fail(process_einval());
  }
  const environment = process_env(env);
  if (environment === null) {
    return io_fail(process_einval());
  }
  let c;
  try {
    c = process_bounded_libc();
  } catch (e) {
    return io_fail(process_errno_named("ENOSYS"));
  }
  const job = process_posix_spawn(c, argv, environment, cwd, { group: false, nonblock: false });
  if (job.code) {
    return io_fail(job.code);
  }
  const child_pid = job.pid >>> 0;
  process_spawned.add(child_pid);
  const files = io_tup(job.in_w, io_tup(job.out_r, job.err_r));
  return io_done(io_tup(child_pid, files));
}

// The host's ETIMEDOUT: 110 on Linux, 60 on macOS.
function etimedout() {
  const code = require("os").constants.errno.ETIMEDOUT;
  return (typeof code === "number" ? code : (process.platform === "darwin" ? 60 : 110)) >>> 0;
}

function process_wait(pid, ms, k) {
  const n = Number(pid);
  if (!Number.isInteger(n) || n < 1 || n > 2147483647) {
    return io_fail(process_einval());
  }
  if (!process_spawned.has(n)) {
    return io_fail(10);
  }
  let c;
  try {
    c = process_bounded_libc();
  } catch (e) {
    return io_fail(process_errno_named("ENOSYS"));
  }
  const { ptr } = require("bun:ffi");
  const sys = io_sys();
  const deadline = ms === 0 ? 0 : performance.now() + ms;
  const status = new Int32Array(1);
  const check = () => {
    status[0] = 0;
    const r = Number(c.lib.waitpid(n, ptr(status), 1));
    if (r > 0) {
      process_spawned.delete(n);
      return io_done(process_exit_status(status[0]));
    }
    if (r < 0) {
      const code = sys.errno();
      if (code !== 4) {
        process_spawned.delete(n);
        return io_fail(code);
      }
    }
    const now = performance.now();
    if (deadline !== 0 && now >= deadline) {
      return io_fail(etimedout());
    }
    io_park_on(undefined, false, k, check,
      deadline === 0 ? now + 5 : Math.min(now + 5, deadline));
    return undefined;
  };
  return check();
}

function wait(pid, k) {
  return process_wait(pid, 0, k);
}

function wait_deadline(pid, ms, k) {
  return process_wait(pid, ms, k);
}

function kill(pid, signal) {
  if (!Number.isInteger(pid) || pid < 1 || pid > 2147483647 ||
      !Number.isInteger(signal) || signal < 0 || signal > 2147483647) {
    return io_fail(process_einval());
  }
  try {
    process.kill(pid, signal);
    return io_done({$: CID(Unit)});
  } catch (e) {
    return io_fail(process_host_fail(e));
  }
}

function read_stdin(max, k) {
  const sys = io_sys();
  const len = Math.min(Number(max), 2147483647);
  const b = new Uint8Array(Math.max(len, 1));
  if (len === 0) {
    return io_done(process_words(b, 0));
  }
  const go = () => {
    const n = Number(sys.read(0, sys.ptr(b), len));
    if (n < 0) {
      const code = sys.errno();
      if (code === (sys.mac ? 35 : 11) || code === 4) {
        io_park_on(0, false, k, go);
        return undefined;
      }
      return io_fail(code);
    }
    return io_done(process_words(b, n));
  };
  io_park_on(0, false, k, go);
  return undefined;
}

function exit_raw(code) {
  process.exit(Number(code));
  return { $: CID(Unit) };
}

function cwd() {
  try {
    return io_done(process.cwd());
  } catch (e) {
    return io_fail(Math.abs(e.errno ?? 5));
  }
}

function chdir(path) {
  if (process_has_nul(path)) {
    return io_fail(process_einval());
  }
  try {
    process.chdir(path);
    return io_done({ $: CID(Unit) });
  } catch (e) {
    const code = e.errno ?? (e.code === "ENOENT" ? 2 : e.code === "EACCES" ? 13 : e.code === "ERR_INVALID_ARG_TYPE" ? 22 : 5);
    return io_fail(Math.abs(code));
  }
}

function hostname() {
  try {
    return io_done(require("os").hostname());
  } catch (e) {
    return io_fail(Math.abs(e.errno ?? 5));
  }
}

function pid() {
  return process.pid >>> 0;
}

let process_signal_native;

function signal_poll() {
  if (process_signal_native === undefined) {
    // Bend's synchronous IO loop does not dispatch Bun's JS signal callbacks.
    // A C handler only stores sig_atomic_t; never enter JavaScript from a signal.
    const fs = require("fs");
    const os = require("os");
    const path = require("path");
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), "bend-kit-signal-"));
    const file = path.join(dir, "signal.c");
    try {
      fs.writeFileSync(file, `
        #include <signal.h>
        static volatile sig_atomic_t pending;
        static void on_signal(int sig) { pending = sig; }
        int process_signal_poll(void) {
          static int installed;
          if (!installed) {
            struct sigaction sa = {0};
            sa.sa_handler = on_signal;
            sigemptyset(&sa.sa_mask);
            sigaction(SIGINT, &sa, 0);
            sigaction(SIGTERM, &sa, 0);
            installed = 1;
          }
          int value = pending;
          pending = 0;
          return value;
        }
      `);
      process_signal_native = require("bun:ffi").cc({
        source: file,
        symbols: { process_signal_poll: { args: [], returns: "i32" } },
      }).symbols.process_signal_poll;
    } finally {
      fs.unlinkSync(file);
      fs.rmdirSync(dir);
    }
  }
  return process_signal_native() >>> 0;
}

io_eff(CID(run.raw), run_raw);
io_eff(CID(run.bounded.raw), run_bounded_raw);
io_eff(CID(spawn), spawn);
io_eff(CID(wait), wait);
io_eff(CID(wait.deadline), wait_deadline);
io_eff(CID(kill), kill);
io_eff(CID(etimedout), etimedout);
io_eff(CID(read_stdin), read_stdin);
io_eff(CID(exit.raw), exit_raw);
io_eff(CID(cwd), cwd);
io_eff(CID(chdir), chdir);
io_eff(CID(hostname), hostname);
io_eff(CID(pid), pid);
io_eff(CID(signal.poll), signal_poll);
