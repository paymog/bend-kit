# Dependency plans with proved order and closure, incremental invalidation, and a build runner.
import Base
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes
import bend-kit-hash@0.4.4.0/hash.bend as Hash
import bend-kit-files@0.6.4.0/files.bend as Files
import bend-kit-files@0.6.4.0/pure.bend as Path
import bend-kit-process@0.8.4.0/process.bend as Proc
import bend-kit-collections@0.4.1.0/omap.bend as OMap
import bend-kit-collections@0.4.1.0/order.bend as Order
import ./pure.bend as Pure

# Builds
# ------

# Equal strings, as the order that build indexes them by sees them.
def String.same(a: String, b: String) -> Bool:
  Cmp.is_eq(Order.string(a, b))

# A node with its command and the source files it reads.
type Task is Data:
  # argv is the command and its arguments; an empty argv is a group with no command.
  Task{id: String, deps: List<&2, String>, argv: List<&2, String>, inputs: List<&2, String>}

def Run(-A: Type) -> Type:
  IO(Result<&1, &1, U32 & String, A>)

def Run.pure(-A: Type, x: A) -> Run(A):
  IO.pure(Result<&1, &1, U32 & String, A>, Done{x})

def Run.fail(-A: Type, e: U32 & String) -> Run(A):
  IO.pure(Result<&1, &1, U32 & String, A>, Fail{e})

def Run.next(-A: Type, -B: Type, r: Result<&1, &1, U32 & String, A>, f: A -> Run(B)) -> Run(B):
  match r:
    case Done{x}:
      f(x)
    case Fail{e}:
      Run.fail(B, e)

def Run.bind(-A: Type, -B: Type, m: Run(A), f: A -> Run(B)) -> Run(B):
  IO.bind(Result<&1, &1, U32 & String, A>, Result<&1, &1, U32 & String, B>, m, r => Run.next(A, B, r, f))

def Run.lift(-A: Type, m: IO(A)) -> Run(A):
  IO.bind(A, Result<&1, &1, U32 & String, A>, m, x => Run.pure(A, x))

def Task.node(t: Task) -> Pure.Node<String>:
  match t:
    case Task{id, ds, a, i}:
      Pure.Node{id, ds}

def graph(ts: List<&2, Task>) -> List<&2, Pure.Node<String>>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, r}:
      Task.node(t) <> graph(r)

# Each task by id; the first task with an id wins.
def tidx(ts: List<&2, Task>) -> OMap.OMap<String, Task>:
  match ts:
    case Nil{}:
      OMap.OMap.new(String, Task)
    case Con{Task{+id, ds, a, i}, r}:
      OMap.OMap.put(~String, ~Task, ~Order.string, tidx(r), id, Task{id, ds, a, i})

def task(+ti: OMap.OMap<String, Task>, +k: String) -> Maybe<&2, Task>:
  OMap.OMap.get(~String, ~Task, ~Order.string, ti, k)

def id.char(c: Char) -> Bool:
  +n = Char.to_u32(c)
  Bool.and((n >= 32 : U32), (n <= 126 : U32))

def id.chars(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{c, t}:
      Bool.and(id.char(c), id.chars(t))

# A stamp file holds one id per line, so an id is printable ASCII and not empty.
def id.ok(+s: String) -> Bool:
  Bool.and(Bool.not(String.is_empty(s)), id.chars(s))

def ids.bad(ts: List<&2, Task>) -> Maybe<&2, String>:
  match ts:
    case Nil{}:
      None{}
    case Con{Task{+id, ds, a, i}, r}:
      Pure.when(Maybe<&2, String>, u => ids.bad(r), Bool.not(id.ok(id)), Some{id})

def Error.show(e: Pure.Error<String>) -> String:
  match e:
    case Pure.Missing{n, Nil{}}:
      "missing node " ++ n
    case Pure.Missing{n, chain}:
      "missing node " ++ n ++ ", required by " ++ String.join(chain, " -> ")
    case Pure.Cycle{path}:
      "cycle: " ++ String.join(path, " -> ")
    case Pure.Refused{}:
      "the plan check refused the candidate; this is a planner bug"

def Status.show(s: Pure.Status) -> String:
  match s:
    case Pure.Built{}:
      "built"
    case Pure.Fresh{}:
      "fresh"
    case Pure.Failed{}:
      "failed"
    case Pure.Skipped{}:
      "skipped"

# Each code point in decimal, so distinct strings give distinct text.
def text(s: String) -> String:
  match s:
    case SNil{}:
      ""
    case SCon{c, t}:
      U32.show(Char.to_u32(c)) ++ "," ++ text(t)

def texts(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{x, t}:
      text(x) ++ ";" ++ texts(t)

def digest.of(r: Bytes.Bytes & Hash.W64) -> String:
  match r:
    case (b, Hash.W64{hi, lo}):
      U32.show(hi) ++ "." ++ U32.show(lo)

def digest(b: Bytes.Bytes) -> String:
  digest.of(Hash.xxh64(b, Hash.W64{0, 0}))

def file.end(empty: Bool, f: File, acc: Bytes.Bytes, b: Bytes.Bytes, k: File -> Bytes.Bytes -> IO(Bytes.Bytes)) -> IO(Bytes.Bytes):
  match empty:
    case True{}:
      do IO<Bytes.Bytes>:
        File.close(f)
        return acc
    case False{}:
      k(f)(Bytes.append(acc, b))

def file.got(r: File & Result<&1, &1, U32 & String, Bytes.Bytes>, acc: Bytes.Bytes, k: File -> Bytes.Bytes -> IO(Bytes.Bytes)) -> IO(Bytes.Bytes):
  match r:
    case (f, Fail{e}):
      do IO<Bytes.Bytes>:
        File.close(f)
        return Bytes.append(acc, Bytes.from_string("unreadable"))
    case (f, Done{b}):
      Bytes.Bytes{+len, buf} = b
      file.end(U32.is_eq(len, 0), f, acc, Bytes.Bytes{len, buf}, k)

# The rest of f, read 1 MiB at a time, in at most n reads.
def file.more(n: Nat, f: File, acc: Bytes.Bytes) -> IO(Bytes.Bytes):
  match n:
    case 0n:
      do IO<Bytes.Bytes>:
        File.close(f)
        return acc
    case 1n+m:
      IO.bind(File & Result<&1, &1, U32 & String, Bytes.Bytes>, Bytes.Bytes, Files.read_bytes(f, 1048576),
        r => file.got(r, acc, g => b => file.more(m, g, b)))

def file.opened(r: Result<&1, &1, U32 & String, File>) -> IO(String):
  match r:
    case Fail{e}:
      IO.pure(String, "m")
    case Done{f}:
      IO.bind(Bytes.Bytes, String, file.more(4097n, f, Bytes.new(0)), b => IO.pure(String, "f" ++ digest(b)))

# "m" when path does not open, else "f" and the hash of its octets.
def file.stamp(path: String) -> IO(String):
  IO.bind(Result<&1, &1, U32 & String, File>, String, File.open(path, "r"), r => file.opened(r))

def inputs.stamp(xs: List<&2, String>, +dir: String, acc: String) -> IO(String):
  match xs:
    case Nil{}:
      IO.pure(String, acc)
    case Con{+x, t}:
      IO.bind(String, String, file.stamp(Path.path.join(dir, x)), s => inputs.stamp(t, dir, acc ++ text(x) ++ ":" ++ s ++ ";"))

# The hash of the command, the prerequisites, and every input file.
def Task.stamp(t: Task, +dir: String) -> IO(String):
  match t:
    case Task{id, ds, a, ins}:
      IO.bind(String, String, inputs.stamp(ins, dir, "argv:" ++ texts(a) ++ "deps:" ++ texts(ds) ++ "inputs:"),
        s => IO.pure(String, digest(Bytes.from_string(s))))

# A node and the hash of its command, prerequisites, and inputs.
type Stamp is Data:
  Stamp{node: String, hash: String}

# Each stamp by node; the first stamp of a node wins.
def stamps.idx(xs: List<&2, Stamp>) -> OMap.OMap<String, String>:
  match xs:
    case Nil{}:
      OMap.OMap.new(String, String)
    case Con{Stamp{+x, +v}, t}:
      OMap.OMap.put(~String, ~String, ~Order.string, stamps.idx(t), x, v)

def lookup(+xi: OMap.OMap<String, String>, +k: String) -> Maybe<&2, String>:
  OMap.OMap.get(~String, ~String, ~Order.string, xi, k)

def stamps.now(p: List<&2, String>, +ti: OMap.OMap<String, Task>, +dir: String, acc: List<&2, Stamp>) -> IO(List<&2, Stamp>):
  match p:
    case Nil{}:
      IO.pure(List<&2, Stamp>, acc)
    case Con{+x, t}:
      IO.bind(String, List<&2, Stamp>,
        Task.stamp(Maybe.default(&2, Task, task(ti, x), Task{x, Nil{}, Nil{}, Nil{}}), dir),
        s => stamps.now(t, ti, dir, Stamp{x, s} <> acc))

def same(a: Maybe<&2, String>, b: Maybe<&2, String>) -> Bool:
  match a b:
    case Some{x} Some{y}:
      String.eq(x, y)
    case _ _:
      False{}

# The nodes of p whose stamp now is not the recorded one.
def changed(p: List<&2, String>, +old: OMap.OMap<String, String>, +now: OMap.OMap<String, String>) -> List<&2, String>:
  match p:
    case Nil{}:
      Nil{}
    case Con{+x, t}:
      Pure.invalidate.if(String, Bool.not(same(lookup(old, x), lookup(now, x))), x, changed(t, old, now))

# The stamps of the nodes that ended Built or Fresh, and the old stamps of nodes the run did not reach.
def after.new(st: List<&2, Pure.Entry<String>>, +now: OMap.OMap<String, String>) -> List<&2, Stamp>:
  match st:
    case Nil{}:
      Nil{}
    case Con{Pure.Entry{+x, s}, t}:
      +r = after.new(t, now)
      Bool.pick(List<&2, Stamp>, Pure.Status.ok(s), Stamp{x, Maybe.default(&2, String, lookup(now, x), "")} <> r, r)

def after.keep(old: List<&2, Stamp>, +done: OMap.OMap<String, Pure.Status>) -> List<&2, Stamp>:
  match old:
    case Nil{}:
      Nil{}
    case Con{Stamp{+k, +v}, t}:
      +r = after.keep(t, done)
      Bool.pick(List<&2, Stamp>, Maybe.is_some(&2, Pure.Status, Pure.status.fast(~String, ~Order.string, done, k)), r, Stamp{k, v} <> r)

def after(+st: List<&2, Pure.Entry<String>>, +si: OMap.OMap<String, Pure.Status>, +now: OMap.OMap<String, String>, old: List<&2, Stamp>) -> List<&2, Stamp>:
  Pure.cat(Stamp, after.new(st, now), after.keep(old, si))

def stamps.line(e: Stamp) -> String:
  match e:
    case Stamp{k, v}:
      v ++ "\t" ++ k ++ "\n"

def stamps.lines(xs: List<&2, Stamp>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{e, t}:
      stamps.line(e) ++ stamps.lines(t)

def stamps.show(xs: List<&2, Stamp>) -> String:
  stamps.lines(xs)

def stamps.entry(fields: List<&2, String>) -> List<&2, Stamp>:
  match fields:
    case Con{v, Con{k, Nil{}}}:
      [Stamp{k, v}]
    case _:
      Nil{}

def stamps.parse(lines: List<&2, String>) -> List<&2, Stamp>:
  match lines:
    case Nil{}:
      Nil{}
    case Con{l, t}:
      Pure.cat(Stamp, stamps.entry(String.split(l, '\t')), stamps.parse(t))

def stamps.got(r: File & Result<&1, &1, U32 & String, String>) -> IO(List<&2, Stamp>):
  match r:
    case (f, Fail{e}):
      do IO<List<&2, Stamp>>:
        File.close(f)
        return Nil{}
    case (f, Done{s}):
      do IO<List<&2, Stamp>>:
        File.close(f)
        return stamps.parse(String.lines(s))

def stamps.opened(r: Result<&1, &1, U32 & String, File>) -> IO(List<&2, Stamp>):
  match r:
    case Fail{e}:
      IO.pure(List<&2, Stamp>, Nil{})
    case Done{f}:
      IO.bind(File & Result<&1, &1, U32 & String, String>, List<&2, Stamp>, File.read(f, 268435456), q => stamps.got(q))

# The recorded stamps; none when the file does not open.
def stamps.read(path: String) -> IO(List<&2, Stamp>):
  IO.bind(Result<&1, &1, U32 & String, File>, List<&2, Stamp>, File.open(path, "r"), r => stamps.opened(r))

def stamps.closed(r: File & Result<&1, &1, U32 & String, Unit>) -> Run(Unit):
  match r:
    case (f, x):
      do IO<Result<&1, &1, U32 & String, Unit>>:
        File.close(f)
        return x

# Writes through path.tmp and a rename, so a reader sees the old file or the new one.
def stamps.write(+path: String, xs: List<&2, Stamp>) -> Run(Unit):
  +tmp = path ++ ".tmp"
  do Run<Unit>:
    f : File <- File.open(tmp, "w")
    r : File & Result<&1, &1, U32 & String, Unit> <- Run.lift(File & Result<&1, &1, U32 & String, Unit>, File.write(f, stamps.show(xs)))
    stamps.closed(r)
    Files.rename(tmp, path)

# What a command left: its exit code and the last 4096 octets of its stdout and stderr, or why it did not start.
type Ran is Data:
  Exited{code: U32, out: String, err: String}
  Unstarted{error: String}

type Log is Data:
  Log{node: String, ran: Ran}

# A planned node, its status, and what its command left; None when no command ran.
type Outcome is Data:
  Outcome{node: String, status: Pure.Status, ran: Maybe<&2, Ran>}

def Ran.ok(r: Ran) -> Bool:
  match r:
    case Exited{code, o, e}:
      U32.is_eq(code, 0)
    case Unstarted{e}:
      False{}

def tail.of(r: Bytes.Bytes & Bytes.Bytes) -> String:
  match r:
    case (b, t):
      Bytes.to_string(t)

# The last 4096 octets of b, one Char per octet.
def tail(b: Bytes.Bytes) -> String:
  Bytes.Bytes{+len, buf} = b
  +n = U32.min(len, 4096)
  tail.of(Bytes.slice(Bytes.Bytes{len, buf}, (len - n : U32), n))

def run.ran(r: Result<&1, &1, U32 & String, U32 & Bytes.Bytes & Bytes.Bytes>) -> Ran:
  match r:
    case Fail{(code, msg)}:
      Unstarted{msg}
    case Done{(code, (out, err))}:
      Exited{code, tail(out), tail(err)}

# Runs argv in dir; None for a group with no command.
def run.argv(argv: List<&2, String>, dir: String) -> IO(Maybe<&2, Ran>):
  match argv:
    case Nil{}:
      IO.pure(Maybe<&2, Ran>, None{})
    case Con{cmd, args}:
      IO.bind(Result<&1, &1, U32 & String, U32 & Bytes.Bytes & Bytes.Bytes>, Maybe<&2, Ran>, Proc.run(cmd, args, Nil{}, dir, Bytes.new(0)),
        r => IO.pure(Maybe<&2, Ran>, Some{run.ran(r)}))

def run.task(dir: String, m: Maybe<&2, Task>) -> IO(Maybe<&2, Ran>):
  match m:
    case None{}:
      IO.pure(Maybe<&2, Ran>, Some{Unstarted{"undefined task"}})
    case Some{Task{id, ds, argv, ins}}:
      run.argv(argv, dir)

# A group succeeds; a command succeeds when it exits 0.
def run.ok(m: Maybe<&2, Ran>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{r}:
      Ran.ok(r)

def run.log(+x: String, m: Maybe<&2, Ran>, logs: List<&2, Log>) -> List<&2, Log>:
  match m:
    case None{}:
      logs
    case Some{r}:
      Log{x, r} <> logs

# A finished command, as its job reports it.
type Msg is Data:
  Msg{node: String, ran: Maybe<&2, Ran>}

type Ledger is Data:
  Ledger{pool: Pure.FPool<String>, logs: List<&2, Log>}

def run.job(dir: String, m: Maybe<&2, Task>, +x: String, chan: Chan(Msg)) -> IO(Unit):
  do IO<Unit>:
    r : Maybe<&2, Ran> <- run.task(dir, m)
    s : Result<&1, &1, Msg, Unit> <- Chan.send(Msg, chan, Msg{x, r})
    return Unit{}

def run.msg(m: Maybe<&1, Msg>, +pool: Pure.FPool<String>, +logs: List<&2, Log>, k: Pure.FPool<String> -> List<&2, Log> -> IO(Ledger)) -> IO(Ledger):
  match m:
    case None{}:
      IO.pure(Ledger, Ledger{pool, logs})
    case Some{Msg{+y, +r}}:
      k(Pure.finish.fast(~String, ~String.same, ~Order.string, pool, Pure.Fin{y, run.ok(r)}), run.log(y, r, logs))

# Takes the next finished command, then goes on with k.
def run.recv(+chan: Chan(Msg), +pool: Pure.FPool<String>, +logs: List<&2, Log>, k: Pure.FPool<String> -> List<&2, Log> -> IO(Ledger)) -> IO(Ledger):
  IO.bind(Maybe<&1, Msg>, Ledger, Chan.recv(Msg, chan), m => run.msg(m, pool, logs, k))

# Waits for n running commands.
def run.drain(n: Nat, +pool: Pure.FPool<String>, +logs: List<&2, Log>, +chan: Chan(Msg)) -> IO(Ledger):
  match n:
    case 0n:
      IO.pure(Ledger, Ledger{pool, logs})
    case 1n+m:
      run.recv(chan, pool, logs, q => l => run.drain(m, q, l, chan))

def Pool.busy(pool: Pure.FPool<String>) -> Nat:
  match pool:
    case Pure.FPool{Pure.Pool{st, running, log}, si}:
      List.length(&2, String, running)

def par.case(-R: Type, a: Pure.Step, wait: Unit -> R, start: Unit -> R, other: Unit -> R) -> R:
  match a:
    case Pure.PWait{}:
      wait(Unit{})
    case Pure.PStart{}:
      start(Unit{})
    case _:
      other(Unit{})

# par, with each finish from a running job. Each wait finishes a node started earlier, so n = 1 + |p| is enough.
def run.par(
  n: Nat, p: List<&2, String>, +ti: OMap.OMap<String, Task>, +gi: OMap.OMap<String, List<&2, String>>, +stale: OMap.OSet(String), +limit: Nat,
  +pool: Pure.FPool<String>, +logs: List<&2, Log>, +dir: String, +chan: Chan(Msg)
) -> IO(Ledger):
  match n:
    case 0n:
      run.drain(Pool.busy(pool), pool, logs, chan)
    case 1n+(+m):
      match p:
        case Nil{}:
          run.drain(Pool.busy(pool), pool, logs, chan)
        case Con{+x, +t}:
          +a = Pure.decide.par.fast(~String, ~String.same, ~Order.string, gi, stale, limit, pool, x)
          par.case(IO(Ledger), a,
            u => run.recv(chan, pool, logs, q => l => run.par(m, x <> t, ti, gi, stale, limit, q, l, dir, chan)),
            u => IO.bind(Unit, Ledger, IO.spawn(Unit, run.job(dir, task(ti, x), x, chan)),
              v => run.par(1n+m, t, ti, gi, stale, limit, Pure.apply.fast(~String, ~Order.string, Pure.PStart{}, pool, x), logs, dir, chan)),
            u => run.par(1n+m, t, ti, gi, stale, limit, Pure.apply.fast(~String, ~Order.string, a, pool, x), logs, dir, chan))

# What each node's command left; the newest log of a node wins.
def ran.idx(logs: List<&2, Log>) -> OMap.OMap<String, Ran>:
  match logs:
    case Nil{}:
      OMap.OMap.new(String, Ran)
    case Con{Log{+x, +r}, t}:
      OMap.OMap.put(~String, ~Ran, ~Order.string, ran.idx(t), x, r)

def outcome.of(m: Maybe<&2, Pure.Status>, +x: String, r: Maybe<&2, Ran>, rest: List<&2, Outcome>) -> List<&2, Outcome>:
  match m:
    case None{}:
      rest
    case Some{s}:
      Outcome{x, s, r} <> rest

# Each node of p that has a status, in plan order.
def outcomes(p: List<&2, String>, +si: OMap.OMap<String, Pure.Status>, +ri: OMap.OMap<String, Ran>) -> List<&2, Outcome>:
  match p:
    case Nil{}:
      Nil{}
    case Con{+x, t}:
      outcome.of(Pure.status.fast(~String, ~Order.string, si, x), x, OMap.OMap.get(~String, ~Ran, ~Order.string, ri, x), outcomes(t, si, ri))

def build.ids(m: Maybe<&2, String>) -> Run(Unit):
  match m:
    case None{}:
      Run.pure(Unit, Unit{})
    case Some{id}:
      Run.fail(Unit, (22, "task id is empty or not printable ASCII: " ++ text(id)))

def build.plan(r: Result<&2, &2, Pure.Error<String>, List<&2, String>>) -> Run(List<&2, String>):
  match r:
    case Fail{e}:
      Run.fail(List<&2, String>, (22, Error.show(e)))
    case Done{p}:
      Run.pure(List<&2, String>, p)

def build.done(+path: String, p: List<&2, String>, +now: OMap.OMap<String, String>, old: List<&2, Stamp>, l: Ledger) -> Run(List<&2, Outcome>):
  match l:
    case Ledger{Pure.FPool{Pure.Pool{st, running, log}, +si}, logs}:
      do Run<List<&2, Outcome>>:
        stamps.write(path, after(st, si, now, old))
        return outcomes(p, si, ran.idx(logs))

# Plans targets, runs each stale task in dir, up to jobs at once, reuses the rest, and records stamps in path.
# The result is each planned node with its status and command output, in plan order.
def build(+tasks: List<&2, Task>, +targets: List<&2, String>, +dir: String, +path: String, +jobs: U32) -> Run(List<&2, Outcome>):
  +g = graph(tasks)
  +ti = tidx(tasks)
  +limit = U32.to_nat(U32.max(jobs, 1))
  do Run<List<&2, Outcome>>:
    build.ids(ids.bad(tasks))
    +gi : Pure.GraphIndex(String) = Pure.gidx(~String, ~Order.string, g)
    +p : List<&2, String> <- build.plan(Pure.plan.indexed(~String, ~String.same, ~Order.string, List.length(&2, Pure.Node<String>, g), gi, targets))
    +old : List<&2, Stamp> <- Run.lift(List<&2, Stamp>, stamps.read(path))
    now : List<&2, Stamp> <- Run.lift(List<&2, Stamp>, stamps.now(p, ti, dir, Nil{}))
    +ni : OMap.OMap<String, String> = stamps.idx(now)
    +stale : List<&2, String> = Pure.invalidate.indexed(~String, ~Order.string, p, gi, changed(p, stamps.idx(old), ni))
    +chan : Chan(Msg) <- Run.lift(Chan(Msg), Chan.new(Msg, U32.max(jobs, 1)))
    l : Ledger <- Run.lift(Ledger, run.par(1n+List.length(&2, String, p), p, ti, gi, Pure.idx(~String, ~Order.string, stale), limit,
      Pure.FPool{Pure.Pool{Nil{}, Nil{}, Nil{}}, OMap.OMap.new(String, Pure.Status)}, Nil{}, dir, chan))
    build.done(path, p, ni, old, l)
