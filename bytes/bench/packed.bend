# Bytes benchmark: a packed Array<U32> byte buffer (see README.md).
import Base
import ../bytes.bend as Bytes
import ./batch.bend as Batch

# Bytes as Array<U32>, 4 bytes per slot, little-endian: byte i = (w[i/4] >> 8*(i%4)) & 255.
# L = 28: N = 2^28 bytes, 2^26 words.

type Config is Data:
  Config{lg: Nat, n: U32, reads: Nat, build1: U32, build2: U32}

def config(args: List<&1, String>) -> Config:
  match args:
    case program <> l <> r <> b1 <> b2 <> Nil{}:
      +lg = U32.to_nat(Maybe.default(&2, U32, U32.read(l), 28))
      Config{lg, U32.shln(1, lg),
        U32.to_nat(Maybe.default(&2, U32, U32.read(r), 16777216)),
        Maybe.default(&2, U32, U32.read(b1), 1000000),
        Maybe.default(&2, U32, U32.read(b2), 4000000)}
    case _:
      Config{28n, 268435456, 16777216n, 1000000, 4000000}

def lg(c: Config) -> Nat:
  match c:
    case Config{l, n, r, b1, b2}:
      l

def n(c: Config) -> U32:
  match c:
    case Config{l, n, r, b1, b2}:
      n

def reads(c: Config) -> Nat:
  match c:
    case Config{l, n, r, b1, b2}:
      r

def build1(c: Config) -> U32:
  match c:
    case Config{l, n, r, b1, b2}:
      b1

def build2(c: Config) -> U32:
  match c:
    case Config{l, n, r, b1, b2}:
      b2

def b8(+x: U32) -> U32:
  (x .&. 255 : U32)

def packw(+t: U32) -> U32:
  (b8(t) .|. (b8((t + 31 : U32)) << 8n) .|. (b8((t + 62 : U32)) << 16n) .|. (b8((t + 93 : U32)) << 24n) : U32)

def byte.of(+sh: U32, r: Array<U32> & U32) -> Array<U32> & U32:
  (b, w) = r
  (b, b8(U32.shrn(w, U32.to_nat(sh))))

# The Bytes read API: one byte at index i.
def byte(a: Array<U32>, +i: U32) -> Array<U32> & U32:
  byte.of(((i .&. 3 : U32) * 8 : U32), Array.get(U32, a, (i >> 2n : U32)))

def add2.of(+x: U32, r: Array<U32> & U32) -> Array<U32> & U32:
  (b, y) = r
  (b, (x + y : U32))

def add2(r: Array<U32> & U32, +j: U32) -> Array<U32> & U32:
  (b, x) = r
  add2.of(x, byte(b, j))

# fill
def fill(n: Nat, a: Array<U32>, +j: U32) -> Array<U32>:
  match n:
    case 0n:
      a
    case 1n+p:
      fill(p, Array.set(U32, a, j, packw((j * 124 + 7 : U32))), (j + 1 : U32))

def fill.all(+cfg: Config) -> Array<U32>:
  Array.set(U32, fill(U32.to_nat((n(cfg) / 4 : U32)), Array.new(U32, Nat.sub(lg(cfg), 2n), 0), 0), (n(cfg) / 4 - 1 : U32), 168626701)

# Sum four words per step. Each 16-bit lane holds at most 8 * 255.
# Benchmark sizes are powers of two >= 256, so there is no tail.
def pairwise(+w: U32) -> U32:
  ((w .&. 16711935) + ((w >> 8n) .&. 16711935) : U32)

def four.d(+s: U32, r: Array<U32> & U32) -> Array<U32> & U32:
  (a, w) = r
  +v = (s + pairwise(w) : U32)
  (a, ((v .&. 65535) + (v >> 16n) : U32))

def four.c(+i: U32, s: U32, r: Array<U32> & U32) -> Array<U32> & U32:
  (a, w) = r
  four.d((s + pairwise(w) : U32), Array.get(U32, a, (i + 3 : U32)))

def four.b(+i: U32, s: U32, r: Array<U32> & U32) -> Array<U32> & U32:
  (a, w) = r
  four.c(i, (s + pairwise(w) : U32), Array.get(U32, a, (i + 2 : U32)))

def four.a(+i: U32, r: Array<U32> & U32) -> Array<U32> & U32:
  (a, w) = r
  four.b(i, pairwise(w), Array.get(U32, a, (i + 1 : U32)))

def sum.go(n: Nat, r: Array<U32> & U32, +i: U32, acc: U32) -> Array<U32> & U32:
  match n:
    case 0n:
      (a, v) = r
      (a, (acc + v : U32))
    case 1n+p:
      (a, v) = r
      sum.go(p, four.a(i, Array.get(U32, a, i)), (i + 4 : U32), (acc + v : U32))

# sum through byte(): what a caller of a Bytes.get API pays
def sumb.go(n: Nat, r: Array<U32> & U32, +i: U32, acc: U32) -> Array<U32> & U32:
  match n:
    case 0n:
      (b, v) = r
      (b, acc)
    case 1n+p:
      (b, +v) = r
      sumb.go(p, byte(b, (i + 1 : U32)), (i + 1 : U32), (acc + v : U32))

def found(r: Bytes.Bytes & Maybe<&2, U32>) -> Array<U32> & U32:
  (Bytes.Bytes{len, a}, hit) = r
  (a, Maybe.default(&2, U32, hit, 4294967295))

def keep(a: Array<U32>, r: Array<U32> & U32) -> Array<U32> & U32:
  (out, value) = r
  (a, value)

def sliced(r: Bytes.Bytes & Bytes.Bytes) -> Array<U32> & U32:
  (Bytes.Bytes{len, a}, Bytes.Bytes{+m, s}) = r
  keep(a, add2(byte(s, 0), (m - 1 : U32)))

def collect(n: Nat, +k: U32, +size: U32, acc: List<&1, Bytes.Bytes>) -> List<&1, Bytes.Bytes>:
  match n:
    case 0n:
      acc
    case 1n+p:
      collect(p, (k - 1 : U32), size, Con{Bytes.Bytes{size, Array.new(U32, Bytes.depth(Bytes.words(size)), (b8(k) * 16843009 : U32))}, acc})

def buf(b: Bytes.Bytes) -> Array<U32>:
  Bytes.Bytes{len, a} = b
  a

def concat(+cfg: Config) -> Array<U32>:
  +size = U32.min(n(cfg), 65536)
  +count = (n(cfg) / size : U32)
  buf(Bytes.concat(collect(U32.to_nat(count), (count - 1 : U32), size, Nil{})))

# random reads through byte()
def rnd.go(n: Nat, +shift: Nat, r: Array<U32> & U32, +x: U32, acc: U32) -> Array<U32> & U32:
  match n:
    case 0n:
      (b, v) = r
      (b, (acc + v : U32))
    case 1n+p:
      (b, v) = r
      +x2 = (x * 1664525 + 1013904223 : U32)
      rnd.go(p, shift, byte(b, U32.shrn(x2, shift)), x2, (acc + v : U32))

# equal, word at a time
def eq.fin(r1: Array<U32> & U32, r2: Array<U32> & U32, ok: Bool) -> Array<U32> & (Array<U32> & U32):
  (a, x) = r1
  (c, y) = r2
  (a, (c, Bool.pick(U32, Bool.and(ok, U32.is_eq(x, y)), 1, 0)))

def eq.go(n: Nat, r1: Array<U32> & U32, r2: Array<U32> & U32, +i: U32, ok: Bool) -> Array<U32> & (Array<U32> & U32):
  match n:
    case 0n:
      eq.fin(r1, r2, ok)
    case 1n+p:
      (a, +x) = r1
      (c, +y) = r2
      eq.go(p, Array.get(U32, a, (i + 1 : U32)), Array.get(U32, c, (i + 1 : U32)), (i + 1 : U32), Bool.and(ok, U32.is_eq(x, y)))

def eq.start(+cfg: Config, ac: Array<U32> & Array<U32>) -> Array<U32> & (Array<U32> & U32):
  (a, c) = ac
  eq.go(U32.to_nat((n(cfg) / 4 : U32)), (a, 0), (c, 0), 4294967295, True{})

def build.go(n: Nat, b: Bytes.Bytes, +i: U32) -> Bytes.Bytes:
  match n:
    case 0n:
      b
    case 1n+p:
      build.go(p, Bytes.push(b, i), (i + 1 : U32))

def build.check(r: Bytes.Bytes & Maybe<&2, U32>, +n: U32) -> U32:
  (b, v) = r
  match v:
    case Some{x}:
      (n + x : U32)
    case None{}:
      0

def step.build(+n: U32) -> U32 & U32:
  (n, build.check(Bytes.get(build.go(U32.to_nat(n), Bytes.new(0), 0), (n - 1 : U32)), n))

def step.fill(+cfg: Config, old: Array<U32>) -> Array<U32> & U32:
  add2(byte(fill.all(cfg), (12345 % n(cfg) : U32)), (n(cfg) - 1 : U32))

def step.sum(+cfg: Config, a: Array<U32>) -> Array<U32> & U32:
  sum.go(U32.to_nat((n(cfg) / 16 : U32)), (a, 0), 0, 0)

def step.sumb(+cfg: Config, a: Array<U32>) -> Array<U32> & U32:
  sumb.go(U32.to_nat(n(cfg)), byte(a, 0), 0, 0)

def step.find(+cfg: Config, a: Array<U32>) -> Array<U32> & U32:
  found(Bytes.find(Bytes.Bytes{n(cfg), a}, "\r\n\r\n"))

def step.slice(+cfg: Config, a: Array<U32>) -> Array<U32> & U32:
  sliced(Bytes.slice(Bytes.Bytes{n(cfg), a}, (n(cfg) / 4 + 1 : U32), (n(cfg) / 2 : U32)))

def step.concat(+cfg: Config, a: Array<U32>) -> Array<U32> & U32:
  keep(a, add2(byte(concat(cfg), 0), (n(cfg) - 1 : U32)))

def step.random(+cfg: Config, a: Array<U32>) -> Array<U32> & U32:
  rnd.go(reads(cfg), Nat.sub(32n, lg(cfg)), (a, 0), 1, 0)

def run.array.done(cfg: Config, r: Array<U32> & U32) -> (Config & Array<U32>) & U32:
  (out, value) = r
  ((cfg, out), value)

def run.array(~step: Config -> Array<U32> -> Array<U32> & U32, state: Config & Array<U32>) -> (Config & Array<U32>) & U32:
  (+cfg, a) = state
  run.array.done(cfg, step(cfg, a))

def run.equal.done(cfg: Config, r: Array<U32> & (Array<U32> & U32)) -> (Config & (Array<U32> & Array<U32>)) & U32:
  (a, (c, value)) = r
  ((cfg, (a, c)), value)

def run.equal(state: Config & (Array<U32> & Array<U32>)) -> (Config & (Array<U32> & Array<U32>)) & U32:
  (+cfg, ac) = state
  run.equal.done(cfg, eq.start(cfg, ac))

def finish(+cfg: Config, ac: Array<U32> & Array<U32>) -> IO(Unit):
  do IO<Unit>:
    unused : Config & (Array<U32> & Array<U32>) <- Batch.run(~(Config & (Array<U32> & Array<U32>)), ~run.equal, "equal", (cfg, ac))
    b1 : U32 <- Batch.run(~U32, ~(n => step.build(n)), "build_" ++ U32.show(build1(cfg)), build1(cfg))
    b2 : U32 <- Batch.run(~U32, ~(n => step.build(n)), "build_" ++ U32.show(build2(cfg)), build2(cfg))
    return Unit{}

def finish.state(state: Config & Array<U32>) -> IO(Unit):
  (cfg, a) = state
  finish(cfg, Array.clone(U32, a))

def start(+cfg: Config) -> IO(Unit):
  do IO<Unit>:
    state : Config & Array<U32> <- Batch.run(~(Config & Array<U32>), ~run.array(~(cfg => a => step.fill(cfg, a))), "fill", (cfg, Array.new(U32, 0n, 0)))
    state : Config & Array<U32> <- Batch.run(~(Config & Array<U32>), ~run.array(~(cfg => a => step.sum(cfg, a))), "sum", state)
    state : Config & Array<U32> <- Batch.run(~(Config & Array<U32>), ~run.array(~(cfg => a => step.sumb(cfg, a))), "sum_bytewise", state)
    state : Config & Array<U32> <- Batch.run(~(Config & Array<U32>), ~run.array(~(cfg => a => step.find(cfg, a))), "find", state)
    state : Config & Array<U32> <- Batch.run(~(Config & Array<U32>), ~run.array(~(cfg => a => step.slice(cfg, a))), "slice", state)
    state : Config & Array<U32> <- Batch.run(~(Config & Array<U32>), ~run.array(~(cfg => a => step.concat(cfg, a))), "concat", state)
    state : Config & Array<U32> <- Batch.run(~(Config & Array<U32>), ~run.array(~(cfg => a => step.random(cfg, a))), "random", state)
    finish.state(state)

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<&1, String> <- IO.args()
    start(config(args))
