# Hash benchmark: each hash over one fixed input (see README.md).
import Base
import ../../time/time.bend as Time
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes
import ../hash.bend as Hash

# 2^24 - 3 bytes, byte i = i mod 251: every tail path runs.
def size() -> U32:
  16777213

def fill(n: Nat, b: Bytes.Bytes, +i: U32) -> Bytes.Bytes:
  match n:
    case 0n:
      b
    case 1n+p:
      fill(p, Bytes.set(b, i, (i % 251 : U32)), (i + 1 : U32))

def input() -> Bytes.Bytes:
  fill(U32.to_nat(size()), Bytes.new(size()), 0)

def hex.go(n: Nat, +x: U32, acc: String) -> String:
  match n:
    case 0n:
      acc
    case 1n+p:
      +d = (x .&. 15 : U32)
      hex.go(p, (x >> 4n : U32), SCon{Chr{Bool.pick(U32, U32.is_lt(d, 10), (48 + d : U32), (87 + d : U32))}, acc})

def hex(+x: U32) -> String:
  hex.go(8n, x, "")

def hex64(w: Hash.W64) -> String:
  match w:
    case Hash.W64{hi, lo}:
      hex(hi) ++ hex(lo)

# Bend evaluates strictly: the hash is done before t1 is read.
def stop(+name: String, t0: Time.Duration, r: Bytes.Bytes & U32) -> IO(Bytes.Bytes):
  (b, +h) = r
  do IO<Bytes.Bytes>:
    t1 : Time.Duration <- Time.mono()
    IO.print(name ++ "\t" ++ Time.Duration.show_ms(Time.Duration.sub(t1, t0)) ++ "\t" ++ hex(h))
    return b

def stop64(+name: String, t0: Time.Duration, r: Bytes.Bytes & Hash.W64) -> IO(Bytes.Bytes):
  (b, h) = r
  do IO<Bytes.Bytes>:
    t1 : Time.Duration <- Time.mono()
    IO.print(name ++ "\t" ++ Time.Duration.show_ms(Time.Duration.sub(t1, t0)) ++ "\t" ++ hex64(h))
    return b

# The first 16 bytes of the input, hashed 100,000 times: the per-call cost.
def short(n: Nat, r: Bytes.Bytes & U32) -> Bytes.Bytes & U32:
  match n:
    case 0n:
      r
    case 1n+p:
      (b, +h) = r
      short(p, Hash.crc32(b))

def matrix.byte(pattern: U32, +i: U32) -> U32:
  match pattern:
    case 0:
      0
    case 1:
      i
    case _:
      (((i * 73 + 19 : U32) .^. (i * i * 11 : U32)) .&. 255 : U32)

def matrix.fill(n: Nat, b: Bytes.Bytes, +pattern: U32, +i: U32) -> Bytes.Bytes:
  match n:
    case 0n:
      b
    case 1n+p:
      matrix.fill(p, Bytes.set(b, i, matrix.byte(pattern, i)), pattern, (i + 1 : U32))

def matrix.lengths(ns: List<U32>, +pattern: U32, +name: String) -> IO(Unit):
  match ns:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{+len, rest}:
      do IO<Unit>:
        b : Bytes.Bytes = matrix.fill(U32.to_nat(len), Bytes.new(len), pattern, 0)
        t : Time.Duration <- Time.mono()
        done : Bytes.Bytes <- stop("crc32_" ++ name ++ "_" ++ U32.show(len), t, short(100000n, (b, 0)))
        matrix.lengths(rest, pattern, name)

def matrix(+pattern: U32, name: String) -> IO(Unit):
  matrix.lengths([0, 1, 3, 4, 7, 8, 15, 16, 17, 31, 32, 33], pattern, name)

# Operation numbers follow OPS in run.py. Keep the CRC matrix in its own batch.
def timed(op: U32, b: Bytes.Bytes, t: Time.Duration) -> IO(Bytes.Bytes):
  match op:
    case 0: stop("crc32", t, Hash.crc32(b))
    case 1: stop("crc32_short", t, short(100000n, (b, 0)))
    case 2: stop("adler32", t, Hash.adler32(b))
    case 3: stop("fnv1a32", t, Hash.fnv1a32(b))
    case 4: stop64("fnv1a64", t, Hash.fnv1a64(b))
    case 5: stop("xxh32", t, Hash.xxh32(b, 0))
    case 6: stop64("xxh64", t, Hash.xxh64(b, Hash.W64{0, 0}))
    case 7: stop64("siphash13", t, Hash.siphash13(b, Hash.W64{0, 0}, Hash.W64{0, 0}))
    case 8: stop64("siphash24", t, Hash.siphash24(b, Hash.W64.of(0, 0), Hash.W64.of(0, 0)))
    case _: IO.die(Bytes.Bytes, 1, "unknown operation")

def buffer(op: U32) -> Bytes.Bytes:
  match op:
    case 1: fill(16n, Bytes.new(16), 0)
    case _: input()

def run(+op: U32) -> IO(Unit):
  match op:
    case 9:
      do IO<Unit>:
        matrix(0, "zero")
        matrix(1, "incrementing")
        matrix(2, "mixed")
        return Unit{}
    case _:
      do IO<Unit>:
        b : Bytes.Bytes = buffer(op)
        t : Time.Duration <- Time.mono()
        done : Bytes.Bytes <- timed(op, b, t)
        return Unit{}

def select(args: List<&1, String>) -> IO(Unit):
  match args:
    case program <> n <> Nil{}:
      run(Maybe.default(&2, U32, U32.read(n), 10))
    case _: IO.die(Unit, 1, "expected an operation number")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<&1, String> <- IO.args()
    select(args)
