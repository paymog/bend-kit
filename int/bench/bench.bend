# Integer benchmark: the Bend side (see README.md).
import Base
import ../../time/time.bend as Time
import ../int.bend as Int

def num(s: String) -> Int.U64:
  Maybe.default(&2, Int.U64, Int.U64.read(s), Int.U64.MIN())

def lap(~T: Type, ~show: T -> String, +name: String, t0: Time.Duration, v: T) -> IO(Unit):
  do IO<Unit>:
    t1 : Time.Duration <- Time.mono()
    IO.print("chk\t" ++ name ++ "\t" ++ show(v))
    IO.print("ms\t" ++ name ++ "\t" ++ Time.Duration.show_ms(Time.Duration.sub(t1, t0)))

# x = x*1664525 + 1013904223 and acc = acc + x / 1000, in wrapping I32.
def i32(n: Nat, x: Int.I32, acc: Int.I32) -> Int.I32:
  match n:
    case 0n:
      acc
    case 1n+p:
      +y = Int.I32.add(Int.I32.mul(x, Int.I32.from_u32(1664525)),
        Int.I32.from_u32(1013904223))
      i32(p, y, Int.I32.add(acc, Int.I32.div(y, Int.I32.from_u32(1000))))

# x = x*25173 + 13849 in wrapping U16; returns the last x.
def u16(n: Nat, x: Int.U16) -> Int.U16:
  match n:
    case 0n:
      x
    case 1n+p:
      u16(p, Int.U16.add(Int.U16.mul(x, Int.U16.from_u32(25173)),
        Int.U16.from_u32(13849)))

# x = x*77 + 13 in wrapping U8; returns the last x.
def u8(n: Nat, x: Int.U8) -> Int.U8:
  match n:
    case 0n:
      x
    case 1n+p:
      u8(p, Int.U8.add(Int.U8.mul(x, Int.U8.from_u32(77)), Int.U8.from_u32(13)))

# x_{i+1} = x_i * a + c (mod 2^64) from x_0 = 1; returns x_N.
def lcg(n: Nat, +a: Int.U64, +c: Int.U64, x: Int.U64) -> Int.U64:
  match n:
    case 0n:
      x
    case 1n+p:
      lcg(p, a, c, Int.U64.add(Int.U64.mul(x, a), c))

def lcg32(+s: U32) -> U32:
  (s * 1664525 + 1013904223 : U32)

def join(hi: U32, lo: U32) -> Int.U64:
  Int.U64.or(Int.U64.shl(Int.U64.from_u32(hi), 32n), Int.U64.from_u32(lo))

# The dividends come from a U32 LCG.
def gen(n: Nat, +small: Bool, +s: U32, l: List<Int.U64>) -> List<Int.U64>:
  match n:
    case 0n:
      l
    case 1n+p:
      +hi = lcg32(s)
      +lo = lcg32(hi)
      gen(p, small, lo, join(Bool.pick(U32, small, 0, hi), lo) <> l)

# Sum of x mod m over the list, wrapping.
def rem(l: List<Int.U64>, +m: Int.U64, acc: Int.U64) -> Int.U64:
  match l:
    case Nil{}:
      acc
    case Con{x, t}:
      rem(t, m, Int.U64.add(acc, Int.U64.mod(x, m)))

# The seed is 1 plus a zero read from the clock (nanos are below 10^9), so the compiler cannot fold the loop.
def one(t: Time.Duration) -> U32:
  match t:
    case Time.Duration{s, n}:
      (n / 1000000000 + 1 : U32)

def op.i32(n: Nat, +t: Time.Duration) -> IO(Unit):
  lap(~Int.I32, ~Int.I32.show, "i32", t, i32(n, Int.I32.from_u32(one(t)), Int.I32.from_u32(0)))

def op.u16(n: Nat, +t: Time.Duration) -> IO(Unit):
  lap(~Int.U16, ~Int.U16.show, "u16", t, u16(n, Int.U16.from_u32(one(t))))

def op.u8(n: Nat, +t: Time.Duration) -> IO(Unit):
  lap(~Int.U8, ~Int.U8.show, "u8", t, u8(n, Int.U8.from_u32(one(t))))

def op.rem(name: String, m: Int.U64, l: List<Int.U64>) -> IO(Unit):
  do IO<Unit>:
    t0 : Time.Duration <- Time.mono()
    lap(~Int.U64, ~Int.U64.show, name, t0, rem(l, m, Int.U64.MIN()))

def run.lcg(n: Nat, a: Int.U64, c: Int.U64) -> IO(Unit):
  do IO<Unit>:
    t0 : Time.Duration <- Time.mono()
    lap(~Int.U64, ~Int.U64.show, "lcg", t0, lcg(n, a, c, Int.U64.from_u32(1)))

def run(op: String, n: Nat, n2: Nat) -> IO(Unit):
  match op:
    case "lcg":
      run.lcg(n, num("6364136223846793005"), num("1442695040888963407"))
    case "rem":
      op.rem("rem", num("1000003"), gen(n, False{}, 1, []))
    case "rem32":
      op.rem("rem32", num("1000003"), gen(n, True{}, 1, []))
    case "i32":
      do IO<Unit>:
        t : Time.Duration <- Time.mono()
        op.i32(n2, t)
    case "u16":
      do IO<Unit>:
        t : Time.Duration <- Time.mono()
        op.u16(n2, t)
    case _:
      do IO<Unit>:
        t : Time.Duration <- Time.mono()
        op.u8(n2, t)

def start(args: List<&1, String>) -> IO(Unit):
  match args:
    case program <> n <> n2 <> op <> Nil{}:
      run(op, U32.to_nat(Maybe.default(&2, U32, U32.read(n), 16384)),
        U32.to_nat(Maybe.default(&2, U32, U32.read(n2), 10000000)))
    case _:
      IO.print("usage: bench N N2 op")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<&1, String> <- IO.args()
    start(args)
