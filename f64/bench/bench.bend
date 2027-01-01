# Soft-float benchmark: the Bend side (see README.md).
import Base
import ../../time/time.bend as Time
import ../f64.bend as F

def vals() -> List<&2, F.F64>:
  F.F64{1072693248, 0} <> F.F64{1073217536, 0} <> F.F64{1074266112, 0} <> F.F64{1017118720, 0} <> F.F64{0, 1} <> F.F64{3220176896, 0} <> Nil{}

def hi(x: F.F64) -> U32:
  match x:
    case F.F64{h, l}:
      h

def mix(h: U32, +a: F.F64, +b: F.F64) -> U32:
  ((h .^. hi(F.F64.add(a, b)) .^. hi(F.F64.mul(a, b)) .^. hi(F.F64.div(a, b)) : U32))

def inner(bs: List<&2, F.F64>, +a: F.F64, h: U32) -> U32:
  match bs:
    case Nil{}:
      h
    case Con{b, t}:
      inner(t, a, mix(h, a, b))

def outer(as: List<&2, F.F64>, +bs: List<&2, F.F64>, h: U32) -> U32:
  match as:
    case Nil{}:
      h
    case Con{a, t}:
      outer(t, bs, inner(bs, a, h))

def xs(+x: U32) -> U32:
  +a = ((x << 13n) .^. x : U32)
  +b = ((a >> 17n) .^. a : U32)
  ((b << 5n) .^. b : U32)

def pick(fin: Bool, +h: U32, l: U32, rest: List<&2, F.F64>) -> List<&2, F.F64>:
  match fin:
    case True{}:
      Con{F.F64{h, l}, rest}
    case False{}:
      rest

# n xorshift32 pairs as high and low words, keeping the finite ones.
def gen(n: Nat, +x: U32) -> List<&2, F.F64>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      +h = xs(x)
      +l = xs(h)
      pick(Bool.not(U32.is_eq(((h >> 20n) .&. 2047 : U32), 2047)), h, l, gen(p, l))

def shows(v: List<&2, F.F64>) -> List<&2, String>:
  match v:
    case Nil{}:
      Nil{}
    case Con{x, t}:
      Con{F.F64.show(x), shows(t)}

def word(m: Maybe<&2, F.F64>) -> U32:
  match m:
    case None{}:
      0
    case Some{x}:
      match x:
        case F.F64{h, l}:
          (h .^. l : U32)

def reads(ss: List<&2, String>, h: U32) -> U32:
  match ss:
    case Nil{}:
      h
    case Con{s, t}:
      reads(t, (h .^. word(F.F64.read(s)) : U32))

def roots(xs: List<&2, F.F64>, h: U32) -> U32:
  match xs:
    case Nil{}:
      h
    case Con{x, t}:
      +r = F.F64.sqrt(F.F64.abs(x))
      roots(t, (h .^. F.F64.hi(r) .^. F.F64.lo(r) : U32))

def pairs(~op: F.F64 -> F.F64 -> F.F64, xs: List<&2, F.F64>, h: U32) -> U32:
  match xs:
    case a <> b <> t:
      pairs(op, t, (h .^. word(Some{op(a, b)}) : U32))
    case _:
      h

def report(+name: String, h: U32, start: Time.Duration, stop: Time.Duration) -> IO(Unit):
  do IO<Unit>:
    IO.print("chk\t" ++ name ++ "\t" ++ U32.show(h))
    IO.print("ms\t" ++ name ++ "\t" ++ Time.Duration.show_ms(Time.Duration.sub(stop, start)))

def timed(~op: List<&2, F.F64> -> U32 -> U32, name: String, nums: List<&2, F.F64>) -> IO(Unit):
  do IO<Unit>:
    t0 : Time.Duration <- Time.mono()
    h : U32 = op(nums, 0)
    t1 : Time.Duration <- Time.mono()
    report(name, h, t0, t1)

# Same distribution and count as stats.mean.
def samples(n: Nat, x: U32) -> List<&2, F.F64>:
  match n:
    case 0n: Nil{}
    case 1n+p:
      +y = xs(x)
      F.F64.from_u32((y >> 12n : U32)) <> samples(p, y)

def packed(xs: List<&2, F.F64>, acc: F.F64) -> U32:
  match xs:
    case Nil{}: word(Some{acc})
    case x <> t: packed(t, F.F64.add(acc, x))

def unpacked(xs: List<&2, F.F64>, acc: F.Parts) -> U32:
  match xs:
    case Nil{}: word(Some{F.Parts.finish(acc)})
    case x <> t: unpacked(t, F.Parts.add(acc, x))

def traverse(xs: List<&2, F.F64>, h: U32) -> U32:
  match xs:
    case Nil{}: h
    case x <> t: traverse(t, (h .^. word(Some{x}) : U32))

def run(name: String) -> IO(Unit):
  match name:
    case "packed": timed(xs => h => packed(xs, F.F64.zero()), "packed", samples(10000n, 44))
    case "unpacked": timed(xs => h => unpacked(xs, F.F64.parts(F.F64.zero())), "unpacked", samples(10000n, 44))
    case "traverse": timed(traverse, "traverse", samples(10000n, 44))
    case "fold":
      +v = vals()
      do IO<Unit>:
        t0 : Time.Duration <- Time.mono()
        h : U32 = outer(v, v, 0)
        t1 : Time.Duration <- Time.mono()
        report("fold", h, t0, t1)
    case "show":
      nums = gen(1000n, 611)
      do IO<Unit>:
        t0 : Time.Duration <- Time.mono()
        ss : List<&2, String> = shows(nums)
        t1 : Time.Duration <- Time.mono()
        report("show", reads(ss, 0), t0, t1)
    case "read":
      ss = shows(gen(1000n, 611))
      do IO<Unit>:
        t0 : Time.Duration <- Time.mono()
        h : U32 = reads(ss, 0)
        t1 : Time.Duration <- Time.mono()
        report("read", h, t0, t1)
    case "sqrt": timed(roots, "sqrt", gen(1000n, 611))
    case "add": timed(pairs(F.F64.add), "add", gen(1000n, 611))
    case "mul": timed(pairs(F.F64.mul), "mul", gen(1000n, 611))
    case "div": timed(pairs(F.F64.div), "div", gen(1000n, 611))
    case _: IO.die(Unit, 1, "unknown operation")

def dispatch(args: List<&1, String>) -> IO(Unit):
  match args:
    case program <> name <> Nil{}: run(name)
    case _: IO.die(Unit, 1, "expected one operation")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<&1, String> <- IO.args()
    dispatch(args)
