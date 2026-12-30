# Time benchmark: the Bend side (see README.md).
import Base
import bend-kit-int@0.3.2.0/int.bend as Int
import ../time.bend as Time

def N() -> Nat:
  4096n

def sum(s: String, +acc: U32) -> U32:
  match s:
    case SNil{}: acc
    case SCon{Chr{c}, t}: sum(t, (acc + c : U32))

def stamp(t: Int.I64) -> String:
  Maybe.default(&2, String, Time.rfc3339(Time.Instant.of_unix(t)), "")

def format(n: Nat, +t: Int.I64, +step: Int.I64, acc: U32) -> U32:
  match n:
    case 0n: acc
    case 1n+p: format(p, Int.I64.add(t, step), step, sum(stamp(t), acc))

def inputs(n: Nat, +t: Int.I64, +step: Int.I64) -> List<&1, String>:
  match n:
    case 0n: Nil{}
    case 1n+p: Con{stamp(t), inputs(p, Int.I64.add(t, step), step)}

def secs(m: Maybe<&2, Time.Instant>) -> U32:
  match m:
    case None{}: 0
    case Some{Time.Instant{s, n}}: Int.I64.to_u32(s)

def parse(xs: List<&1, String>, +acc: U32) -> U32:
  match xs:
    case Nil{}: acc
    case Con{x, rest}: parse(rest, (acc + secs(Time.rfc3339.parse(x)) : U32))

def report(t0: Time.Duration, chk: U32) -> IO(Unit):
  do IO<Unit>:
    t1 : Time.Duration <- Time.mono()
    IO.print(Time.Duration.show_ms(Time.Duration.sub(t1, t0)) ++ "\t" ++ U32.show(chk))

def run(op: Bool, start: Int.I64, step: Int.I64) -> IO(Unit):
  match op:
    case True{}:
      do IO<Unit>:
        xs : List<&1, String> = inputs(N(), start, step)
        t0 : Time.Duration <- Time.mono()
        report(t0, parse(xs, 0))
    case False{}:
      do IO<Unit>:
        t0 : Time.Duration <- Time.mono()
        report(t0, format(N(), start, step, 0))

def select(args: List<&1, String>) -> Bool:
  match args:
    case program <> op <> Nil{}: String.eq(op, "parse")
    case _: False{}

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<&1, String> <- IO.args()
    run(select(args), Int.I64.neg(Int.I64.from_u32(2208988800)), Int.I64.from_u32(3155761))
