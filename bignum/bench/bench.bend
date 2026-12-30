import Base
import ../../time/time.bend as Time
import ../bigint.bend as Big

def low(x: Big.BigInt) -> U32:
  match x:
    case Big.BigInt{s, Nil{}}:
      0
    case Big.BigInt{s, Con{h, t}}:
      h

def both(qr: Maybe<&1, Big.BigInt & Big.BigInt>) -> U32:
  match qr:
    case Some{(q, r)}:
      (low(q) + low(r) : U32)
    case None{}:
      0

def first(s: String) -> U32:
  match s:
    case SCon{Chr{c}, t}:
      c
    case SNil{}:
      0

def parse(s: String) -> Big.BigInt:
  Maybe.default(&2, Big.BigInt, Big.BigInt.read(s), Big.BigInt.zero())

def mul(n: Nat, +x: Big.BigInt, +y: Big.BigInt, acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      mul(p, x, y, (acc + low(Big.BigInt.mul(x, y)) : U32))

def divide(n: Nat, +x: Big.BigInt, +y: Big.BigInt, acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      divide(p, x, y, (acc + both(Big.BigInt.divmod(x, y)) : U32))

def read_text(n: Nat, +s: String, acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      read_text(p, s, (acc + low(parse(s)) : U32))

def show_text(n: Nat, +x: Big.BigInt, acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      show_text(p, x, (acc + first(Big.BigInt.show(x)) : U32))

def run(op: String, n: Nat, +s: String, +x: Big.BigInt, +y: Big.BigInt) -> U32:
  match op:
    case "mul":
      mul(n, x, y, 0)
    case "div":
      divide(n, x, y, 0)
    case "read":
      read_text(n, s, 0)
    case _:
      show_text(n, x, 0)

def bench(args: List<&1, String>) -> IO(Unit):
  match args:
    case prog <> +op <> count <> +s <> t <> Nil{}:
      do IO<Unit>:
        n : Nat = U32.to_nat(Maybe.default(&2, U32, U32.read(count), 0))
        x : Big.BigInt = parse(s)
        y : Big.BigInt = parse(t)
        t0 : Time.Duration <- Time.mono()
        chk : U32 = run(op, n, s, x, y)
        t1 : Time.Duration <- Time.mono()
        IO.print(op ++ "\t" ++ Time.Duration.show_ms(Time.Duration.sub(t1, t0)) ++ "\t" ++ U32.show(chk))
    case _:
      IO.print("expected op count x y")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<&1, String> <- IO.args()
    bench(args)
