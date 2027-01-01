# Pipes 1 MiB through cat and back, 20 times, then prints a byte sum.
import Base
import ../process.bend as Proc
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes

def sum.go(n: Nat, r: Array<U32> & U32, +i: U32, acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      (a, v) = r
      sum.go(p, Bytes.peek(a, (i + 1 : U32)), (i + 1 : U32), (acc + v : U32))

def sum(b: Bytes.Bytes) -> U32:
  Bytes.Bytes{n, a} = b
  sum.go(U32.to_nat(n), Bytes.peek(a, 0), 0, 0)

def fill(n: Nat, +i: U32, b: Bytes.Bytes) -> Bytes.Bytes:
  match n:
    case 0n:
      b
    case 1n+p:
      fill(p, (i + 1 : U32), Bytes.set(b, i, (i * 31 .&. 255 : U32)))

def out(r: Result<&1, &1, U32 & String, U32 & Bytes.Bytes & Bytes.Bytes>) -> IO(Bytes.Bytes):
  match r:
    case Fail{(code, msg)}:
      IO.die(Bytes.Bytes, code, msg)
    case Done{(code, o, e)}:
      IO.pure(Bytes.Bytes, o)

def rounds(n: Nat, b: Bytes.Bytes) -> IO(Bytes.Bytes):
  match n:
    case 0n:
      IO.pure(Bytes.Bytes, b)
    case 1n+p:
      do IO<Bytes.Bytes>:
        r : Result<&1, &1, U32 & String, U32 & Bytes.Bytes & Bytes.Bytes> <- Proc.run("/bin/cat", [], [], ".", b)
        o : Bytes.Bytes <- out(r)
        rounds(p, o)

def main() -> IO(Unit):
  do IO<Unit>:
    b : Bytes.Bytes <- rounds(20n, fill(1048576n, 0, Bytes.new(1048576)))
    IO.print(U32.show(sum(b)))
