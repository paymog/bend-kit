# Append N octets to a 3-octet buffer, so the target is not word-aligned (see README.md).
import Base
import ../bytes.bend as Bytes
import ./batch.bend as Batch

def fill(n: Nat, a: Array<U32>, +i: U32) -> Array<U32>:
  match n:
    case 0n:
      a
    case 1n+p:
      fill(p, Bytes.poke(a, i, (i * 31 : U32)), (i + 1 : U32))

def last(r: Bytes.Bytes & Maybe<&2, U32>) -> U32:
  (b, v) = r
  Maybe.default(&2, U32, v, 0)

def join(+n: U32, r: Bytes.Bytes & Bytes.Bytes) -> Bytes.Bytes & U32:
  (src, piece) = r
  (src, last(Bytes.get(Bytes.append(Bytes.new(3), piece), (n + 2 : U32))))

def step(src: Bytes.Bytes) -> Bytes.Bytes & U32:
  Bytes.Bytes{+n, a} = src
  join(n, Bytes.slice(Bytes.Bytes{n, a}, 0, n))

def size(args: List<&1, String>) -> U32:
  match args:
    case program <> n <> Nil{}:
      Maybe.default(&2, U32, U32.read(n), 1048576)
    case _:
      1048576

def start(+n: U32) -> IO(Unit):
  do IO<Unit>:
    src : Bytes.Bytes <- Batch.run(~Bytes.Bytes, ~step, "append_unaligned_" ++ U32.show(n), Bytes.Bytes{n, fill(U32.to_nat(n), Bytes.alloc(n), 0)})
    return Unit{}

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<&1, String> <- IO.args()
    start(size(args))
