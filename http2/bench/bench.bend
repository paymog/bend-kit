import Base
import ../http2.bend as H
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes

def payload.low(high: U32, r: Bytes.Bytes & Maybe<&2, U32>) -> U32:
  (b, low) = r
  (high + H.number(low) : U32)

def payload.sum(r: Bytes.Bytes & Maybe<&2, U32>) -> U32:
  (b, high) = r
  payload.low(H.number(high), Bytes.get.u32be(b, 4))

def one(d: H.Decode) -> U32:
  match d:
    case H.Need{b}:
      0
    case H.Bad{e}:
      0
    case H.Got{H.Frame{kind, flags, stream, payload}, rest}:
      payload.sum(Bytes.get.u32be(payload, 0))

def run(n: Nat, +sum: U32) -> U32:
  match n:
    case 0n:
      sum
    case 1n+p:
      +v = one(H.parse(16384, Bytes.from_string("\u{0}\u{0}\u{8}\u{6}\u{1}\u{0}\u{0}\u{0}\u{0}12345678")))
      run(p, (sum + v : U32))

def main() -> IO(Unit):
  IO.print(U32.show(run(10000n, 0)))
