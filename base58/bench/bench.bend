# Base58 benchmark: N encode-then-decode rounds of a 25-octet P2PKH payload (see README.md).
import Base
import ../../time/time.bend as Time
import ../base58.bend as B58
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

def start(m: Maybe<&1, Bytes.Bytes>) -> Bytes.Bytes:
  match m:
    case None{}:
      Bytes.new(0)
    case Some{b}:
      b

def next(m: Maybe<&1, Bytes.Bytes>) -> Bytes.Bytes:
  match m:
    case None{}:
      Bytes.new(0)
    case Some{b}:
      b

# Each round decodes what the round before encoded.
def rounds(n: Nat, b: Bytes.Bytes) -> Bytes.Bytes:
  match n:
    case 0n:
      b
    case 1n+k:
      rounds(k, next(B58.decode.bytes(B58.encode.bytes(b))))

def run(b: Bytes.Bytes) -> IO(Bytes.Bytes):
  do IO<Bytes.Bytes>:
    return b

def lap(t0: Time.Duration, t1: Time.Duration, b: Bytes.Bytes) -> IO(Unit):
  IO.print("roundtrip\t" ++ Time.Duration.show_ms(Time.Duration.sub(t1, t0)) ++ "\t" ++ B58.encode.bytes(b))

def main() -> IO(Unit):
  do IO<Unit>:
    t0 : Time.Duration <- Time.mono()
    b : Bytes.Bytes <- run(rounds(10000n, start(Bytes.from_hex("00eb15231dfceb60925886b67d065299925915aeb172c06647"))))
    t1 : Time.Duration <- Time.mono()
    lap(t0, t1, b)
