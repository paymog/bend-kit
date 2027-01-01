# Bech32 benchmark: N decode-then-encode rounds of a Taproot address (see README.md).
import Base
import ../../time/time.bend as Time
import ../bech32.bend as B32

def again(m: Maybe<&2, B32.Parsed>) -> String:
  match m:
    case None{}:
      ""
    case Some{B32.Parsed{+v, +hrp, +data}}:
      B32.encode(v, hrp, data)

# Each round decodes the string the round before encoded.
def rounds(n: Nat, +s: String) -> String:
  match n:
    case 0n:
      s
    case 1n+k:
      rounds(k, again(B32.decode(s)))

def run(+s: String) -> IO(String):
  do IO<String>:
    return s

def main() -> IO(Unit):
  do IO<Unit>:
    t0 : Time.Duration <- Time.mono()
    +s : String <- run(rounds(10000n, "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqzk5jj0"))
    t1 : Time.Duration <- Time.mono()
    IO.print("roundtrip\t" ++ Time.Duration.show_ms(Time.Duration.sub(t1, t0)) ++ "\t" ++ s)
