import Base
import ./pure.bend as J

# Header fields occupy four positions in both representations. The symbolic
# representation stores the whole word in the first position of each field.
def word(+a: U32, +b: U32, +c: U32, +d: U32) -> U32:
  U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(0, d), 8n), c), 8n), b), 8n), a)

def field(xs: List<&2, U32>) -> U32:
  match xs:
    case Con{a, Con{b, Con{c, Con{d, rest}}}}:
      word(a, b, c, d)
    case _:
      0

def len(xs: List<&2, U32>) -> Nat:
  List.length(&2, U32, xs)

def take(xs: List<&2, U32>, n: Nat) -> List<&2, U32>:
  List.take(&2, U32, xs, n)

def drop(xs: List<&2, U32>, n: Nat) -> List<&2, U32>:
  List.drop(&2, U32, xs, n)

def cat(xs: List<&2, U32>, ys: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, xs, ys)

def header(+xs: List<&2, U32>) -> List<&2, U32>:
  take([field(xs), 0, 0, 0, field(drop(xs, 4n)), 0, 0, 0, field(drop(xs, 8n)), 0, 0, 0], len(xs))

# The lift never interprets payload octets. We split only at a declared frame
# boundary; validation of the two length fields, max, and CRC lives in replay.
# On the last budget slot, translate just the header, as replay won't recurse.
def lift(n: Nat, +xs: List<&2, U32>) -> List<&2, U32>:
  match n xs:
    case _ Nil{}:
      Nil{}
    case 0n Con{+a, +t}:
      +s : List<&2, U32> = Con{a, t}
      cat(header(s), drop(s, 12n))
    case 1n+p Con{+a, +t}:
      +s : List<&2, U32> = Con{a, t}
      +size = U32.to_nat(field(s))
      +body = drop(s, 12n)
      cat(header(s), cat(take(body, size), lift(p, drop(body, size))))
