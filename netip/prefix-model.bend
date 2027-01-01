import Base
import ./netip.bend as Netip

# Words are stored least-significant bit first. Drop the lower bits before
# comparing the retained suffix, rather than constructing a numeric mask.
def equal.high(+d: Nat, skip: Nat, a: Word(d), b: Word(d)) -> Bool:
  match d skip:
    case 0n _:
      True{}
    case 1n+p 0n:
      Cmp.is_eq(Word.cmp(1n+p, a, b))
    case 1n+p 1n+k:
      match a b:
        case WCon{x, xs} WCon{y, ys}:
          equal.high(p, k, xs, ys)

def high(a: U32, b: U32, +take: Nat) -> Bool:
  match a b:
    case U32{x} U32{y}:
      equal.high(32n, Nat.sub(32n, take), x, y)

def contains(p: Netip.Prefix, addr: Netip.Addr) -> Bool:
  match p addr:
    case Netip.Prefix{Netip.V4{a}, +bits} Netip.V4{b}:
      +n = U32.to_nat(bits)
      Bool.and(Nat.is_le(n, 32n), high(a, b, n))
    case Netip.Prefix{Netip.V6{a, b, c, d}, +bits} Netip.V6{e, f, g, h}:
      +n = U32.to_nat(bits)
      Bool.and(Nat.is_le(n, 128n), Bool.and(high(a, e, n),
        Bool.and(high(b, f, Nat.sub(n, 32n)), Bool.and(high(c, g, Nat.sub(n, 64n)), high(d, h, Nat.sub(n, 96n))))))
    case _ _:
      False{}
