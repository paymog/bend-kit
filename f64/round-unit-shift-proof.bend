import Base
import ./f64.bend as F
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def aligned(high: Bool, n: Nat) -> F.W4:
  match high:
    case True{}:
      F.W4{U32.shln(1,Nat.sub(20n,n)),0,0,0}
    case False{}:
      F.W4{0,U32.shln(1,Nat.sub(52n,n)),0,0}

def unit_shift(+n: Nat) -> F.W4 & Bool:
  (aligned(Nat.is_lt(n,21n),n),False{})

# The adjustment aligns the exact unit significand by 0–52 positions.
# The finite dispatch checks all shifts in that range, including the limb crossing.
def bounded(n: Nat, h: N.lt(n,53n)) ->
    {F.W4.shr(F.W4{1048576,0,0,0},U32.from_nat(n)) == unit_shift(n) : F.W4 & Bool}:
  match n:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n: {==}
    case 11n: {==}
    case 12n: {==}
    case 13n: {==}
    case 14n: {==}
    case 15n: {==}
    case 16n: {==}
    case 17n: {==}
    case 18n: {==}
    case 19n: {==}
    case 20n: {==}
    case 21n: {==}
    case 22n: {==}
    case 23n: {==}
    case 24n: {==}
    case 25n: {==}
    case 26n: {==}
    case 27n: {==}
    case 28n: {==}
    case 29n: {==}
    case 30n: {==}
    case 31n: {==}
    case 32n: {==}
    case 33n: {==}
    case 34n: {==}
    case 35n: {==}
    case 36n: {==}
    case 37n: {==}
    case 38n: {==}
    case 39n: {==}
    case 40n: {==}
    case 41n: {==}
    case 42n: {==}
    case 43n: {==}
    case 44n: {==}
    case 45n: {==}
    case 46n: {==}
    case 47n: {==}
    case 48n: {==}
    case 49n: {==}
    case 50n: {==}
    case 51n: {==}
    case 52n: {==}
    case 53n+ +k:
      Empty.absurd({F.W4.shr(F.W4{1048576,0,0,0},U32.from_nat(53n+k)) == unit_shift(53n+k) : F.W4 & Bool},N.lt_zero(k)(h))

def reencode(+w: U32, +n: Nat, eq: {U32.to_nat(w) == n : Nat}, h: N.lt(n,L.pow2(32n))) -> {U32.from_nat(n) == w : U32}:
  L.u32_to_nat_inj(U32.from_nat(n),w,Equal.trans(Nat,U32.to_nat(U32.from_nat(n)),n,U32.to_nat(w),L.u32_to_from_nat(n,h),Equal.sym(Nat,U32.to_nat(w),n,eq)))

def exact(+w: U32, +h: N.lt(U32.to_nat(w),53n)) ->
    {F.W4.shr(F.W4{1048576,0,0,0},w) == unit_shift(U32.to_nat(w)) : F.W4 & Bool}:
  +n = U32.to_nat(w)
  +ew = reencode(w,n,{==},L.u32_to_nat_lt(w))
  %ew : {F.W4.shr(F.W4{1048576,0,0,0},_) == unit_shift(n) : F.W4 & Bool}
  bounded(n,h)
