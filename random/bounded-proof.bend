import Base
import ./random.bend as Rand
import ./LAWS.bend as Laws
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def Below(+n: U32, xr: U32 & Rand.Rng) -> Type:
  MNat.lt(U32.to_nat(Laws.value(xr)), U32.to_nat(n))

def modulus.pair(+n: U32, +x: U32, -r: Rand.Rng,
  proof: {Nat.add(Nat.mul(U32.to_nat(U32.div(x, n)), U32.to_nat(n)), U32.to_nat(U32.mod(x, n))) == U32.to_nat(x) : Nat}
    & MNat.lt(U32.to_nat(U32.mod(x, n)), U32.to_nat(n))) ->
  Below(n, (U32.mod(x, n), r)):
  (division, bound) = proof
  bound

def modulus(+n: U32, +x: U32, -r: Rand.Rng, positive: MNat.lt(0n, U32.to_nat(n))) ->
  Below(n, (U32.mod(x, n), r)):
  modulus.pair(n, x, r, Lemmas.u32_divmod_nat(x, n, positive))

def accept.or.retry(accept: Bool, +n: U32, +x: U32, +r: Rand.Rng, +p: Nat, +t: U32,
  yes: Below(n, (U32.mod(x, n), r)), no: Below(n, Rand.below.go(p, n, t, Rand.next(r)))) ->
  Below(n, Rand.Bool.case(U32 & Rand.Rng, accept, u => (U32.mod(x, n), r), u => Rand.below.go(p, n, t, Rand.next(r)))):
  match accept:
    case True{}:
      yes
    case False{}:
      no

def below.go(+fuel: Nat, +n: U32, +t: U32, xr: U32 & Rand.Rng, +positive: MNat.lt(0n, U32.to_nat(n))) ->
  Below(n, Rand.below.go(fuel, n, t, xr)):
  match fuel xr:
    case 0n Tuple{+x, +r}:
      modulus(n, x, r, positive)
    case 1n+ +p Tuple{+x, +r}:
      accept.or.retry(U32.is_ge(x, t), n, x, r, p, t, modulus(n, x, r, positive), below.go(p, n, t, Rand.next(r), positive))

def below.if(small: Bool, +n: U32, +r: Rand.Rng, positive: MNat.lt(0n, U32.to_nat(n))) ->
  Below(n, Rand.below.if(small, n, r)):
  match small:
    case True{}:
      positive
    case False{}:
      below.go(64n, n, U32.mod(U32.sub(0, n), n), Rand.next(r), positive)

def below(+n: U32, +r: Rand.Rng, positive: MNat.lt(0n, U32.to_nat(n))) -> Below(n, Rand.below(n, r)):
  below.if(U32.is_lt(n, 2), n, r, positive)

def delta.exact(+lo: U32, +hi: U32, ordered: MNat.lt(U32.to_nat(lo), U32.to_nat(hi))) ->
  {Nat.add(U32.to_nat(lo), U32.to_nat(U32.sub(hi, lo))) == U32.to_nat(hi) : Nat}:
  +l = U32.to_nat(lo)
  +h = U32.to_nat(hi)
  +le = MNat.le_of_lt(l, h, ordered)
  %Equal.sym(Nat, U32.to_nat(U32.sub(hi, lo)), Nat.sub(h, l), Lemmas.u32_sub_nat(hi, lo, le)) :
    {Nat.add(l, _) == h : Nat}
  MNat.add_sub_of_le(l, h, le)

def delta.positive(delta: Nat, +lo: Nat, +hi: Nat, e: {Nat.add(lo, delta) == hi : Nat}, ordered: MNat.lt(lo, hi)) ->
  MNat.lt(0n, delta):
  match delta:
    case 0n:
      +same = Equal.trans(Nat, lo, Nat.add(lo, 0n), hi, MNat.add_zero_sym(lo), e)
      Empty.absurd(MNat.lt(0n, 0n), MNat.lt_irrefl(lo)((%Equal.sym(Nat, lo, hi, same) : MNat.lt(lo, _); ordered)))
    case 1n+p:
      {==}

def offset(+lo: U32, +hi: U32, +d: U32, +x: U32, -r: Rand.Rng, e: {Nat.add(U32.to_nat(lo), U32.to_nat(d)) == U32.to_nat(hi) : Nat},
  bound: MNat.lt(U32.to_nat(x), U32.to_nat(d))) -> Laws.InRange(lo, hi, (U32.add(lo, x), r)):
  +l = U32.to_nat(lo)
  +h = U32.to_nat(hi)
  +y = U32.to_nat(x)
  +s = Nat.add(l, y)
  +lt : MNat.lt(s, h) = (%e : MNat.lt(s, _); MNat.add_lt_add_left(y, U32.to_nat(d), l, bound))
  +room = MNat.lt_trans(s, h, Lemmas.pow2(32n), lt, Lemmas.u32_to_nat_lt(hi))
  %Equal.sym(Nat, U32.to_nat(U32.add(lo, x)), s, Lemmas.u32_add_nat(lo, x, room)) : (MNat.le(l, _) & MNat.lt(_, h))
  (MNat.le_add_right(l, y), lt)

def range.fin(+lo: U32, +hi: U32, +d: U32, xr: U32 & Rand.Rng,
  e: {Nat.add(U32.to_nat(lo), U32.to_nat(d)) == U32.to_nat(hi) : Nat}, bound: Below(d, xr)) ->
  Laws.InRange(lo, hi, Rand.range.fin(lo, xr)):
  match xr:
    case Tuple{+x, r}:
      offset(lo, hi, d, x, r, e, bound)

def range(+lo: U32, +hi: U32, +r: Rand.Rng, +ordered: MNat.lt(U32.to_nat(lo), U32.to_nat(hi))) ->
  Laws.InRange(lo, hi, Rand.range(lo, hi, r)):
  +d = U32.sub(hi, lo)
  +e = delta.exact(lo, hi, ordered)
  +p = delta.positive(U32.to_nat(d), U32.to_nat(lo), U32.to_nat(hi), e, ordered)
  range.fin(lo, hi, d, Rand.below(d, r), e, below(d, r, p))
