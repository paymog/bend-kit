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
