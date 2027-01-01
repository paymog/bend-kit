import Base
import ./f64.bend as F
import ./round-pack-fields-proof.bend as P
import ./high-order-proof.bend as H
import ./trunc-model.bend as M
import ./round-adjust-rank-proof.bend as R
import ./round-significand-proof.bend as S
import ../bits/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def split(s: Bool, t: Bool, +m: Nat, +a: Nat, +b: Nat, ha: N.lt(a,m), hb: N.lt(b,m),
    eq: {Nat.add(L.scale(s,m),a) == Nat.add(L.scale(t,m),b) : Nat}) -> {s == t : Bool} & {a == b : Nat}:
  match s t:
    case False{} False{}:
      ({==},eq)
    case True{} True{}:
      ({==},R.cancel(m,a,b,eq))
    case False{} True{}:
      +bad = L.lt_rw(Nat.add(m,b),a,m,Equal.sym(Nat,a,Nat.add(m,b),eq),ha)
      Empty.absurd({False{} == True{} : Bool} & {a == b : Nat},N.lt_irrefl(m)(N.lt_of_le_of_lt(m,Nat.add(m,b),m,N.le_add_right(m,b),bad)))
    case True{} False{}:
      +bad = L.lt_rw(Nat.add(m,a),b,m,eq,hb)
      Empty.absurd({True{} == False{} : Bool} & {a == b : Nat},N.lt_irrefl(m)(N.lt_of_le_of_lt(m,Nat.add(m,a),m,N.le_add_right(m,a),bad)))

def exp_lt(+a: U32) -> N.lt(M.exponent(a),L.pow2(11n)):
  +w = U32.shrn(a,20n)
  S.frac_bound(U32.and(w,2047),U32.and(w,Bits.mask(11)),11n,U32.to_nat(11),{==},{==},S.mask_room(w,11))

def fields(+s: Bool, +e: U32, +a: U32, +b: U32, +h: N.lt(U32.to_nat(e),L.pow2(11n))) ->
    {U32.is_ge(F.F64.hi(F.F64.pack(F.u01(s),e,a,b)),2147483648) == s : Bool} &
    {M.exponent(F.F64.hi(F.F64.pack(F.u01(s),e,a,b))) == U32.to_nat(e) : Nat}:
  +v = F.F64.hi(F.F64.pack(F.u01(s),e,a,b))
  +ss = U32.is_ge(v,2147483648)
  +x = M.exponent(v)
  +n = U32.to_nat(e)
  +m = L.pow2(11n)
  +p = U32.to_nat(U32.shrn(v,20n))
  split(ss,s,m,x,n,exp_lt(v),h,Equal.trans(Nat,Nat.add(L.scale(ss,m),x),p,Nat.add(L.scale(s,m),n),
    Equal.sym(Nat,p,Nat.add(L.scale(ss,m),x),H.rank(v)),P.exp_head(s,e,a,b,h)))
