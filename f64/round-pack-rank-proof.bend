import Base
import ./f64.bend as F
import ./round-rank-proof.bend as R
import ./round-significand-proof.bend as S
import ./round-pack-fields-proof.bend as P
import ./round-packed-value-proof.bend as V
import ./round-increment-proof.bend as I
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def frac(+m: Nat, +a: U32, +b: U32) -> Nat:
  Nat.add(Nat.mul(U32.to_nat(S.fraction(a)),m),U32.to_nat(b))

def rewrite_fields(+m: Nat, +w: Nat, +s: U32, +e: U32, +a: U32, +b: U32, +p: Nat, +q: Nat,
    head: {q == p : Nat},
    decoded: {R.rank(F.F64.pack(s,e,a,b)) ==
      Nat.add(Nat.mul(q,w),Nat.add(Nat.mul(U32.to_nat(S.fraction(F.F64.hi(F.F64.pack(s,e,a,b)))),m),U32.to_nat(b))) : Nat}) ->
    {R.rank(F.F64.pack(s,e,a,b)) == Nat.add(Nat.mul(p,w),Nat.add(Nat.mul(U32.to_nat(S.fraction(a)),m),U32.to_nat(b))) : Nat}:
  +v = F.F64.pack(s,e,a,b)
  +t = F.F64.hi(v)
  %head : {R.rank(v) == Nat.add(Nat.mul(_,w),Nat.add(Nat.mul(U32.to_nat(S.fraction(a)),m),U32.to_nat(b))) : Nat}
  %P.fraction(s,e,a,b) : {R.rank(v) == Nat.add(Nat.mul(q,w),Nat.add(Nat.mul(U32.to_nat(_),m),U32.to_nat(b))) : Nat}
  decoded

def actual_fields(+s: U32, +e: U32, +a: U32, +b: U32) ->
    {R.rank(F.F64.pack(s,e,a,b)) ==
      Nat.add(Nat.mul(U32.to_nat(U32.shrn(F.F64.hi(F.F64.pack(s,e,a,b)),20n)),L.pow2(Nat.add(20n,32n))),
        Nat.add(Nat.mul(U32.to_nat(S.fraction(F.F64.hi(F.F64.pack(s,e,a,b)))),L.pow2(32n)),U32.to_nat(b))) : Nat}:
  +v = F.F64.pack(s,e,a,b)
  +t = F.F64.hi(v)
  +r = Nat.add(Nat.mul(U32.to_nat(U32.shrn(t,20n)),L.pow2(Nat.add(20n,32n))),
    Nat.add(Nat.mul(U32.to_nat(S.fraction(t)),L.pow2(32n)),U32.to_nat(b)))
  %Equal.sym(F.F64,v,F.F64{t,b},{==}) : {R.rank(_) == r : Nat}
  V.fields(t,b)

def packed(+s: Bool, +e: U32, +a: U32, +b: U32, h: N.lt(U32.to_nat(e),L.pow2(11n))) ->
    {R.rank(F.F64.pack(F.u01(s),e,a,b)) ==
      Nat.add(Nat.mul(Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e)),L.pow2(Nat.add(20n,32n))),
        Nat.add(Nat.mul(U32.to_nat(S.fraction(a)),L.pow2(32n)),U32.to_nat(b))) : Nat}:
  +t = F.F64.hi(F.F64.pack(F.u01(s),e,a,b))
  +p = Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e))
  rewrite_fields(L.pow2(32n),L.pow2(Nat.add(20n,32n)),F.u01(s),e,a,b,p,U32.to_nat(U32.shrn(t,20n)),P.exp_head(s,e,a,b,h),actual_fields(F.u01(s),e,a,b))

def decode_normal(+m: Nat, +hidden: Nat, +w: Nat, +a: U32, +b: U32,
    e: {U32.to_nat(a) == Nat.add(hidden,U32.to_nat(S.fraction(a))) : Nat}, ew: {w == Nat.mul(hidden,m) : Nat}) ->
    {I.decode(m,F.W2{a,b}) == Nat.add(w,frac(m,a,b)) : Nat}:
  V.hidden(m,hidden,U32.to_nat(a),U32.to_nat(S.fraction(a)),U32.to_nat(b),w,e,ew)
