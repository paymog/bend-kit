import Base
import ./f64.bend as F
import ./round-rank-proof.bend as R
import ./round-pack-rank-proof.bend as K
import ./round-significand-proof.bend as S
import ./round-packed-value-proof.bend as V
import ./round-increment-proof.bend as I
import ./round-unit-add-proof.bend as U
import ./round-adjust-rank-proof.bend as A
import ./round-adjust-witness-proof.bend as Witness
import ./round-exponent-proof.bend as E
import ./round-adjust-normal-proof.bend as Z
import ./round-remainder-proof.bend as J
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def balanced_normal(+base: Nat, +h: Nat, +w: Nat, +p: Nat, +a: U32, +b: U32, +r: Nat,
    sig: {U32.to_nat(a) == Nat.add(h,U32.to_nat(S.fraction(a))) : Nat}, pow: {w == Nat.mul(h,base) : Nat},
    rank: {r == Nat.add(Nat.mul(p,w),K.frac(base,a,b)) : Nat}) ->
    {Nat.add(w,r) == Nat.add(Nat.mul(p,w),I.decode(base,F.W2{a,b})) : Nat}:
  A.balance(p,w,K.frac(base,a,b),I.decode(base,F.W2{a,b}),r,rank,K.decode_normal(base,h,w,a,b,sig,pow))

def carry_rank(+f: Nat, +p: Nat, +q: Nat, +w: Nat, +r: Nat, eq: {r == Nat.add(Nat.mul(q,w),f) : Nat},
    zero: {f == 0n : Nat}, next: {q == 1n+p : Nat}) -> {r == Nat.mul(1n+p,w) : Nat}:
  %Equal.sym(Nat,r,Nat.add(Nat.mul(q,w),f),eq) : {_ == Nat.mul(1n+p,w) : Nat}
  %Equal.sym(Nat,f,0n,zero) : {Nat.add(Nat.mul(q,w),_) == Nat.mul(1n+p,w) : Nat}
  %Equal.sym(Nat,q,1n+p,next) : {Nat.add(Nat.mul(_,w),0n) == Nat.mul(1n+p,w) : Nat}
  N.add_zero(Nat.mul(1n+p,w))

def double_product(+m: Nat, +h: Nat) -> {Nat.mul(Nat.double(h),m) == Nat.add(Nat.mul(h,m),Nat.mul(h,m)) : Nat}:
  %N.double_eq_add_sym(h) : {Nat.mul(_,m) == Nat.add(Nat.mul(h,m),Nat.mul(h,m)) : Nat}
  N.add_mul(h,h,m)

def double_width(+m: Nat, +h: Nat, +w: Nat, e: {w == Nat.mul(h,m) : Nat}) -> {Nat.mul(Nat.double(h),m) == Nat.add(w,w) : Nat}:
  %Equal.sym(Nat,w,Nat.mul(h,m),e) : {Nat.mul(Nat.double(h),m) == Nat.add(_ ,_) : Nat}
  double_product(m,h)

def prefix_next(+s: Nat, +e: Nat, +b: Nat, eq: {b == 1n+e : Nat}) -> {Nat.add(s,b) == 1n+Nat.add(s,e) : Nat}:
  %Equal.sym(Nat,b,1n+e,eq) : {Nat.add(s,_) == 1n+Nat.add(s,e) : Nat}
  N.add_succ(s,e)

def raw_normal(+a: U32, +b: U32, lo: N.le(L.pow2(20n),U32.to_nat(a)), hi: N.lt(U32.to_nat(a),Nat.double(L.pow2(20n)))) ->
    {I.decode(L.pow2(32n),F.W2{a,b}) == Nat.add(L.pow2(Nat.add(20n,32n)),K.frac(L.pow2(32n),a,b)) : Nat}:
  K.decode_normal(L.pow2(32n),L.pow2(20n),L.pow2(Nat.add(20n,32n)),a,b,S.normal_frac(a,lo,hi),V.combined_power())

def rank_advance(+s: Bool, +e: Nat, +r: Nat, +u: Nat, +base: Nat, +w: Nat, +p: Nat, +v: Nat, +sum: Nat,
    +y: F.F64, +c: U32, +d: U32, +ee: U32, +a: U32, +b: U32, er: {r == Nat.add(Nat.mul(p,w),K.frac(base,a,b)) : Nat},
    input: {v == Nat.add(w,K.frac(base,a,b)) : Nat}, total: {sum == Nat.add(v,u) : Nat},
    balance: {Nat.add(w,R.rank(F.F64.pack(F.u01(s),ee,c,d))) == Nat.add(Nat.mul(p,w),sum) : Nat},
    eq: {y == F.F64.pack(F.u01(s),ee,c,d) : F.F64},
    lo: N.le(e,U32.to_nat(ee)), hi: N.lt(U32.to_nat(ee),1076n)) -> Witness.Witness(s,e,Nat.add(r,u),y):
  +z = F.F64.pack(F.u01(s),ee,c,d)
  +new = A.advance(w,r,R.rank(z),u,Nat.mul(p,w),v,sum,A.balance(p,w,K.frac(base,a,b),v,r,er,input),balance,total)
  Witness.transport(s,e,Nat.add(r,u),y,z,eq,Witness.packed(s,e,Nat.add(r,u),ee,c,d,lo,hi,new))

def prefix(+s: Bool, +e: U32) -> Nat:
  Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e))

def wide() -> Nat:
  L.pow2(Nat.add(20n,32n))

def base() -> Nat:
  L.pow2(32n)

def encoded_at(+base: Nat, +wide: Nat, +p: Nat, +c: U32, +d: U32, +r: Nat,
    rank: {r == Nat.add(Nat.mul(p,wide),Nat.add(Nat.mul(U32.to_nat(S.fraction(c)),base),U32.to_nat(d))) : Nat},
    raw: {I.decode(base,F.W2{c,d}) == Nat.add(wide,K.frac(base,c,d)) : Nat}) ->
    {Nat.add(wide,r) == Nat.add(Nat.mul(p,wide),I.decode(base,F.W2{c,d})) : Nat}:
  A.balance(p,wide,K.frac(base,c,d),I.decode(base,F.W2{c,d}),r,rank,raw)

def encoded_balance(+s: Bool, +e: U32, +c: U32, +d: U32, +h: N.lt(U32.to_nat(e),1076n),
    lo: N.le(L.pow2(20n),U32.to_nat(c)), hi: N.lt(U32.to_nat(c),Nat.double(L.pow2(20n)))) ->
    {Nat.add(L.pow2(Nat.add(20n,32n)),R.rank(F.F64.pack(F.u01(s),e,c,d))) ==
      Nat.add(Nat.mul(Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e)),L.pow2(Nat.add(20n,32n))),I.decode(L.pow2(32n),F.W2{c,d})) : Nat}:
  +p = Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e))
  +r = R.rank(F.F64.pack(F.u01(s),e,c,d))
  +m = L.pow2(32n)
  +w = L.pow2(Nat.add(20n,32n))
  +rk : {r == Nat.add(Nat.mul(p,w),Nat.add(Nat.mul(U32.to_nat(S.fraction(c)),m),U32.to_nat(d))) : Nat} =
    K.packed(s,e,c,d,E.exp_room(U32.to_nat(e),h))
  +raw : {I.decode(m,F.W2{c,d}) == Nat.add(w,K.frac(m,c,d)) : Nat} = raw_normal(c,d,lo,hi)
  encoded_at(m,w,p,c,d,r,rk,raw)

def bumped_prefix(+s: Bool, +e: U32, h: N.lt(U32.to_nat(e),1075n)) ->
    {Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(U32.sub(U32.add(U32.add(e,4096),1),4096))) ==
      1n+Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e)) : Nat}:
  +p = U32.sub(U32.add(U32.add(e,4096),1),4096)
  prefix_next(L.scale(s,L.pow2(11n)),U32.to_nat(e),U32.to_nat(p),E.debias_bump(e,h))

def fraction_zero(+m: Nat) -> {K.frac(m,1048576,0) == 0n : Nat}:
  {==}

def sum_edge(+m: Nat, +h: Nat, +w: Nat, +sum: Nat, ew: {w == Nat.mul(h,m) : Nat},
    e: {sum == Nat.mul(Nat.double(h),m) : Nat}) -> {sum == Nat.add(w,w) : Nat}:
  Equal.trans(Nat,sum,Nat.mul(Nat.double(h),m),Nat.add(w,w),e,double_width(m,h,w,ew))

def carry_at(+m: Nat, +w: Nat, +p: Nat, +q: Nat, +sum: Nat, +r: Nat,
    rank: {r == Nat.add(Nat.mul(q,w),Nat.add(Nat.mul(U32.to_nat(S.fraction(1048576)),m),U32.to_nat(0))) : Nat},
    bump: {q == 1n+p : Nat}, total: {sum == Nat.add(w,w) : Nat}) ->
    {Nat.add(w,r) == Nat.add(Nat.mul(p,w),sum) : Nat}:
  A.carry_balance(p,w,sum,r,carry_rank(K.frac(m,1048576,0),p,q,w,r,rank,fraction_zero(m),bump),total)

def bumped_balance(+s: Bool, +e: U32, +h: N.lt(U32.to_nat(e),1075n), +sum: Nat,
    edge: {sum == Nat.mul(Nat.double(L.pow2(20n)),L.pow2(32n)) : Nat}) ->
    {Nat.add(L.pow2(Nat.add(20n,32n)),R.rank(F.F64.pack(F.u01(s),U32.sub(U32.add(U32.add(e,4096),1),4096),1048576,0))) ==
      Nat.add(Nat.mul(Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e)),L.pow2(Nat.add(20n,32n))),sum) : Nat}:
  +p = U32.sub(U32.add(U32.add(e,4096),1),4096)
  +r = R.rank(F.F64.pack(F.u01(s),p,1048576,0))
  +q = Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(p))
  +m = L.pow2(32n)
  +w = L.pow2(Nat.add(20n,32n))
  +rk : {r == Nat.add(Nat.mul(q,w),Nat.add(Nat.mul(U32.to_nat(S.fraction(1048576)),m),U32.to_nat(0))) : Nat} =
    K.packed(s,p,1048576,0,E.exp_room(U32.to_nat(p),E.bumped_room(e,h)))
  +total : {sum == Nat.add(w,w) : Nat} = sum_edge(m,L.pow2(20n),w,sum,V.combined_power(),edge)
  carry_at(m,w,Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e)),q,sum,r,rk,bumped_prefix(s,e,h),total)

def source_decode_at(+a: U32, +b: U32, +m: Nat, +w: Nat,
    e: {Nat.add(Nat.mul(U32.to_nat(U.sig_word(a)),m),U32.to_nat(b)) ==
      Nat.add(w,Nat.add(Nat.mul(U32.to_nat(S.fraction(a)),m),U32.to_nat(b))) : Nat}) ->
    {I.decode(m,F.W2{U.sig_word(a),b}) == Nat.add(w,K.frac(m,a,b)) : Nat}:
  e

def source_decode(+a: U32, +b: U32) ->
    {I.decode(L.pow2(32n),F.W2{U.sig_word(a),b}) == Nat.add(L.pow2(Nat.add(20n,32n)),K.frac(L.pow2(32n),a,b)) : Nat}:
  source_decode_at(a,b,L.pow2(32n),L.pow2(Nat.add(20n,32n)),V.sig(a,b))

def normal_case(+s: Bool, +e: U32, +a: U32, +b: U32, +c: U32, +d: U32, +r: Nat, +u: Nat, +y: F.F64,
    +hi: N.lt(U32.to_nat(e),1075n), lo_sig: N.le(L.pow2(20n),U32.to_nat(c)), hi_sig: N.lt(U32.to_nat(c),Nat.double(L.pow2(20n))),
    source: {r == Nat.add(Nat.mul(Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e)),L.pow2(Nat.add(20n,32n))),
      K.frac(L.pow2(32n),a,b)) : Nat},
    total: {I.decode(L.pow2(32n),F.W2{c,d}) == Nat.add(I.decode(L.pow2(32n),F.W2{U.sig_word(a),b}),u) : Nat},
    eq: {y == F.F64.pack(F.u01(s),U32.sub(U32.add(e,4096),4096),c,d) : F.F64}) ->
    Witness.Witness(s,U32.to_nat(e),Nat.add(r,u),y):
  +m = L.pow2(32n)
  +wide = L.pow2(Nat.add(20n,32n))
  +pr = Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e))
  +v = I.decode(m,F.W2{U.sig_word(a),b})
  +z = I.decode(m,F.W2{c,d})
  +w = U32.sub(U32.add(e,4096),4096)
  +event = F.F64.pack(F.u01(s),e,c,d)
  +eq2 = Equal.cong(U32,F.F64,x => F.F64.pack(F.u01(s),x,c,d),w,e,E.debias(e,hi))
  +fin = N.lt_trans(U32.to_nat(e),1075n,1076n,hi,{==})
  +en : {Nat.add(wide,R.rank(event)) == Nat.add(Nat.mul(pr,wide),z) : Nat} = encoded_balance(s,e,c,d,fin,lo_sig,hi_sig)
  rank_advance(s,U32.to_nat(e),r,u,m,wide,pr,v,z,y,c,d,e,a,b,source,source_decode(a,b),total,
    en,Equal.trans(F.F64,y,F.F64.pack(F.u01(s),w,c,d),event,eq,eq2),N.le_refl(U32.to_nat(e)),fin)

def carry_case(+s: Bool, +e: U32, +a: U32, +b: U32, +r: Nat, +u: Nat, +v: Nat, +y: F.F64,
    +hi: N.lt(U32.to_nat(e),1075n),
    source: {r == Nat.add(Nat.mul(Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e)),L.pow2(Nat.add(20n,32n))),
      K.frac(L.pow2(32n),a,b)) : Nat},
    total: {v == Nat.add(I.decode(L.pow2(32n),F.W2{U.sig_word(a),b}),u) : Nat},
    edge: {v == Nat.mul(Nat.double(L.pow2(20n)),L.pow2(32n)) : Nat},
    eq: {y == F.F64.pack(F.u01(s),U32.sub(U32.add(U32.add(e,4096),1),4096),1048576,0) : F.F64}) ->
    Witness.Witness(s,U32.to_nat(e),Nat.add(r,u),y):
  +ex = U32.to_nat(e)
  +p = U32.sub(U32.add(U32.add(e,4096),1),4096)
  +ep = U32.to_nat(p)
  +lo : N.le(ex,ep) = (%Equal.sym(Nat,ep,1n+ex,E.debias_bump(e,hi)) : N.le(ex,_); N.le_of_lt(ex,1n+ex,N.lt_succ_self(ex)))
  +m = L.pow2(32n)
  +w = L.pow2(Nat.add(20n,32n))
  +pr = Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e))
  +encoded : {Nat.add(w,R.rank(F.F64.pack(F.u01(s),p,1048576,0))) == Nat.add(Nat.mul(pr,w),v) : Nat} = bumped_balance(s,e,hi,v,edge)
  rank_advance(s,ex,r,u,m,w,pr,I.decode(m,F.W2{U.sig_word(a),b}),v,y,1048576,0,p,a,b,source,source_decode(a,b),total,
    encoded,eq,lo,E.bumped_room(e,hi))
