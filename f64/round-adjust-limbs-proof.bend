import Base
import ./f64.bend as F
import ./trunc-model.bend as M
import ./trunc-order-bits.bend as Bits
import ./round-rank-proof.bend as R
import ./round-adjust-source-proof.bend as S
import ./round-adjust-add-proof.bend as A
import ./round-adjust-sum-proof.bend as Q
import ./round-adjust-limits-proof.bend as Lm
import ./round-adjust-compose-proof.bend as C
import ./round-adjust-output-proof.bend as O
import ./round-adjust-witness-proof.bend as V
import ./round-wide-add-proof.bend as W
import ./round-packed-value-proof.bend as K
import ./round-pack-rank-proof.bend as P
import ./round-unit-shift-proof.bend as Shift
import ./high-order-proof.bend as H
import ./round-unit-value-proof.bend as Unit
import ./round-unit-add-proof.bend as U
import ./round-significand-proof.bend as Sig
import ./round-increment-proof.bend as I
import ./round-middle-trunc-proof.bend as T
import ./trunc-direction-proof.bend as D
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def total_at(+w: Nat, +u: Nat, +z: Nat, +v: Nat, +f: Nat, eq: {v == Nat.add(w,f) : Nat}, raw: {z == Nat.add(v,u) : Nat}) ->
    {z == Nat.add(Nat.add(w,f),u) : Nat}:
  %eq : {z == Nat.add(_,u) : Nat}
  raw

def unpack_total(+a: U32, +b: U32, +c: U32, +d: U32, +w: F.W4, +m: Nat, +v: Nat, +u: Nat,
    eq: {w == F.W4{c,d,0,0} : F.W4}, total: {W.upper_value(m,w) == Nat.add(v,u) : Nat}) ->
    {I.decode(m,F.W2{c,d}) == Nat.add(v,u) : Nat}:
  %eq : {W.upper_value(m,_) == Nat.add(v,u) : Nat}
  total

def narrow_at(+n: Nat, +k: Nat, eq: {52n == n : Nat}, h: N.le(k,52n)) -> N.le(k,n):
  %eq : N.le(k,_)
  h

def cut_rank_at(+r: Nat, +p: Nat, +q: Nat, +w: Nat, +f: Nat, pref: {q == p : Nat}, eq: {r == Nat.add(Nat.mul(q,w),f) : Nat}) ->
    {r == Nat.add(Nat.mul(p,w),f) : Nat}:
  S.rank_at(r,p,q,w,f,pref,eq)

def fix_unit(+v: Nat, +raw: Nat, +w: Nat, +u: Nat, eu: {u == w : Nat}, eq: {v == Nat.add(raw,u) : Nat}) -> {v == Nat.add(raw,w) : Nat}:
  %eu : {v == Nat.add(raw,_) : Nat}
  eq

def prefix_eq(+a: U32, +t: U32, eq: {U32.shrn(t,20n) == U32.shrn(a,20n) : U32}) ->
    {U32.to_nat(U32.shrn(a,20n)) == Nat.add(L.scale(D.neg(t),L.pow2(11n)),M.exponent(t)) : Nat}:
  +x = U32.shrn(a,20n)
  +y = U32.shrn(t,20n)
  %Equal.sym(U32,x,y,Equal.sym(U32,y,x,eq)) : {U32.to_nat(_) == Nat.add(L.scale(D.neg(t),L.pow2(11n)),M.exponent(t)) : Nat}
  H.rank(t)

def unit_same(+e: U32, +v: U32, lo: N.le(1023n,U32.to_nat(v)), hi: N.lt(U32.to_nat(v),1075n), same: {v == e : U32}) ->
    {L.pow2(Nat.sub(52n,S.distance(v))) == L.pow2(Nat.sub(1075n,U32.to_nat(e))) : Nat}:
  Equal.trans(Nat,L.pow2(Nat.sub(52n,S.distance(v))),L.pow2(Nat.sub(1075n,U32.to_nat(v))),L.pow2(Nat.sub(1075n,U32.to_nat(e))),
    S.power_width(v,lo,hi),Equal.cong(U32,Nat,x => L.pow2(Nat.sub(1075n,U32.to_nat(x))),v,e,same))

def total_limbs_at(+t: U32, +l: U32, +m: Nat, +w: Nat, +u: Nat, +v: Nat,
    sig: {Nat.add(Nat.mul(U32.to_nat(U.sig_word(t)),m),U32.to_nat(l)) ==
      Nat.add(w,Nat.add(Nat.mul(U32.to_nat(Sig.fraction(t)),m),U32.to_nat(l))) : Nat},
    numeric: {v == Nat.add(I.decode(m,F.W2{U.sig_word(t),l}),u) : Nat}) ->
    {v == Nat.add(Nat.add(w,Nat.add(Nat.mul(U32.to_nat(Sig.fraction(t)),m),U32.to_nat(l))),u) : Nat}:
  +f = Nat.add(Nat.mul(U32.to_nat(Sig.fraction(t)),m),U32.to_nat(l))
  total_at(w,u,v,I.decode(m,F.W2{U.sig_word(t),l}),f,sig,numeric)

def source_limits(+a: U32, +b: U32, +t: U32, +l: U32, +k: Nat, +u: Nat, +raw: Nat,
    pref: {U32.shrn(t,20n) == U32.shrn(a,20n) : U32}, bound: N.le(k,Nat.add(20n,32n)),
    step: {R.target(k,F.F64{a,b}) == Nat.add(R.rank(F.F64{t,l}),u) : Nat},
    numeric: {raw == Nat.add(I.decode(L.pow2(32n),F.W2{U.sig_word(t),l}),u) : Nat}) ->
    N.le(L.pow2(Nat.add(20n,32n)),raw) & N.le(raw,Nat.add(L.pow2(Nat.add(20n,32n)),L.pow2(Nat.add(20n,32n)))):
  +x = {F.F64{a,b} : F.F64}
  +cut = {F.F64{t,l} : F.F64}
  +m = L.pow2(32n)
  +w = L.pow2(Nat.add(20n,32n))
  +p = Nat.add(L.scale(D.neg(t),L.pow2(11n)),M.exponent(t))
  +f = Nat.add(Nat.mul(U32.to_nat(Sig.fraction(t)),m),U32.to_nat(l))
  +orig = Nat.add(Nat.mul(U32.to_nat(Sig.fraction(a)),m),U32.to_nat(b))
  +rt = R.rank(cut)
  +rank0 = S.rank_at(R.rank(x),p,U32.to_nat(U32.shrn(a,20n)),w,orig,prefix_eq(a,t,pref),K.fields(a,b))
  +upper = Lm.target_limit(k,Nat.add(20n,32n),x,p,orig,bound,rank0,Lm.fraction_binary(a,b))
  +total = total_limbs_at(t,l,m,w,u,raw,K.sig(t,l),numeric)
  Lm.sig_limits(p,w,f,rt,u,raw,R.target(k,x),S.rank_fields(t,l),step,total,upper)

def source_frac(+a: U32, +b: U32, +r: Nat, +p: Nat, +m: Nat, +w: Nat,
    eq: {r == Nat.add(Nat.mul(p,w),Nat.add(Nat.mul(U32.to_nat(Sig.fraction(a)),m),U32.to_nat(b))) : Nat}) ->
    {r == Nat.add(Nat.mul(p,w),P.frac(m,a,b)) : Nat}:
  eq

def retarget(+s: Bool, +e: Nat, +a: Nat, +b: Nat, +y: F.F64, eq: {a == b : Nat}, p: V.Witness(s,e,b,y)) -> V.Witness(s,e,a,y):
  %Equal.sym(Nat,a,b,eq) : V.Witness(s,e,_,y)
  p

def finish_limbs(+a: U32, +b: U32, +t: U32, +l: U32, +c: U32, +d: U32, +k: Nat, +u: Nat,
    hi: N.lt(U32.to_nat(U.exp_word(t)),1075n), pref: {U32.shrn(t,20n) == U32.shrn(a,20n) : U32}, bound: N.le(k,Nat.add(20n,32n)),
    +step: {R.target(k,F.F64{a,b}) == Nat.add(R.rank(F.F64{t,l}),u) : Nat},
    +sum: {I.decode(L.pow2(32n),F.W2{c,d}) == Nat.add(I.decode(L.pow2(32n),F.W2{U.sig_word(t),l}),u) : Nat},
    source: {R.rank(F.F64{t,l}) == Nat.add(Nat.mul(Nat.add(L.scale(D.neg(t),L.pow2(11n)),U32.to_nat(U.exp_word(t))),L.pow2(Nat.add(20n,32n))),
      P.frac(L.pow2(32n),t,l)) : Nat}) ->
    V.Witness(D.neg(t),U32.to_nat(U.exp_word(t)),R.target(k,F.F64{a,b}),F.norm.go(F.Norm{F.u01(D.neg(t)),U32.add(U.exp_word(t),4096),F.W4{c,d,0,0},False{}})):
  +rt = R.rank(F.F64{t,l})
  +m = L.pow2(32n)
  +v = I.decode(m,F.W2{c,d})
  +w = L.pow2(Nat.add(20n,32n))
  +e = U.exp_word(t)
  +y = F.norm.go(F.Norm{F.u01(D.neg(t)),U32.add(e,4096),F.W4{c,d,0,0},False{}})
  interval = source_limits(a,b,t,l,k,u,v,pref,bound,step,sum)
  retarget(D.neg(t),U32.to_nat(e),R.target(k,F.F64{a,b}),Nat.add(rt,u),y,step,
    C.known(D.neg(t),e,t,l,c,d,rt,u,hi,source,sum,interval))

def retain_adjusted(+t: U32, +l: U32) -> W.Retained(A.adjusted(t,l)):
  +d = S.distance(U.exp_word(t))
  +go = Nat.is_lt(d,21n)
  +w = Shift.aligned(go,d)
  Q.retained_at(U.sig_word(t),l,w,Unit.retained(go,d))

def strict_upper(+lo: Nat, +value: Nat, +hi: Nat, bounds: N.le(lo,value) & N.lt(value,hi)) -> N.lt(value,hi):
  (_,h) = bounds
  h

def adjusted_total_at(+t: U32, +l: U32, hi: N.lt(U32.to_nat(U.sig_word(t)),L.pow2(21n))) ->
    {W.upper_value(L.pow2(32n),F.W4.add(F.W4{U.sig_word(t),l,0,0},Shift.aligned(Nat.is_lt(S.distance(U.exp_word(t)),21n),S.distance(U.exp_word(t))))) ==
      Nat.add(I.decode(L.pow2(32n),F.W2{U.sig_word(t),l}),L.pow2(Nat.sub(52n,S.distance(U.exp_word(t))))) : Nat}:
  Q.exact(U.sig_word(t),l,S.distance(U.exp_word(t)),hi)

def adjusted_total(+t: U32, +l: U32) ->
    {W.upper_value(L.pow2(32n),F.W4.add(F.W4{U.sig_word(t),l,0,0},Shift.aligned(Nat.is_lt(S.distance(U.exp_word(t)),21n),S.distance(U.exp_word(t))))) ==
      Nat.add(I.decode(L.pow2(32n),F.W2{U.sig_word(t),l}),L.pow2(Nat.sub(52n,S.distance(U.exp_word(t))))) : Nat}:
  adjusted_total_at(t,l,strict_upper(L.pow2(20n),U32.to_nat(U.sig_word(t)),L.pow2(21n),Sig.sig_range(t)))

def retain_norm(+s: Bool,+e: U32,+w: F.W4,+a: U32,+b: U32,shape: {w == F.W4{a,b,0,0} : F.W4}) ->
    {F.norm.go(F.Norm{F.u01(s),U32.add(e,4096),w,False{}}) ==
      F.norm.go(F.Norm{F.u01(s),U32.add(e,4096),F.W4{a,b,0,0},False{}}) : F.F64}:
  Equal.cong(F.W4,F.F64,x => F.norm.go(F.Norm{F.u01(s),U32.add(e,4096),x,False{}}),w,F.W4{a,b,0,0},shape)

def assemble(+a: U32,+b: U32,+t: U32,+l: U32,+k: Nat,+u: Nat,+w: F.W4,+c: U32,+d: U32,
    hi: N.lt(U32.to_nat(U.exp_word(t)),1075n),pref: {U32.shrn(t,20n) == U32.shrn(a,20n) : U32},
    bound: N.le(k,Nat.add(20n,32n)),step: {R.target(k,F.F64{a,b}) == Nat.add(R.rank(F.F64{t,l}),u) : Nat},
    +shape: {w == F.W4{c,d,0,0} : F.W4},
    total: {W.upper_value(L.pow2(32n),w) == Nat.add(I.decode(L.pow2(32n),F.W2{U.sig_word(t),l}),u) : Nat},
    normalized: {F.F64.add(F.F64{t,l},U.step(D.neg(t))) ==
      F.norm.go(F.Norm{F.u01(D.neg(t)),U32.add(U.exp_word(t),4096),w,False{}}) : F.F64}) ->
    V.Witness(D.neg(t),U32.to_nat(U.exp_word(t)),R.target(k,F.F64{a,b}),F.F64.add(F.F64{t,l},U.step(D.neg(t)))):
  +s = D.neg(t)
  +e = U.exp_word(t)
  +r = R.target(k,F.F64{a,b})
  +out = F.F64.add(F.F64{t,l},U.step(s))
  +norm = F.norm.go(F.Norm{F.u01(s),U32.add(e,4096),w,False{}})
  +pair = F.norm.go(F.Norm{F.u01(s),U32.add(e,4096),F.W4{c,d,0,0},False{}})
  +eq = Equal.trans(F.F64,out,norm,pair,normalized,retain_norm(s,e,w,c,d,shape))
  +m = L.pow2(32n)
  +source = I.decode(m,F.W2{U.sig_word(t),l})
  +sum : {I.decode(L.pow2(32n),F.W2{c,d}) == Nat.add(I.decode(L.pow2(32n),F.W2{U.sig_word(t),l}),u) : Nat} =
    unpack_total(t,l,c,d,w,m,source,u,shape,total)
  +bin = L.pow2(Nat.add(20n,32n))
  +tag_model = Nat.add(L.scale(s,L.pow2(11n)),M.exponent(t))
  +tag_runtime = Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e))
  +same_tag : {tag_model == tag_runtime : Nat} = {==}
  +rt = R.rank(F.F64{t,l})
  +raw_fields = source_frac(t,l,rt,tag_model,m,bin,S.rank_fields(t,l))
  +fields = S.rank_at(rt,tag_runtime,tag_model,bin,P.frac(m,t,l),same_tag,raw_fields)
  %Equal.sym(F.F64,out,pair,eq) : V.Witness(s,U32.to_nat(e),r,_)
  finish_limbs(a,b,t,l,c,d,k,u,hi,pref,bound,step,sum,fields)

def known_cut(+a: U32, +b: U32, +t: U32, +l: U32, +k: Nat,
    +lo: N.le(1023n,U32.to_nat(U.exp_word(t))), +hi: N.lt(U32.to_nat(U.exp_word(t)),1075n), exp: {U.exp_word(t) == U.exp_word(a) : U32},
    pref: {U32.shrn(t,20n) == U32.shrn(a,20n) : U32}, bound: N.le(k,Nat.add(20n,32n)),
    step: {R.target(k,F.F64{a,b}) == Nat.add(R.rank(F.F64{t,l}),L.pow2(T.width(a))) : Nat}) ->
    V.Witness(D.neg(t),U32.to_nat(U.exp_word(t)),R.target(k,F.F64{a,b}),F.F64.add(F.F64{t,l},U.step(D.neg(t)))):
  +e = U.exp_word(t)
  +distance = S.distance(e)
  +v = F.W4.add(F.W4{U.sig_word(t),l,0,0},Shift.aligned(Nat.is_lt(distance,21n),distance))
  +c = W.high(v)
  +d = W.low(v)
  +m = L.pow2(32n)
  +q = L.pow2(Nat.sub(52n,S.distance(e)))
  +u = L.pow2(T.width(a))
  +ss = I.decode(m,F.W2{U.sig_word(t),l})
  +numeric = fix_unit(W.upper_value(m,v),ss,u,q,unit_same(U.exp_word(a),e,lo,hi,exp),adjusted_total(t,l))
  assemble(a,b,t,l,k,u,v,c,d,hi,pref,bound,step,retain_adjusted(t,l),numeric,A.exact(t,l,lo,hi))

def exact(+a: U32, +b: U32, +lo: N.le(1023n,M.exponent(a)), hi: N.lt(M.exponent(a),1075n)) ->
    V.Witness(D.neg(F.F64.hi(M.cut(T.width(a),a,b))),U32.to_nat(U.exp_word(F.F64.hi(M.cut(T.width(a),a,b)))),
      R.target(T.width(a),F.F64{a,b}),F.F64.add(M.cut(T.width(a),a,b),U.step(D.neg(F.F64.hi(M.cut(T.width(a),a,b)))))):
  +k = T.width(a)
  +t = Bits.trim_word(Nat.sub(k,32n),a)
  +l = Bits.trim_word(k,b)
  +ex = T.exp_same(a,lo)
  +en = Equal.cong(U32,Nat,U32.to_nat,U.exp_word(t),U.exp_word(a),ex)
  +lt = L.lt_rw(M.exponent(t),M.exponent(a),1075n,en,hi)
  +le : N.le(1023n,M.exponent(t)) = (%Equal.sym(Nat,M.exponent(t),M.exponent(a),en) : N.le(1023n,_); lo)
  known_cut(a,b,t,l,k,le,lt,ex,T.cut_prefix(a,lo),narrow_at(Nat.add(20n,32n),k,{==},T.cut_short(a,lo)),R.target_is_next(k,a,b))
