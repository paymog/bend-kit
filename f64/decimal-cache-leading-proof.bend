import Base
import ./powers.bend as P
import ./f64.bend as F
import ./decimal-cache-edge-proof.bend as B
import ./decimal-cache-edges.bend as E
import ./decimal-quotient-word-proof.bend as W
import ./decimal-large-shift-proof.bend as Large
import ./decimal-nearest-proof.bend as Near
import ./trunc-proof.bend as T
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def inverted(b: Bool,not_b: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},T.false_true(not_b))

def compare(+a: U32,+threshold: U32,ge: {U32.is_ge(a,threshold) == True{} : Bool}) -> N.le(U32.to_nat(threshold),U32.to_nat(a)):
  +lt = U32.is_lt(a,threshold)
  +check = Equal.trans(Bool,Bool.not(lt),U32.is_ge(a,threshold),True{},
    Equal.sym(Bool,U32.is_ge(a,threshold),Bool.not(lt),Near.ov_equiv(U32.cmp(a,threshold))),ge)
  N.le_of_not_lt(U32.to_nat(a),U32.to_nat(threshold),(%L.u32_is_lt_nat(a,threshold) : {_ == False{} : Bool}; inverted(lt,check)))

def high_rank(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,+n: Nat,+p: Nat,
    upper: N.le(p,U32.to_nat(a)),+cube: {L.pow2(n) == Nat.mul(Nat.mul(base,base),base) : Nat}) -> N.le(Nat.mul(p,L.pow2(n)),W.rank(F.W4{a,b,c,d},base)):
  +s = Nat.mul(Nat.mul(base,base),base)
  +hi = Nat.mul(U32.to_nat(a),s)
  +tail = W.push(base,W.push(base,U32.to_nat(b),U32.to_nat(c)),U32.to_nat(d))
  +rank = W.rank(F.W4{a,b,c,d},base)
  +at : N.le(Nat.mul(p,s),rank) = (
    %Equal.sym(Nat,rank,Nat.add(hi,tail),Large.group_three(base,U32.to_nat(a),U32.to_nat(b),U32.to_nat(c),U32.to_nat(d))) : N.le(Nat.mul(p,s),_);
    N.le_trans(Nat.mul(p,s),hi,Nat.add(hi,tail),N.mul_le_mul_right(p,U32.to_nat(a),s,upper),N.le_add_right(hi,tail)))
  %Equal.sym(Nat,L.pow2(n),s,cube) : N.le(Nat.mul(p,_),rank)
  at

def at(+base: Nat,+m: Nat,+n: Nat,+k: Nat,+a: U32,+b: U32,+c: U32,+d: U32,
    cube: {L.pow2(n) == Nat.mul(Nat.mul(base,base),base) : Nat},
    threshold: U32,+threshold_rank: {U32.to_nat(threshold) == L.pow2(m) : Nat},
    sum: {Nat.add(m,n) == k : Nat},valid: {U32.is_ge(a,threshold) == True{} : Bool}) ->
    N.le(L.pow2(k),W.rank(F.W4{a,b,c,d},base)):
  +r = W.rank(F.W4{a,b,c,d},base)
  +bounds : N.le(L.pow2(m),U32.to_nat(a)) = (%threshold_rank : N.le(_,U32.to_nat(a)); compare(a,threshold,valid))
  +joined = Equal.trans(Nat,Nat.mul(L.pow2(m),L.pow2(n)),L.pow2(Nat.add(m,n)),L.pow2(k),
    Equal.sym(Nat,L.pow2(Nat.add(m,n)),Nat.mul(L.pow2(m),L.pow2(n)),Field.pow2_add(m,n)),Equal.cong(Nat,Nat,L.pow2,Nat.add(m,n),k,sum))
  %joined : N.le(_,r)
  high_rank(base,a,b,c,d,n,L.pow2(m),bounds,cube)

def exact(+base: Nat,+m: Nat,+n: Nat,+k: Nat,p: P.Power,
    cube: {L.pow2(n) == Nat.mul(Nat.mul(base,base),base) : Nat},
    threshold_rank: {U32.to_nat(2147483648) == L.pow2(m) : Nat},
    sum: {Nat.add(m,n) == k : Nat},valid: {E.leading(p) == True{} : Bool}) ->
    N.le(L.pow2(k),W.rank(B.w4(p),base)):
  match p:
    case P.Power{a,b,c,d,_,_}: at(base,m,n,k,a,b,c,d,cube,2147483648,threshold_rank,sum,valid)
