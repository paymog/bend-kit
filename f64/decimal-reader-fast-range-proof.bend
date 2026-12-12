import Base
import ./decimal-reader-value-join-proof.bend as Join
import ./decimal-reader-cache-bound-proof.bend as Bound
import ./decimal-reader-grid-proof.bend as Grid
import ./decimal-reader-cutoff-scale-proof.bend as Cut
import ./decimal-power-comparison-proof.bend as Decimal
import ./decimal-positive-cut-proof.bend as Pow
import ./decimal-reader-round-cell-proof.bend as Round
import ./decimal-div-proof.bend as Digit
import ./trunc-proof.bend as T
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def both(x: Bool,y: Bool,p: {Bool.and(x,y) == True{} : Bool}) -> {x == True{} : Bool} & {y == True{} : Bool}:
  match x:
    case True{}: ({==},p)
    case False{}: Empty.absurd({False{} == True{} : Bool} & {y == True{} : Bool},T.false_true(p))

def extract(+nd: U32,+eb: U32,d: {U32.is_gt(nd,0) == True{} : Bool} & {U32.is_le(nd,19) == True{} : Bool},
    r: {U32.is_ge(eb,1073741474) == True{} : Bool} & {U32.is_le(eb,1073742174) == True{} : Bool}) ->
    {U32.is_le(nd,19) == True{} : Bool} & {U32.is_ge(eb,1073741474) == True{} : Bool} & {U32.is_le(eb,1073742174) == True{} : Bool}:
  (unused,keep) = d
  (lo,hi) = r
  (keep,lo,hi)

def unpack(+nd: U32,+eb: U32,p: {Bool.and(U32.is_gt(nd,0),U32.is_le(nd,19)) == True{} : Bool} &
    {Bool.and(U32.is_ge(eb,1073741474),U32.is_le(eb,1073742174)) == True{} : Bool}) ->
    {U32.is_le(nd,19) == True{} : Bool} & {U32.is_ge(eb,1073741474) == True{} : Bool} & {U32.is_le(eb,1073742174) == True{} : Bool}:
  (d,r) = p
  extract(nd,eb,both(U32.is_gt(nd,0),U32.is_le(nd,19),d),both(U32.is_ge(eb,1073741474),U32.is_le(eb,1073742174),r))

def range(+nd: U32,+eb: U32,p: {Join.elig(nd,eb) == True{} : Bool}) ->
    {U32.is_le(nd,19) == True{} : Bool} & {U32.is_ge(eb,1073741474) == True{} : Bool} & {U32.is_le(eb,1073742174) == True{} : Bool}:
  unpack(nd,eb,both(Bool.and(U32.is_gt(nd,0),U32.is_le(nd,19)),Bool.and(U32.is_ge(eb,1073741474),U32.is_le(eb,1073742174)),p))

def ge(+a: U32,+b: U32,p: {U32.is_ge(a,b) == True{} : Bool}) -> N.le(U32.to_nat(b),U32.to_nat(a)):
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  N.le_of_not_lt(x,y,Digit.ge_case(Nat.cmp(x,y),(%L.u32_cmp_nat(a,b) : {Cmp.is_ge(_) == True{} : Bool}; p)))

def coefficient(+coef: Nat,+n: Nat,+word: Nat,span: N.le(n,19n),fit: N.lt(coef,Nat.pow(10n,n)),base: {L.pow2(64n) == word : Nat}) -> N.lt(coef,word):
  +x = Nat.pow(10n,n)
  +y = Nat.pow(10n,19n)
  +z = L.pow2(64n)
  %base : N.lt(coef,_)
  N.lt_of_lt_of_le(coef,x,z,fit,N.le_trans(x,y,z,Pow.power_mono(n,19n,10n,{==},span),Decimal.lo(19n,64n,{==})))

def lower_product(+k: Nat,+b: Nat,+r: Nat,+d: Nat,+n: Nat,+coef: Nat,
    have: N.le(Nat.mul(k,b),r),cell: N.le(Nat.mul(r,d),n),pos: N.le(1n,coef)) ->
    N.le(Nat.mul(Nat.mul(k,b),d),Nat.mul(coef,n)):
  +p = Nat.mul(Nat.mul(k,b),d)
  +q = Nat.mul(r,d)
  +v = Nat.mul(coef,n)
  +a : N.le(n,v) = (%N.one_mul(n) : N.le(_,v); N.mul_le_mul_right(1n,coef,n,pos))
  N.le_trans(p,q,v,N.mul_le_mul_right(Nat.mul(k,b),r,d,have),N.le_trans(q,n,v,cell,a))

def exponent_bound(+exp: Nat,+i: Nat,+r: Nat,+T0: Nat,+K: Nat,+t: Nat,+k: Nat,+end: Nat,
    lo: N.le(Nat.mul(r,Nat.mul(L.pow2(exp),T0)),Nat.mul(Nat.pow(10n,i),K)),rank: N.le(1n,r),den: N.le(1n,T0),
    key: {L.pow2(k) == K : Nat},span: N.le(Nat.mul(i,10n),Nat.mul(3n,t)),sum: {Nat.add(t,k) == end : Nat}) -> N.le(exp,end):
  +a = Nat.pow(10n,i)
  +b = L.pow2(t)
  +p = Nat.mul(a,K)
  +eq = Equal.trans(Nat,L.pow2(end),Nat.mul(b,L.pow2(k)),Nat.mul(b,K),
    (%sum : {L.pow2(_) == Nat.mul(b,L.pow2(k)) : Nat}; Field.pow2_add(t,k)),
    Equal.cong(Nat,Nat,v => Nat.mul(b,v),L.pow2(k),K,key))
  Bound.floor_at(r,T0,exp,end,p,rank,den,lo,(%Equal.sym(Nat,L.pow2(end),Nat.mul(b,K),eq) : N.le(p,_); N.mul_le_mul_right(a,b,K,Decimal.lo(i,t,span))))
