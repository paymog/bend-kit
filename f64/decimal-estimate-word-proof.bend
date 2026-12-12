import Base
import ./decimal-limb-proof.bend as Big
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def product(+m: U32,+x: U32) -> U32:
  U32.mul(U32.add(x,24),m)

def quotient(+m: U32,+x: U32) -> U32:
  U32.shrn(product(m,x),18n)

def estimate(+m: U32,+x: U32) -> U32:
  U32.add(quotient(m,x),70)

def remainder(+m: U32,+x: U32) -> Nat:
  U32.to_nat(U32.and(product(m,x),262143))

type Estimate<-m: U32,-x: U32,-unit: Nat> is Data:
  Estimate{division: {Nat.add(Nat.mul(U32.to_nat(quotient(m,x)),unit),remainder(m,x)) == Nat.mul(Nat.add(U32.to_nat(x),24n),U32.to_nat(m)) : Nat},
    spare: N.lt(remainder(m,x),unit),index: {U32.to_nat(estimate(m,x)) == Nat.add(U32.to_nat(quotient(m,x)),70n) : Nat}}

def division(+w: U32,+unit: Nat,+target: Nat,block: {L.pow2(18n) == unit : Nat},rank: {U32.to_nat(w) == target : Nat}) ->
    {Nat.add(Nat.mul(U32.to_nat(U32.shrn(w,18n)),unit),U32.to_nat(U32.and(w,262143))) == target : Nat}:
  +q = U32.to_nat(U32.shrn(w,18n))
  +r = U32.to_nat(U32.and(w,262143))
  %block : {Nat.add(Nat.mul(q,_),r) == target : Nat}
  Equal.trans(Nat,Nat.add(Nat.mul(q,L.pow2(18n)),r),U32.to_nat(w),target,Big.mask_split(w,18,18n,262143,{==},{==}),rank)

def low_room(+p: U32,+unit: Nat,block: {L.pow2(18n) == unit : Nat}) -> N.lt(U32.to_nat(U32.and(p,262143)),unit):
  %block : N.lt(U32.to_nat(U32.and(p,262143)),_)
  Big.low_bound(p,18,18n,262143,{==},{==})

def exact_product(+m: U32,+s: U32,+a: Nat,+cap: Nat,word: {L.pow2(32n) == cap : Nat},
    +eq: {U32.to_nat(s) == a : Nat},product_fit: N.lt(Nat.mul(a,U32.to_nat(m)),cap)) ->
    {U32.to_nat(U32.mul(s,m)) == Nat.mul(a,U32.to_nat(m)) : Nat}:
  +b = U32.to_nat(m)
  +fit : N.lt(Nat.mul(U32.to_nat(s),b),cap) =
    (%Equal.sym(Nat,U32.to_nat(s),a,eq) : N.lt(Nat.mul(_,b),cap); product_fit)
  Equal.trans(Nat,U32.to_nat(U32.mul(s,m)),Nat.mul(U32.to_nat(s),b),Nat.mul(a,b),
    L.u32_mul_nat(s,m,Big.below_word(Nat.mul(U32.to_nat(s),b),cap,word,fit)),Equal.cong(Nat,Nat,v => Nat.mul(v,b),U32.to_nat(s),a,eq))

# Keep the literal out of the bounded addition motive (bendlang/bend#1071).
def add_rank(+q: U32,+b: U32,+k: Nat,+cap: Nat,word: {L.pow2(32n) == cap : Nat},
    +rank: {U32.to_nat(b) == k : Nat},fit: N.lt(Nat.add(U32.to_nat(q),k),cap)) ->
    {U32.to_nat(U32.add(q,b)) == Nat.add(U32.to_nat(q),k) : Nat}:
  +r = U32.to_nat(q)
  +t = U32.to_nat(b)
  +room : N.lt(Nat.add(r,t),cap) = (%Equal.sym(Nat,t,k,rank) : N.lt(Nat.add(r,_),cap); fit)
  Equal.trans(Nat,U32.to_nat(U32.add(q,b)),Nat.add(r,t),Nat.add(r,k),
    L.u32_add_nat(q,b,Big.below_word(Nat.add(r,t),cap,word,room)),Equal.cong(Nat,Nat,v => Nat.add(r,v),t,k,rank))

def words(+m: U32,+x: U32,+unit: Nat,+cap: Nat,+block: {L.pow2(18n) == unit : Nat},+word: {L.pow2(32n) == cap : Nat},
    sum_fit: N.lt(Nat.add(U32.to_nat(x),24n),cap),
    product_fit: N.lt(Nat.mul(Nat.add(U32.to_nat(x),24n),U32.to_nat(m)),cap),
    index_fit: N.lt(Nat.add(U32.to_nat(quotient(m,x)),70n),cap)) -> Estimate<m,x,unit>:
  +s = U32.add(x,24)
  +p = product(m,x)
  +a = Nat.add(U32.to_nat(x),24n)
  +b = U32.to_nat(m)
  +eq = add_rank(x,24,24n,cap,word,{==},sum_fit)
  Estimate{division(p,unit,Nat.mul(a,b),block,exact_product(m,s,a,cap,word,eq,product_fit)),low_room(p,unit,block),
    add_rank(quotient(m,x),70,70n,cap,word,{==},index_fit)}
