import Base
import ./f64.bend as F
import ./round-clz-proof.bend as Clz
import ./decimal-printer-band-proof.bend as Index
import ./decimal-cache-product-interval-proof.bend as Cell
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def count(k: Nat,+x: U32,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},fit: N.le(Nat.add(k,U32.to_nat(x)),31n)) ->
    {U32.to_nat(Clz.count(k,x)) == Nat.add(k,U32.to_nat(x)) : Nat}:
  match k:
    case 0n: {==}
    case 1n+ +p:
      +n = U32.to_nat(x)
      +z = U32.to_nat(U32.add(x,1))
      +t = Nat.add(p,n)
      +sum = 1n+t
      +lo = N.le_add_left(n,p)
      +bound = N.le_trans(1n+n,sum,31n,N.succ_le_succ(n,t,lo),fit)
      +rank = Equal.trans(Nat,z,Nat.add(n,1n),1n+n,L.u32_add_nat(x,1,
        (%Equal.sym(Nat,Nat.add(n,1n),1n+n,N.add_comm(n,1n)) : N.lt(_,L.pow2(32n)); %Equal.sym(Nat,L.pow2(32n),cap,word) : N.lt(1n+n,_)
          Index.word_fit(1n+n,cap,word,N.le_trans(1n+n,31n,2099n,bound,{==})))),N.add_comm(n,1n))
      +mid = Nat.add(p,z)
      +e = Equal.trans(Nat,mid,Nat.add(p,1n+n),sum,Equal.cong(Nat,Nat,j => Nat.add(p,j),z,1n+n,rank),N.add_succ(p,n))
      Equal.trans(Nat,U32.to_nat(Clz.count(p,U32.add(x,1))),mid,sum,count(p,U32.add(x,1),cap,word,Cell.le_left_at(mid,sum,31n,e,fit)),e)

def exact(+w: U32,+k: Nat,+bit: Nat,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},
    +rank: {Nat.add(k,bit) == 31n : Nat},lo: N.le(L.pow2(bit),U32.to_nat(w)),hi: N.lt(U32.to_nat(w),L.pow2(1n+bit))) ->
    {U32.to_nat(F.clz(w)) == k : Nat}:
  +sum = Nat.add(k,1n+bit)
  +nr = Equal.trans(Nat,sum,1n+Nat.add(k,bit),32n,N.add_succ(k,bit),Equal.cong(Nat,Nat,j => 1n+j,Nat.add(k,bit),31n,rank))
  +kc = Cell.le_right_at(k,Nat.add(k,bit),31n,rank,N.le_add_right(k,bit))
  +c = Clz.count(k,0)
  +main : {F.clz(w) == c : U32} = (%nr : {F.clz.go(_,U32.is_zero(U32.and(w,2147483648)),0,w) == c : U32};
    Clz.go(k,bit,bit,31n,L.pow2(31n),U32.shln(1,31n),w,0,{==},{==},Field.shln_one_nat(31n,{==}),rank,lo,hi))
  Equal.trans(Nat,U32.to_nat(F.clz(w)),U32.to_nat(c),k,Equal.cong(U32,Nat,U32.to_nat,F.clz(w),c,main),
    Equal.trans(Nat,U32.to_nat(c),Nat.add(k,0n),k,count(k,0,cap,word,Cell.le_left_at(Nat.add(k,0n),k,31n,N.add_zero(k),kc)),N.add_zero(k)))
