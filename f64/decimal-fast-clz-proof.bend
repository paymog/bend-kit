import Base
import ./f64.bend as F
import ./round-clz-proof.bend as Clz
import ./decimal-printer-band-proof.bend as Index
import ./decimal-estimate-word-proof.bend as Word
import ./decimal-fast-div10-proof.bend as D
import ./decimal-cache-product-interval-proof.bend as Cell
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def next_rank(+x: U32,+cap: Nat,+p: Nat,+word: {L.pow2(32n) == cap : Nat},fit: N.le(Nat.add(1n+p,U32.to_nat(x)),31n)) ->
    {U32.to_nat(U32.add(x,1)) == Nat.add(U32.to_nat(x),1n) : Nat}:
  +n = U32.to_nat(x)
  +t = Nat.add(p,n)
  +bound = N.le_trans(1n+n,1n+t,31n,N.succ_le_succ(n,t,N.le_add_left(n,p)),fit)
  +size = Index.word_fit(1n+n,cap,word,N.le_trans(1n+n,31n,2099n,bound,{==}))
  Word.add_rank(x,1,1n,cap,word,{==},D.lt_at(Nat.add(n,1n),1n+n,cap,N.add_comm(n,1n),size))

def count_at(+p: Nat,+prev: Nat,+next: Nat,+out: Nat,rank: {next == Nat.add(prev,1n) : Nat},
    fit: N.le(Nat.add(1n+p,prev),31n),rec: N.le(Nat.add(p,next),31n) -> {out == Nat.add(p,next) : Nat}) -> {out == Nat.add(1n+p,prev) : Nat}:
  +a = Nat.add(p,next)
  +b = Nat.add(p,Nat.add(prev,1n))
  +c = Nat.add(p,1n+prev)
  +d = Nat.add(1n+p,prev)
  +e = Equal.trans(Nat,a,b,d,Equal.cong(Nat,Nat,j => Nat.add(p,j),next,Nat.add(prev,1n),rank),
    Equal.trans(Nat,b,c,d,Equal.cong(Nat,Nat,j => Nat.add(p,j),Nat.add(prev,1n),1n+prev,N.add_comm(prev,1n)),N.add_succ(p,prev)))
  Equal.trans(Nat,out,a,d,rec(Cell.le_left_at(a,d,31n,e,fit)),e)

def count(k: Nat,+x: U32,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+fit: N.le(Nat.add(k,U32.to_nat(x)),31n)) ->
    {U32.to_nat(Clz.count(k,x)) == Nat.add(k,U32.to_nat(x)) : Nat}:
  match k:
    case 0n: {==}
    case 1n+ +p:
      +next = U32.add(x,1)
      count_at(p,U32.to_nat(x),U32.to_nat(next),U32.to_nat(Clz.count(p,next)),next_rank(x,cap,p,word,fit),fit,
        ok => count(p,next,cap,word,ok))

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
