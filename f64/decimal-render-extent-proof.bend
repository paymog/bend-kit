import Base
import ./decimal-digit-replay-proof.bend as Replay
import ./decimal-print-pick-proof.bend as Pick
import ./decimal-printer-band-proof.bend as Index
import ./decimal-render-count-proof.bend as Count
import ./decimal-render-cursor-proof.bend as Cursor
import ./decimal-render-scan-proof.bend as Scan
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def zero(n: Nat,+x: U32,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+fit: N.lt(U32.to_nat(x),cap)) ->
    {Count.bump(n,0,x) == x : U32}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      %Equal.sym(U32,U32.add(x,0),x,Pick.zero_add(x,cap,word,fit)) : {Count.bump(p,0,_) == x : U32}
      zero(p,x,cap,word,fit)

def increment(n: Nat,+x: U32,+v: Nat,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},rank: {U32.to_nat(x) == v : Nat},
    +fit: N.lt(Nat.add(v,n),cap)) -> {U32.to_nat(Count.bump(n,1,x)) == Nat.add(v,n) : Nat}:
  match n:
    case 0n: Equal.trans(Nat,U32.to_nat(x),v,Nat.add(v,0n),rank,N.add_zero_sym(v))
    case 1n+ +p:
      +total = Nat.add(v,1n+p)
      +first = Nat.add(v,1n)
      +move = Cursor.add_start(v,p)
      +room = N.lt_of_le_of_lt(first,total,cap,N.add_le_add_left(1n,1n+p,v,N.le_add_right(1n,p)),fit)
      Equal.trans(Nat,U32.to_nat(Count.bump(1n+p,1,x)),Nat.add(1n+v,p),total,
        increment(p,U32.add(x,1),1n+v,cap,word,Cursor.add_one(x,cap,v,word,rank,room),(%Equal.sym(Nat,Nat.add(1n+v,p),total,move) : N.lt(_,cap); fit)),move)

def congr(+a: U32,+b: U32,eq: {a == b : U32}) -> {U32.to_nat(a) == U32.to_nat(b) : Nat}:
  Equal.cong(U32,Nat,U32.to_nat,a,b,eq)

type Extent<-whole: List<&2,U32>,-frac: List<&2,U32>> is Data:
  Extent{fractional: {U32.to_nat(Count.frac(Scan.frac_acc(whole,frac))) == List.length(&2,U32,frac) : Nat},
    total: {U32.to_nat(Count.seen(Scan.frac_acc(whole,frac))) == Nat.add(List.length(&2,U32,whole),List.length(&2,U32,frac)) : Nat}}

def folded(+whole: List<&2,U32>,+frac: List<&2,U32>,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},
    +w_fit: N.lt(List.length(&2,U32,whole),cap),+f_fit: N.lt(List.length(&2,U32,frac),cap),both_fit: N.lt(Nat.add(List.length(&2,U32,whole),List.length(&2,U32,frac)),cap),
    original: Count.Counts<whole,False{},Scan.empty()>,
    final: Count.Counts<frac,True{},Replay.push_all(whole,False{},Scan.empty())>) -> Extent<whole,frac>:
  Count.Counts{_,whole_f,whole_s} = original
  Count.Counts{_,end_f,end_s} = final
  +p = List.length(&2,U32,whole)
  +q = List.length(&2,U32,frac)
  +first = Replay.push_all(whole,False{},Scan.empty())
  +last = Scan.frac_acc(whole,frac)
  +wfrac = Count.frac(first)
  +wseen = Count.seen(first)
  +f_rank : {U32.to_nat(wfrac) == 0n : Nat} = congr(wfrac,0,Equal.trans(U32,wfrac,Count.bump(p,0,0),0,whole_f,zero(p,0,cap,word,Index.word_fit(0n,cap,word,{==}))))
  +s_rank : {U32.to_nat(wseen) == p : Nat} = Equal.trans(Nat,U32.to_nat(wseen),U32.to_nat(Count.bump(p,1,0)),p,
    congr(wseen,Count.bump(p,1,0),whole_s),increment(p,0,0n,cap,word,{==},w_fit))
  Extent{
    Equal.trans(Nat,U32.to_nat(Count.frac(last)),U32.to_nat(Count.bump(q,1,wfrac)),q,
      congr(Count.frac(last),Count.bump(q,1,wfrac),end_f),increment(q,wfrac,0n,cap,word,f_rank,f_fit)),
    Equal.trans(Nat,U32.to_nat(Count.seen(last)),U32.to_nat(Count.bump(q,1,wseen)),Nat.add(p,q),
      congr(Count.seen(last),Count.bump(q,1,wseen),end_s),increment(q,wseen,p,cap,word,s_rank,both_fit))}

def exact(+whole: List<&2,U32>,+frac: List<&2,U32>,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},
    +fit: N.lt(Nat.add(List.length(&2,U32,whole),List.length(&2,U32,frac)),cap)) -> Extent<whole,frac>:
  +p = List.length(&2,U32,whole)
  +q = List.length(&2,U32,frac)
  +n = Nat.add(p,q)
  folded(whole,frac,cap,word,N.lt_of_le_of_lt(p,n,cap,N.le_add_right(p,q),fit),N.lt_of_le_of_lt(q,n,cap,N.le_add_left(q,p),fit),fit,
    Count.exact(whole,False{},Scan.empty()),Count.exact(frac,True{},Replay.push_all(whole,False{},Scan.empty())))
