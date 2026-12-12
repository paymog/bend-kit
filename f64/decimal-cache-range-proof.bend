import Base
import ./decimal-cache-chain.bend as C
import ./decimal-cache-chunk-proof.bend as Chunk
import ./decimal-cache-edge-proof.bend as B
import ./decimal-cache-motion-proof.bend as M
import ./decimal-cache-walk-proof.bend as Walk
import ./decimal-cache-lookup-proof.bend as Lookup
import bend-mathlib@0.8.0.0/nat.bend as N

def above_bound(+i: Nat,+start: Nat,+count: Nat,high: N.le(i,Nat.add(start,count))) -> N.le(Nat.sub(i,start),count):
  +x = Nat.sub(i,start)
  +y = Nat.add(start,count)
  +z = Nat.add(count,start)
  +d = Nat.sub(y,start)
  +e = Nat.sub(z,start)
  +same = Equal.trans(Nat,d,e,count,Equal.cong(Nat,Nat,w => Nat.sub(w,start),y,z,N.add_comm(start,count)),N.add_sub_cancel(count,start))
  %same : N.le(x,_)
  N.sub_le_sub_right(i,y,high,start)

def below_bound(+i: Nat,+start: Nat,+count: Nat,low: N.le(Nat.sub(start,count),i),span: N.le(count,start)) -> N.le(Nat.sub(start,i),count):
  +x = Nat.sub(start,i)
  +y = Nat.sub(start,count)
  %Lookup.below_index(count,start,span) : N.le(x,_)
  N.sub_le_sub_left(y,i,low,start)

def up(+base: Nat,+word: Nat,+d: Nat,+K: Nat,+i: Nat,+start: Nat,+count: Nat,+lo: U32,+hi: U32,
    +r: B.Radix<base,word>,pos: N.lt(0n,d),low: N.le(start,i),high: N.le(i,Nat.add(start,count)),
    rows: C.Chain<True{},start,lo,hi,count>,seed: M.Reached<base,d,Nat.mul(K,base),start,C.get(start),lo,hi>) ->
    Lookup.Enclosure(word,d,K,i,C.get(i)):
  +gap = Nat.sub(i,start)
  %N.sub_add_cancel(i,start,low) : Lookup.Enclosure(word,d,K,_,C.get(_))
  Lookup.narrow(base,word,d,K,Nat.add(gap,start),r,pos,Walk.up(gap,base,word,d,Nat.mul(K,base),start,lo,hi,count,r,rows,seed,above_bound(i,start,count,high)))

def down(+base: Nat,+word: Nat,+d: Nat,+K: Nat,+i: Nat,+start: Nat,+count: Nat,+lo: U32,+hi: U32,
    +r: B.Radix<base,word>,pos: N.lt(0n,d),low: N.le(Nat.sub(start,count),i),high: N.le(i,start),span: N.le(count,start),
    rows: C.Chain<False{},start,lo,hi,count>,seed: M.Reached<base,d,Nat.mul(K,base),start,C.get(start),lo,hi>) ->
    Lookup.Enclosure(word,d,K,i,C.get(i)):
  +gap = Nat.sub(start,i)
  %Lookup.below_index(i,start,high) : Lookup.Enclosure(word,d,K,_,C.get(_))
  Lookup.narrow(base,word,d,K,Nat.sub(start,gap),r,pos,Walk.down(gap,start,base,word,d,Nat.mul(K,base),lo,hi,count,r,rows,seed,below_bound(i,start,count,low,span),N.sub_le(start,i)))

def change_tails(+base: Nat,+d: Nat,+n: Nat,+i: Nat,-p: U32 & U32,+l: U32,+h: U32,
    eq: {p == (l,h) : U32 & U32},state: Chunk.AtEnd(base,d,n,i,p)) -> M.Reached<base,d,n,i,C.get(i),l,h>:
  %eq : Chunk.AtEnd(base,d,n,i,_)
  state

def finish_up(+base: Nat,+word: Nat,+d: Nat,+n: Nat,+start: Nat,+count: Nat,+lo: U32,+hi: U32,+l: U32,+h: U32,
    r: B.Radix<base,word>,rows: C.Chain<True{},start,lo,hi,count>,seed: M.Reached<base,d,n,start,C.get(start),lo,hi>,
    edge: {C.ends(count,True{},start,lo,hi,count,rows) == (l,h) : U32 & U32}) ->
    M.Reached<base,d,n,Nat.add(count,start),C.get(Nat.add(count,start)),l,h>:
  change_tails(base,d,n,Nat.add(count,start),C.ends(count,True{},start,lo,hi,count,rows),l,h,edge,
    Chunk.up(count,base,word,d,n,start,lo,hi,count,r,rows,seed,N.le_refl(count)))

def finish_down(+base: Nat,+word: Nat,+d: Nat,+n: Nat,+start: Nat,+count: Nat,+lo: U32,+hi: U32,+l: U32,+h: U32,
    r: B.Radix<base,word>,rows: C.Chain<False{},start,lo,hi,count>,seed: M.Reached<base,d,n,start,C.get(start),lo,hi>,fit: N.le(count,start),
    edge: {C.ends(count,False{},start,lo,hi,count,rows) == (l,h) : U32 & U32}) ->
    M.Reached<base,d,n,Nat.sub(start,count),C.get(Nat.sub(start,count)),l,h>:
  change_tails(base,d,n,Nat.sub(start,count),C.ends(count,False{},start,lo,hi,count,rows),l,h,edge,
    Chunk.down(count,start,base,word,d,n,lo,hi,count,r,rows,seed,N.le_refl(count),fit))

def choose(flag: Bool,-A: Type,-S: Type,+i: Nat,+cut: Nat,test: {Nat.is_le(i,cut) == flag : Bool},state: S,
    lo: N.le(i,cut) -> S -> A,hi: N.lt(cut,i) -> S -> A) -> A:
  match flag:
    case True{}: lo(test,state)
    case False{}: hi(N.lt_of_not_le(i,cut,test),state)
