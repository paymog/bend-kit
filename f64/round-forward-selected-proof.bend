import Base
import ./f64.bend as F
import ./decimal-quotient-word-proof.bend as W
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-round-cell-proof.bend as Replay
import ./decimal-large-shift-proof.bend as Large
import ./round-forward-left-proof.bend as Left
import ./round-forward-rank-proof.bend as Rank
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Low<-e: U32,-hidden: Nat,-m: Nat> is Data:
  Floor{exp: {e == 4097 : U32}}
  Normal{rank: N.le(hidden,m)}

def low(+base: Nat,+e: U32,+w: F.W4,+d: Nat,+r: Nat,+m: Nat,+hidden: Nat,+block: Nat,
    span: {Nat.mul(base,base) == block : Nat},edge: {Nat.mul(hidden,block) == L.pow2(116n) : Nat},
    pos: N.lt(0n,Nat.mul(block,d)),band: Left.Lower<e,W.rank(w,base)>,cell: Replay.Input(base,w,d,r,m)) -> Low<e,hidden,m>:
  match band:
    case Left.Floor{exp}: Floor{exp}
    case Left.Normal{bound}:
      +n = W.rank(w,base)
      +point = Nat.double(Replay.source(base,w,d,r))
      +even = Bool.not(Cell.odd(m))
      +grid = Nat.mul(block,d)
      +inside : Cell.Cell(even,m,point,grid) = (%span : Cell.Cell(even,m,point,Nat.mul(_,d)); cell)
      Normal{Rank.lower(even,m,hidden,point,grid,pos,Rank.lower_center(hidden,block,d,n,r,L.pow2(116n),edge,bound),inside)}

def upper(+base: Nat,+w: F.W4,+d: Nat,+r: Nat,+m: Nat,+last: Nat,+cap: Nat,+block: Nat,+lim: Nat,
    span: {Nat.mul(base,base) == block : Nat},edge: {Nat.mul(cap,block) == lim : Nat},index: {1n+last == cap : Nat},
    pos: N.lt(0n,Nat.mul(block,d)),band: N.lt(W.rank(w,base),lim),fit: N.lt(r,d),cell: Replay.Input(base,w,d,r,m)) -> N.le(m,cap):
  +n = W.rank(w,base)
  +point = Nat.double(Replay.source(base,w,d,r))
  +even = Bool.not(Cell.odd(m))
  +grid = Nat.mul(block,d)
  +inside : Cell.Cell(even,m,point,grid) = (%span : Cell.Cell(even,m,point,Nat.mul(_,d)); cell)
  Rank.upper(even,m,last,cap,point,grid,pos,index,Rank.upper_center(cap,block,d,n,r,lim,edge,band,fit),inside)
