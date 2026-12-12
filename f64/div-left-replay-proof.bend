import Base
import ./f64.bend as F
import ./div-left-grid-proof.bend as Grid
import ./div-left-choice-proof.bend as Choice
import ./decimal-reader-left-cell-proof.bend as Scale
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-round-cell-proof.bend as Replay
import ./decimal-quotient-word-proof.bend as W
import ./decimal-nearest-proof.bend as Near
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-large-shift-proof.bend as Large
import ./decimal-retained-proof.bend as Retained
import ./decimal-fast-floor-proof.bend as Strict
import ./round-forward-remainder-proof.bend as Forward
import ./round-increment-proof.bend as Inc
import ./round-remainder-proof.bend as Rem
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Input(+base: Nat,+n: Nat,+d: Nat,+r: Nat,+factor: Nat,+m: Nat) -> Data:
  Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(Nat.mul(Nat.add(Nat.mul(n,d),r),factor)),Nat.mul(Nat.mul(base,base),d))

type Chosen<-base: Nat,-limit: Nat,-s: U32,-e: U32,-w: F.W4,-sticky: Bool,-n: Nat,-d: Nat,-r: Nat,-factor: Nat> is Type:
  Chosen{m: Nat,inside: Input(base,n,d,r,factor,m),resolution: Replay.Resolved<base,limit,s,e,w,sticky,m>}

def choose(+q: Nat,+lo: Nat,+n: Nat,+h: Nat,+g: Nat,+factor: Nat,+d: Nat,+r: Nat,+sticky: Bool,
    +gp: N.lt(0n,g),+fp: N.lt(0n,factor),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    shape: {Nat.mul(g,factor) == h : Nat},small: N.lt(lo,Nat.mul(Nat.double(g),factor)),
    rank: {Nat.add(Nat.mul(q,Nat.mul(Nat.double(g),factor)),lo) == Nat.mul(n,factor) : Nat}) ->
    Cell.Cell(Bool.not(Cell.odd(Forward.grid(q,lo,h,sticky))),Forward.grid(q,lo,h,sticky),
      Nat.double(Nat.mul(Nat.add(Nat.mul(n,d),r),factor)),Nat.mul(Nat.double(h),d)):
  Choice.at_match(q,lo,n,h,g,factor,d,r,sticky,gp,dp,fp,fit,loss,shape,Scale.unscale(q,lo,n,g,factor,gp,fp,small,rank))

def at(+base: Nat,+half: Nat,+limit: Nat,+s: U32,+e: U32,+a: U32,+b: U32,+c: U32,+l: U32,+sticky: Bool,
    +n: Nat,+d: Nat,+r: Nat,+g: Nat,+factor: Nat,
    +word: {L.pow2(32n) == base : Nat},+radix: {Nat.double(half) == base : Nat},half_word: Replay.Half<half>,
    +gp: N.lt(0n,g),+fp: N.lt(0n,factor),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    +shape: {Nat.mul(g,factor) == Nat.mul(half,base) : Nat},shifted: {W.rank(F.W4{a,b,c,l},base) == Nat.mul(n,factor) : Nat},
    steps: Near.Replay<s,e,a,b,c,l,sticky,base,limit>) -> Chosen<base,limit,s,e,F.W4{a,b,c,l},sticky,n,d,r,factor>:
  +q = Inc.decode(base,F.W2{a,b})
  +lo = Rem.value(base,U32.to_nat(c),U32.to_nat(l))
  +h = Nat.mul(half,base)
  +span = Nat.mul(Nat.double(g),factor)
  +block = Nat.mul(base,base)
  +span0 = Nat.double(h)
  +m = Forward.grid(q,lo,h,sticky)
  +span_eq = Equal.trans(Nat,span,span0,block,Grid.twice_factor(g,factor,h,shape),Replay.rest_span(base,half,radix))
  +small : N.lt(lo,span) = (%Equal.sym(Nat,span,block,span_eq) : N.lt(lo,_); Large.push_room(base,c,l,word))
  +rank : {Nat.add(Nat.mul(q,span),lo) == Nat.mul(n,factor) : Nat} =
    (%Equal.sym(Nat,span,block,span_eq) : {Nat.add(Nat.mul(q,_),lo) == Nat.mul(n,factor) : Nat};
     Equal.trans(Nat,Nat.add(Nat.mul(q,block),lo),W.rank(F.W4{a,b,c,l},base),Nat.mul(n,factor),
       Equal.sym(Nat,W.rank(F.W4{a,b,c,l},base),Nat.add(Nat.mul(q,block),lo),Whole.group_two(base,q,U32.to_nat(c),U32.to_nat(l))),shifted))
  +point = Nat.double(Nat.mul(Nat.add(Nat.mul(n,d),r),factor))
  +scaled = choose(q,lo,n,h,g,factor,d,r,sticky,gp,fp,dp,fit,loss,shape,small,rank)
  +inside : Input(base,n,d,r,factor,m) = (%Replay.rest_span(base,half,radix) :
    Cell.Cell(Bool.not(Cell.odd(m)),m,point,Nat.mul(_,d)); scaled)
  Chosen{m,inside,Replay.replay_bits(base,half,limit,s,e,a,b,c,l,sticky,m,half_word,Replay.parity(base,half,a,b,radix),steps,{==})}

def join(+base: Nat,+half: Nat,+limit: Nat,+s: U32,+e: U32,w: F.W4,+sticky: Bool,+n: Nat,+d: Nat,+r: Nat,+g: Nat,+factor: Nat,
    word: {L.pow2(32n) == base : Nat},radix: {Nat.double(half) == base : Nat},half_word: Replay.Half<half>,
    gp: N.lt(0n,g),fp: N.lt(0n,factor),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    shape: {Nat.mul(g,factor) == Nat.mul(half,base) : Nat},shifted: {W.rank(w,base) == Nat.mul(n,factor) : Nat},
    steps: Retained.Rounded(s,e,sticky,base,limit,w)) -> Chosen<base,limit,s,e,w,sticky,n,d,r,factor>:
  match w:
    case F.W4{a,b,c,l}: at(base,half,limit,s,e,a,b,c,l,sticky,n,d,r,g,factor,word,radix,half_word,gp,fp,dp,fit,loss,shape,shifted,steps)

def exact(+base: Nat,+half: Nat,+limit: Nat,+cap: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+n: Nat,+d: Nat,+r: Nat,+g: Nat,+factor: Nat,
    +word: {L.pow2(32n) == base : Nat},radix: {Nat.double(half) == base : Nat},half_word: Replay.Half<half>,
    cut: {U32.to_nat(2097152) == limit : Nat},power: {L.pow2(U32.to_nat(21)) == limit : Nat},
    upper: {cap == Nat.mul(limit,Nat.mul(Nat.mul(base,base),base)) : Nat},room: N.lt(limit,base),bound: N.lt(W.rank(w,base),cap),
    gp: N.lt(0n,g),fp: N.lt(0n,factor),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    shape: {Nat.mul(g,factor) == Nat.mul(half,base) : Nat},shifted: {W.rank(w,base) == Nat.mul(n,factor) : Nat}) ->
    Chosen<base,limit,s,e,w,sticky,n,d,r,factor>:
  +ceiling = Nat.mul(limit,Nat.mul(Nat.mul(base,base),base))
  join(base,half,limit,s,e,w,sticky,n,d,r,g,factor,word,radix,half_word,gp,fp,dp,fit,loss,shape,shifted,
    Retained.round_from_rank(s,e,sticky,base,limit,w,word,cut,power,Strict.lt_right_at(W.rank(w,base),cap,ceiling,upper,bound),room))
