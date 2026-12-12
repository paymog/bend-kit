import Base
import ./f64.bend as F
import ./round-forward-remainder-proof.bend as Forward
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-round-cell-proof.bend as Replay
import ./decimal-nearest-proof.bend as Near
import ./decimal-quotient-word-proof.bend as W
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-large-shift-proof.bend as Large
import ./round-increment-proof.bend as Inc
import ./round-remainder-proof.bend as Rem
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def rebase(+base: Nat,+a: U32,+b: U32,+c: U32,+l: U32,+h: Nat,+d: Nat,+r: Nat,
    block: {Nat.double(h) == Nat.mul(base,base) : Nat}) ->
    {Replay.source(base,F.W4{a,b,c,l},d,r) == Nat.add(Nat.mul(Inc.decode(base,F.W2{a,b}),Nat.double(Nat.mul(h,d))),Nat.add(Nat.mul(Rem.value(base,U32.to_nat(c),U32.to_nat(l)),d),r)) : Nat}:
  +q = Inc.decode(base,F.W2{a,b})
  +lo = Rem.value(base,U32.to_nat(c),U32.to_nat(l))
  +raw = Replay.source(base,F.W4{a,b,c,l},d,r)
  +chosen = Nat.add(Nat.mul(Nat.add(Nat.mul(q,Nat.mul(base,base)),lo),d),r)
  +model = Nat.add(Nat.mul(Nat.add(Nat.mul(q,Nat.double(h)),lo),d),r)
  +normalized = Nat.add(Nat.mul(q,Nat.double(Nat.mul(h,d))),Nat.add(Nat.mul(lo,d),r))
  Equal.trans(Nat,raw,chosen,normalized,
    Equal.cong(Nat,Nat,t => Nat.add(Nat.mul(t,d),r),W.rank(F.W4{a,b,c,l},base),Nat.add(Nat.mul(q,Nat.mul(base,base)),lo),Whole.group_two(base,q,U32.to_nat(c),U32.to_nat(l))),
    Equal.trans(Nat,chosen,model,normalized,
      Equal.cong(Nat,Nat,t => Nat.add(Nat.mul(Nat.add(Nat.mul(q,t),lo),d),r),Nat.mul(base,base),Nat.double(h),Equal.sym(Nat,Nat.double(h),Nat.mul(base,base),block)),
      Replay.rebase(q,lo,h,d,r)))

def lift(+base: Nat,+w: F.W4,+d: Nat,+r: Nat,+m: Nat,+n: Nat,+span: Nat,
    source: {Nat.double(Replay.source(base,w,d,r)) == n : Nat},bound: {Nat.mul(Nat.mul(base,base),d) == span : Nat},
    proof: Cell.Cell(Bool.not(Cell.odd(m)),m,n,span)) -> Replay.Input(base,w,d,r,m):
  %Equal.sym(Nat,Nat.double(Replay.source(base,w,d,r)),n,source) : Cell.Cell(Bool.not(Cell.odd(m)),m,_,Nat.mul(Nat.mul(base,base),d))
  %Equal.sym(Nat,Nat.mul(Nat.mul(base,base),d),span,bound) : Cell.Cell(Bool.not(Cell.odd(m)),m,n,_)
  proof

type Chosen<-base: Nat,-limit: Nat,-s: U32,-e: U32,-w: F.W4,-sticky: Bool,-d: Nat,-r: Nat> is Type:
  Chosen{m: Nat,inside: Replay.Input(base,w,d,r,m),resolution: Replay.Resolved<base,limit,s,e,w,sticky,m>}

def at(+base: Nat,+half: Nat,+limit: Nat,+s: U32,+e: U32,+a: U32,+b: U32,+c: U32,+l: U32,+sticky: Bool,+d: Nat,+r: Nat,
    +word: {L.pow2(32n) == base : Nat},+radix: {Nat.double(half) == base : Nat},half_word: Replay.Half<half>,
    bp: N.lt(0n,base),hp: N.lt(0n,half),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    steps: Near.Replay<s,e,a,b,c,l,sticky,base,limit>) -> Chosen<base,limit,s,e,F.W4{a,b,c,l},sticky,d,r>:
  +w : F.W4 = F.W4{a,b,c,l}
  +q = Inc.decode(base,F.W2{a,b})
  +lo = Rem.value(base,U32.to_nat(c),U32.to_nat(l))
  +h = Nat.mul(half,base)
  +span0 = Nat.double(h)
  +span = Nat.double(Nat.mul(h,d))
  +n = Nat.double(Nat.add(Nat.mul(q,span),Nat.add(Nat.mul(lo,d),r)))
  +m = Forward.grid(q,lo,h,sticky)
  +block : {Nat.double(h) == Nat.mul(base,base) : Nat} = Replay.rest_span(base,half,radix)
  +source = Equal.cong(Nat,Nat,Nat.double,Replay.source(base,w,d,r),Nat.add(Nat.mul(q,span),Nat.add(Nat.mul(lo,d),r)),rebase(base,a,b,c,l,h,d,r,block))
  +bound = Equal.trans(Nat,Nat.mul(Nat.mul(base,base),d),Nat.mul(span0,d),span,
    Equal.cong(Nat,Nat,t => Nat.mul(t,d),Nat.mul(base,base),span0,Equal.sym(Nat,span0,Nat.mul(base,base),block)),
    Equal.sym(Nat,span,Nat.mul(span0,d),N.double_mul(h,d)))
  +small : N.lt(lo,span0) = (%Equal.sym(Nat,span0,Nat.mul(base,base),block) : N.lt(lo,_); Large.push_room(base,c,l,word))
  Chosen{m,lift(base,w,d,r,m,n,span,source,bound,Forward.exact(q,lo,h,d,r,sticky,dp,Large.product_positive(half,base,hp,bp),small,fit,loss)),
    Replay.replay_bits(base,half,limit,s,e,a,b,c,l,sticky,m,half_word,Replay.parity(base,half,a,b,radix),steps,{==})}
