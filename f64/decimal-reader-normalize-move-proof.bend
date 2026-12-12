import Base
import ./f64.bend as F
import ./decimal-reader-left-route-proof.bend as Left
import ./decimal-reader-left-floor-proof.bend as Floor
import ./decimal-reader-binade-exponent-proof.bend as Index
import ./decimal-reader-normalize-position-proof.bend as Pos
import ./decimal-norm-exponent-proof.bend as Exp
import ./decimal-quotient-word-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Move<-s: U32,-e: U32,-top: U32,-w: F.W4,-sticky: Bool,-be: Nat> is Type:
  Chosen{out: U32,k: U32,index: {U32.to_nat(out) == Nat.add(4096n,be) : Nat},fits: Exp.Fits(e,k,out),
    room: N.le(U32.to_nat(k),U32.to_nat(U32.sub(e,4097))),span: N.le(Nat.add(U32.to_nat(top),U32.to_nat(k)),116n),
    step: {F.under(s,e,w,sticky) == F.round.go(s,out,F.W4.shl(w,k),sticky) : F.F64}}

def opened(+s: U32,+e: U32,+top: U32,+w: F.W4,+sticky: Bool,+be: Nat,
    high: N.le(4097n,U32.to_nat(e)),gate: {U32.is_le(Left.amount(top),U32.sub(e,4097)) == True{} : Bool},
    room: N.le(U32.to_nat(Left.amount(top)),U32.to_nat(U32.sub(e,4097))),span: N.le(Nat.add(U32.to_nat(top),U32.to_nat(Left.amount(top))),116n),
    entry: Left.Fitting<s,e,top,w,sticky,Nat.add(4096n,be)>) -> Move<s,e,top,w,sticky,be>:
  Left.Fitting{index,step} = entry
  +k = Left.amount(top)
  Chosen{U32.sub(e,k),k,index,Exp.fitted(e,k,high,gate),room,span,step}

def fitted_case(+base: Nat,+s: U32,+e: U32,+top: U32,+w: F.W4,+sticky: Bool,+be: Nat,
    bp: N.lt(0n,base),pos: N.lt(0n,W.rank(w,base)),head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},
    +small: N.lt(U32.to_nat(top),116n),+high: N.le(4097n,U32.to_nat(e)),
    +gate: {U32.is_le(Left.amount(top),U32.sub(e,4097)) == True{} : Bool},
    index: {U32.to_nat(U32.sub(e,Left.amount(top))) == Nat.add(4096n,be) : Nat}) -> Move<s,e,top,w,sticky,be>:
  +k = Left.amount(top)
  +t = U32.to_nat(top)
  +n = U32.to_nat(k)
  +span = Left.index(top,N.le_of_lt(t,116n,small))
  +room : N.le(n,U32.to_nat(U32.sub(e,4097))) = (%L.u32_is_le_nat(k,U32.sub(e,4097)) : {_ == True{} : Bool}; gate)
  opened(s,e,top,w,sticky,be,high,gate,room,
    (%Equal.sym(Nat,Nat.add(t,n),116n,span) : N.le(_,116n); N.le_refl(116n)),
    Left.ready(base,s,e,top,w,sticky,Nat.add(4096n,be),bp,pos,head,small,(high,gate,index)))

def normal_at(+base: Nat,+s: U32,+e: U32,+top: U32,+w: F.W4,+sticky: Bool,+be: Nat,
    bp: N.lt(0n,base),pos: N.lt(0n,W.rank(w,base)),head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},
    small: N.lt(U32.to_nat(top),116n),
    proof: N.le(4097n,U32.to_nat(e)) & {U32.is_le(Left.amount(top),U32.sub(e,4097)) == True{} : Bool} &
      {U32.to_nat(U32.sub(e,Left.amount(top))) == Nat.add(4096n,be) : Nat}) -> Move<s,e,top,w,sticky,be>:
  (high,gate,index) = proof
  fitted_case(base,s,e,top,w,sticky,be,bp,pos,head,small,high,gate,index)

def normal(+base: Nat,+s: U32,+e: U32,+top: U32,+w: F.W4,+sticky: Bool,+be: Nat,
    bp: N.lt(0n,base),pos: N.lt(0n,W.rank(w,base)),head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},
    +small: N.lt(U32.to_nat(top),116n),floor: N.le(1n,be),index: {Nat.add(U32.to_nat(top),U32.to_nat(e)) == Nat.add(be,4212n) : Nat}) -> Move<s,e,top,w,sticky,be>:
  +k = Left.amount(top)
  +n = U32.to_nat(k)
  +t = U32.to_nat(top)
  +x = U32.to_nat(e)
  +a = Nat.add(4096n,be)
  +freq = N.add_le_add_left(1n,be,4096n,floor)
  +eq = Equal.trans(Nat,Nat.add(t,x),Nat.add(be,4212n),Nat.add(116n,a),index,N.add_comm(be,4212n))
  +calc = Index.left_exact(x,t,a,n,116n,Left.index(top,N.le_of_lt(t,116n,small)),eq)
  +sum = Equal.trans(Nat,Nat.add(a,n),Nat.add(n,a),x,N.add_comm(a,n),Equal.sym(Nat,x,Nat.add(n,a),calc))
  normal_at(base,s,e,top,w,sticky,be,bp,pos,head,small,Left.fitting(e,k,a,freq,sum))

def limited(+base: Nat,+s: U32,+e: U32,+top: U32,+w: F.W4,+sticky: Bool,+be: Nat,
    bp: N.lt(0n,base),pos: N.lt(0n,W.rank(w,base)),head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},
    +small: N.lt(U32.to_nat(top),116n),+high: N.le(4097n,U32.to_nat(e)),cap: N.le(Nat.add(U32.to_nat(top),U32.to_nat(e)),4213n),
    minimum: {be == 1n : Nat}) -> Move<s,e,top,w,sticky,be>:
  +k = Floor.room(e)
  +f = U32.to_nat(k)
  +t = U32.to_nat(top)
  +span = Pos.floor_room(e,top,cap,Exp.limited(e,high))
  +limit = Pos.room_limit(top,f,span,N.le_of_lt(t,116n,small))
  Chosen{4097,k,(%Equal.sym(Nat,be,1n,minimum) : {4097n == Nat.add(4096n,_) : Nat}; {==}),Exp.limited(e,high),N.le_refl(f),span,
    Floor.exact(base,s,e,top,w,sticky,bp,pos,head,small,high,limit)}
