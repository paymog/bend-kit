import Base
import ./f64.bend as F
import ./decimal-reader-left-bound-proof.bend as Shift
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-reader-left-route-proof.bend as Left
import ./decimal-reader-left-floor-proof.bend as Floor
import ./decimal-reader-right-route-proof.bend as Word
import ./decimal-reader-target-proof.bend as Target
import ./decimal-reader-cutoff-proof.bend as Guard
import ./decimal-norm-route-proof.bend as Route
import ./decimal-norm-exponent-proof.bend as Exp
import ./decimal-quotient-word-proof.bend as W
import ./decimal-estimate-room-proof.bend as Pow
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./decimal-cache-product-interval-proof.bend as Cast
import bend-mathlib@0.8.0.0/nat.bend as N

type Lower<-e: U32,-v: Nat> is Data:
  Floor{exponent: {e == 4097 : U32}}
  Normal{rank: N.le(L.pow2(116n),v)}

type Range<-base: Nat,-limit: Nat> is Data:
  Range{word: {L.pow2(32n) == base : Nat},positive: N.lt(0n,base),square: {L.pow2(64n) == Wide.square(base) : Nat},
    cube: {L.pow2(96n) == Wide.cube(base) : Nat},capacity: {L.pow2(128n) == Wide.capacity(base) : Nat},
    rounded: {L.pow2(117n) == Nat.mul(limit,Wide.cube(base)) : Nat}}

type Placed<-base: Nat,-limit: Nat,-s: U32,-source: F.F64,-e: U32,-w: F.W4,-sticky: Bool> is Type:
  Placed{out: U32,k: U32,exponent: Exp.Fits(e,k,out),shift: Shift.Shifted<base,limit,w,k>,
    lower: Lower<out,W.rank(F.W4.shl(w,k),base)>,step: {source == F.round.go(s,out,F.W4.shl(w,k),sticky) : F.F64}}

def lower_at(+base: Nat,+w: F.W4,+k: U32,+out: U32,+v: Nat,+t: Nat,
    pow: {Nat.add(t,U32.to_nat(k)) == 116n : Nat},lo: N.le(L.pow2(t),W.rank(w,base)),
    rank: {v == Nat.mul(W.rank(w,base),L.pow2(U32.to_nat(k))) : Nat}) -> Lower<out,v>:
  +a = L.pow2(t)
  +b = L.pow2(U32.to_nat(k))
  +x = W.rank(w,base)
  +power = Pow.split_power(t,U32.to_nat(k),116n,pow)
  Normal{Cast.le_left_at(L.pow2(116n),Nat.mul(a,b),v,Equal.sym(Nat,Nat.mul(a,b),L.pow2(116n),power),
    Cast.le_right_at(Nat.mul(a,b),Nat.mul(x,b),v,Equal.sym(Nat,v,Nat.mul(x,b),rank),N.mul_le_mul_right(a,x,b,lo)))}

def shifted(+base: Nat,+limit: Nat,+w: F.W4,+k: U32,+t: Nat,range: Range<base,limit>,
    hi: N.lt(W.rank(w,base),L.pow2(1n+t)),fit: N.le(Nat.add(t,U32.to_nat(k)),116n)) -> Shift.Shifted<base,limit,w,k>:
  Range{word,bp,two,three,cap,rounded} = range
  Shift.exact(base,limit,w,k,t,word,bp,two,three,cap,rounded,hi,fit)

def normal(+base: Nat,+limit: Nat,+s: U32,+source: F.F64,+e: U32,+w: F.W4,+sticky: Bool,+out: U32,+k: U32,+t: Nat,
    at: {Nat.add(t,U32.to_nat(k)) == 116n : Nat},lo: N.le(L.pow2(t),W.rank(w,base)),exponent: Exp.Fits(e,k,out),
    step: {source == F.round.go(s,out,F.W4.shl(w,k),sticky) : F.F64},moved: Shift.Shifted<base,limit,w,k>) -> Placed<base,limit,s,source,e,w,sticky>:
  Shift.Shifted{+rank,room} = moved
  Placed{out,k,exponent,Shift.Shifted{rank,room},lower_at(base,w,k,out,W.rank(F.W4.shl(w,k),base),t,at,lo,rank),step}

def left_move(+base: Nat,+limit: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+top: U32,
    range: Range<base,limit>,high: N.le(4097n,U32.to_nat(e)),
    +sum: {Nat.add(U32.to_nat(top),U32.to_nat(Left.amount(top))) == 116n : Nat},lo: N.le(L.pow2(U32.to_nat(top)),W.rank(w,base)),
    hi: N.lt(W.rank(w,base),L.pow2(1n+U32.to_nat(top))),
    enter: {F.under(s,e,w,sticky) == F.norm.left.room(Left.amount(top),Floor.room(e),s,e,w,sticky) : F.F64},
    move: Route.Move<s,e,Left.amount(top),Floor.room(e),w,sticky>) -> Placed<base,limit,s,F.under(s,e,w,sticky),e,w,sticky>:
  match move:
    case Route.Fitting{guard,step}:
      +need = Left.amount(top)
      +t = U32.to_nat(top)
      +source = F.under(s,e,w,sticky)
      +mid = F.norm.left.room(need,Floor.room(e),s,e,w,sticky)
      +out = U32.sub(e,need)
      +end = F.round.go(s,out,F.W4.shl(w,need),sticky)
      +span : N.le(Nat.add(t,U32.to_nat(need)),116n) = (%Equal.sym(Nat,Nat.add(t,U32.to_nat(need)),116n,sum) : N.le(_,116n); N.le_refl(116n))
      normal(base,limit,s,source,e,w,sticky,out,need,t,sum,lo,Exp.fitted(e,need,high,guard),Equal.trans(F.F64,source,mid,end,enter,step),
        shifted(base,limit,w,need,t,range,hi,span))
    case Route.Limited{guard,step}:
      +need = Left.amount(top)
      +room = Floor.room(e)
      +r = U32.to_nat(room)
      +t = U32.to_nat(top)
      +source = F.under(s,e,w,sticky)
      +mid = F.norm.left.room(need,room,s,e,w,sticky)
      +k = U32.to_nat(need)
      +end = F.round.go(s,4097,F.W4.shl(w,room),sticky)
      +small = N.lt_of_not_le(k,r,(%L.u32_is_le_nat(need,room) : {_ == False{} : Bool}; guard))
      +span : N.le(Nat.add(t,r),116n) = (%sum : N.le(Nat.add(t,r),_); N.add_le_add_left(r,k,t,N.le_of_lt(r,k,small)))
      Placed{4097,room,Exp.limited(e,high),shifted(base,limit,w,room,t,range,hi,span),Floor{{==}},Equal.trans(F.F64,source,mid,end,enter,step)}

def exact(+base: Nat,+limit: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+top: U32,
    +range: Range<base,limit>,+bp: N.lt(0n,base),+high: N.le(4097n,U32.to_nat(e)),
    +small: N.lt(U32.to_nat(top),116n),pos: N.lt(0n,W.rank(w,base)),head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},
    lo: N.le(L.pow2(U32.to_nat(top)),W.rank(w,base)),hi: N.lt(W.rank(w,base),L.pow2(1n+U32.to_nat(top)))) ->
    Placed<base,limit,s,F.under(s,e,w,sticky),e,w,sticky>:
  +t = U32.to_nat(top)
  +le = N.le_of_lt(t,116n,small)
  left_move(base,limit,s,e,w,sticky,top,range,high,Left.index(top,le),lo,hi,
    Floor.enter(s,e,top,w,sticky,Guard.not_lt(e,4097,high),Word.word_nz(base,w,bp,pos),head,Guard.not_gt(top,116,le),Target.low_flag(top,116,small)),
    Route.move(s,e,top,w,sticky))
