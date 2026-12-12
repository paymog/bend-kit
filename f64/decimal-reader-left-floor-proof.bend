import Base
import ./f64.bend as F
import ./decimal-under-proof.bend as Under
import ./decimal-reader-left-route-proof.bend as Left
import ./decimal-reader-right-route-proof.bend as Word
import ./decimal-reader-cutoff-proof.bend as Guard
import ./decimal-reader-target-proof.bend as Target
import ./decimal-norm-route-proof.bend as Route
import ./decimal-norm-exponent-proof.bend as Exp
import ./decimal-quotient-word-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def room(+e: U32) -> U32:
  U32.sub(e,4097)

def enter(+s: U32,+e: U32,+top: U32,+w: F.W4,+sticky: Bool,
    floor: {U32.is_lt(e,4097) == False{} : Bool},nz: {F.W4.nz(w) == True{} : Bool},
    head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},
    right: {U32.is_gt(top,116) == False{} : Bool},left: {U32.is_lt(top,116) == True{} : Bool}) ->
    {F.under(s,e,w,sticky) == F.norm.left.room(Left.amount(top),room(e),s,e,w,sticky) : F.F64}:
  +out = F.norm.left.room(Left.amount(top),room(e),s,e,w,sticky)
  %Equal.sym(F.F64,F.under(s,e,w,sticky),F.norm.go(F.Norm{s,e,w,sticky}),Under.unshifted(s,e,w,sticky,floor)) : {_ == out : F.F64}
  %Equal.sym(Bool,F.W4.nz(w),True{},nz) : {F.norm.z(_,s,e,w,sticky) == out : F.F64}
  %Equal.sym(Maybe<&2,U32>,F.W4.msb(w),Some{top},head) : {F.norm.top(_,s,e,w,sticky) == out : F.F64}
  %Equal.sym(Bool,U32.is_gt(top,116),False{},right) : {F.norm.hi(_,top,s,e,w,sticky) == out : F.F64}
  %Equal.sym(Bool,U32.is_lt(top,116),True{},left) : {F.norm.lo(_,top,s,e,w,sticky) == out : F.F64}
  {==}

def same_exp(+e: U32,+k: U32,+r: U32,+a: U32,word: {k == r : U32},first: Exp.Fits(e,k,a),second: Exp.Fits(e,r,4097)) -> {a == 4097 : U32}:
  (f1,eq1) = first
  (f2,eq2) = second
  +x = U32.to_nat(a)
  +y = U32.to_nat(k)
  +z = U32.to_nat(r)
  +e1 : {Nat.add(x,z) == U32.to_nat(e) : Nat} = (%word : {Nat.add(x,U32.to_nat(_)) == U32.to_nat(e) : Nat}; eq1)
  L.u32_to_nat_inj(a,4097,N.add_right_cancel(x,z,4097n,
    Equal.trans(Nat,Nat.add(x,z),U32.to_nat(e),Nat.add(4097n,z),e1,Equal.sym(Nat,Nat.add(4097n,z),U32.to_nat(e),eq2))))

def on_move(+s: U32,+e: U32,+k: U32,+w: F.W4,+sticky: Bool,+high: N.le(4097n,U32.to_nat(e)),
    enough: N.le(U32.to_nat(room(e)),U32.to_nat(k)),
    move: Route.Move<s,e,k,room(e),w,sticky>) ->
    {F.norm.left.room(k,room(e),s,e,w,sticky) == F.round.go(s,4097,F.W4.shl(w,room(e)),sticky) : F.F64}:
  match move:
    case Route.Limited{guard,step}: step
    case Route.Fitting{+guard,step}:
      +r = room(e)
      +n = U32.to_nat(k)
      +m = U32.to_nat(r)
      +fit : N.le(n,m) = (%L.u32_is_le_nat(k,r) : {_ == True{} : Bool}; guard)
      +same = L.u32_to_nat_inj(k,r,N.le_antisymm(n,m,fit,enough))
      +a = U32.sub(e,k)
      +a_eq = same_exp(e,k,r,a,same,Exp.fitted(e,k,high,guard),Exp.limited(e,high))
      +tmp = F.round.go(s,a,F.W4.shl(w,k),sticky)
      +mid = F.round.go(s,4097,F.W4.shl(w,k),sticky)
      +out = F.round.go(s,4097,F.W4.shl(w,r),sticky)
      Equal.trans(F.F64,F.norm.left.room(k,r,s,e,w,sticky),tmp,out,step,
        Equal.trans(F.F64,tmp,mid,out,Equal.cong(U32,F.F64,t => F.round.go(s,t,F.W4.shl(w,k),sticky),a,4097,a_eq),
          Equal.cong(U32,F.F64,t => F.round.go(s,4097,F.W4.shl(w,t),sticky),k,r,same)))

def exact(+base: Nat,+s: U32,+e: U32,+top: U32,+w: F.W4,+sticky: Bool,bp: N.lt(0n,base),
    pos: N.lt(0n,W.rank(w,base)),head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},+sm: N.lt(U32.to_nat(top),116n),
    +floor: N.le(4097n,U32.to_nat(e)),limit: N.le(U32.to_nat(room(e)),U32.to_nat(Left.amount(top)))) ->
    {F.under(s,e,w,sticky) == F.round.go(s,4097,F.W4.shl(w,room(e)),sticky) : F.F64}:
  +k = Left.amount(top)
  +r = room(e)
  +v = F.norm.left.room(k,r,s,e,w,sticky)
  +z = F.round.go(s,4097,F.W4.shl(w,r),sticky)
  Equal.trans(F.F64,F.under(s,e,w,sticky),v,z,enter(s,e,top,w,sticky,Guard.not_lt(e,4097,floor),Word.word_nz(base,w,bp,pos),head,
    Guard.not_gt(top,116,N.le_of_lt(U32.to_nat(top),116n,sm)),Target.low_flag(top,116,sm)),
    on_move(s,e,k,w,sticky,floor,limit,Route.move(s,e,top,w,sticky)))
