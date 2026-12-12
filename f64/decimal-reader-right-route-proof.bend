import Base
import ./f64.bend as F
import ./decimal-reader-right-proof.bend as Right
import ./decimal-reader-normalized-proof.bend as Normal
import ./decimal-under-proof.bend as Under
import ./decimal-quotient-word-proof.bend as W
import ./decimal-large-shift-proof.bend as Large
import ../bits/field-proof.bend as Field
import ./round-remainder-proof.bend as Rem
import ./trunc-proof.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def amount(+top: U32) -> U32:
  U32.sub(top,116)

def width(+top: U32,+fit: N.le(116n,U32.to_nat(top))) -> {Nat.add(U32.to_nat(amount(top)),116n) == U32.to_nat(top) : Nat}:
  %Equal.sym(Nat,U32.to_nat(amount(top)),Nat.sub(U32.to_nat(top),116n),L.u32_sub_nat(top,116,fit)) :
    {Nat.add(_,116n) == U32.to_nat(top) : Nat}
  N.sub_add_cancel(U32.to_nat(top),116n,fit)

def upper_bound(+rank: Nat,+t: Nat,+k: Nat,+cut: Nat,+cap: Nat,span: {Nat.add(k,cut) == t : Nat},power: {L.pow2(1n+cut) == cap : Nat},
    hi: N.lt(rank,L.pow2(1n+t))) -> N.lt(rank,Nat.mul(cap,L.pow2(k))):
  %power : N.lt(rank,Nat.mul(_,L.pow2(k)))
  %Field.pow2_add(1n+cut,k) : N.lt(rank,_)
  %N.add_comm(k,cut) : N.lt(rank,L.pow2(1n+_))
  %Equal.sym(Nat,Nat.add(k,cut),t,span) : N.lt(rank,L.pow2(1n+_))
  hi

def gt_flip(c: Cmp,+a: Nat,+b: Nat,seen: {Nat.cmp(a,b) == c : Cmp},gt: {Cmp.is_gt(c) == True{} : Bool}) -> N.lt(b,a):
  match c:
    case LT{}: Empty.absurd(N.lt(b,a),T.false_true(gt))
    case EQ{}: Empty.absurd(N.lt(b,a),T.false_true(gt))
    case GT{}: Rem.reverse_lt(a,b,seen)

def greater(+a: U32,+b: U32,gt: {U32.is_gt(a,b) == True{} : Bool}) -> N.lt(U32.to_nat(b),U32.to_nat(a)):
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  gt_flip(Nat.cmp(x,y),x,y,{==},(%L.u32_cmp_nat(a,b) : {Cmp.is_gt(_) == True{} : Bool}; gt))

def word_nz(+base: Nat,w: F.W4,pos: N.lt(0n,base),nonzero: N.lt(0n,W.rank(w,base))) -> {F.W4.nz(w) == True{} : Bool}:
  match w:
    case F.W4{a,b,c,d}:
      %Equal.sym(Bool,F.W4.nz(F.W4{a,b,c,d}),Nat.is_lt(0n,W.rank(F.W4{a,b,c,d},base)),Large.loss_four(base,a,b,c,d,pos)) : {_ == True{} : Bool}
      nonzero

def enter(+s: U32,+e: U32,+top: U32,+w: F.W4,+sticky: Bool,
    route: {U32.is_lt(e,4097) == False{} : Bool},nz: {F.W4.nz(w) == True{} : Bool},
    head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},right: {U32.is_gt(top,116) == True{} : Bool}) ->
    {F.under(s,e,w,sticky) == F.norm.right.sh(amount(top),s,e,w,sticky) : F.F64}:
  %Equal.sym(F.F64,F.under(s,e,w,sticky),F.norm.go(F.Norm{s,e,w,sticky}),Under.unshifted(s,e,w,sticky,route)) :
    {_ == F.norm.right.sh(amount(top),s,e,w,sticky) : F.F64}
  %Equal.sym(Bool,F.W4.nz(w),True{},nz) : {F.norm.z(_,s,e,w,sticky) == F.norm.right.sh(amount(top),s,e,w,sticky) : F.F64}
  %Equal.sym(Maybe<&2,U32>,F.W4.msb(w),Some{top},head) : {F.norm.top(_,s,e,w,sticky) == F.norm.right.sh(amount(top),s,e,w,sticky) : F.F64}
  %Equal.sym(Bool,U32.is_gt(top,116),True{},right) : {F.norm.hi(_,top,s,e,w,sticky) == F.norm.right.sh(amount(top),s,e,w,sticky) : F.F64}
  {==}

def exact(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+top: U32,+w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,+goal: F.F64,
    constants: Normal.Constants<base,half,lim>,+word: {L.pow2(32n) == base : Nat},half_pos: N.lt(0n,half),den_pos: N.lt(0n,d),
    power: {L.pow2(117n) == Nat.mul(lim,Nat.mul(Nat.mul(base,base),base)) : Nat},
    head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},pos: N.lt(0n,W.rank(w,base)),hi: N.lt(W.rank(w,base),L.pow2(1n+U32.to_nat(top))),
    route: {U32.is_lt(e,4097) == False{} : Bool},+right: {U32.is_gt(top,116) == True{} : Bool},fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    expected: Right.Expected<base,lim,s,U32.add(e,amount(top)),L.pow2(U32.to_nat(amount(top))),W.rank(w,base),d,r,goal>) ->
    {F.under(s,e,w,sticky) == goal : F.F64}:
  +a = amount(top)
  +k = U32.to_nat(a)
  +n = U32.to_nat(top)
  +soft = greater(top,116,right)
  +cap = Nat.mul(lim,Nat.mul(Nat.mul(base,base),base))
  +base_pos : N.lt(0n,base) = (%word : N.lt(0n,_); Field.pow2_pos(32n))
  Equal.trans(F.F64,F.under(s,e,w,sticky),F.norm.right.sh(a,s,e,w,sticky),goal,
    enter(s,e,top,w,sticky,route,word_nz(base,w,base_pos,pos),head,right),
    Right.exact(base,half,lim,s,e,a,w,sticky,d,r,goal,constants,word,half_pos,den_pos,fit,loss,
      upper_bound(W.rank(w,base),n,k,116n,cap,width(top,N.le_of_lt(116n,n,soft)),power,hi),expected))
