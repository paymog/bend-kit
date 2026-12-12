import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-quotient-word-proof.bend as Q
import ./decimal-fast-digits-proof.bend as Digits
import ./decimal-fast-length-proof.bend as Length
import ./div-restoring-step-proof.bend as Step
import ./restoring-prefix-proof.bend as Prefix
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# The prefix source certifies input digits, not quotient digits or a result.
type InputBit<-p: Nat,-ma: F.W2,-x: Nat> is Data:
  InputBit{bit: Bool,native: {F.div.bit(p,ma) == F.u01(bit) : U32},rank: {L.scale(bit,1n) == Nat.mod(Nat.div(x,L.pow2(p)),2n) : Nat}}

def Source(k: Nat,+ma: F.W2,+x: Nat) -> Data:
  match k:
    case 0n: Unit
    case 1n+p: +Sigma<InputBit<p,ma,x>,_ => Source(p,ma,x)>

def sticky_at(nz: Bool,+base: Nat,+r: F.W2,+pos: N.lt(0n,base),eq: {F.W2.nz(r) == nz : Bool}) -> {nz == Nat.is_lt(0n,W.rank(base,r)) : Bool}:
  match nz:
    case True{}: Equal.sym(Bool,Nat.is_lt(0n,W.rank(base,r)),True{},Length.positive(base,r,pos,eq))
    case False{}:
      %Equal.sym(Nat,W.rank(base,r),0n,Digits.rank_zero(base,r,eq)) : {False{} == Nat.is_lt(0n,_) : Bool}
      {==}

def sticky(+base: Nat,+r: F.W2,pos: N.lt(0n,base)) -> {F.W2.nz(r) == Nat.is_lt(0n,W.rank(base,r)) : Bool}:
  sticky_at(F.W2.nz(r),base,r,pos,{==})

def Output(+base: Nat,+D: Nat,+x: Nat,res: F.W4 & Bool) -> Type:
  (+q,s) = res
  (&r: Nat -> {Nat.add(Nat.mul(Q.rank(q,base),D),r) == x : Nat} & N.lt(r,D) & {s == Nat.is_lt(0n,r) : Bool})

def complete(+base: Nat,+D: Nat,+x: Nat,st: F.Step,pos: N.lt(0n,base),valid: Step.State(base,D,x,st)) ->
    Output(base,D,x,F.div.finish(st)):
  match st:
    case F.Step{+r,q}:
      (e,h) = valid
      (W.rank(base,r),e,h,sticky(base,r,pos))

def clear(+base: Nat,+half: Nat,+D: Nat,+prefix: Nat,st: F.Step,word: {L.pow2(31n) == half : Nat},
    fit: N.lt(prefix,Nat.mul(Q.room(half,base),D)),valid: Step.State(base,D,prefix,st)) -> {Q.top_u32(Q.high_word(Step.quo(st))) == False{} : Bool}:
  match st:
    case F.Step{+r,+q}:
      (eq,_) = valid
      +a = Q.rank(q,base)
      +b = Q.room(half,base)
      +m = Nat.mul(a,D)
      +z = W.rank(base,r)
      +low : N.le(m,prefix) = (%eq : N.le(m,_); N.le_add_right(m,z))
      Q.clear(q,base,half,word,N.lt_of_mul_lt_mul_right(a,b,D,N.lt_of_le_of_lt(m,prefix,Nat.mul(b,D),low,fit)))

def run(k: Nat,+base: Nat,+half: Nat,+d: F.W2,+ma: F.W2,+x: Nat,+st: F.Step,
    +w: {L.pow2(32n) == base : Nat},+h: {L.pow2(31n) == half : Nat},+pos: N.lt(0n,base),
    +small_d: N.le(W.rank(base,d),Nat.mul(half,base)),+cap: N.lt(x,Nat.mul(Q.room(half,base),W.rank(base,d))),
    src: Source(k,ma,x),+valid: Step.State(base,W.rank(base,d),Nat.div(x,L.pow2(k)),st)) -> Output(base,W.rank(base,d),x,F.div.go(k,st,d,ma)):
  match k:
    case 0n:
      +D = W.rank(base,d)
      complete(base,D,x,st,pos,(%Prefix.id(x) : Step.State(base,D,_,st); valid))
    case 1n+ +p:
      (head,tail) = src
      InputBit{+b,code,rank} = head
      +here = Nat.div(x,L.pow2(1n+p))
      +D = W.rank(base,d)
      +bound = N.lt_of_le_of_lt(here,x,Nat.mul(Q.room(half,base),D),Prefix.bound(x,L.pow2(1n+p),Field.pow2_pos(1n+p)),cap)
      +next = F.div.advance(p,st,d,ma)
      +fit = clear(base,half,D,here,st,h,bound,valid)
      +updated = Step.step(base,half,st,d,ma,p,b,here,w,h,code,fit,small_d,valid)
      run(p,base,half,d,ma,x,next,w,h,pos,small_d,cap,tail,
        (%Prefix.advance(x,p,b,rank) : Step.State(base,D,_,next); updated))
