import Base
import ./f64.bend as F
import ./decimal-bits-proof.bend as Bits
import ./decimal-reader-finish-proof.bend as Bound
import ./decimal-whole-shift-proof.bend as Whole
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def nz_rank(+w: U32,test: {U32.is_zero(w) == False{} : Bool}) -> N.lt(0n,U32.to_nat(w)):
  %Whole.word_nonzero(w) : {_ == True{} : Bool}
  %Equal.sym(Bool,U32.is_zero(w),False{},test) : {Bool.not(_) == True{} : Bool}
  {==}

def add_offset(+off: Nat,+k: Nat,+g: Nat,+top: Nat,fit: {Nat.add(k,g) == 31n : Nat},end: {Nat.add(off,31n) == top : Nat}) ->
    {Nat.add(Nat.add(off,g),k) == top : Nat}:
  %end : {Nat.add(Nat.add(off,g),k) == Nat.add(off,_) : Nat}
  %fit : {Nat.add(Nat.add(off,g),k) == Nat.add(off,_) : Nat}
  Equal.trans(Nat,Nat.add(Nat.add(off,g),k),Nat.add(off,Nat.add(g,k)),Nat.add(off,Nat.add(k,g)),N.add_assoc(off,g,k),
    Equal.cong(Nat,Nat,t => Nat.add(off,t),Nat.add(g,k),Nat.add(k,g),N.add_comm(g,k)))

def offset_word(+top: U32,+count: U32,+off: Nat,+g: Nat,+k: Nat,clz: {U32.to_nat(count) == k : Nat},
    sum: {Nat.add(k,g) == 31n : Nat},end: {Nat.add(off,31n) == U32.to_nat(top) : Nat}) ->
    {U32.to_nat(U32.sub(top,count)) == Nat.add(off,g) : Nat}:
  +want = Nat.add(off,g)
  +side = U32.to_nat(top)
  +h = add_offset(off,k,g,side,sum,end)
  +fit : N.le(U32.to_nat(count),side) = (
    %Equal.sym(Nat,U32.to_nat(count),k,clz) : N.le(_,side)
    %h : N.le(k,_)
    N.le_add_left(k,want))
  Equal.trans(Nat,U32.to_nat(U32.sub(top,count)),Nat.sub(side,U32.to_nat(count)),want,L.u32_sub_nat(top,count,fit),
    (%Equal.sym(Nat,U32.to_nat(count),k,clz) : {Nat.sub(side,_) == want : Nat}
     %h : {Nat.sub(_,k) == want : Nat}
     N.add_sub_cancel(want,k)))

type At<-w: U32,-off: Nat,-top: U32> is Data:
  At{floor: Nat,lower: N.le(L.pow2(floor),U32.to_nat(w)),upper: N.lt(U32.to_nat(w),L.pow2(1n+floor)),fit: N.lt(floor,32n),
    index: {U32.to_nat(U32.sub(top,F.clz(w))) == Nat.add(off,floor) : Nat}}

def with_band(+w: U32,+off: Nat,+top: U32,+cap: Nat,word: {L.pow2(32n) == cap : Nat},
    end: {Nat.add(off,31n) == U32.to_nat(top) : Nat},room: N.lt(31n,cap),band: Bits.Band<U32.to_nat(w),32n>) -> At<w,off,top>:
  Bits.Band{+g,+lo,+hi,+fit} = band
  +k = Nat.sub(31n,g)
  +sum = N.sub_add_cancel(31n,g,N.le_of_lt_succ(g,31n,fit))
  +kb = N.lt_of_le_of_lt(k,31n,cap,N.sub_le(31n,g),room)
  At{g,lo,hi,fit,offset_word(top,F.clz(w),off,g,k,Bits.clz_at(w,g,k,cap,word,sum,kb,lo,hi),sum,end)}

def word(+w: U32,+off: Nat,+top: U32,+cap: Nat,+width: {L.pow2(32n) == cap : Nat},
    end: {Nat.add(off,31n) == U32.to_nat(top) : Nat},positive: N.lt(0n,U32.to_nat(w))) -> At<w,off,top>:
  with_band(w,off,top,cap,width,end,Bound.limb_bound(cap,31,width),Bits.band(32n,U32.to_nat(w),positive,L.u32_to_nat_lt(w)))
