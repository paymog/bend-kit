import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-fast-floor-proof.bend as Strict
import ./mul-round-radix-proof.bend as Radix
import ./decimal-cache-product-interval-proof.bend as Order
import ./sqrt-radicand-proof.bend as Rad
import ./sqrt-exponent-bits-proof.bend as Exp
import ./sqrt-restoring-math-proof.bend as Root
import ./sqrt-loop-entry-proof.bend as Entry
import ./sqrt-loop-ledger-proof.bend as Ledger
import ./sqrt-loop-result-proof.bend as Result
import ./sqrt-stream-shift-proof.bend as Stream
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def distance(+bit: Bool) -> Nat: Nat.add(L.scale(bit,1n),54n)

def input(+base: Nat,+w: F.W2,+bit: Bool) -> Nat: Nat.mul(W.rank(base,w),L.pow2(distance(bit)))

type Layout<-base: Nat,-half: Nat> is Data:
  Layout{word: {L.pow2(32n) == base : Nat},half_word: {L.pow2(31n) == half : Nat},bp: N.lt(0n,base),
    two: {L.pow2(64n) == Wide.square(base) : Nat},three: {L.pow2(96n) == Wide.cube(base) : Nat},
    wide: {L.pow2(128n) == Wide.capacity(base) : Nat},stream: {L.pow2(128n) == Stream.capacity(base) : Nat},
    sp: N.lt(0n,Stream.capacity(base)),room: N.le(Ledger.width(54n,Root.quad(1n)),Nat.mul(half,base))}

type Span<-e: U32,-bit: Bool> is Data:
  Span{small: N.lt(U32.to_nat(Rad.shift(e)),128n),size: N.le(Nat.add(53n,U32.to_nat(Rad.shift(e))),128n),
    balance: {Nat.add(Nat.double(54n),U32.to_nat(Rad.shift(e))) == Nat.add(distance(bit),128n) : Nat}}

def span_at(+e: U32,+bit: Bool,+k: Nat,+rank: {U32.to_nat(Rad.shift(e)) == k : Nat},small: N.lt(k,128n),size: N.le(Nat.add(53n,k),128n),
    scale: {Nat.add(Nat.double(54n),k) == Nat.add(distance(bit),128n) : Nat}) -> Span<e,bit>:
  +m = U32.to_nat(Rad.shift(e))
  Span{(%Equal.sym(Nat,m,k,rank) : N.lt(_,128n); small),(%Equal.sym(Nat,m,k,rank) : N.le(Nat.add(53n,_),128n); size),
    Equal.trans(Nat,Nat.add(Nat.double(54n),m),Nat.add(Nat.double(54n),k),Nat.add(distance(bit),128n),
      Equal.cong(Nat,Nat,t => Nat.add(Nat.double(54n),t),m,k,rank),scale)}

def span(bit: Bool,+e: U32,flag: {Exp.parity(e) == F.u01(bit) : U32}) -> Span<e,bit>:
  match bit:
    case False{}:
      +rank = Equal.cong(U32,Nat,t => U32.to_nat(U32.add(74,t)),Exp.parity(e),0,flag)
      span_at(e,False{},74n,rank,{==},{==},{==})
    case True{}:
      +rank = Equal.cong(U32,Nat,t => U32.to_nat(U32.add(74,t)),Exp.parity(e),1,flag)
      span_at(e,True{},75n,rank,{==},{==},{==})

def route(+e: U32,+h: U32,+l: U32) ->
    {F.sqrt.go(54n,Rad.stream(F.W2{h,l},Rad.shift(e)),Entry.start(),Rad.exponent(e)) == F.sqrt.sig(e,F.W2{h,l}) : F.F64}:
  {==}

def reindex(+base: Nat,+e: U32,+n: Nat,+a: F.F64,+b: F.F64,eq: {a == b : F.F64},p: Result.Projected<base,e,n,a>) -> Result.Projected<base,e,n,b>:
  %eq : Result.Projected<base,e,n,_>
  p

def shifted(+base: Nat,+half: Nat,+e: U32,+h: U32,+l: U32,+bit: Bool,layout: Layout<base,half>,plan: Span<e,bit>,
    fit: N.lt(W.rank(base,F.W2{h,l}),L.pow2(53n))) -> Result.Projected<base,Rad.exponent(e),input(base,F.W2{h,l},bit),F.sqrt.sig(e,F.W2{h,l})>:
  Layout{word,halfword,bp,two,three,wide,stream,sp,room} = layout
  Span{small,size,balance} = plan
  +v : F.W2 = F.W2{h,l}
  +k = Rad.shift(e)
  +b = Rad.exponent(e)
  +x = W.rank(base,v)
  +n = input(base,v,bit)
  +out = F.sqrt.go(54n,Rad.stream(v,k),Entry.start(),b)
  +left = Rad.shift_room(x,53n,U32.to_nat(k),128n,Wide.capacity(base),fit,size,wide)
  reindex(base,b,n,out,F.sqrt.sig(e,v),route(e,h,l),
    Rad.run(54n,base,half,b,v,k,distance(bit),128n,word,halfword,small,bp,two,three,left,sp,stream,room,balance))

def shifted_word(+base: Nat,+half: Nat,+e: U32,w: F.W2,+bit: Bool,layout: Layout<base,half>,plan: Span<e,bit>,
    fit: N.lt(W.rank(base,w),L.pow2(53n))) -> Result.Projected<base,Rad.exponent(e),input(base,w,bit),F.sqrt.sig(e,w)>:
  match w:
    case F.W2{h,l}: shifted(base,half,e,h,l,bit,layout,plan,fit)

def window(bit: Bool,+x: Nat,lo: N.le(L.pow2(52n),x),hi: N.lt(x,L.pow2(53n))) ->
    N.le(L.pow2(106n),Nat.mul(x,L.pow2(distance(bit)))) & N.lt(Nat.mul(x,L.pow2(distance(bit))),L.pow2(108n)):
  match bit:
    case False{}:
      +k = distance(False{})
      +a = Nat.mul(L.pow2(52n),L.pow2(k))
      +n = Nat.mul(x,L.pow2(k))
      (Order.le_left_at(L.pow2(106n),a,n,Radix.product_power(52n,k,106n,L.pow2(52n),L.pow2(k),{==},{==},{==}),N.mul_le_mul_right(L.pow2(52n),x,L.pow2(k),lo)),
        Rad.shift_room(x,53n,k,108n,L.pow2(108n),hi,{==},{==}))
    case True{}:
      +k = distance(True{})
      +a = Nat.mul(L.pow2(52n),L.pow2(k))
      +n = Nat.mul(x,L.pow2(k))
      (N.le_trans(L.pow2(106n),L.pow2(107n),n,N.le_of_lt(L.pow2(106n),L.pow2(107n),Field.pow2_lt(106n,107n,{==})),
        Order.le_left_at(L.pow2(107n),a,n,Radix.product_power(52n,k,107n,L.pow2(52n),L.pow2(k),{==},{==},{==}),N.mul_le_mul_right(L.pow2(52n),x,L.pow2(k),lo))),
        Rad.shift_room(x,53n,k,108n,L.pow2(108n),hi,{==},{==}))
