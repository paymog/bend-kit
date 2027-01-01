import Base
import ./decimal-estimate-balance-proof.bend as Balance
import ./decimal-estimate-bounds-proof.bend as Bounds
import ./decimal-estimate-signed-proof.bend as Signed
import ./decimal-estimate-word-proof.bend as Word
import ./decimal-estimate-margin-proof.bend as Margin
import ./decimal-fix-proof.bend as Fix
import ./decimal-printer-offset-proof.bend as Offset
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def kword(+be: U32,+bits: U32) -> U32: Word.estimate(78913,U32.add(be,bits))

def with_width(+a: Nat,+b: Nat,+w: Nat,+e: Nat,+center: Nat,+x: Nat,split: {Nat.add(a,center) == Nat.add(b,e) : Nat},
    sum: {x == Nat.add(e,w) : Nat}) -> {Nat.add(Nat.add(a,w),center) == Nat.add(b,x) : Nat}:
  +start = Nat.add(Nat.add(a,w),center)
  +first = Nat.add(Nat.add(a,center),w)
  +second = Nat.add(Nat.add(b,e),w)
  +last = Nat.add(b,Nat.add(e,w))
  Equal.trans(Nat,start,first,Nat.add(b,x),Balance.sum_swap(a,w,center),
    Equal.trans(Nat,first,second,Nat.add(b,x),Equal.cong(Nat,Nat,j => Nat.add(j,w),Nat.add(a,center),Nat.add(b,e),split),
      Equal.trans(Nat,second,last,Nat.add(b,x),N.add_assoc(b,e,w),Equal.cong(Nat,Nat,j => Nat.add(b,j),Nat.add(e,w),x,Equal.sym(Nat,x,Nat.add(e,w),sum)))))

def Margins(+x: U32) -> Type:
  Margin.Between<U32.to_nat(Word.estimate(78913,x)),U32.to_nat(x),53n,16n,3788n,4196n> &
  Margin.Between<U32.to_nat(Word.estimate(78913,x)),U32.to_nat(x),10n,3n,735n,812n>

def band(+be: U32,+bits: U32,+floor: Nat,+base: Nat,+cap: Nat,+radix: Fix.Radix<base,cap>,
    rank: {U32.to_nat(U32.add(be,bits)) == Nat.add(U32.to_nat(be),1n+floor) : Nat},
    est: Margins(U32.add(be,bits)),binary: Offset.Offset<be,1075,U32.is_ge(be,1075)>,
    decimal: Offset.Offset<kword(be,bits),400,U32.is_ge(kword(be,bits),400)>) ->
    Signed.Room<Nat.add(Offset.plus(be,1075),1n+floor),Offset.minus(be,1075),Offset.plus(kword(be,bits),400),Offset.minus(kword(be,bits),400)>:
  (wide,narrow) = est
  Offset.Offset{bin,_,_} = binary
  Offset.Offset{dec,_,_} = decimal
  +x = U32.to_nat(U32.add(be,bits))
  +k = U32.to_nat(kword(be,bits))
  +a = Offset.plus(be,1075)
  +b = Offset.minus(be,1075)
  Signed.bands(x,k,base,cap,Nat.add(a,1n+floor),b,Offset.plus(kword(be,bits),400),Offset.minus(kword(be,bits),400),radix,
    with_width(a,b,1n+floor,U32.to_nat(be),1075n,x,bin,rank),dec,wide,narrow)

def x_fit(+e: Nat,+w: Nat,be: N.le(e,2046n),bits: N.le(w,53n)) -> N.le(Nat.add(e,w),2099n):
  N.add_le_add(e,w,2046n,53n,be,bits)

def word_fit(+n: Nat,+cap: Nat,word: {L.pow2(32n) == cap : Nat},fit: N.le(n,2099n)) -> N.lt(n,cap):
  +p = L.pow2(12n)
  +lo = N.lt_of_le_of_lt(n,2099n,p,fit,{==})
  N.lt_trans(n,p,cap,lo,(%word : N.lt(p,_); Field.pow2_lt(12n,32n,{==})))

def exact(+be: U32,+bits: U32,+floor: Nat,+base: Nat,+cap: Nat,+radix: Fix.Radix<base,cap>,+word: {L.pow2(32n) == cap : Nat},
    be_fit: N.le(U32.to_nat(be),2046n),width_fit: N.le(1n+floor,53n),width: {U32.to_nat(bits) == 1n+floor : Nat}) ->
    Signed.Room<Nat.add(Offset.plus(be,1075),1n+floor),Offset.minus(be,1075),Offset.plus(kword(be,bits),400),Offset.minus(kword(be,bits),400)>:
  +n = Nat.add(U32.to_nat(be),1n+floor)
  +fit = x_fit(U32.to_nat(be),1n+floor,be_fit,width_fit)
  +x = U32.add(be,bits)
  +rank = Word.add_rank(be,bits,1n+floor,cap,word,width,word_fit(n,cap,word,fit))
  band(be,bits,floor,base,cap,radix,rank,
    Bounds.exact(x,(%Equal.sym(Nat,U32.to_nat(x),n,rank) : N.le(_,2099n); fit)),Offset.exact(be,1075),Offset.exact(kword(be,bits),400))
