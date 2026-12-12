import Base
import ./decimal-fast-div10-proof.bend as D
import ./decimal-estimate-word-proof.bend as Add
import ./decimal-limb-proof.bend as Big
import ./decimal-right-bits-proof.bend as Spill
import ../bits/field-proof.bend as Field
import ../bits/huff-pack-proof.bend as Mask
import ../bits/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def transfer(+a: Nat,+b: Nat,+c: Nat,eq: {b == c : Nat},h: N.lt(a,b)) -> N.lt(a,c):
  %eq : N.lt(a,_)
  h

def product_fit(+a: Nat,+b: Nat,+base: Nat,+bound_a: N.lt(a,base),bound_b: N.lt(b,base)) -> N.lt(Nat.mul(a,b),Nat.mul(base,base)):
  +v = Nat.mul(a,b)
  D.lt_at(v,Nat.add(v,0n),Nat.mul(base,base),N.add_zero_sym(v),
    Big.mul_add_bound(a,b,0n,base,bound_a,N.le_of_lt(b,base,bound_b),N.lt_of_le_of_lt(0n,a,base,N.zero_le(a),bound_a)))

def product(+x: U32,+y: U32,+base: Nat,+cap: Nat,word: {L.pow2(32n) == cap : Nat},square: {cap == Nat.mul(base,base) : Nat},
    xb: N.lt(U32.to_nat(x),base),yb: N.lt(U32.to_nat(y),base)) -> {U32.to_nat(U32.mul(x,y)) == Nat.mul(U32.to_nat(x),U32.to_nat(y)) : Nat}:
  +a = U32.to_nat(x)
  +b = U32.to_nat(y)
  +v = Nat.mul(a,b)
  L.u32_mul_nat(x,y,Big.below_word(v,cap,word,transfer(v,Nat.mul(base,base),cap,Equal.sym(Nat,cap,Nat.mul(base,base),square),product_fit(a,b,base,xb,yb))))

def plus(+x: U32,+y: U32,+a: Nat,+b: Nat,+cap: Nat,word: {L.pow2(32n) == cap : Nat},
    +left: {U32.to_nat(x) == a : Nat},right: {U32.to_nat(y) == b : Nat},fit: N.lt(Nat.add(a,b),cap)) ->
    {U32.to_nat(U32.add(x,y)) == Nat.add(a,b) : Nat}:
  +u = U32.to_nat(x)
  +room : N.lt(Nat.add(u,b),cap) = (%Equal.sym(Nat,u,a,left) : N.lt(Nat.add(_,b),cap); fit)
  Equal.trans(Nat,U32.to_nat(U32.add(x,y)),Nat.add(u,b),Nat.add(a,b),Add.add_rank(x,y,b,cap,word,right,room),
    Equal.cong(Nat,Nat,j => Nat.add(j,b),u,a,left))

def prefix(+a: Nat,+b: Nat,+cap: Nat,fit: N.lt(Nat.add(a,b),cap)) -> N.lt(a,cap):
  N.lt_of_le_of_lt(a,Nat.add(a,b),cap,N.le_add_right(a,b),fit)

def plus3(+x: U32,+y: U32,+z: U32,+a: Nat,+b: Nat,+c: Nat,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},
    ea: {U32.to_nat(x) == a : Nat},eb: {U32.to_nat(y) == b : Nat},ec: {U32.to_nat(z) == c : Nat},+fit: N.lt(Nat.add(Nat.add(a,b),c),cap)) ->
    {U32.to_nat(U32.add(U32.add(x,y),z)) == Nat.add(Nat.add(a,b),c) : Nat}:
  plus(U32.add(x,y),z,Nat.add(a,b),c,cap,word,plus(x,y,a,b,cap,word,ea,eb,prefix(Nat.add(a,b),c,cap,fit)),ec,fit)

def plus4(+x: U32,+y: U32,+z: U32,+u: U32,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},
    ea: {U32.to_nat(x) == a : Nat},eb: {U32.to_nat(y) == b : Nat},ec: {U32.to_nat(z) == c : Nat},ed: {U32.to_nat(u) == d : Nat},
    +fit: N.lt(Nat.add(Nat.add(Nat.add(a,b),c),d),cap)) -> {U32.to_nat(U32.add(U32.add(U32.add(x,y),z),u)) == Nat.add(Nat.add(Nat.add(a,b),c),d) : Nat}:
  +lo = Nat.add(Nat.add(a,b),c)
  plus(U32.add(U32.add(x,y),z),u,lo,d,cap,word,plus3(x,y,z,a,b,c,cap,word,ea,eb,ec,prefix(lo,d,cap,fit)),ed,fit)

def high_fit(+h: Nat,+l: Nat,+cap: Nat,+value: Nat,rank: {D.push(cap,h,l) == value : Nat},fit: N.lt(value,Nat.mul(cap,cap))) -> N.lt(h,cap):
  +p = Nat.mul(h,cap)
  +v = D.push(cap,h,l)
  N.lt_of_mul_lt_mul_right(h,cap,cap,N.lt_of_le_of_lt(p,v,Nat.mul(cap,cap),N.le_add_right(p,l),D.lt_at(v,value,Nat.mul(cap,cap),rank,fit)))

def low_pack(+size: U32,+h: U32,+l: U32,+b: Nat,radix: {L.pow2(U32.to_nat(size)) == b : Nat},width: N.le(U32.to_nat(size),32n),
    +both: {Nat.add(U32.to_nat(size),U32.to_nat(size)) == 32n : Nat},fit: N.lt(U32.to_nat(l),L.pow2(U32.to_nat(size)))) ->
    {U32.to_nat(U32.or(l,U32.shln(h,U32.to_nat(size)))) == D.push(b,U32.to_nat(U32.and(h,Bits.mask(size))),U32.to_nat(l)) : Nat}:
  +k = U32.to_nat(size)
  +m = U32.shln(l,k)
  +s = U32.shrn(m,k)
  +q = U32.shln(h,k)
  +lh = U32.and(h,Bits.mask(size))
  +ll : U32 = U32{Field.low(32n,k,Field.word(l))}
  +u = U32.to_nat(l)
  +v = U32.to_nat(lh)
  +left = Spill.low(k,h)
  +right = Spill.high(k,m)
  +pow = L.pow2(k)
  +sl = Equal.trans(U32,s,ll,l,Field.u32_shr_shl(k,k,l,both),Mask.low_is(l,size,width,fit))
  +right_rank = Equal.trans(Nat,right,U32.to_nat(s),u,Equal.sym(Nat,U32.to_nat(s),right,Field.shrn_high(k,m)),Equal.cong(U32,Nat,U32.to_nat,s,l,sl))
  +left_rank = Equal.sym(Nat,v,left,Equal.cong(U32,Nat,U32.to_nat,lh,U32{Field.low(32n,k,Field.word(h))},Field.and_mask_word(h,size)))
  +e = Equal.trans(Nat,D.push(pow,left,right),D.push(pow,v,right),D.push(b,v,u),Equal.cong(Nat,Nat,j => D.push(pow,j,right),left,v,left_rank),
    Equal.trans(Nat,D.push(pow,v,right),D.push(pow,v,u),D.push(b,v,u),Equal.cong(Nat,Nat,j => D.push(pow,v,j),right,u,right_rank),
      Equal.cong(Nat,Nat,j => D.push(j,v,u),pow,b,radix)))
  Equal.trans(Nat,U32.to_nat(U32.or(l,q)),U32.to_nat(Spill.join(k,k,h,m)),D.push(b,v,u),
    Equal.cong(U32,Nat,j => U32.to_nat(U32.or(j,q)),l,s,Equal.sym(U32,s,l,sl)),
    Equal.trans(Nat,U32.to_nat(Spill.join(k,k,h,m)),D.push(pow,left,right),D.push(b,v,u),Spill.join_rank(k,k,h,m,both),e))

def pack16(+h: U32,+l: U32,+b: Nat,radix: {L.pow2(16n) == b : Nat},fit: N.lt(U32.to_nat(l),b)) ->
    {U32.to_nat(U32.or(l,U32.shln(h,16n))) == D.push(b,U32.to_nat(U32.and(h,65535)),U32.to_nat(l)) : Nat}:
  +scale = D.width_eq(U32.to_nat(16),16n,b,{==},radix)
  low_pack(16,h,l,b,scale,{==},{==},(%Equal.sym(Nat,L.pow2(U32.to_nat(16)),b,scale) : N.lt(U32.to_nat(l),_); fit))
