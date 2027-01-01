import Base
import ./f64.bend as F
import ./mul-unpack-proof.bend as Parts
import ./mul-operand-proof.bend as Operand
import ./mul-round-constants-proof.bend as Known
import ./sqrt-midpoint-proof.bend as Mid
import ./div-normalize-proof.bend as Norm
import ./div-restoring-proof.bend as Sticky
import ./round-forward-pack-route-proof.bend as Pack
import ./decimal-nearest-proof.bend as W
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-packed-proof.bend as Bits
import ./decimal-cache-product-interval-proof.bend as Order
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def shift(+h: U32,+l: U32) -> U32: U32.sub(52,F.W2.msb(Parts.mantissa(h,l)))

def adjusted(+h: U32,+l: U32) -> U32: U32.sub(Parts.exponent(h),shift(h,l))

def significand(+h: U32,+l: U32) -> F.W2: F.W2.shl(Parts.mantissa(h,l),shift(h,l))

def remove_right(+a: Nat,+b: Nat,+k: Nat,fit: N.le(Nat.add(a,k),Nat.add(b,k))) -> N.le(a,b):
  Equal.trans(Bool,Nat.is_le(a,b),Nat.is_le(Nat.add(a,k),Nat.add(b,k)),True{},N.add_le_add_iff_right(a,b,k),fit)

def room(+a: Nat,+k: Nat,+lo: Nat,+hi: Nat,+old: Nat,+limit: Nat,+kmax: Nat,
    +ledger: {Nat.add(a,k) == old : Nat},floor: N.le(limit,old),ceiling: N.le(old,hi),head: N.le(k,kmax),
    lower: {Nat.add(lo,kmax) == limit : Nat}) -> N.le(lo,a) & N.le(a,hi):
  +u = Nat.add(lo,k)
  +v = Nat.add(lo,kmax)
  +w = Nat.add(a,k)
  +start = Order.le_left_at(v,limit,old,lower,floor)
  +step = N.le_trans(u,v,old,N.add_le_add_left(k,kmax,lo,head),start)
  (remove_right(lo,a,k,Order.le_right_at(u,old,w,Equal.sym(Nat,w,old,ledger),step)),
    N.le_trans(a,w,hi,N.le_add_right(a,k),Order.le_left_at(w,old,hi,ledger,ceiling)))

type Normalized<-base: Nat,-h: U32,-l: U32> is Data:
  Normalized{+amount: Nat,scale: {W.rank(base,significand(h,l)) == Nat.mul(W.rank(base,Parts.mantissa(h,l)),L.pow2(amount)) : Nat},
    lo: N.le(L.pow2(52n),W.rank(base,significand(h,l))),hi: N.lt(W.rank(base,significand(h,l)),L.pow2(53n)),
    exponent: {Nat.add(U32.to_nat(adjusted(h,l)),amount) == Nat.add(U32.to_nat(Fields.biased(h)),U32.to_nat(4096)) : Nat},
    min_exp: N.le(U32.to_nat(4045),U32.to_nat(adjusted(h,l))),max_exp: N.le(U32.to_nat(adjusted(h,l)),U32.to_nat(6142))}

def prepare(+base: Nat,+h: U32,+l: U32,+amount: Nat,scale: {W.rank(base,significand(h,l)) == Nat.mul(W.rank(base,Parts.mantissa(h,l)),L.pow2(amount)) : Nat},
    lo: N.le(L.pow2(52n),W.rank(base,significand(h,l))),hi: N.lt(W.rank(base,significand(h,l)),L.pow2(53n)),
    exponent: {Nat.add(U32.to_nat(adjusted(h,l)),amount) == Nat.add(U32.to_nat(Fields.biased(h)),U32.to_nat(4096)) : Nat},
    bounds: N.le(U32.to_nat(4045),U32.to_nat(adjusted(h,l))) & N.le(U32.to_nat(adjusted(h,l)),U32.to_nat(6142))) -> Normalized<base,h,l>:
  (lo_exp,high_exp) = bounds
  Normalized{amount,scale,lo,hi,exponent,lo_exp,high_exp}

def join(+base: Nat,+h: U32,+l: U32,+word: {L.pow2(32n) == base : Nat},
    exponent: {U32.to_nat(Parts.exponent(h)) == Nat.add(U32.to_nat(Fields.biased(h)),U32.to_nat(4096)) : Nat},
    +floor: N.le(U32.to_nat(4097),U32.to_nat(Parts.exponent(h))),ceiling: N.le(U32.to_nat(Parts.exponent(h)),U32.to_nat(6142)),
    norm: Norm.Normalized<base,Parts.mantissa(h,l)>) -> Normalized<base,h,l>:
  Norm.Normalized{+amount,+native,scale,+fit,lo,hi} = norm
  +k = shift(h,l)
  +a = U32.to_nat(adjusted(h,l))
  +old = Parts.exponent(h)
  +outer = U32.to_nat(old)
  +sum = Nat.add(a,amount)
  +allowed = Order.le_left_at(U32.to_nat(k),amount,outer,native,N.le_trans(amount,52n,outer,fit,
    N.le_trans(52n,U32.to_nat(4097),outer,{==},floor)))
  +pref = Pack.encoding(old,k,allowed)
  +com = Equal.trans(Nat,sum,Nat.add(a,U32.to_nat(k)),outer,
    Equal.cong(Nat,Nat,z => Nat.add(a,z),amount,U32.to_nat(k),Equal.sym(Nat,U32.to_nat(k),amount,native)),
    Equal.trans(Nat,Nat.add(a,U32.to_nat(k)),Nat.add(U32.to_nat(k),a),outer,N.add_comm(a,U32.to_nat(k)),pref))
  +w = F.div.norm(U32.sub(52,F.W2.msb(Parts.mantissa(h,l))),Parts.mantissa(h,l))
  +v = significand(h,l)
  +x = W.rank(base,w)
  +y = W.rank(base,v)
  +eq = Equal.cong(F.W2,Nat,z => W.rank(base,z),v,w,{==})
  prepare(base,h,l,amount,Equal.trans(Nat,y,x,Nat.mul(W.rank(base,Parts.mantissa(h,l)),L.pow2(amount)),eq,scale),
    Order.le_right_at(L.pow2(52n),x,y,Equal.sym(Nat,y,x,eq),lo),Mid.lt_left(y,x,L.pow2(53n),eq,hi),
    Equal.trans(Nat,sum,outer,Nat.add(U32.to_nat(Fields.biased(h)),U32.to_nat(4096)),com,exponent),
    room(a,amount,U32.to_nat(4045),U32.to_nat(6142),outer,U32.to_nat(4097),52n,com,floor,ceiling,fit,
      Known.add_ranks(4045,52,4097,U32.to_nat(4045),52n,base,word,{==},{==},{==},{==},{==})))

def positive(+base: Nat,+w: F.W2,bp: N.lt(0n,base),yes: {F.W2.nz(w) == True{} : Bool}) -> N.lt(0n,W.rank(base,w)):
  +n = W.rank(base,w)
  +nz = F.W2.nz(w)
  Equal.trans(Bool,Nat.is_lt(0n,n),nz,True{},Equal.sym(Bool,nz,Nat.is_lt(0n,n),Sticky.sticky(base,w,bp)),yes)

def from_fields(+base: Nat,+h: U32,+l: U32,+word: {L.pow2(32n) == base : Nat},two: {L.pow2(64n) == Wide.square(base) : Nat},
    three: {L.pow2(96n) == Wide.cube(base) : Nat},+bp: N.lt(0n,base),fields: Fields.FieldProof<h,U32.is_lt(Fields.exponent(h),1)>,
    p: Operand.Finite<base,h,l>,nz: {Bits.zero(h,l) == False{} : Bool}) -> Normalized<base,h,l>:
  Fields.FieldProof{high,_,_} = fields
  Operand.Finite{notzero,_,exponent,floor,ceiling} = p
  +v = Parts.mantissa(h,l)
  +z = Bits.zero(h,l)
  +yes = Equal.trans(Bool,F.W2.nz(v),Bool.not(z),True{},notzero,Equal.cong(Bool,Bool,Bool.not,z,False{},nz))
  join(base,h,l,word,exponent,floor,ceiling,Norm.exact(base,Fields.high(h),l,word,two,three,bp,high,positive(base,v,bp,yes)))

def exact(+base: Nat,+h: U32,+l: U32,+word: {L.pow2(32n) == base : Nat},two: {L.pow2(64n) == Wide.square(base) : Nat},
    three: {L.pow2(96n) == Wide.cube(base) : Nat},bp: N.lt(0n,base),+fin: {U32.is_eq(Fields.exponent(h),2047) == False{} : Bool},
    nz: {Bits.zero(h,l) == False{} : Bool}) -> Normalized<base,h,l>:
  from_fields(base,h,l,word,two,three,bp,Fields.exact(h,fin),Operand.exact(base,h,l,word,fin),nz)
