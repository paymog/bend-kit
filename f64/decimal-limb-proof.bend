import Base
import ./f64.bend as F
import ../bits/bits.bend as Bits
import ../bits/field-proof.bend as Field
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def value(+base: Nat, limbs: List<&2,U32>) -> Nat:
  match limbs:
    case Nil{}: 0n
    case Con{x,t}: Nat.add(Nat.mul(value(base,t),base),U32.to_nat(x))

def limb(+base: Nat,+x: U32) -> {value(base,Con{x,Nil{}}) == U32.to_nat(x) : Nat}:
  {==}

def lone(b: Bool,+base: Nat,+x: U32,z: {U32.is_zero(x) == b : Bool}) ->
    {value(base,F.Big.lone(b,x)) == U32.to_nat(x) : Nat}:
  match b:
    case False{}: limb(base,x)
    case True{}:
      %Equal.sym(U32,x,0,Packed.u32_eq_true(x,0,z)) : {0n == U32.to_nat(_) : Nat}
      {==}

def cons(r: List<&2,U32>,+base: Nat,+x: U32) ->
    {value(base,F.Big.cons(x,r)) == Nat.add(Nat.mul(value(base,r),base),U32.to_nat(x)) : Nat}:
  match r:
    case Nil{}: lone(U32.is_zero(x),base,x,{==})
    case Con{a,t}: {==}

def norm(limbs: List<&2,U32>,+base: Nat) -> {value(base,F.Big.norm(limbs)) == value(base,limbs) : Nat}:
  match limbs:
    case Nil{}: {==}
    case Con{+x,+t}:
      +r = F.Big.norm(t)
      +u = U32.to_nat(x)
      %Equal.sym(Nat,value(base,F.Big.cons(x,r)),Nat.add(Nat.mul(value(base,r),base),u),cons(r,base,x)) :
        {_ == Nat.add(Nat.mul(value(base,t),base),u) : Nat}
      Equal.cong(Nat,Nat,y => Nat.add(Nat.mul(y,base),u),value(base,r),value(base,t),norm(t,base))

def word_split(+x: U32,+n: U32) ->
    {Nat.add(Nat.mul(U32.to_nat(U32.shrn(x,U32.to_nat(n))),L.pow2(U32.to_nat(n))),U32.to_nat(U32.and(x,Bits.mask(n)))) == U32.to_nat(x) : Nat}:
  U32{+w} = x
  +v : U32 = U32{w}
  +k = U32.to_nat(n)
  +hi = Field.high(32n,k,w)
  +lo = Field.low(32n,k,w)
  %Equal.sym(U32,U32.and(v,Bits.mask(n)),U32{lo},Field.and_mask_word(v,n)) :
    {Nat.add(Nat.mul(U32.to_nat(U32.shrn(v,k)),L.pow2(k)),U32.to_nat(_)) == U32.to_nat(v) : Nat}
  %Equal.sym(Nat,U32.to_nat(U32.shrn(v,k)),hi,Field.shrn_high(k,v)) :
    {Nat.add(Nat.mul(_,L.pow2(k)),U32.to_nat(U32{lo})) == U32.to_nat(v) : Nat}
  Field.low_high(32n,k,w)

def mask_split(+x: U32,+n: U32,+k: Nat,+lim: U32,width: {U32.to_nat(n) == k : Nat},mask: {Bits.mask(n) == lim : U32}) ->
    {Nat.add(Nat.mul(U32.to_nat(U32.shrn(x,k)),L.pow2(k)),U32.to_nat(U32.and(x,lim))) == U32.to_nat(x) : Nat}:
  %width : {Nat.add(Nat.mul(U32.to_nat(U32.shrn(x,_)),L.pow2(_)),U32.to_nat(U32.and(x,lim))) == U32.to_nat(x) : Nat}
  %mask : {Nat.add(Nat.mul(U32.to_nat(U32.shrn(x,U32.to_nat(n))),L.pow2(U32.to_nat(n))),U32.to_nat(U32.and(x,_))) == U32.to_nat(x) : Nat}
  word_split(x,n)

def split16(+x: U32) ->
    {Nat.add(Nat.mul(U32.to_nat(U32.shrn(x,16n)),L.pow2(16n)),U32.to_nat(U32.and(x,65535))) == U32.to_nat(x) : Nat}:
  mask_split(x,16,16n,65535,{==},{==})
