import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./decimal-reader-align-proof.bend as Align
import ./decimal-reader-negative-scale-proof.bend as X
import ./decimal-reader-rational-scale-proof.bend as R
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def num_factor(+v: Nat,+factor: Nat,+k: Nat,+w: Nat,shift: {w == Nat.mul(v,L.pow2(k)) : Nat}) ->
    {Nat.mul(factor,w) == Nat.mul(Nat.mul(v,factor),L.pow2(k)) : Nat}:
  +p = L.pow2(k)
  %Equal.sym(Nat,w,Nat.mul(v,p),shift) : {Nat.mul(factor,_) == Nat.mul(Nat.mul(v,factor),p) : Nat}
  Equal.trans(Nat,Nat.mul(factor,Nat.mul(v,p)),Nat.mul(Nat.mul(v,p),factor),Nat.mul(Nat.mul(v,factor),p),
    N.mul_comm(factor,Nat.mul(v,p)),Big.product_order(v,p,factor))

def den_factor(+v: Nat,+factor: Nat,+k: Nat,+w: Nat,shift: {w == Nat.mul(v,L.pow2(k)) : Nat}) ->
    {Nat.mul(w,factor) == Nat.mul(Nat.mul(v,factor),L.pow2(k)) : Nat}:
  %Equal.sym(Nat,w,Nat.mul(v,L.pow2(k)),shift) : {Nat.mul(_,factor) == Nat.mul(Nat.mul(v,factor),L.pow2(k)) : Nat}
  Big.product_order(v,L.pow2(k),factor)

def num_unshifted(+v: Nat,+f: Nat) -> {Nat.mul(f,v) == Nat.mul(Nat.mul(v,f),L.pow2(0n)) : Nat}:
  +x = Nat.mul(v,f)
  Equal.trans(Nat,Nat.mul(f,v),x,Nat.mul(x,1n),N.mul_comm(f,v),Equal.sym(Nat,Nat.mul(x,1n),x,N.mul_one(x)))

def den_unshifted(+v: Nat,+f: Nat) -> {Nat.mul(v,f) == Nat.mul(Nat.mul(v,f),L.pow2(0n)) : Nat}:
  +x = Nat.mul(v,f)
  Equal.sym(Nat,Nat.mul(x,1n),x,N.mul_one(x))

def from_left(+C: Nat,+P: Nat,+f: Nat,+x: Nat,+k: Nat,+m: Nat,+bias: Nat,+w: Nat,
    shift: {w == Nat.mul(C,L.pow2(k)) : Nat},exp: {Nat.add(Nat.add(x,k),m) == bias : Nat}) ->
    {Nat.mul(Nat.mul(Nat.mul(f,w),L.pow2(x)),Nat.mul(P,L.pow2(m))) == Nat.mul(C,Nat.mul(Nat.mul(P,f),L.pow2(bias))) : Nat}:
  R.conservation(C,P,f,Nat.mul(f,w),Nat.mul(P,f),k,0n,x,m,bias,num_factor(C,f,k,w,shift),den_unshifted(P,f),
    Equal.trans(Nat,Nat.add(Nat.add(k,x),m),Nat.add(Nat.add(x,k),m),Nat.add(0n,bias),
      Equal.cong(Nat,Nat,v => Nat.add(v,m),Nat.add(k,x),Nat.add(x,k),N.add_comm(k,x)),exp))

def from_right(+C: Nat,+P: Nat,+f: Nat,+x: Nat,+k: Nat,+m: Nat,+bias: Nat,+w: Nat,
    shift: {w == Nat.mul(P,L.pow2(k)) : Nat},exp: {Nat.add(x,m) == Nat.add(bias,k) : Nat}) ->
    {Nat.mul(Nat.mul(Nat.mul(f,C),L.pow2(x)),Nat.mul(P,L.pow2(m))) == Nat.mul(C,Nat.mul(Nat.mul(w,f),L.pow2(bias))) : Nat}:
  R.conservation(C,P,f,Nat.mul(f,C),Nat.mul(w,f),0n,k,x,m,bias,num_unshifted(C,f),den_factor(P,f,k,w,shift),
    Equal.trans(Nat,Nat.add(x,m),Nat.add(bias,k),Nat.add(k,bias),exp,N.add_comm(bias,k)))

def ratio_left(+base: Nat,+s: List<&2,U32>,+d: List<&2,U32>,+bd: U32,+bs: U32,+m: U32,+f: Nat,
    scale: X.Scale<True{},bd,bs,m>,shift: {Big.value(base,F.Big.shl(d,Align.offset(True{},bd,bs))) ==
      Nat.mul(Big.value(base,d),L.pow2(U32.to_nat(Align.offset(True{},bd,bs)))) : Nat}) ->
    {Nat.mul(Nat.mul(Nat.mul(f,Big.value(base,F.Big.shl(d,Align.offset(True{},bd,bs)))),L.pow2(U32.to_nat(X.exponent(bd,bs,m)))),
      Nat.mul(Big.value(base,s),L.pow2(U32.to_nat(m)))) == Nat.mul(Big.value(base,d),Nat.mul(Nat.mul(Big.value(base,s),f),L.pow2(5235n))) : Nat}:
  X.Scale{exp} = scale
  from_left(Big.value(base,d),Big.value(base,s),f,U32.to_nat(X.exponent(bd,bs,m)),U32.to_nat(Align.offset(True{},bd,bs)),U32.to_nat(m),5235n,
    Big.value(base,F.Big.shl(d,Align.offset(True{},bd,bs))),shift,exp)

def ratio_right(+base: Nat,+s: List<&2,U32>,+d: List<&2,U32>,+bd: U32,+bs: U32,+m: U32,+f: Nat,
    scale: X.Scale<False{},bd,bs,m>,shift: {Big.value(base,F.Big.shl(s,Align.offset(False{},bd,bs))) ==
      Nat.mul(Big.value(base,s),L.pow2(U32.to_nat(Align.offset(False{},bd,bs)))) : Nat}) ->
    {Nat.mul(Nat.mul(Nat.mul(f,Big.value(base,d)),L.pow2(U32.to_nat(X.exponent(bd,bs,m)))),
      Nat.mul(Big.value(base,s),L.pow2(U32.to_nat(m)))) == Nat.mul(Big.value(base,d),Nat.mul(Nat.mul(Big.value(base,F.Big.shl(s,Align.offset(False{},bd,bs))),f),L.pow2(5235n))) : Nat}:
  X.Scale{exp} = scale
  from_right(Big.value(base,d),Big.value(base,s),f,U32.to_nat(X.exponent(bd,bs,m)),U32.to_nat(Align.offset(False{},bd,bs)),U32.to_nat(m),5235n,
    Big.value(base,F.Big.shl(s,Align.offset(False{},bd,bs))),shift,exp)
