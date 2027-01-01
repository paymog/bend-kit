import Base
import ./restoring-word-proof.bend as Word
import ./decimal-fast-width-proof.bend as Width
import ./decimal-estimate-room-proof.bend as Pow
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def swap_tail(+a: Nat,+b: Nat,+c: Nat) -> {Nat.add(Nat.add(a,b),c) == Nat.add(Nat.add(a,c),b) : Nat}:
  Equal.trans(Nat,Nat.add(Nat.add(a,b),c),Nat.add(a,Nat.add(b,c)),Nat.add(Nat.add(a,c),b),N.add_assoc(a,b,c),
    Equal.trans(Nat,Nat.add(a,Nat.add(b,c)),Nat.add(a,Nat.add(c,b)),Nat.add(Nat.add(a,c),b),
      Equal.cong(Nat,Nat,t => Nat.add(a,t),Nat.add(b,c),Nat.add(c,b),N.add_comm(b,c)),N.add_assoc_sym(a,c,b)))

def subtract_bias(+E: Nat,+a: Nat,+b: Nat,+k: Nat,+off: Nat,+pad: Nat,
    h: {Nat.add(E,Nat.add(b,pad)) == Nat.add(Nat.add(Nat.add(a,pad),off),k) : Nat}) ->
    {Nat.add(E,b) == Nat.add(Nat.add(a,k),off) : Nat}:
  +u = Nat.add(a,pad)
  +p = Nat.add(a,off)
  +q = Nat.add(pad,k)
  +rank : {Nat.add(Nat.add(u,off),k) == Nat.add(Nat.add(Nat.add(a,k),off),pad) : Nat} =
    (%Equal.sym(Nat,Nat.add(Nat.add(u,off),k),Nat.add(u,Nat.add(off,k)),N.add_assoc(u,off,k)) : {_ == Nat.add(Nat.add(Nat.add(a,k),off),pad) : Nat}
     %Equal.sym(Nat,Nat.add(u,Nat.add(off,k)),Nat.add(p,q),Word.sum_pairs(a,pad,off,k)) : {_ == Nat.add(Nat.add(Nat.add(a,k),off),pad) : Nat}
     %Equal.sym(Nat,q,Nat.add(k,pad),N.add_comm(pad,k)) : {Nat.add(p,_) == Nat.add(Nat.add(Nat.add(a,k),off),pad) : Nat}
     %N.add_assoc(p,k,pad) : {_ == Nat.add(Nat.add(Nat.add(a,k),off),pad) : Nat}
     Equal.cong(Nat,Nat,t => Nat.add(t,pad),Nat.add(p,k),Nat.add(Nat.add(a,k),off),swap_tail(a,off,k)))
  Width.append_right(Nat.add(E,b),Nat.add(Nat.add(a,k),off),pad,
    Equal.trans(Nat,Nat.add(Nat.add(E,b),pad),Nat.add(E,Nat.add(b,pad)),Nat.add(Nat.add(Nat.add(a,k),off),pad),
      N.add_assoc(E,b,pad),Equal.trans(Nat,Nat.add(E,Nat.add(b,pad)),Nat.add(Nat.add(u,off),k),Nat.add(Nat.add(Nat.add(a,k),off),pad),h,rank)))

def exponents(+E: Nat,+a: Nat,+b: Nat,+k: Nat,+off: Nat,+pad: Nat,+shift: Nat,+bias: Nat,
    ledger: {Nat.add(E,Nat.add(b,pad)) == Nat.add(Nat.add(Nat.add(a,pad),off),k) : Nat},
    center: {Nat.add(off,shift) == bias : Nat}) -> {Nat.add(Nat.add(shift,E),b) == Nat.add(a,Nat.add(k,bias)) : Nat}:
  +u = Nat.add(E,b)
  +p = Nat.add(a,k)
  +q = Nat.add(p,off)
  +x = Nat.add(Nat.add(shift,E),b)
  +y = Nat.add(a,Nat.add(k,bias))
  +left = Equal.trans(Nat,x,Nat.add(shift,u),Nat.add(u,shift),N.add_assoc(shift,E,b),N.add_comm(shift,u))
  +right = Equal.trans(Nat,Nat.add(q,shift),Nat.add(p,Nat.add(off,shift)),y,N.add_assoc(p,off,shift),
    Equal.trans(Nat,Nat.add(p,Nat.add(off,shift)),Nat.add(p,bias),y,
      Equal.cong(Nat,Nat,z => Nat.add(p,z),Nat.add(off,shift),bias,center),N.add_assoc(a,k,bias)))
  Equal.trans(Nat,x,Nat.add(u,shift),y,left,
    Equal.trans(Nat,Nat.add(u,shift),Nat.add(q,shift),y,
      Equal.cong(Nat,Nat,z => Nat.add(z,shift),u,q,subtract_bias(E,a,b,k,off,pad,ledger)),right))

def power_ledger(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: Nat,+f: Nat,
    h: {Nat.add(Nat.add(a,b),c) == Nat.add(d,Nat.add(e,f)) : Nat}) ->
    {Nat.mul(Nat.mul(L.pow2(a),L.pow2(b)),L.pow2(c)) == Nat.mul(L.pow2(d),Nat.mul(L.pow2(e),L.pow2(f))) : Nat}:
  +p = Nat.add(a,b)
  +q = Nat.add(e,f)
  %Equal.sym(Nat,Nat.mul(L.pow2(a),L.pow2(b)),L.pow2(p),Pow.split_power(a,b,p,{==})) :
    {Nat.mul(_,L.pow2(c)) == Nat.mul(L.pow2(d),Nat.mul(L.pow2(e),L.pow2(f))) : Nat}
  %Equal.sym(Nat,Nat.mul(L.pow2(e),L.pow2(f)),L.pow2(q),Pow.split_power(e,f,q,{==})) :
    {Nat.mul(L.pow2(p),L.pow2(c)) == Nat.mul(L.pow2(d),_) : Nat}
  +t = Nat.add(d,q)
  Equal.trans(Nat,Nat.mul(L.pow2(p),L.pow2(c)),L.pow2(t),Nat.mul(L.pow2(d),L.pow2(q)),Pow.split_power(p,c,t,h),
    Equal.sym(Nat,Nat.mul(L.pow2(d),L.pow2(q)),L.pow2(t),Pow.split_power(d,q,t,{==})))

def regroup(+a: Nat,+b: Nat,+c: Nat,+d: Nat) -> {Nat.mul(Nat.mul(a,b),Nat.mul(c,d)) == Nat.mul(Nat.mul(a,c),Nat.mul(b,d)) : Nat}:
  +p = Nat.mul(c,d)
  +q = Nat.mul(a,c)
  +r = Nat.mul(b,d)
  %N.mul_assoc_sym(a,b,p) : {_ == Nat.mul(q,r) : Nat}
  %N.mul_assoc(b,c,d) : {Nat.mul(a,_) == Nat.mul(q,r) : Nat}
  %Equal.sym(Nat,Nat.mul(b,c),Nat.mul(c,b),N.mul_comm(b,c)) : {Nat.mul(a,Nat.mul(_,d)) == Nat.mul(q,r) : Nat}
  %N.mul_assoc_sym(c,b,d) : {Nat.mul(a,_) == Nat.mul(q,r) : Nat}
  N.mul_assoc_sym(a,c,r)

def ratio(+A: Nat,+B: Nat,+ea: Nat,+eb: Nat,+k: Nat,+E: Nat,+stride: Nat,+bias: Nat,+off: Nat,+pad: Nat,
    ledger: {Nat.add(E,Nat.add(eb,pad)) == Nat.add(Nat.add(Nat.add(ea,pad),off),k) : Nat},
    center: {Nat.add(off,stride) == bias : Nat}) ->
    {Nat.mul(Nat.mul(Nat.mul(A,L.pow2(stride)),L.pow2(E)),Nat.mul(B,L.pow2(eb))) ==
      Nat.mul(Nat.mul(A,L.pow2(ea)),Nat.mul(Nat.mul(B,L.pow2(k)),L.pow2(bias))) : Nat}:
  +p = L.pow2(stride)
  +q = L.pow2(E)
  +t = L.pow2(eb)
  +x = L.pow2(ea)
  +y = L.pow2(k)
  +z = L.pow2(bias)
  +u = Nat.mul(Nat.mul(A,Nat.mul(p,q)),Nat.mul(B,t))
  +v = Nat.mul(Nat.mul(A,x),Nat.mul(B,Nat.mul(y,z)))
  +ab = Nat.mul(A,B)
  +left = Nat.mul(Nat.mul(p,q),t)
  +right = Nat.mul(x,Nat.mul(y,z))
  %Equal.sym(Nat,Nat.mul(Nat.mul(A,p),q),Nat.mul(A,Nat.mul(p,q)),N.mul_assoc(A,p,q)) : {Nat.mul(_,Nat.mul(B,t)) == Nat.mul(Nat.mul(A,x),Nat.mul(Nat.mul(B,y),z)) : Nat}
  %N.mul_assoc_sym(B,y,z) : {u == Nat.mul(Nat.mul(A,x),_) : Nat}
  Equal.trans(Nat,u,Nat.mul(ab,left),v,regroup(A,Nat.mul(p,q),B,t),
    Equal.trans(Nat,Nat.mul(ab,left),Nat.mul(ab,right),v,
      Equal.cong(Nat,Nat,w => Nat.mul(ab,w),left,right,power_ledger(stride,E,eb,ea,k,bias,exponents(E,ea,eb,k,off,pad,stride,bias,ledger,center))),
      Equal.sym(Nat,v,Nat.mul(ab,right),regroup(A,x,B,Nat.mul(y,z)))))
