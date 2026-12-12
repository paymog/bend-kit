import Base
import ./sqrt-restoring-math-proof.bend as Root
import ./restoring-word-proof.bend as Word
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def pivot(+a: Nat,+b: Nat,+c: Nat) -> {Nat.add(Nat.add(a,b),c) == Nat.add(Nat.add(a,c),b) : Nat}:
  +x = Nat.add(b,c)
  +y = Nat.add(c,b)
  Equal.trans(Nat,Nat.add(Nat.add(a,b),c),Nat.add(a,x),Nat.add(Nat.add(a,c),b),N.add_assoc(a,b,c),
    Equal.trans(Nat,Nat.add(a,x),Nat.add(a,y),Nat.add(Nat.add(a,c),b),
      Equal.cong(Nat,Nat,t => Nat.add(a,t),x,y,N.add_comm(b,c)),N.add_assoc_sym(a,c,b)))

def strip(+b: Nat,+bias: Nat,+p: Nat,+e: Nat,+adjusted: Nat,+offset: Nat,
    encoded: {Nat.add(bias,b) == e : Nat},half: {Nat.add(Nat.double(e),p) == Nat.add(adjusted,offset) : Nat}) ->
    {Nat.add(Nat.add(Nat.double(b),p),Nat.double(bias)) == Nat.add(adjusted,offset) : Nat}:
  +a = Nat.double(b)
  +t = Nat.double(bias)
  +x = Nat.add(a,t)
  +w = Nat.double(e)
  +native = Equal.trans(Nat,Nat.add(b,bias),Nat.add(bias,b),e,N.add_comm(b,bias),encoded)
  +join = Equal.trans(Nat,x,Nat.double(Nat.add(b,bias)),w,Equal.sym(Nat,Nat.double(Nat.add(b,bias)),x,Root.double_add(b,bias)),
    Equal.cong(Nat,Nat,Nat.double,Nat.add(b,bias),e,native))
  Equal.trans(Nat,Nat.add(Nat.add(a,p),t),Nat.add(x,p),Nat.add(adjusted,offset),pivot(a,p,t),
    Equal.trans(Nat,Nat.add(x,p),Nat.add(w,p),Nat.add(adjusted,offset),Equal.cong(Nat,Nat,z => Nat.add(z,p),x,w,join),half))

def sum_shape(+k: Nat,+j: Nat,+r: Nat,+g: Nat,+b: Nat,jp: {j == Nat.add(r,g) : Nat}) ->
    {Nat.add(Nat.add(k,j),b) == Nat.add(Nat.add(b,r),Nat.add(k,g)) : Nat}:
  +x = Nat.add(k,j)
  +y = Nat.add(k,Nat.add(r,g))
  +z = Nat.add(r,Nat.add(k,g))
  +rest = Nat.add(Nat.add(b,r),Nat.add(k,g))
  +swap = Equal.trans(Nat,y,Nat.add(Nat.add(k,r),g),z,N.add_assoc_sym(k,r,g),
    Equal.trans(Nat,Nat.add(Nat.add(k,r),g),Nat.add(Nat.add(r,k),g),z,
      Equal.cong(Nat,Nat,t => Nat.add(t,g),Nat.add(k,r),Nat.add(r,k),N.add_comm(k,r)),N.add_assoc(r,k,g)))
  Equal.trans(Nat,Nat.add(x,b),Nat.add(b,x),rest,N.add_comm(x,b),
    Equal.trans(Nat,Nat.add(b,x),Nat.add(b,y),rest,Equal.cong(Nat,Nat,t => Nat.add(b,Nat.add(k,t)),j,Nat.add(r,g),jp),
      Equal.trans(Nat,Nat.add(b,y),Nat.add(b,z),rest,Equal.cong(Nat,Nat,t => Nat.add(b,t),y,z,swap),N.add_assoc_sym(b,r,Nat.add(k,g)))))

def index(+k: Nat,+j: Nat,+r: Nat,+g: Nat,+b: Nat,+bias: Nat,+adjusted: Nat,+incoming: Nat,+offset: Nat,+delta: Nat,
    jp: {j == Nat.add(r,g) : Nat},unbias: {Nat.add(Nat.add(Nat.double(b),r),Nat.double(bias)) == Nat.add(adjusted,offset) : Nat},
    norm: {Nat.add(adjusted,k) == Nat.add(incoming,bias) : Nat},constants: {Nat.add(bias,Nat.add(offset,g)) == Nat.add(delta,Nat.double(bias)) : Nat}) ->
    {Nat.add(Nat.add(k,j),Nat.double(b)) == Nat.add(incoming,delta) : Nat}:
  +pad = Nat.double(bias)
  +a = Nat.add(Nat.add(k,j),Nat.double(b))
  +c = Nat.add(incoming,delta)
  +w = Nat.add(Nat.double(b),r)
  +f = Nat.add(k,g)
  +t = Nat.add(adjusted,offset)
  +u = Nat.add(adjusted,k)
  +v = Nat.add(incoming,bias)
  +tail = Nat.add(offset,g)
  +rhs = Nat.add(c,pad)
  +first = Equal.cong(Nat,Nat,z => Nat.add(z,pad),a,Nat.add(w,f),sum_shape(k,j,r,g,Nat.double(b),jp))
  +early = Equal.trans(Nat,Nat.add(a,pad),Nat.add(Nat.add(w,f),pad),Nat.add(t,f),first,
    Equal.trans(Nat,Nat.add(Nat.add(w,f),pad),Nat.add(Nat.add(w,pad),f),Nat.add(t,f),pivot(w,f,pad),
      Equal.cong(Nat,Nat,z => Nat.add(z,f),Nat.add(w,pad),t,unbias)))
  +late = Equal.trans(Nat,Nat.add(v,tail),Nat.add(incoming,Nat.add(bias,tail)),rhs,N.add_assoc(incoming,bias,tail),
    Equal.trans(Nat,Nat.add(incoming,Nat.add(bias,tail)),Nat.add(incoming,Nat.add(delta,pad)),rhs,
      Equal.cong(Nat,Nat,z => Nat.add(incoming,z),Nat.add(bias,tail),Nat.add(delta,pad),constants),N.add_assoc_sym(incoming,delta,pad)))
  N.add_right_cancel(a,pad,c,Equal.trans(Nat,Nat.add(a,pad),Nat.add(t,f),rhs,early,
    Equal.trans(Nat,Nat.add(t,f),Nat.add(u,tail),rhs,Word.sum_pairs(adjusted,offset,k,g),
      Equal.trans(Nat,Nat.add(u,tail),Nat.add(v,tail),rhs,Equal.cong(Nat,Nat,z => Nat.add(z,tail),u,v,norm),late))))

def value(+m: Nat,+n: Nat,+u: Nat,+k: Nat,+j: Nat,+b: Nat,+in_exp: Nat,+delta: Nat,
    normalized: {u == Nat.mul(m,L.pow2(k)) : Nat},radicand: {n == Nat.mul(u,L.pow2(j)) : Nat},
    count: {Nat.add(Nat.add(k,j),Nat.double(b)) == Nat.add(in_exp,delta) : Nat}) ->
    {Nat.mul(n,L.pow2(Nat.double(b))) == Nat.mul(m,L.pow2(Nat.add(in_exp,delta))) : Nat}:
  +v = Nat.mul(m,L.pow2(k))
  +a = L.pow2(k)
  +p = L.pow2(j)
  +s = L.pow2(Nat.double(b))
  +joined = L.pow2(Nat.add(k,j))
  +target = L.pow2(Nat.add(in_exp,delta))
  +x = Nat.mul(Nat.mul(v,p),s)
  +y = Nat.mul(Nat.mul(m,joined),s)
  +eq = Equal.trans(Nat,n,Nat.mul(u,p),Nat.mul(v,p),radicand,
    Equal.cong(Nat,Nat,z => Nat.mul(z,p),u,v,normalized))
  +first = Equal.trans(Nat,Nat.mul(v,p),Nat.mul(m,Nat.mul(a,p)),Nat.mul(m,joined),N.mul_assoc(m,a,p),
    Equal.cong(Nat,Nat,z => Nat.mul(m,z),Nat.mul(a,p),joined,Equal.sym(Nat,joined,Nat.mul(a,p),Field.pow2_add(k,j))))
  +last = Equal.trans(Nat,Nat.mul(joined,s),L.pow2(Nat.add(Nat.add(k,j),Nat.double(b))),target,
    Equal.sym(Nat,L.pow2(Nat.add(Nat.add(k,j),Nat.double(b))),Nat.mul(joined,s),Field.pow2_add(Nat.add(k,j),Nat.double(b))),
    Equal.cong(Nat,Nat,L.pow2,Nat.add(Nat.add(k,j),Nat.double(b)),Nat.add(in_exp,delta),count))
  Equal.trans(Nat,Nat.mul(n,s),x,Nat.mul(m,target),Equal.cong(Nat,Nat,z => Nat.mul(z,s),n,Nat.mul(v,p),eq),
    Equal.trans(Nat,x,y,Nat.mul(m,target),Equal.cong(Nat,Nat,z => Nat.mul(z,s),Nat.mul(v,p),Nat.mul(m,joined),first),
      Equal.trans(Nat,y,Nat.mul(m,Nat.mul(joined,s)),Nat.mul(m,target),N.mul_assoc(m,joined,s),
        Equal.cong(Nat,Nat,z => Nat.mul(m,z),Nat.mul(joined,s),target,last))))
