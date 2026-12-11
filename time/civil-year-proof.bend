import Base
import ./civil-quotient-proof.bend as Q
import ./duration-carry-proof.bend as A
import bend-mathlib@0.8.0.0/nat.bend as N

def start(+y: Nat) -> Nat:
  Nat.sub(Nat.add(Nat.mul(y,365n),Nat.div(y,4n)),Nat.div(y,100n))

def corrected(+d: Nat) -> Nat:
  Nat.sub(Nat.add(Nat.sub(d,Nat.div(d,1460n)),Nat.div(d,36524n)),Nat.div(d,146096n))

def decode(+d: Nat) -> Nat: Nat.div(corrected(d),365n)

def add.right(+x: Nat,+a: Nat,+b: Nat,e: {a == b : Nat}) -> {Nat.add(x,a) == Nat.add(x,b) : Nat}:
  Equal.cong(Nat,Nat,v => Nat.add(x,v),a,b,e)

def add.left(+x: Nat,+a: Nat,+b: Nat,e: {a == b : Nat}) -> {Nat.add(a,x) == Nat.add(b,x) : Nat}:
  Equal.cong(Nat,Nat,v => Nat.add(v,x),a,b,e)

def fold.add(+a: Nat,+b: Nat,+c: Nat,+d: Nat) -> {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}:
  +l = Nat.add(Nat.add(a,b),Nat.add(c,d))
  +m = Nat.add(Nat.add(Nat.add(a,b),c),d)
  +n = Nat.add(Nat.add(Nat.add(a,c),b),d)
  +r = Nat.add(Nat.add(a,c),Nat.add(b,d))
  Equal.trans(Nat,l,m,r,N.add_assoc_sym(Nat.add(a,b),c,d),
    Equal.trans(Nat,m,n,r,add.left(d,Nat.add(Nat.add(a,b),c),Nat.add(Nat.add(a,c),b),A.swap_tail(a,b,c)),N.add_assoc(Nat.add(a,c),b,d)))

def sub.plus(+a: Nat,+b: Nat,+c: Nat,h: N.le(b,a)) -> {Nat.sub(Nat.add(a,c),b) == Nat.add(Nat.sub(a,b),c) : Nat}:
  +v = Nat.add(Nat.sub(a,b),c)
  +x = Nat.add(a,c)
  +e = Equal.trans(Nat,Nat.add(v,b),Nat.add(Nat.add(Nat.sub(a,b),b),c),x,
    A.swap_tail(Nat.sub(a,b),c,b),add.left(c,Nat.add(Nat.sub(a,b),b),a,N.sub_add_cancel(a,b,h)))
  Equal.trans(Nat,Nat.sub(x,b),Nat.sub(Nat.add(v,b),b),v,
    Equal.cong(Nat,Nat,u => Nat.sub(u,b),x,Nat.add(v,b),Equal.sym(Nat,Nat.add(v,b),x,e)),N.add_sub_cancel(v,b))

def add.cancel(+a: Nat,+b: Nat,+c: Nat,e: {Nat.add(a,c) == Nat.add(b,c) : Nat}) -> {a == b : Nat}:
  N.add_right_cancel(a,c,b,e)

def compensate(+base: Nat,+d: Nat,+block: Nat,+century: Nat,+step: Nat,+extra: Nat,+z: Nat,
  decomp: {Nat.add(z,century) == Nat.add(Nat.add(base,d),block) : Nat},h: N.le(step,d),
  used: N.le(Nat.add(block,step),z)) ->
  {Nat.sub(Nat.add(Nat.sub(z,Nat.add(block,step)),Nat.add(century,extra)),extra) == Nat.add(base,Nat.sub(d,step)) : Nat}:
  +k = Nat.add(block,step)
  +a = Nat.sub(z,k)
  +b = Nat.sub(d,step)
  +l = Nat.add(a,century)
  +r = Nat.add(base,b)
  +join = Nat.add(Nat.add(base,d),block)
  +left = Equal.trans(Nat,Nat.add(l,k),Nat.add(Nat.add(a,k),century),join,
    A.swap_tail(a,century,k),Equal.trans(Nat,Nat.add(Nat.add(a,k),century),Nat.add(z,century),join,
      add.left(century,Nat.add(a,k),z,N.sub_add_cancel(z,k,used)),decomp))
  +right = Equal.trans(Nat,Nat.add(r,k),Nat.add(Nat.add(base,b),Nat.add(step,block)),join,
    add.right(r,k,Nat.add(step,block),N.add_comm(block,step)),
    Equal.trans(Nat,Nat.add(r,Nat.add(step,block)),Nat.add(Nat.add(base,Nat.add(b,step)),block),join,
      Equal.trans(Nat,Nat.add(r,Nat.add(step,block)),Nat.add(Nat.add(r,step),block),Nat.add(Nat.add(base,Nat.add(b,step)),block),
        N.add_assoc_sym(r,step,block),add.left(block,Nat.add(r,step),Nat.add(base,Nat.add(b,step)),N.add_assoc(base,b,step))),
      add.left(block,Nat.add(base,Nat.add(b,step)),Nat.add(base,d),add.right(base,Nat.add(b,step),d,N.sub_add_cancel(d,step,h)))))
  +numer = Nat.add(a,Nat.add(century,extra))
  +other = Nat.add(l,extra)
  Equal.trans(Nat,Nat.sub(numer,extra),l,r,
    Equal.trans(Nat,Nat.sub(numer,extra),Nat.sub(other,extra),l,
      Equal.cong(Nat,Nat,u => Nat.sub(u,extra),numer,other,N.add_assoc_sym(a,century,extra)),N.add_sub_cancel(l,extra)),
    add.cancel(l,r,k,Equal.trans(Nat,Nat.add(l,k),join,Nat.add(r,k),left,Equal.sym(Nat,Nat.add(r,k),join,right))))

# The three exceptional divisors in the decoder amount to (block + step,
# century + extra, extra). The residual day after removing step fits 365.
def correct(+y: Nat,+d: Nat,+k: Nat,+c: Nat,+step: Nat,+extra: Nat,+z: Nat,
  decomp: {Nat.add(z,c) == Nat.add(Nat.add(Nat.mul(y,365n),d),k) : Nat},
  +a: {Nat.div(z,1460n) == Nat.add(k,step) : Nat},b: {Nat.div(z,36524n) == Nat.add(c,extra) : Nat},
  e: {Nat.div(z,146096n) == extra : Nat},h: N.le(step,d)) ->
  {corrected(z) == Nat.add(Nat.mul(y,365n),Nat.sub(d,step)) : Nat}:
  +used : N.le(Nat.add(k,step),z) = (%a : N.le(_,z); N.div_le_self(z,1460n))
  %Equal.sym(Nat,Nat.div(z,1460n),Nat.add(k,step),a) : {Nat.sub(Nat.add(Nat.sub(z,_),Nat.div(z,36524n)),Nat.div(z,146096n)) == Nat.add(Nat.mul(y,365n),Nat.sub(d,step)) : Nat}
  %Equal.sym(Nat,Nat.div(z,36524n),Nat.add(c,extra),b) : {Nat.sub(Nat.add(Nat.sub(z,Nat.add(k,step)),_),Nat.div(z,146096n)) == Nat.add(Nat.mul(y,365n),Nat.sub(d,step)) : Nat}
  %Equal.sym(Nat,Nat.div(z,146096n),extra,e) : {Nat.sub(Nat.add(Nat.sub(z,Nat.add(k,step)),Nat.add(c,extra)),_) == Nat.add(Nat.mul(y,365n),Nat.sub(d,step)) : Nat}
  compensate(Nat.mul(y,365n),d,k,c,step,extra,z,decomp,h,used)

def ordered.pack(+scale: Nat,+y: Nat,+d: Nat) -> {Nat.add(Nat.mul(y,scale),d) == A.pack(scale,y,d) : Nat}:
  Equal.trans(Nat,Nat.add(Nat.mul(y,scale),d),Nat.add(d,Nat.mul(y,scale)),A.pack(scale,y,d),
    N.add_comm(Nat.mul(y,scale),d),add.right(d,Nat.mul(y,scale),Nat.mul(scale,y),N.mul_comm(y,scale)))

def year(+y: Nat,+remain: Nat,+z: Nat,h: N.lt(remain,365n),e: {corrected(z) == Nat.add(Nat.mul(y,365n),remain) : Nat}) -> {decode(z) == y : Nat}:
  +a = Nat.add(Nat.mul(y,365n),remain)
  +b = A.pack(365n,y,remain)
  Equal.trans(Nat,decode(z),Nat.div(b,365n),y,
    Equal.cong(Nat,Nat,u => Nat.div(u,365n),corrected(z),b,Equal.trans(Nat,corrected(z),a,b,e,ordered.pack(365n,y,remain))),A.quotient(365n,y,remain,h))
