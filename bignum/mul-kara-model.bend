import Base
import ./sub-limbs-proof.bend as S
import ./sub-model-proof.bend as Sub
import bend-mathlib@0.8.0.0/nat.bend as N

def cross(+a: Nat,+b: Nat,+c: Nat,+d: Nat) -> Nat: Nat.add(Nat.mul(a,d),Nat.mul(b,c))

def expand(+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {Nat.mul(Nat.add(a,b),Nat.add(c,d)) == Nat.add(Nat.mul(a,c),Nat.add(cross(a,b,c,d),Nat.mul(b,d))) : Nat}:
  +p = Nat.mul(a,c)
  +q = Nat.mul(a,d)
  +s = Nat.mul(b,c)
  +t = Nat.mul(b,d)
  +al = Nat.mul(a,Nat.add(c,d))
  +bl = Nat.mul(b,Nat.add(c,d))
  +adj = Nat.add(p,Nat.add(q,Nat.add(s,t)))
  %Equal.sym(Nat,Nat.mul(Nat.add(a,b),Nat.add(c,d)),Nat.add(al,bl),N.add_mul(a,b,Nat.add(c,d))) : {_ == Nat.add(p,Nat.add(Nat.add(q,s),t)) : Nat}
  %Equal.sym(Nat,al,Nat.add(p,q),N.mul_add(a,c,d)) : {Nat.add(_,bl) == Nat.add(p,Nat.add(Nat.add(q,s),t)) : Nat}
  %Equal.sym(Nat,bl,Nat.add(s,t),N.mul_add(b,c,d)) : {Nat.add(Nat.add(p,q),_) == Nat.add(p,Nat.add(Nat.add(q,s),t)) : Nat}
  Equal.trans(Nat,Nat.add(Nat.add(p,q),Nat.add(s,t)),adj,Nat.add(p,Nat.add(Nat.add(q,s),t)),N.add_assoc(p,q,Nat.add(s,t)),
    Equal.cong(Nat,Nat,n => Nat.add(p,n),Nat.add(q,Nat.add(s,t)),Nat.add(Nat.add(q,s),t),
      Equal.sym(Nat,Nat.add(Nat.add(q,s),t),Nat.add(q,Nat.add(s,t)),N.add_assoc(q,s,t))))

def scaled.left(+a: Nat,+p: Nat,+b: Nat) -> {Nat.mul(Nat.mul(p,a),b) == Nat.mul(p,Nat.mul(a,b)) : Nat}:
  N.mul_assoc(p,a,b)

def scaled.right(+a: Nat,+p: Nat,+b: Nat) -> {Nat.mul(a,Nat.mul(p,b)) == Nat.mul(p,Nat.mul(a,b)) : Nat}:
  Equal.trans(Nat,Nat.mul(a,Nat.mul(p,b)),Nat.mul(Nat.mul(a,p),b),Nat.mul(p,Nat.mul(a,b)),
    Equal.sym(Nat,Nat.mul(Nat.mul(a,p),b),Nat.mul(a,Nat.mul(p,b)),N.mul_assoc(a,p,b)),
    Equal.trans(Nat,Nat.mul(Nat.mul(a,p),b),Nat.mul(Nat.mul(p,a),b),Nat.mul(p,Nat.mul(a,b)),
      Equal.cong(Nat,Nat,n => Nat.mul(n,b),Nat.mul(a,p),Nat.mul(p,a),N.mul_comm(a,p)),scaled.left(a,p,b)))

def scaled.both(+a: Nat,+p: Nat,+b: Nat) -> {Nat.mul(Nat.mul(p,a),Nat.mul(p,b)) == Nat.mul(p,Nat.mul(p,Nat.mul(a,b))) : Nat}:
  Equal.trans(Nat,Nat.mul(Nat.mul(p,a),Nat.mul(p,b)),Nat.mul(p,Nat.mul(a,Nat.mul(p,b))),Nat.mul(p,Nat.mul(p,Nat.mul(a,b))),
    N.mul_assoc(p,a,Nat.mul(p,b)),
    Equal.cong(Nat,Nat,n => Nat.mul(p,n),Nat.mul(a,Nat.mul(p,b)),Nat.mul(p,Nat.mul(a,b)),scaled.right(a,p,b)))

def fitted(+p: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {Nat.mul(Nat.add(a,Nat.mul(p,b)),Nat.add(c,Nat.mul(p,d))) == Nat.add(Nat.mul(a,c),Nat.mul(p,Nat.add(cross(a,b,c,d),Nat.mul(p,Nat.mul(b,d))))) : Nat}:
  +z0 = Nat.mul(a,c)
  +a1 = Nat.mul(p,b)
  +b1 = Nat.mul(p,d)
  +p1 = Nat.mul(a,d)
  +p2 = Nat.mul(b,c)
  +p3 = Nat.mul(p,Nat.mul(b,d))
  +target = Nat.add(z0,Nat.mul(p,Nat.add(cross(a,b,c,d),p3)))
  +fixed = Nat.add(z0,Nat.add(cross(a,a1,c,b1),Nat.mul(a1,b1)))
  %Equal.sym(Nat,Nat.mul(Nat.add(a,a1),Nat.add(c,b1)),fixed,expand(a,a1,c,b1)) : {_ == target : Nat}
  %Equal.sym(Nat,Nat.mul(a,b1),Nat.mul(p,p1),scaled.right(a,p,d)) : {Nat.add(z0,Nat.add(Nat.add(_,Nat.mul(a1,c)),Nat.mul(a1,b1))) == target : Nat}
  %Equal.sym(Nat,Nat.mul(a1,c),Nat.mul(p,p2),scaled.left(b,p,c)) : {Nat.add(z0,Nat.add(Nat.add(Nat.mul(p,p1),_),Nat.mul(a1,b1))) == target : Nat}
  %Equal.sym(Nat,Nat.mul(a1,b1),Nat.mul(p,p3),scaled.both(b,p,d)) : {Nat.add(z0,Nat.add(Nat.add(Nat.mul(p,p1),Nat.mul(p,p2)),_)) == target : Nat}
  %N.mul_add(p,p1,p2) : {Nat.add(z0,Nat.add(_,Nat.mul(p,p3))) == target : Nat}
  %N.mul_add(p,cross(a,b,c,d),p3) : {Nat.add(z0,_) == target : Nat}
  {==}

def middle.first(+s: Nat,+lo: Nat,+hi: Nat,+mid: Nat,e: {s == Nat.add(lo,Nat.add(mid,hi)) : Nat}) ->
  {Nat.sub(s,lo) == Nat.add(mid,hi) : Nat}:
  +t = Nat.add(mid,hi)
  Equal.sym(Nat,t,Nat.sub(s,lo),S.subtract(s,lo,t,
    Equal.trans(Nat,Nat.add(t,lo),Nat.add(lo,t),s,N.add_comm(t,lo),Equal.sym(Nat,s,Nat.add(lo,t),e))))

def middle.first_le(+s: Nat,+lo: Nat,+hi: Nat,+mid: Nat,e: {s == Nat.add(lo,Nat.add(mid,hi)) : Nat}) -> N.le(lo,s):
  +t = Nat.add(lo,Nat.add(mid,hi))
  Sub.le.right(lo,t,s,Equal.sym(Nat,s,t,e),N.le_add_right(lo,Nat.add(mid,hi)))

def middle.second_le(+s: Nat,+lo: Nat,+hi: Nat,+mid: Nat,e: {s == Nat.add(lo,Nat.add(mid,hi)) : Nat}) -> N.le(hi,Nat.sub(s,lo)):
  Sub.le.right(hi,Nat.add(mid,hi),Nat.sub(s,lo),
    Equal.sym(Nat,Nat.sub(s,lo),Nat.add(mid,hi),middle.first(s,lo,hi,mid,e)),N.le_add_left(hi,mid))

def middle.second(+s: Nat,+lo: Nat,+hi: Nat,+mid: Nat,e: {s == Nat.add(lo,Nat.add(mid,hi)) : Nat}) ->
  {Nat.sub(Nat.sub(s,lo),hi) == mid : Nat}:
  Equal.trans(Nat,Nat.sub(Nat.sub(s,lo),hi),Nat.sub(Nat.add(mid,hi),hi),mid,
    Equal.cong(Nat,Nat,n => Nat.sub(n,hi),Nat.sub(s,lo),Nat.add(mid,hi),middle.first(s,lo,hi,mid,e)),N.add_sub_cancel(mid,hi))
