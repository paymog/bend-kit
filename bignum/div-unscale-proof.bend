import Base
import ./div-fold-proof.bend as Fold
import ./div-short-proof.bend as Short
import ./sub-model-proof.bend as Sub
import ./add-limbs-proof.bend as A
import bend-mathlib@0.8.0.0/nat.bend as N

def strict.mul(+a: Nat,+b: Nat,+f: Nat,h: N.lt(a,b),pos: N.lt(0n,f)) -> N.lt(Nat.mul(a,f),Nat.mul(b,f)):
  +p = Nat.mul(a,f)
  +t = Nat.mul(1n+a,f)
  +q = Nat.mul(b,f)
  +before : N.lt(p,t) = (%N.add_comm(p,f) : N.lt(p,_); A.add.pos(p,f,pos))
  N.lt_of_lt_of_le(p,t,q,before,N.mul_le_mul_right(1n+a,b,f,N.succ_le_of_lt(a,b,h)))

def cancel.le(+a: Nat,+b: Nat,+f: Nat,t: Bool,eq: {Nat.is_lt(b,a) == t : Bool},h: N.le(Nat.mul(a,f),Nat.mul(b,f)),pos: N.lt(0n,f)) -> N.le(a,b):
  match t:
    case False{}: N.le_of_not_lt(b,a,eq)
    case True{}:
      +l = Nat.mul(a,f)
      +r = Nat.mul(b,f)
      +step = strict.mul(b,a,f,eq,pos)
      Empty.absurd(N.le(a,b),N.lt_irrefl(r)(N.lt_of_lt_of_le(r,l,r,step,h)))

def cancel.eq(+a: Nat,+b: Nat,+f: Nat,+pos: N.lt(0n,f),+e: {Nat.mul(a,f) == Nat.mul(b,f) : Nat}) -> {a == b : Nat}:
  +p = Nat.mul(a,f)
  +q = Nat.mul(b,f)
  N.le_antisymm(a,b,
    cancel.le(a,b,f,Nat.is_lt(b,a),{==},Sub.le.right(p,p,q,e,N.le_refl(p)),pos),
    cancel.le(b,a,f,Nat.is_lt(a,b),{==},Sub.le.right(q,q,p,Equal.sym(Nat,p,q,e),N.le_refl(q)),pos))

def exact.rem(+a: Nat,+b: Nat,+q: Nat,+f: Nat,+s: Nat,+pos: N.lt(0n,f),e: {Fold.pack(Nat.mul(b,f),q,s) == Nat.mul(a,f) : Nat}) ->
  {s == Nat.mul(Nat.sub(a,Nat.mul(q,b)),f) : Nat}:
  +p = Nat.mul(q,b)
  +pf = Nat.mul(p,f)
  +af = Nat.mul(a,f)
  +u = Nat.mul(q,Nat.mul(b,f))
  +sum = Nat.add(s,pf)
  +e0 = Equal.trans(Nat,sum,Nat.add(s,u),af,Equal.cong(Nat,Nat,t => Nat.add(s,t),pf,u,N.mul_assoc(q,b,f)),e)
  +lt = Sub.le.right(pf,sum,af,e0,N.le_add_left(pf,s))
  +le = cancel.le(p,a,f,Nat.is_lt(a,p),{==},lt,pos)
  +r = Nat.sub(a,p)
  +rf = Nat.mul(r,f)
  +x = Nat.add(rf,pf)
  +e1 = Equal.trans(Nat,x,Nat.mul(Nat.add(r,p),f),af,Equal.sym(Nat,Nat.mul(Nat.add(r,p),f),x,N.add_mul(r,p,f)),
    Equal.cong(Nat,Nat,t => Nat.mul(t,f),Nat.add(r,p),a,N.sub_add_cancel(a,p,le)))
  Sub.cancel.right(s,rf,pf,Equal.trans(Nat,sum,af,x,e0,Equal.sym(Nat,x,af,e1)))

def short.exact(+f: Nat,+q: Nat,pos: N.lt(0n,f)) -> {Nat.div(Nat.mul(q,f),f) == q : Nat}:
  %N.zero_add(Nat.mul(q,f)) : {Nat.div(_,f) == q : Nat}
  Short.quotient(f,q,0n,pos)

type Reconstructed<-a: Nat,-b: Nat,-q: Nat,-r: Nat> is Data:
  Reconstructed{sum: {Fold.pack(b,q,r) == a : Nat}, strict: N.lt(r,b)}
def unscale(+a: Nat,+b: Nat,+q: Nat,+f: Nat,+s: Nat,+pos: N.lt(0n,f),+e: {Fold.pack(Nat.mul(b,f),q,s) == Nat.mul(a,f) : Nat},
  small: N.lt(s,Nat.mul(b,f))) -> Reconstructed<a,b,q,Nat.div(s,f)>:
  +p = Nat.mul(q,b)
  +r = Nat.sub(a,p)
  +prod = Nat.mul(r,f)
  +eq = exact.rem(a,b,q,f,s,pos,e)
  +rv = Equal.trans(Nat,Nat.div(s,f),Nat.div(prod,f),r,Equal.cong(Nat,Nat,t => Nat.div(t,f),s,prod,eq),short.exact(f,r,pos))
  +lt = N.lt_of_mul_lt_mul_right(r,b,f,(%eq : N.lt(_,Nat.mul(b,f)); small))
  +sf = Nat.mul(Nat.add(r,p),f)
  +row = Equal.trans(Nat,sf,Nat.add(prod,Nat.mul(p,f)),Nat.mul(a,f),N.add_mul(r,p,f),
    Equal.trans(Nat,Nat.add(prod,Nat.mul(p,f)),Nat.add(s,Nat.mul(q,Nat.mul(b,f))),Nat.mul(a,f),
      Equal.trans(Nat,Nat.add(prod,Nat.mul(p,f)),Nat.add(s,Nat.mul(p,f)),Nat.add(s,Nat.mul(q,Nat.mul(b,f))),
        Equal.cong(Nat,Nat,t => Nat.add(t,Nat.mul(p,f)),prod,s,Equal.sym(Nat,s,prod,eq)),
        Equal.cong(Nat,Nat,t => Nat.add(s,t),Nat.mul(p,f),Nat.mul(q,Nat.mul(b,f)),N.mul_assoc(q,b,f))),e))
  +hr = cancel.eq(Nat.add(r,p),a,f,pos,row)
  Reconstructed{Equal.trans(Nat,Fold.pack(b,q,Nat.div(s,f)),Nat.add(r,p),a,
    Equal.cong(Nat,Nat,t => Fold.pack(b,q,t),Nat.div(s,f),r,rv),hr),
    (%Equal.sym(Nat,Nat.div(s,f),r,rv) : N.lt(_,b); lt)}
