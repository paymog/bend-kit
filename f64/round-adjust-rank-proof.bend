import Base
import bend-mathlib@0.8.0.0/nat.bend as N

def balance(+p: Nat, +w: Nat, +f: Nat, +v: Nat, +r: Nat,
    er: {r == Nat.add(Nat.mul(p,w),f) : Nat}, ev: {v == Nat.add(w,f) : Nat}) ->
    {Nat.add(w,r) == Nat.add(Nat.mul(p,w),v) : Nat}:
  %Equal.sym(Nat,r,Nat.add(Nat.mul(p,w),f),er) : {Nat.add(w,_) == Nat.add(Nat.mul(p,w),v) : Nat}
  %Equal.sym(Nat,v,Nat.add(w,f),ev) : {Nat.add(w,Nat.add(Nat.mul(p,w),f)) == Nat.add(Nat.mul(p,w),_) : Nat}
  +t = Nat.mul(p,w)
  Equal.trans(Nat,Nat.add(w,Nat.add(t,f)),Nat.add(Nat.add(w,t),f),Nat.add(t,Nat.add(w,f)),
    Equal.sym(Nat,Nat.add(Nat.add(w,t),f),Nat.add(w,Nat.add(t,f)),N.add_assoc(w,t,f)),
    Equal.trans(Nat,Nat.add(Nat.add(w,t),f),Nat.add(Nat.add(t,w),f),Nat.add(t,Nat.add(w,f)),
      Equal.cong(Nat,Nat,x => Nat.add(x,f),Nat.add(w,t),Nat.add(t,w),N.add_comm(w,t)),N.add_assoc(t,w,f)))

def carry_balance(+p: Nat, +w: Nat, +v: Nat, +r: Nat,
    er: {r == Nat.mul(1n+p,w) : Nat}, ev: {v == Nat.add(w,w) : Nat}) ->
    {Nat.add(w,r) == Nat.add(Nat.mul(p,w),v) : Nat}:
  +m = Nat.mul(p,w)
  +re = Equal.trans(Nat,r,Nat.mul(1n+p,w),Nat.add(m,w),er,N.add_comm(w,m))
  balance(p,w,w,v,r,re,ev)

def pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+k: k

def cancel(w: Nat, +a: Nat, +b: Nat, e: {Nat.add(w,a) == Nat.add(w,b) : Nat}) -> {a == b : Nat}:
  match w:
    case 0n: e
    case 1n+k:
      cancel(k,a,b,Equal.cong(Nat,Nat,pred,1n+Nat.add(k,a),1n+Nat.add(k,b),e))

def advance(+w: Nat, +x: Nat, +y: Nat, +u: Nat, +p: Nat, +v: Nat, +t: Nat,
    ex: {Nat.add(w,x) == Nat.add(p,v) : Nat}, ey: {Nat.add(w,y) == Nat.add(p,t) : Nat},
    et: {t == Nat.add(v,u) : Nat}) -> {y == Nat.add(x,u) : Nat}:
  +l = Nat.add(w,y)
  +r = Nat.add(w,Nat.add(x,u))
  +e1 = Equal.trans(Nat,l,Nat.add(p,t),Nat.add(p,Nat.add(v,u)),ey,Equal.cong(Nat,Nat,n => Nat.add(p,n),t,Nat.add(v,u),et))
  +e2 = Equal.cong(Nat,Nat,n => Nat.add(n,u),Nat.add(w,x),Nat.add(p,v),ex)
  +e3 = Equal.trans(Nat,Nat.add(p,Nat.add(v,u)),Nat.add(Nat.add(p,v),u),Nat.add(Nat.add(w,x),u),
    Equal.sym(Nat,Nat.add(Nat.add(p,v),u),Nat.add(p,Nat.add(v,u)),N.add_assoc(p,v,u)),
    Equal.sym(Nat,Nat.add(Nat.add(w,x),u),Nat.add(Nat.add(p,v),u),e2))
  +e4 = Equal.trans(Nat,l,Nat.add(Nat.add(w,x),u),r,Equal.trans(Nat,l,Nat.add(p,Nat.add(v,u)),Nat.add(Nat.add(w,x),u),e1,e3),N.add_assoc(w,x,u))
  cancel(w,y,Nat.add(x,u),e4)
