import Base
import ./magnitude-proof.bend as M
import bend-mathlib@0.8.0.0/nat.bend as N

def push(+r: Nat,+x: Nat,+v: Nat) -> Nat: Nat.add(x,Nat.mul(r,v))

def pack(+b: Nat,+q: Nat,+rem: Nat) -> Nat: Nat.add(rem,Nat.mul(q,b))

def run(+r: Nat,xs: M.Limbs,+acc: Nat) -> Nat:
  match xs:
    case Nil{}: acc
    case x <> t: run(r,t,push(r,U32.to_nat(x),acc))

def reverse.go(+r: Nat,+xs: M.Limbs,+acc: M.Limbs) ->
  {run(r,List.reverse.go(&2,U32,xs,acc),0n) == run(r,acc,M.value(r,xs)) : Nat}:
  match xs:
    case Nil{}: {==}
    case x <> t: reverse.go(r,t,x <> acc)

def reversed(+r: Nat,+xs: M.Limbs) -> {run(r,List.reverse(&2,U32,xs),0n) == M.value(r,xs) : Nat}:
  reverse.go(r,xs,Nil{})

def reverse.digits.go(+base: U32,+xs: M.Limbs,+acc: M.Limbs,ds: M.digits(base,xs),a: M.digits(base,acc)) ->
  M.digits(base,List.reverse.go(&2,U32,xs,acc)):
  match xs:
    case Nil{}: a
    case x <> t:
      (d,tail) = ds
      reverse.digits.go(base,t,x <> acc,tail,(d,a))

def reverse.digits(+base: U32,+xs: M.Limbs,ds: M.digits(base,xs)) -> M.digits(base,List.reverse(&2,U32,xs)):
  reverse.digits.go(base,xs,Nil{},ds,Unit{})

def advance(+r: Nat,+b: Nat,+x: Nat,+q: Nat,+qr: Nat,+s: Nat,+sr: Nat,
  rel: {pack(b,qr,sr) == push(r,x,s) : Nat}) ->
  {pack(b,push(r,qr,q),sr) == push(r,x,pack(b,q,s)) : Nat}:
  +qb = Nat.mul(q,b)
  +rb = Nat.mul(r,qb)
  +qr_b = Nat.mul(qr,b)
  +rq = Nat.mul(r,q)
  +rq_b = Nat.mul(rq,b)
  +rq_s = Nat.mul(r,s)
  +left = pack(b,push(r,qr,q),sr)
  +mid0 = Nat.add(sr,Nat.add(qr_b,rq_b))
  +mid1 = Nat.add(sr,Nat.add(qr_b,rb))
  +mid2 = Nat.add(Nat.add(sr,qr_b),rb)
  +mid3 = Nat.add(Nat.add(x,rq_s),rb)
  +mid4 = Nat.add(x,Nat.add(rq_s,rb))
  +out = push(r,x,pack(b,q,s))
  +start = Equal.trans(Nat,left,mid0,mid2,
    Equal.cong(Nat,Nat,v => Nat.add(sr,v),Nat.mul(Nat.add(qr,rq),b),Nat.add(qr_b,rq_b),N.add_mul(qr,rq,b)),
    Equal.trans(Nat,mid0,mid1,mid2,Equal.cong(Nat,Nat,v => Nat.add(sr,Nat.add(qr_b,v)),rq_b,rb,N.mul_assoc(r,q,b)),
      Equal.sym(Nat,mid2,mid1,N.add_assoc(sr,qr_b,rb))))
  +finish = Equal.trans(Nat,mid2,mid3,out,
    Equal.cong(Nat,Nat,v => Nat.add(v,rb),Nat.add(sr,qr_b),Nat.add(x,rq_s),rel),
    Equal.trans(Nat,mid3,mid4,out,N.add_assoc(x,rq_s,rb),
      Equal.cong(Nat,Nat,v => Nat.add(x,v),Nat.add(rq_s,rb),Nat.mul(r,Nat.add(s,qb)),
        Equal.sym(Nat,Nat.mul(r,Nat.add(s,qb)),Nat.add(rq_s,rb),N.mul_add(r,s,qb)))))
  Equal.trans(Nat,left,mid2,out,start,finish)

def advance.exact(+r: Nat,+b: Nat,+x: Nat,+qi: Nat,+ri: Nat,+qo: Nat,+ro: Nat,+qd: Nat,+total: Nat,
  old: {pack(b,qi,ri) == total : Nat},newq: {qo == push(r,qd,qi) : Nat},newr: {pack(b,qd,ro) == push(r,x,ri) : Nat}) ->
  {pack(b,qo,ro) == push(r,x,total) : Nat}:
  +a = pack(b,qi,ri)
  +b0 = pack(b,push(r,qd,qi),ro)
  +c = push(r,x,a)
  Equal.trans(Nat,pack(b,qo,ro),b0,push(r,x,total),
    Equal.cong(Nat,Nat,q => pack(b,q,ro),qo,push(r,qd,qi),newq),
    Equal.trans(Nat,b0,c,push(r,x,total),advance(r,b,x,qi,qd,ri,ro,newr),Equal.cong(Nat,Nat,z => push(r,x,z),a,total,old)))
