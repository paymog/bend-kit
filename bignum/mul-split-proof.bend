import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./digit-proof.bend as D
import bend-mathlib@0.8.0.0/nat.bend as N

def place(+r: Nat,k: Nat) -> Nat:
  match k:
    case 0n: 1n
    case 1n+j: Nat.mul(r,place(r,j))

def zeros(+r: Nat,k: Nat,+xs: M.Limbs) -> {M.value(r,B.Mag.zeros(k,xs)) == Nat.mul(place(r,k),M.value(r,xs)) : Nat}:
  match k:
    case 0n: Equal.sym(Nat,Nat.mul(1n,M.value(r,xs)),M.value(r,xs),N.one_mul(M.value(r,xs)))
    case 1n+ +j:
      +a = M.value(r,B.Mag.zeros(j,xs))
      +b = Nat.mul(place(r,j),M.value(r,xs))
      +target = Nat.mul(Nat.mul(r,place(r,j)),M.value(r,xs))
      Equal.trans(Nat,Nat.add(0n,Nat.mul(r,a)),Nat.mul(r,a),target,N.zero_add(Nat.mul(r,a)),
        Equal.trans(Nat,Nat.mul(r,a),Nat.mul(r,b),target,
          Equal.cong(Nat,Nat,v => Nat.mul(r,v),a,b,zeros(r,j,xs)),
          Equal.sym(Nat,target,Nat.mul(r,b),N.mul_assoc(r,place(r,j),M.value(r,xs)))))

def shift(+r: Nat,+k: Nat,+xs: M.Limbs) -> {M.value(r,B.Mag.shift(xs,k)) == Nat.mul(place(r,k),M.value(r,xs)) : Nat}:
  match xs:
    case Nil{}: Equal.sym(Nat,Nat.mul(place(r,k),0n),0n,N.mul_zero(place(r,k)))
    case h <> t: zeros(r,k,h <> t)

def zeros.digits(+base: U32,k: Nat,+xs: M.Limbs,+z: N.lt(0n,U32.to_nat(base)),h: M.digits(base,xs)) -> M.digits(base,B.Mag.zeros(k,xs)):
  match k:
    case 0n: h
    case 1n+p: (z,zeros.digits(base,p,xs,z,h))

def shift.digits(+base: U32,+k: Nat,+xs: M.Limbs,z: N.lt(0n,U32.to_nat(base)),h: M.digits(base,xs)) -> M.digits(base,B.Mag.shift(xs,k)):
  match xs:
    case Nil{}: Unit{}
    case x <> t: zeros.digits(base,k,x <> t,z,h)

def take.digits(+base: U32,k: Nat,+xs: M.Limbs,h: M.digits(base,xs)) -> M.digits(base,List.take(&2,U32,xs,k)):
  match k xs:
    case 0n Nil{}: Unit{}
    case 0n x <> t: Unit{}
    case 1n+p Nil{}: Unit{}
    case 1n+p x <> t:
      (xd,td) = h
      (xd,take.digits(base,p,t,td))

def drop.digits(+base: U32,k: Nat,+xs: M.Limbs,h: M.digits(base,xs)) -> M.digits(base,List.drop(&2,U32,xs,k)):
  match k xs:
    case 0n Nil{}: h
    case 0n x <> t: h
    case 1n+p Nil{}: Unit{}
    case 1n+p x <> t:
      (xd,td) = h
      drop.digits(base,p,t,td)

def low.digits(+base: U32,+k: Nat,+xs: M.Limbs,h: M.digits(base,xs)) -> M.digits(base,B.Mag.lo(xs,k)):
  D.norm(base,List.take(&2,U32,xs,k),take.digits(base,k,xs,h))

def split.fold(+r: Nat,+f: Nat,+x: Nat,+a: Nat,+b: Nat,+t: Nat,e: {t == Nat.add(a,Nat.mul(f,b)) : Nat}) ->
  {Nat.add(x,Nat.mul(r,t)) == Nat.add(Nat.add(x,Nat.mul(r,a)),Nat.mul(Nat.mul(r,f),b)) : Nat}:
  +ra = Nat.mul(r,a)
  +rb = Nat.mul(r,Nat.mul(f,b))
  +rb0 = Nat.mul(Nat.mul(r,f),b)
  %Equal.sym(Nat,t,Nat.add(a,Nat.mul(f,b)),e) : {Nat.add(x,Nat.mul(r,_)) == Nat.add(Nat.add(x,ra),rb0) : Nat}
  %Equal.sym(Nat,Nat.mul(r,Nat.add(a,Nat.mul(f,b))),Nat.add(ra,rb),N.mul_add(r,a,Nat.mul(f,b))) : {Nat.add(x,_) == Nat.add(Nat.add(x,ra),rb0) : Nat}
  %Equal.sym(Nat,rb0,rb,N.mul_assoc(r,f,b)) : {Nat.add(x,Nat.add(ra,rb)) == Nat.add(Nat.add(x,ra),_) : Nat}
  Equal.sym(Nat,Nat.add(Nat.add(x,ra),rb),Nat.add(x,Nat.add(ra,rb)),N.add_assoc(x,ra,rb))

def split.zero(+r: Nat,+n: Nat) -> {n == Nat.add(0n,Nat.mul(place(r,0n),n)) : Nat}:
  Equal.sym(Nat,Nat.add(0n,Nat.mul(1n,n)),n,
    Equal.trans(Nat,Nat.add(0n,Nat.mul(1n,n)),Nat.mul(1n,n),n,N.zero_add(Nat.mul(1n,n)),N.one_mul(n)))

def split.nil(+r: Nat,+k: Nat) -> {0n == Nat.add(0n,Nat.mul(place(r,k),0n)) : Nat}:
  Equal.sym(Nat,Nat.add(0n,Nat.mul(place(r,k),0n)),0n,
    Equal.trans(Nat,Nat.add(0n,Nat.mul(place(r,k),0n)),Nat.mul(place(r,k),0n),0n,N.zero_add(Nat.mul(place(r,k),0n)),N.mul_zero(place(r,k))))

def split(+r: Nat,+k: Nat,+xs: M.Limbs) ->
  {M.value(r,xs) == Nat.add(M.value(r,List.take(&2,U32,xs,k)),Nat.mul(place(r,k),M.value(r,List.drop(&2,U32,xs,k)))) : Nat}:
  match k xs:
    case 0n Nil{}: {==}
    case 0n +x <> +t: split.zero(r,M.value(r,x <> t))
    case 1n+p Nil{}: split.nil(r,1n+p)
    case 1n+ +p +x <> +t:
      split.fold(r,place(r,p),U32.to_nat(x),M.value(r,List.take(&2,U32,t,p)),M.value(r,List.drop(&2,U32,t,p)),M.value(r,t),split(r,p,t))

def split.lo(+r: Nat,+k: Nat,+xs: M.Limbs) ->
  {M.value(r,xs) == Nat.add(M.value(r,B.Mag.lo(xs,k)),Nat.mul(place(r,k),M.value(r,List.drop(&2,U32,xs,k)))) : Nat}:
  +a = M.value(r,List.take(&2,U32,xs,k))
  +l = M.value(r,B.Mag.lo(xs,k))
  +h = Nat.mul(place(r,k),M.value(r,List.drop(&2,U32,xs,k)))
  Equal.trans(Nat,M.value(r,xs),Nat.add(a,h),Nat.add(l,h),split(r,k,xs),
    Equal.cong(Nat,Nat,v => Nat.add(v,h),a,l,Equal.sym(Nat,l,a,M.norm(r,List.take(&2,U32,xs,k)))))
