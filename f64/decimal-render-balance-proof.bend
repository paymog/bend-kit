import Base
import ./decimal-positive-cut-proof.bend as Cut
import bend-mathlib@0.8.0.0/nat.bend as N

def balance_at(+p: Nat,+q: Nat,+a: Nat,+b: Nat,+k: Nat,+bias: Nat,
    printer: {Nat.add(q,bias) == Nat.add(p,k) : Nat},reader: {Nat.add(a,bias) == Nat.add(b,k) : Nat}) ->
    {Nat.add(p,a) == Nat.add(b,q) : Nat}:
  +pa = Nat.add(p,a)
  +bq = Nat.add(b,q)
  +bk = Nat.add(b,k)
  +pk = Nat.add(p,k)
  +pb = Nat.add(p,b)
  +bp = Nat.add(b,p)
  +center = Nat.add(b,pk)
  +out = Nat.add(bq,bias)
  +left : {Nat.add(pa,bias) == center : Nat} =
    (%Equal.sym(Nat,Nat.add(pa,bias),Nat.add(p,Nat.add(a,bias)),N.add_assoc(p,a,bias)) : {_ == center : Nat};
     %Equal.sym(Nat,Nat.add(a,bias),bk,reader) : {Nat.add(p,_) == center : Nat};
     Equal.trans(Nat,Nat.add(p,bk),Nat.add(pb,k),center,Equal.sym(Nat,Nat.add(pb,k),Nat.add(p,bk),N.add_assoc(p,b,k)),
       Equal.trans(Nat,Nat.add(pb,k),Nat.add(bp,k),center,Equal.cong(Nat,Nat,x => Nat.add(x,k),pb,bp,N.add_comm(p,b)),N.add_assoc(b,p,k))))
  +right : {center == out : Nat} = Equal.trans(Nat,center,Nat.add(b,Nat.add(q,bias)),out,
    Equal.cong(Nat,Nat,x => Nat.add(b,x),pk,Nat.add(q,bias),Equal.sym(Nat,Nat.add(q,bias),pk,printer)),
    Equal.sym(Nat,out,Nat.add(b,Nat.add(q,bias)),N.add_assoc(b,q,bias)))
  Cut.cancel_length(pa,bq,bias,out,Equal.trans(Nat,Nat.add(pa,bias),center,out,left,right),{==})

def power(+n: Nat) -> Nat: Nat.pow(10n,n)

def power_add(a: Nat,+b: Nat) -> {power(Nat.add(a,b)) == Nat.mul(power(a),power(b)) : Nat}:
  match a:
    case 0n: Equal.sym(Nat,Nat.mul(1n,power(b)),power(b),N.one_mul(power(b)))
    case 1n+ +p:
      +x = power(p)
      +y = power(b)
      Equal.trans(Nat,Nat.mul(10n,power(Nat.add(p,b))),Nat.mul(10n,Nat.mul(x,y)),Nat.mul(Nat.mul(10n,x),y),
        Equal.cong(Nat,Nat,t => Nat.mul(10n,t),power(Nat.add(p,b)),Nat.mul(x,y),power_add(p,b)),
        Equal.sym(Nat,Nat.mul(Nat.mul(10n,x),y),Nat.mul(10n,Nat.mul(x,y)),N.mul_assoc(10n,x,y)))

def times(+value: Nat,+a: Nat,+b: Nat) ->
    {Nat.mul(Nat.mul(value,power(a)),power(b)) == Nat.mul(value,power(Nat.add(a,b))) : Nat}:
  +x = power(a)
  +y = power(b)
  Equal.trans(Nat,Nat.mul(Nat.mul(value,x),y),Nat.mul(value,Nat.mul(x,y)),Nat.mul(value,power(Nat.add(a,b))),
    N.mul_assoc(value,x,y),Equal.cong(Nat,Nat,z => Nat.mul(value,z),Nat.mul(x,y),power(Nat.add(a,b)),
      Equal.sym(Nat,power(Nat.add(a,b)),Nat.mul(x,y),power_add(a,b))))

def product(+value: Nat,+z: Nat,+a: Nat,+p: Nat,+len: Nat) ->
    {Nat.mul(Nat.mul(Nat.mul(value,power(z)),power(a)),Nat.mul(power(p),power(len))) ==
      Nat.mul(value,power(Nat.add(p,Nat.add(Nat.add(z,a),len)))) : Nat}:
  +n = Nat.add(z,a)
  +r = Nat.mul(value,power(n))
  +s = Nat.mul(power(p),power(len))
  +l = Nat.add(p,len)
  +v = Nat.add(n,l)
  +w = Nat.add(p,Nat.add(n,len))
  +rank : {v == w : Nat} = Equal.trans(Nat,v,Nat.add(Nat.add(n,p),len),w,
    Equal.sym(Nat,Nat.add(Nat.add(n,p),len),v,N.add_assoc(n,p,len)),
    Equal.trans(Nat,Nat.add(Nat.add(n,p),len),Nat.add(Nat.add(p,n),len),w,
      Equal.cong(Nat,Nat,x => Nat.add(x,len),Nat.add(n,p),Nat.add(p,n),N.add_comm(n,p)),N.add_assoc(p,n,len)))
  +first = Equal.cong(Nat,Nat,x => Nat.mul(x,s),Nat.mul(Nat.mul(value,power(z)),power(a)),r,times(value,z,a))
  +second = Equal.cong(Nat,Nat,x => Nat.mul(r,x),s,power(l),Equal.sym(Nat,power(l),s,power_add(p,len)))
  Equal.trans(Nat,Nat.mul(Nat.mul(Nat.mul(value,power(z)),power(a)),s),Nat.mul(r,s),Nat.mul(value,power(w)),first,
    Equal.trans(Nat,Nat.mul(r,s),Nat.mul(r,power(l)),Nat.mul(value,power(w)),second,
      Equal.trans(Nat,Nat.mul(r,power(l)),Nat.mul(value,power(v)),Nat.mul(value,power(w)),times(value,n,l),
        Equal.cong(Nat,Nat,x => Nat.mul(value,power(x)),v,w,rank))))

def exact(+value: Nat,+z: Nat,+a: Nat,+b: Nat,+p: Nat,+q: Nat,+len: Nat,+k: Nat,+bias: Nat,
    printer: {Nat.add(q,bias) == Nat.add(p,k) : Nat},
    reader: {Nat.add(Nat.add(Nat.add(z,a),len),bias) == Nat.add(b,k) : Nat}) ->
    {Nat.mul(Nat.mul(Nat.mul(value,power(z)),power(a)),Nat.mul(power(p),power(len))) ==
      Nat.mul(Nat.mul(value,power(q)),power(b)) : Nat}:
  +r = Nat.add(Nat.add(z,a),len)
  +l = Nat.add(p,r)
  +t = Nat.add(b,q)
  +s = Nat.add(q,b)
  +x = Nat.mul(Nat.mul(Nat.mul(value,power(z)),power(a)),Nat.mul(power(p),power(len)))
  +y = Nat.mul(Nat.mul(value,power(q)),power(b))
  +exp = Equal.trans(Nat,l,t,s,balance_at(p,q,r,b,k,bias,printer,reader),N.add_comm(b,q))
  Equal.trans(Nat,x,Nat.mul(value,power(l)),y,product(value,z,a,p,len),
    Equal.trans(Nat,Nat.mul(value,power(l)),Nat.mul(value,power(s)),y,
      Equal.cong(Nat,Nat,j => Nat.mul(value,power(j)),l,s,exp),
      Equal.sym(Nat,y,Nat.mul(value,power(s)),times(value,q,b))))
