import Base
import ./decimal-reader-rational-scale-proof.bend as Products
import ./decimal-render-balance-proof.bend as Dec
import ./decimal-limb-proof.bend as Big
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def decimal(+coef: Nat,+i: Nat,+down: Nat,+up: Nat,+center: Nat,
    same: {Nat.add(i,down) == Nat.add(up,center) : Nat}) ->
    {Nat.mul(Nat.mul(coef,Dec.power(i)),Dec.power(down)) == Nat.mul(Nat.mul(coef,Dec.power(up)),Dec.power(center)) : Nat}:
  +a = Dec.power(i)
  +b = Dec.power(down)
  +c = Dec.power(up)
  +d = Dec.power(center)
  +l = Nat.add(i,down)
  +r = Nat.add(up,center)
  +p = Nat.mul(a,b)
  +q = Nat.mul(c,d)
  +balance = Equal.trans(Nat,p,Dec.power(l),q,Equal.sym(Nat,Dec.power(l),p,Dec.power_add(i,down)),
    Equal.trans(Nat,Dec.power(l),Dec.power(r),q,Equal.cong(Nat,Nat,t => Dec.power(t),l,r,same),Dec.power_add(up,center)))
  Equal.trans(Nat,Nat.mul(Nat.mul(coef,a),b),Nat.mul(coef,p),Nat.mul(Nat.mul(coef,c),d),N.mul_assoc(coef,a,b),
    Equal.trans(Nat,Nat.mul(coef,p),Nat.mul(coef,q),Nat.mul(Nat.mul(coef,c),d),Equal.cong(Nat,Nat,t => Nat.mul(coef,t),p,q,balance),
      Equal.sym(Nat,Nat.mul(Nat.mul(coef,c),d),Nat.mul(coef,q),N.mul_assoc(coef,c,d))))

def reorder(+C: Nat,+den: Nat,+S: Nat,+bias: Nat,+j: Nat,+up: Nat,
    +key: {Nat.mul(j,up) == bias : Nat}) ->
    {Nat.mul(Nat.mul(C,den),Nat.mul(j,Nat.mul(S,up))) == Nat.mul(Nat.mul(C,Nat.mul(S,bias)),den) : Nat}:
  +x = Nat.mul(C,den)
  +y = Nat.mul(S,Nat.mul(j,up))
  +z = Nat.mul(S,bias)
  +lift : {Nat.mul(j,Nat.mul(S,up)) == z : Nat} = Equal.trans(Nat,Nat.mul(j,Nat.mul(S,up)),y,z,
    Equal.trans(Nat,Nat.mul(j,Nat.mul(S,up)),Nat.mul(Nat.mul(j,S),up),y,
      Equal.sym(Nat,Nat.mul(Nat.mul(j,S),up),Nat.mul(j,Nat.mul(S,up)),N.mul_assoc(j,S,up)),
      Equal.trans(Nat,Nat.mul(Nat.mul(j,S),up),Nat.mul(Nat.mul(S,j),up),y,
        Equal.cong(Nat,Nat,t => Nat.mul(t,up),Nat.mul(j,S),Nat.mul(S,j),N.mul_comm(j,S)),N.mul_assoc(S,j,up))),
    Equal.cong(Nat,Nat,t => Nat.mul(S,t),Nat.mul(j,up),bias,key))
  Equal.trans(Nat,Nat.mul(x,Nat.mul(j,Nat.mul(S,up))),Nat.mul(x,z),Nat.mul(Nat.mul(C,z),den),
    Equal.cong(Nat,Nat,v => Nat.mul(x,v),Nat.mul(j,Nat.mul(S,up)),z,lift),Big.product_order(C,den,z))

def value(+coef: Nat,+p: Nat,+key: Nat,+C: Nat,+D: Nat,+T: Nat,+S: Nat,+lift: Nat,+bias: Nat,
    decimal: {Nat.mul(Nat.mul(coef,p),D) == Nat.mul(C,T) : Nat},binary: {Nat.mul(key,lift) == bias : Nat}) ->
    {Nat.mul(Nat.mul(coef,Nat.mul(p,key)),Nat.mul(D,Nat.mul(S,lift))) == Nat.mul(Nat.mul(C,Nat.mul(S,bias)),T) : Nat}:
  +a = Nat.mul(coef,p)
  +b = Nat.mul(S,lift)
  +z = Nat.mul(Nat.mul(C,Nat.mul(S,bias)),T)
  +m = Nat.mul(Nat.mul(a,key),Nat.mul(D,b))
  +v = Nat.mul(Nat.mul(a,D),Nat.mul(key,b))
  +w = Nat.mul(Nat.mul(C,T),Nat.mul(key,b))
  Equal.trans(Nat,Nat.mul(Nat.mul(coef,Nat.mul(p,key)),Nat.mul(D,b)),m,z,
    Equal.cong(Nat,Nat,t => Nat.mul(t,Nat.mul(D,b)),Nat.mul(coef,Nat.mul(p,key)),Nat.mul(a,key),
      Equal.sym(Nat,Nat.mul(a,key),Nat.mul(coef,Nat.mul(p,key)),N.mul_assoc(coef,p,key))),
    Equal.trans(Nat,m,v,z,Products.pair_product(a,key,D,b),
      Equal.trans(Nat,v,w,z,Equal.cong(Nat,Nat,t => Nat.mul(t,Nat.mul(key,b)),Nat.mul(a,D),Nat.mul(C,T),decimal),reorder(C,T,S,bias,key,lift,binary))))

def stride(+block: Nat,+pow: Nat,+D: Nat,+T: Nat,+S: Nat,+lift: Nat,+e: Nat,
    binary: {Nat.mul(Nat.mul(block,pow),lift) == e : Nat}) ->
    {Nat.mul(Nat.mul(block,Nat.mul(pow,T)),Nat.mul(D,Nat.mul(S,lift))) == Nat.mul(Nat.mul(D,Nat.mul(S,e)),T) : Nat}:
  +a = Nat.mul(block,pow)
  +b = Nat.mul(S,lift)
  +c = Nat.mul(D,b)
  +out = Nat.mul(Nat.mul(D,Nat.mul(S,e)),T)
  +mid = Nat.mul(Nat.mul(a,T),c)
  +alt = Nat.mul(Nat.mul(T,a),c)
  +l = Nat.mul(Nat.mul(T,D),Nat.mul(a,b))
  Equal.trans(Nat,Nat.mul(Nat.mul(block,Nat.mul(pow,T)),c),mid,out,
    Equal.cong(Nat,Nat,v => Nat.mul(v,c),Nat.mul(block,Nat.mul(pow,T)),Nat.mul(a,T),
      Equal.sym(Nat,Nat.mul(a,T),Nat.mul(block,Nat.mul(pow,T)),N.mul_assoc(block,pow,T))),
    Equal.trans(Nat,mid,alt,out,Equal.cong(Nat,Nat,v => Nat.mul(v,c),Nat.mul(a,T),Nat.mul(T,a),N.mul_comm(a,T)),
      Equal.trans(Nat,alt,l,out,Products.pair_product(T,a,D,b),
        Equal.trans(Nat,l,Nat.mul(Nat.mul(D,T),Nat.mul(a,b)),out,
          Equal.cong(Nat,Nat,v => Nat.mul(v,Nat.mul(a,b)),Nat.mul(T,D),Nat.mul(D,T),N.mul_comm(T,D)),reorder(D,T,S,e,a,lift,binary)))))

def binary_stride(+word: Nat,+exp: Nat,+lift: Nat,+native: Nat,
    index: {Nat.add(Nat.add(word,exp),lift) == native : Nat}) ->
    {Nat.mul(Nat.mul(L.pow2(word),L.pow2(exp)),L.pow2(lift)) == L.pow2(native) : Nat}:
  +v = L.pow2(Nat.add(word,exp))
  +w = L.pow2(lift)
  Equal.trans(Nat,Nat.mul(Nat.mul(L.pow2(word),L.pow2(exp)),w),Nat.mul(v,w),L.pow2(native),
    Equal.cong(Nat,Nat,t => Nat.mul(t,w),Nat.mul(L.pow2(word),L.pow2(exp)),v,Equal.sym(Nat,v,Nat.mul(L.pow2(word),L.pow2(exp)),Field.pow2_add(word,exp))),
    Equal.trans(Nat,Nat.mul(v,w),L.pow2(Nat.add(Nat.add(word,exp),lift)),L.pow2(native),
      Equal.sym(Nat,L.pow2(Nat.add(Nat.add(word,exp),lift)),Nat.mul(v,w),Field.pow2_add(Nat.add(word,exp),lift)),
      Equal.cong(Nat,Nat,t => L.pow2(t),Nat.add(Nat.add(word,exp),lift),native,index)))
