import Base
import ./f64.bend as F
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def lt(+x: U32,+y: U32,e: {U32.is_lt(x,y) == True{} : Bool}) -> N.lt(U32.to_nat(x),U32.to_nat(y)):
  %L.u32_is_lt_nat(x,y) : {_ == True{} : Bool}
  e

def le(+x: U32,+y: U32,e: {U32.is_lt(x,y) == False{} : Bool}) -> N.le(U32.to_nat(y),U32.to_nat(x)):
  N.le_of_not_lt(U32.to_nat(x),U32.to_nat(y),(%L.u32_is_lt_nat(x,y) : {_ == False{} : Bool}; e))

def digit(borrow: Bool,+base: Nat,+x: U32,+y: U32,+word: {L.pow2(32n) == base : Nat},gate: {U32.is_lt(x,y) == borrow : Bool}) ->
    {Nat.add(U32.to_nat(x),Nat.mul(U32.to_nat(F.u01(borrow)),base)) == Nat.add(U32.to_nat(y),U32.to_nat(U32.sub(x,y))) : Nat}:
  match borrow:
    case False{}:
      +a = U32.to_nat(x)
      +b = U32.to_nat(y)
      +z = U32.to_nat(U32.sub(x,y))
      +fit = le(x,y,gate)
      +v = Nat.sub(a,b)
      +r = Equal.trans(Nat,Nat.add(v,b),Nat.add(b,v),Nat.add(b,z),N.add_comm(v,b),
        Equal.cong(Nat,Nat,t => Nat.add(b,t),v,z,Equal.sym(Nat,z,v,L.u32_sub_nat(x,y,fit))))
      Equal.trans(Nat,Nat.add(a,0n),a,Nat.add(b,z),N.add_zero(a),
        Equal.trans(Nat,a,Nat.add(v,b),Nat.add(b,z),Equal.sym(Nat,Nat.add(v,b),a,N.sub_add_cancel(a,b,fit)),r))
    case True{}:
      +a = U32.to_nat(x)
      +b = U32.to_nat(y)
      +z = U32.to_nat(U32.sub(x,y))
      +top = Nat.add(a,base)
      +room = N.le_trans(b,base,top,N.le_of_lt(b,base,(%word : N.lt(b,_); L.u32_to_nat_lt(y))),N.le_add_left(base,a))
      +rank : {z == Nat.sub(top,b) : Nat} = (%word : {z == Nat.sub(Nat.add(a,_),b) : Nat}; L.u32_sub_wrap(x,y,lt(x,y,gate)))
      +v = Nat.sub(top,b)
      Equal.trans(Nat,Nat.add(a,Nat.mul(1n,base)),top,Nat.add(b,z),
        Equal.cong(Nat,Nat,t => Nat.add(a,t),Nat.mul(1n,base),base,N.one_mul(base)),
        Equal.trans(Nat,top,Nat.add(v,b),Nat.add(b,z),Equal.sym(Nat,Nat.add(v,b),top,N.sub_add_cancel(top,b,room)),
          Equal.trans(Nat,Nat.add(v,b),Nat.add(b,v),Nat.add(b,z),N.add_comm(v,b),
            Equal.cong(Nat,Nat,t => Nat.add(b,t),v,z,Equal.sym(Nat,z,v,rank)))))

def combine(+x: Nat,+y: Nat,+br: Nat,+z: Nat,+b: Nat,+c: Nat,+w: Nat,
    p: {Nat.add(x,b) == Nat.add(y,z) : Nat},q: {Nat.add(z,c) == Nat.add(br,w) : Nat}) ->
    {Nat.add(x,Nat.add(b,c)) == Nat.add(Nat.add(y,br),w) : Nat}:
  +left = Nat.add(x,Nat.add(b,c))
  +mid = Nat.add(Nat.add(x,b),c)
  +p1 = Nat.add(Nat.add(y,z),c)
  +p2 = Nat.add(y,Nat.add(z,c))
  +p3 = Nat.add(y,Nat.add(br,w))
  +right = Nat.add(Nat.add(y,br),w)
  Equal.trans(Nat,left,mid,right,Equal.sym(Nat,mid,left,N.add_assoc(x,b,c)),
    Equal.trans(Nat,mid,p1,right,Equal.cong(Nat,Nat,t => Nat.add(t,c),Nat.add(x,b),Nat.add(y,z),p),
      Equal.trans(Nat,p1,p2,right,N.add_assoc(y,z,c),
        Equal.trans(Nat,p2,p3,right,Equal.cong(Nat,Nat,t => Nat.add(y,t),Nat.add(z,c),Nat.add(br,w),q),
          Equal.sym(Nat,right,p3,N.add_assoc(y,br,w))))))

def wrapped_pos(+x: Nat,+y: Nat,z: Nat,+base: Nat,fit: N.lt(y,base),p: {Nat.add(x,base) == Nat.add(y,z) : Nat}) -> N.lt(0n,z):
  match z:
    case 0n:
      +big = Nat.add(x,base)
      +lt = N.lt_of_lt_of_le(y,base,big,fit,N.le_add_left(base,x))
      +eq = Equal.trans(Nat,big,Nat.add(y,0n),y,p,N.add_zero(y))
      Empty.absurd(N.lt(0n,0n),N.lt_irrefl(y)((%eq : N.lt(y,_); lt)))
    case 1n+ k: {==}

def double_borrow(+base: Nat,+x: U32,+y: U32,+br: U32,+z: U32,word: {L.pow2(32n) == base : Nat},bit: N.le(U32.to_nat(br),1n),
    q: {U32.is_lt(z,br) == True{} : Bool},p: {Nat.add(U32.to_nat(x),base) == Nat.add(U32.to_nat(y),U32.to_nat(z)) : Nat}) -> Empty:
  +n = U32.to_nat(z)
  +fit = wrapped_pos(U32.to_nat(x),U32.to_nat(y),n,base,(%word : N.lt(U32.to_nat(y),_); L.u32_to_nat_lt(y)),p)
  +small = N.lt_of_lt_of_le(n,U32.to_nat(br),1n,lt(z,br,q),bit)
  N.lt_irrefl(1n)(N.lt_of_le_of_lt(1n,n,1n,N.succ_le_of_lt(0n,n,fit),small))

def amount(first: Bool,second: Bool,+base: Nat,+x: U32,+y: U32,+br: U32,+z: U32,+v: Nat,
    +word: {L.pow2(32n) == base : Nat},bit: N.le(U32.to_nat(br),1n),q: {U32.is_lt(z,br) == second : Bool},
    p: {Nat.add(U32.to_nat(x),Nat.mul(U32.to_nat(F.u01(first)),base)) == Nat.add(U32.to_nat(y),U32.to_nat(z)) : Nat},
    d: {Nat.add(U32.to_nat(z),Nat.mul(U32.to_nat(F.u01(second)),base)) == Nat.add(U32.to_nat(br),v) : Nat}) ->
    {Nat.add(U32.to_nat(x),Nat.mul(U32.to_nat(F.u01(Bool.or(first,second))),base)) == Nat.add(Nat.add(U32.to_nat(y),U32.to_nat(br)),v) : Nat}:
  match first second:
    case False{} False{}: combine(U32.to_nat(x),U32.to_nat(y),U32.to_nat(br),U32.to_nat(z),0n,0n,v,p,d)
    case False{} True{}: combine(U32.to_nat(x),U32.to_nat(y),U32.to_nat(br),U32.to_nat(z),0n,Nat.mul(1n,base),v,p,d)
    case True{} False{}:
      +a = U32.to_nat(x)
      +b = U32.to_nat(y)
      +k = U32.to_nat(br)
      +m = U32.to_nat(z)
      +u = Nat.mul(1n,base)
      +w = Nat.add(u,0n)
      Equal.trans(Nat,Nat.add(a,u),Nat.add(a,w),Nat.add(Nat.add(b,k),v),
        Equal.cong(Nat,Nat,t => Nat.add(a,t),u,w,Equal.sym(Nat,w,u,N.add_zero(u))),combine(a,b,k,m,u,0n,v,p,d))
    case True{} True{}:
      +a = U32.to_nat(x)
      +b = U32.to_nat(y)
      +k = U32.to_nat(br)
      +m = U32.to_nat(z)
      Empty.absurd({Nat.add(a,Nat.mul(1n,base)) == Nat.add(Nat.add(b,k),v) : Nat},
        double_borrow(base,x,y,br,z,word,bit,q,(%N.one_mul(base) : {Nat.add(a,_) == Nat.add(b,m) : Nat}; p)))

type Diff<-base: Nat,-x: Nat,-y: Nat,-k: Nat,-out: F.Limb> is Data:
  Diff{digit: U32,borrow: U32,same: {out == F.Limb{digit,borrow} : F.Limb},bit: N.le(U32.to_nat(borrow),1n),
    balance: {Nat.add(x,Nat.mul(U32.to_nat(borrow),base)) == Nat.add(Nat.add(y,k),U32.to_nat(digit)) : Nat}}

def bit(b: Bool) -> N.le(U32.to_nat(F.u01(b)),1n):
  match b:
    case True{}: {==}
    case False{}: {==}

def exact(+base: Nat,+x: U32,+y: U32,+br: U32,+word: {L.pow2(32n) == base : Nat},room: N.le(U32.to_nat(br),1n)) ->
    Diff<base,U32.to_nat(x),U32.to_nat(y),U32.to_nat(br),F.Limb.sub(x,y,br)>:
  +z = U32.sub(x,y)
  +p = U32.is_lt(x,y)
  +q = U32.is_lt(z,br)
  +choose = Bool.or(p,q)
  Diff{U32.sub(z,br),F.u01(choose),{==},bit(choose),
    amount(p,q,base,x,y,br,z,U32.to_nat(U32.sub(z,br)),word,room,{==},digit(p,base,x,y,word,{==}),digit(q,base,z,br,word,{==}))}
