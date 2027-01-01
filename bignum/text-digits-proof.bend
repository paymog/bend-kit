import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./add-limbs-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def offset.cancel(+o: U32,+d: U32,+top: Nat,e: {top == L.pow2(32n) : Nat},
  h: N.lt(Nat.add(U32.to_nat(o),U32.to_nat(d)),top)) -> {U32.sub(U32.add(o,d),o) == d : U32}:
  +x = U32.to_nat(o)
  +y = U32.to_nat(d)
  +s = U32.add(o,d)
  +r = U32.sub(s,o)
  +sum = Nat.add(x,y)
  +exact = A.plus.exact(o,d,top,e,h)
  +ok : N.le(x,U32.to_nat(s)) = (%Equal.sym(Nat,U32.to_nat(s),sum,exact) : N.le(x,_); N.le_add_right(x,y))
  L.u32_to_nat_inj(r,d,N.add_left_cancel(x,U32.to_nat(r),y,L.u32_sub_prefix(s,o,sum,ok,exact)))

def code_room(+d: U32,+top: Nat,lim: N.le(58n,top),h: N.lt(U32.to_nat(d),10n)) ->
  N.lt(Nat.add(U32.to_nat(48),U32.to_nat(d)),top):
  N.lt_of_lt_of_le(Nat.add(48n,U32.to_nat(d)),58n,top,N.add_lt_add_left(U32.to_nat(d),10n,48n,h),lim)

def digit(+d: U32,+top: Nat,e: {top == L.pow2(32n) : Nat},lim: N.le(58n,top),h: N.lt(U32.to_nat(d),10n)) ->
  {U32.sub(U32.add(48,d),48) == d : U32}:
  offset.cancel(48,d,top,e,code_room(d,top,lim,h))

def step(+d: U32,+s: String,+acc: M.Limbs,+e: {U32.sub(U32.add(48,d),48) == d : U32},h: {U32.is_lt(d,10) == True{} : Bool}) ->
  {B.Mag.digits(SCon{B.Mag.dig(d),s},True{},acc) == B.Mag.digits(s,True{},d <> acc) : Bool & M.Limbs}:
  +code = U32.sub(U32.add(48,d),48)
  x = B.Mag.digits(s,U32.is_lt(code,10),code <> acc)
  y = B.Mag.digits(s,U32.is_lt(d,10),code <> acc)
  z = B.Mag.digits(s,True{},code <> acc)
  out = B.Mag.digits(s,True{},d <> acc)
  Equal.trans(Bool & M.Limbs,x,y,out,
    Equal.cong(U32,Bool & M.Limbs,n => B.Mag.digits(s,U32.is_lt(n,10),code <> acc),code,d,e),
    Equal.trans(Bool & M.Limbs,y,z,out,
      Equal.cong(Bool,Bool & M.Limbs,ok => B.Mag.digits(s,ok,code <> acc),U32.is_lt(d,10),True{},h),
      Equal.cong(U32,Bool & M.Limbs,n => B.Mag.digits(s,True{},n <> acc),code,d,e)))

def one(+d: U32,+s: String,+acc: M.Limbs,+top: Nat,e: {top == L.pow2(32n) : Nat},lim: N.le(58n,top),+h: N.lt(U32.to_nat(d),10n)) ->
  {B.Mag.digits(SCon{B.Mag.dig(d),s},True{},acc) == B.Mag.digits(s,True{},d <> acc) : Bool & M.Limbs}:
  parsed : {U32.sub(U32.add(48,d),48) == d : U32} = digit(d,top,e,lim,h)
  allowed : {U32.is_lt(d,10) == True{} : Bool} =
    Equal.trans(Bool,U32.is_lt(d,10),Nat.is_lt(U32.to_nat(d),10n),True{},L.u32_is_lt_nat(d,10),h)
  step(d,s,acc,parsed,allowed)

def render(ds: M.Limbs,s: String) -> String:
  match ds:
    case Nil{}: s
    case d <> t: SCon{B.Mag.dig(d),render(t,s)}

def collect(ds: M.Limbs,acc: M.Limbs) -> M.Limbs:
  match ds:
    case Nil{}: acc
    case d <> t: collect(t,d <> acc)

def scan(+ds: M.Limbs,+s: String,+acc: M.Limbs,+top: Nat,
  +e: {top == L.pow2(32n) : Nat},+lim: N.le(58n,top),valid: M.digits(10,ds)) ->
  {B.Mag.digits(render(ds,s),True{},acc) == B.Mag.digits(s,True{},collect(ds,acc)) : Bool & M.Limbs}:
  match ds:
    case Nil{}: {==}
    case +d <> +t:
      (hd,ht) = valid
      Equal.trans(Bool & M.Limbs,B.Mag.digits(render(d <> t,s),True{},acc),
        B.Mag.digits(render(t,s),True{},d <> acc),B.Mag.digits(s,True{},collect(t,d <> acc)),
        one(d,render(t,s),acc,top,e,lim,hd),scan(t,s,d <> acc,top,e,lim,ht))
