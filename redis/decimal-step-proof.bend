import Base
import ./decimal-join-proof.bend as Join
import ./decimal-limb-proof.bend as Half
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Qty(+w: U32) -> Nat:
  U32.to_nat(U32.div(w,10))

def Rem(+w: U32) -> Nat:
  U32.to_nat(U32.mod(w,10))

def div_exact(+w: U32) -> {Qty(w) == Nat.div(U32.to_nat(w),10n) : Nat}:
  L.u32_div_nat(w,10,{==})

def rem_exact(+w: U32) -> {Rem(w) == Nat.mod(U32.to_nat(w),10n) : Nat}:
  L.u32_mod_nat(w,10,{==})

def rem_small(+w: U32) -> N.lt(Rem(w),10n):
  %Equal.sym(Nat,Rem(w),Nat.mod(U32.to_nat(w),10n),rem_exact(w)) : N.lt(_,10n)
  N.mod_lt(U32.to_nat(w),9n)

def divide(+w: U32) -> {Nat.add(Nat.mul(Qty(w),10n),Rem(w)) == U32.to_nat(w) : Nat}:
  %Equal.sym(Nat,Qty(w),Nat.div(U32.to_nat(w),10n),div_exact(w)) : {Nat.add(Nat.mul(_,10n),Rem(w)) == U32.to_nat(w) : Nat}
  %Equal.sym(Nat,Rem(w),Nat.mod(U32.to_nat(w),10n),rem_exact(w)) : {Nat.add(Nat.mul(Nat.div(U32.to_nat(w),10n),10n),_) == U32.to_nat(w) : Nat}
  %N.mul_comm(10n,Nat.div(U32.to_nat(w),10n)) : {Nat.add(_,Nat.mod(U32.to_nat(w),10n)) == U32.to_nat(w) : Nat}
  N.div_add_mod(U32.to_nat(w),10n)

def join_room(+carry: Nat,+digit: Nat,+b: Nat,high: N.lt(carry,10n),low: N.lt(digit,b)) ->
    N.lt(Nat.add(Nat.mul(carry,b),digit),Nat.mul(10n,b)):
  +v = Nat.mul(carry,b)
  N.lt_of_lt_of_le(Nat.add(v,digit),Nat.add(v,b),Nat.mul(10n,b),N.add_lt_add_left(digit,b,v,low),
    (%N.succ_mul(carry,b) : N.le(_,Nat.mul(10n,b));
      N.mul_le_mul_right(1n+carry,10n,b,N.succ_le_of_lt(carry,10n,high))))

def word_room(+carry: Nat,+digit: Nat,+b: Nat,+cap: Nat,square: {Nat.mul(b,b) == cap : Nat},large: N.le(10n,b),
    limit: N.lt(Nat.add(Nat.mul(carry,b),digit),Nat.mul(10n,b))) -> N.lt(Nat.mul(carry,b),cap):
  %square : N.lt(Nat.mul(carry,b),_)
  +x = Nat.mul(carry,b)
  +y = Nat.add(x,digit)
  +z = Nat.mul(10n,b)
  N.lt_of_le_of_lt(x,y,Nat.mul(b,b),N.le_add_right(x,digit),
    N.lt_of_lt_of_le(y,z,Nat.mul(b,b),limit,N.mul_le_mul_right(10n,b,b,large)))

def under(+w: U32,+b: Nat,room: N.lt(U32.to_nat(w),Nat.mul(10n,b))) -> N.lt(Qty(w),b):
  %Equal.sym(Nat,Qty(w),Nat.div(U32.to_nat(w),10n),div_exact(w)) : N.lt(_,b)
  +a = U32.to_nat(w)
  +q = Nat.div(a,10n)
  +lim : N.lt(a,Nat.mul(b,10n)) = (%N.mul_comm(10n,b) : N.lt(a,_); room)
  N.lt_of_mul_lt_mul_right(q,b,10n,N.lt_of_le_of_lt(Nat.mul(q,10n),a,Nat.mul(b,10n),N.div_mul_le_self(a,10n),lim))

def step(+c: U32,+d: U32,+k: U32,+b: Nat,+cap: Nat,+base: {L.pow2(U32.to_nat(k)) == b : Nat},
    width: {L.pow2(32n) == cap : Nat},square: {Nat.mul(b,b) == cap : Nat},bits: N.le(U32.to_nat(k),32n),
    +pos: N.lt(0n,b),large: N.le(10n,b),high: N.lt(U32.to_nat(c),10n),+low: N.lt(U32.to_nat(d),b)) ->
    N.lt(Qty(Join.join(c,d,k)),b) &
    {Nat.add(Nat.mul(Qty(Join.join(c,d,k)),10n),Rem(Join.join(c,d,k))) == Nat.add(Nat.mul(U32.to_nat(c),b),U32.to_nat(d)) : Nat}:
  +w = Join.join(c,d,k)
  +v = Nat.add(Nat.mul(U32.to_nat(c),b),U32.to_nat(d))
  +lim = join_room(U32.to_nat(c),U32.to_nat(d),b,high,low)
  +eq = Join.join_nat(c,d,k,b,base,bits,pos,low,
    Join.shift_exact(c,k,b,cap,base,width,word_room(U32.to_nat(c),U32.to_nat(d),b,cap,square,large,lim)))
  (under(w,b,(%eq : N.lt(_,Nat.mul(10n,b)); lim)),
    Equal.trans(Nat,Nat.add(Nat.mul(Qty(w),10n),Rem(w)),U32.to_nat(w),v,divide(w),Equal.sym(Nat,v,U32.to_nat(w),eq)))
