import Base
import ./f64.bend as F
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-quotient-word-proof.bend as W
import ./decimal-restoring-proof.bend as Restore
import ./decimal-pack-proof.bend as Pack
import ./decimal-reader-ratio-proof.bend as Ratio
import ./round-remainder-proof.bend as Rem
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def limb_room(+base: Nat,+x: U32,word: {L.pow2(32n) == base : Nat}) -> N.lt(U32.to_nat(x),base):
  %word : N.lt(U32.to_nat(x),_)
  L.u32_to_nat_lt(x)

def push_room(+base: Nat,+a: U32,+b: U32,+word: {L.pow2(32n) == base : Nat}) -> N.lt(W.push(base,U32.to_nat(a),U32.to_nat(b)),Nat.mul(base,base)):
  Rem.rem_lt(base,U32.to_nat(a),U32.to_nat(b),base,limb_room(base,a,word),limb_room(base,b,word))

def product_positive(+a: Nat,+b: Nat,a_pos: N.lt(0n,a),b_pos: N.lt(0n,b)) -> N.lt(0n,Nat.mul(a,b)):
  +one = N.succ_le_of_lt(0n,a,a_pos)
  +le : N.le(b,Nat.mul(a,b)) = (%N.one_mul(b) : N.le(_,Nat.mul(a,b)); N.mul_le_mul_right(1n,a,b,one))
  N.lt_of_lt_of_le(0n,b,Nat.mul(a,b),b_pos,le)

def group_three(+base: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
    {W.push(base,W.push(base,W.push(base,a,b),c),d) == Nat.add(Nat.mul(a,Nat.mul(Nat.mul(base,base),base)),W.push(base,W.push(base,b,c),d)) : Nat}:
  +t = Nat.mul(Nat.mul(a,Nat.mul(base,base)),base)
  +p = W.push(base,b,c)
  +q = Nat.mul(p,base)
  +s = Nat.mul(a,Nat.mul(Nat.mul(base,base),base))
  %Equal.sym(Nat,W.push(base,W.push(base,a,b),c),Nat.add(Nat.mul(a,Nat.mul(base,base)),p),Whole.group_two(base,a,b,c)) :
    {W.push(base,_,d) == Nat.add(s,Nat.add(q,d)) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.add(Nat.mul(a,Nat.mul(base,base)),p),base),Nat.add(t,q),N.add_mul(Nat.mul(a,Nat.mul(base,base)),p,base)) :
    {Nat.add(_,d) == Nat.add(s,Nat.add(q,d)) : Nat}
  %Equal.sym(Nat,t,s,N.mul_assoc(a,Nat.mul(base,base),base)) : {Nat.add(Nat.add(_,q),d) == Nat.add(s,Nat.add(q,d)) : Nat}
  N.add_assoc(s,q,d)

def sticky_at(+a: Bool,+b: Bool,+x: Nat,+y: Nat,+base: Nat,ae: {a == Nat.is_eq(x,0n) : Bool},be: {b == Nat.is_eq(y,0n) : Bool},
    pos: N.lt(0n,base)) -> {Bool.not(Bool.and(a,b)) == Nat.is_lt(0n,W.push(base,x,y)) : Bool}:
  +u = Nat.is_eq(x,0n)
  +v = Nat.is_eq(y,0n)
  +whole = W.push(base,x,y)
  %Equal.sym(Bool,a,u,ae) : {Bool.not(Bool.and(_,b)) == Nat.is_lt(0n,whole) : Bool}
  %Equal.sym(Bool,b,v,be) : {Bool.not(Bool.and(u,_)) == Nat.is_lt(0n,whole) : Bool}
  %Pack.zero_case(u,v,x,y,base,{==},{==},pos) : {Bool.not(_) == Nat.is_lt(0n,whole) : Bool}
  Whole.nonzero(whole)

def loss_three(+base: Nat,+b: U32,+c: U32,+d: U32,+pos: N.lt(0n,base)) ->
    {Bool.not(Bool.and(U32.is_zero(b),Bool.and(U32.is_zero(c),U32.is_zero(d)))) ==
      Nat.is_lt(0n,W.push(base,W.push(base,U32.to_nat(b),U32.to_nat(c)),U32.to_nat(d))) : Bool}:
  +x = U32.to_nat(b)
  +y = U32.to_nat(c)
  +z = U32.to_nat(d)
  +lhs = Bool.not(Bool.and(U32.is_zero(b),Bool.and(U32.is_zero(c),U32.is_zero(d))))
  %Equal.sym(Nat,W.push(base,W.push(base,x,y),z),W.push(Nat.mul(base,base),x,W.push(base,y,z)),Whole.group_two(base,x,y,z)) :
    {lhs == Nat.is_lt(0n,_) : Bool}
  sticky_at(U32.is_zero(b),Bool.and(U32.is_zero(c),U32.is_zero(d)),x,W.push(base,y,z),Nat.mul(base,base),L.u32_is_eq_nat(b,0),
    Pack.zero_rank(c,d,base,pos),product_positive(base,base,pos,pos))

def drop_three(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,+word: {L.pow2(32n) == base : Nat},pos: N.lt(0n,base)) ->
    Restore.Restored(base,W.rank(F.W4{a,b,c,d},base),Nat.mul(Nat.mul(base,base),base),F.W4.drop3(F.W4{a,b,c,d})):
  +p = W.push(base,U32.to_nat(b),U32.to_nat(c))
  +r = W.push(base,p,U32.to_nat(d))
  +cap = Nat.mul(Nat.mul(base,base),base)
  +n = W.rank(F.W4{a,b,c,d},base)
  (r,((%Whole.rank1(base,a) : {W.push(cap,_,r) == n : Nat};
      Equal.sym(Nat,n,W.push(cap,U32.to_nat(a),r),group_three(base,U32.to_nat(a),U32.to_nat(b),U32.to_nat(c),U32.to_nat(d)))),
    Rem.rem_lt(base,p,U32.to_nat(d),Nat.mul(base,base),push_room(base,b,c,word),limb_room(base,d,word)),loss_three(base,b,c,d,pos)))

def loss_four(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,+pos: N.lt(0n,base)) ->
    {F.W4.nz(F.W4{a,b,c,d}) == Nat.is_lt(0n,W.rank(F.W4{a,b,c,d},base)) : Bool}:
  +x = W.push(base,U32.to_nat(a),U32.to_nat(b))
  +y = W.push(base,U32.to_nat(c),U32.to_nat(d))
  +v = W.rank(F.W4{a,b,c,d},base)
  +p = Nat.mul(base,base)
  %Equal.sym(Nat,v,W.push(p,x,y),Whole.group_two(base,x,U32.to_nat(c),U32.to_nat(d))) :
    {F.W4.nz(F.W4{a,b,c,d}) == Nat.is_lt(0n,_) : Bool}
  sticky_at(Bool.and(U32.is_zero(a),U32.is_zero(b)),Bool.and(U32.is_zero(c),U32.is_zero(d)),x,y,p,
    Pack.zero_rank(a,b,base,pos),Pack.zero_rank(c,d,base,pos),product_positive(base,base,pos,pos))

def rank_bound(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,+word: {L.pow2(32n) == base : Nat}) ->
    N.lt(W.rank(F.W4{a,b,c,d},base),Nat.mul(Nat.mul(base,base),Nat.mul(base,base))):
  +x = W.push(base,U32.to_nat(a),U32.to_nat(b))
  +y = W.push(base,U32.to_nat(c),U32.to_nat(d))
  +v = W.rank(F.W4{a,b,c,d},base)
  +p = Nat.mul(base,base)
  %Equal.sym(Nat,v,W.push(p,x,y),Whole.group_two(base,x,U32.to_nat(c),U32.to_nat(d))) : N.lt(_,Nat.mul(p,p))
  Rem.rem_lt(p,x,y,p,push_room(base,a,b,word),push_room(base,c,d,word))

def whole_zero(+base: Nat,+scale: Nat,+a: U32,+b: U32,+c: U32,+d: U32,fit: N.lt(W.rank(F.W4{a,b,c,d},base),scale),pos: N.lt(0n,base)) ->
    Restore.Restored(base,W.rank(F.W4{a,b,c,d},base),scale,(F.W4{0,0,0,0},F.W4.nz(F.W4{a,b,c,d}))):
  +n = W.rank(F.W4{a,b,c,d},base)
  (n,((%Equal.sym(Nat,W.rank(F.W4{0,0,0,0},base),0n,Ratio.zero_rank(base)) : {W.push(scale,_,n) == n : Nat}
       %Equal.sym(Nat,Nat.mul(0n,scale),0n,N.zero_mul(scale)) : {Nat.add(_,n) == n : Nat}
       {==}),fit,loss_four(base,a,b,c,d,pos)))
