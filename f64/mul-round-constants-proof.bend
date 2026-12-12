import Base
import ./f64.bend as F
import ./mul-dispatch-proof.bend as Dispatch
import ./mul-exponent-proof.bend as Exp
import ./round-unit-add-proof.bend as U
import ./trunc-direction-proof.bend as D
import ./decimal-limb-proof.bend as Big
import ./decimal-fast-rational-ledger-proof.bend as Algebra
import ./decimal-midpoint-transfer-proof.bend as Sums
import ./decimal-reader-repack-proof.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def add_known(+a: U32,+b: U32,+sum: U32,+base: Nat,+word: {L.pow2(32n) == base : Nat},
    high_a: {U32.is_le(a,6142) == True{} : Bool},high_b: {U32.is_le(b,6142) == True{} : Bool},native: {U32.add(a,b) == sum : U32}) ->
    {Nat.add(U32.to_nat(a),U32.to_nat(b)) == U32.to_nat(sum) : Nat}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +m = U32.to_nat(6142)
  +total = Nat.add(x,y)
  +boundary = Nat.add(m,m)
  +le = Exp.sum_upper(x,y,Exp.literal_le(a,6142,high_a),Exp.literal_le(b,6142,high_b))
  +fit = N.lt_of_le_of_lt(total,boundary,base,le,Exp.pow_room(base,word))
  +rank = L.u32_add_nat(a,b,Big.below_word(total,base,word,fit))
  Equal.trans(Nat,total,U32.to_nat(U32.add(a,b)),U32.to_nat(sum),Equal.sym(Nat,U32.to_nat(U32.add(a,b)),total,rank),
    Equal.cong(U32,Nat,U32.to_nat,U32.add(a,b),sum,native))

def add_ranks(+a: U32,+b: U32,+sum: U32,+x: Nat,+y: Nat,+base: Nat,word: {L.pow2(32n) == base : Nat},
    xe: {x == U32.to_nat(a) : Nat},ye: {y == U32.to_nat(b) : Nat},
    a_fit: {U32.is_le(a,6142) == True{} : Bool},b_fit: {U32.is_le(b,6142) == True{} : Bool},
    bits: {U32.add(a,b) == sum : U32}) -> {Nat.add(x,y) == U32.to_nat(sum) : Nat}:
  +u = U32.to_nat(a)
  +v = U32.to_nat(b)
  Equal.trans(Nat,Nat.add(x,y),Nat.add(u,v),U32.to_nat(sum),Sums.sum_cong(x,y,u,v,xe,ye),
    add_known(a,b,sum,base,word,a_fit,b_fit,bits))

def pair_swap(+a: Nat,+b: Nat,+c: Nat,+d: Nat) -> {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}:
  +u = Nat.add(Nat.add(a,b),Nat.add(c,d))
  +v = Nat.add(a,Nat.add(b,Nat.add(c,d)))
  +w = Nat.add(a,Nat.add(c,Nat.add(b,d)))
  +z = Nat.add(Nat.add(a,c),Nat.add(b,d))
  Equal.trans(Nat,u,v,z,N.add_assoc(a,b,Nat.add(c,d)),
    Equal.trans(Nat,v,w,z,Equal.cong(Nat,Nat,t => Nat.add(a,t),Nat.add(b,Nat.add(c,d)),Nat.add(c,Nat.add(b,d)),Algebra.swap_sum(b,c,d)),
      Equal.sym(Nat,z,w,N.add_assoc(a,c,Nat.add(b,d)))))
def stitch_at(+p: Nat,+b: Nat,+h: Nat,+i: Nat,+g: Nat,+s: Nat,
    parts: {Nat.add(h,i) == Nat.add(p,p) : Nat},gap: {Nat.add(b,h) == g : Nat},cut: {Nat.add(b,i) == s : Nat}) ->
    {Nat.add(Nat.add(p,p),Nat.add(b,b)) == Nat.add(g,s) : Nat}:
  +x = Nat.add(p,p)
  +y = Nat.add(b,b)
  +u = Nat.add(b,h)
  +v = Nat.add(b,i)
  +w = Nat.add(h,i)
  Equal.trans(Nat,Nat.add(x,y),Nat.add(y,x),Nat.add(g,s),N.add_comm(x,y),
    Equal.trans(Nat,Nat.add(y,x),Nat.add(y,w),Nat.add(g,s),Equal.cong(Nat,Nat,t => Nat.add(y,t),x,w,Equal.sym(Nat,w,x,parts)),
      Equal.trans(Nat,Nat.add(y,w),Nat.add(u,v),Nat.add(g,s),Equal.sym(Nat,Nat.add(u,v),Nat.add(y,w),pair_swap(b,h,b,i)),Sums.sum_cong(u,v,g,s,gap,cut))))

def stitch(+base: Nat,+word: {L.pow2(32n) == base : Nat}) ->
    {Nat.add(Nat.add(U32.to_nat(1075),U32.to_nat(1075)),Nat.add(U32.to_nat(4096),U32.to_nat(4096))) ==
      Nat.add(U32.to_nat(5223),U32.to_nat(5119)) : Nat}:
  +a = Nat.add(U32.to_nat(1127),U32.to_nat(1023))
  +p = Nat.add(U32.to_nat(1075),U32.to_nat(1075))
  +v = U32.to_nat(2150)
  +left = add_known(1127,1023,2150,base,word,{==},{==},{==})
  +right = add_known(1075,1075,2150,base,word,{==},{==},{==})
  stitch_at(U32.to_nat(1075),U32.to_nat(4096),U32.to_nat(1127),U32.to_nat(1023),U32.to_nat(5223),U32.to_nat(5119),
    Equal.trans(Nat,a,v,p,left,Equal.sym(Nat,p,v,right)),
    add_known(4096,1127,5223,base,word,{==},{==},{==}),add_known(4096,1023,5119,base,word,{==},{==},{==}))

def xor01(a: Bool,b: Bool) -> {U32.xor(F.u01(a),F.u01(b)) == F.u01(Bool.xor(a,b)) : U32}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def sign(+a: U32,+b: U32) -> {Dispatch.sign(a,b) == F.u01(Bool.xor(D.neg(a),D.neg(b))) : U32}:
  +x = Bits.sign(a)
  +y = Bits.sign(b)
  +u = F.u01(D.neg(a))
  +v = F.u01(D.neg(b))
  Equal.trans(U32,Dispatch.sign(a,b),U32.xor(u,y),F.u01(Bool.xor(D.neg(a),D.neg(b))),
    Equal.cong(U32,U32,t => U32.xor(t,y),x,u,U.sign(a)),
    Equal.trans(U32,U32.xor(u,y),U32.xor(u,v),F.u01(Bool.xor(D.neg(a),D.neg(b))),
      Equal.cong(U32,U32,t => U32.xor(u,t),y,v,U.sign(b)),xor01(D.neg(a),D.neg(b))))
