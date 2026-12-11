import Base
import ./f64.bend as F
import ./decimal-quotient-word-proof.bend as W
import ./decimal-restoring-proof.bend as Restore
import ./decimal-pack-proof.bend as Pack
import ./round-remainder-proof.bend as Rem
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def leading_zero(+base: Nat,+w: Nat) -> {W.push(base,0n,w) == w : Nat}:
  %Equal.sym(Nat,Nat.mul(0n,base),0n,N.zero_mul(base)) : {Nat.add(_,w) == w : Nat}
  {==}

def rank3(+base: Nat,+a: U32,+b: U32,+c: U32) ->
    {W.rank(F.W4{0,a,b,c},base) == W.push(base,W.push(base,U32.to_nat(a),U32.to_nat(b)),U32.to_nat(c)) : Nat}:
  %Equal.sym(Nat,W.push(base,0n,U32.to_nat(a)),U32.to_nat(a),leading_zero(base,U32.to_nat(a))) :
    {W.push(base,W.push(base,_,U32.to_nat(b)),U32.to_nat(c)) == W.push(base,W.push(base,U32.to_nat(a),U32.to_nat(b)),U32.to_nat(c)) : Nat}
  {==}

def rank2(+base: Nat,+a: U32,+b: U32) -> {W.rank(F.W4{0,0,a,b},base) == W.push(base,U32.to_nat(a),U32.to_nat(b)) : Nat}:
  %rank3(base,0,a,b) : {_ == W.push(base,U32.to_nat(a),U32.to_nat(b)) : Nat}
  %Equal.sym(Nat,W.push(base,0n,U32.to_nat(a)),U32.to_nat(a),leading_zero(base,U32.to_nat(a))) :
    {W.push(base,_,U32.to_nat(b)) == W.push(base,U32.to_nat(a),U32.to_nat(b)) : Nat}
  {==}

def rank1(+base: Nat,+a: U32) -> {W.rank(F.W4{0,0,0,a},base) == U32.to_nat(a) : Nat}:
  Equal.trans(Nat,W.rank(F.W4{0,0,0,a},base),W.push(base,0n,U32.to_nat(a)),U32.to_nat(a),rank2(base,0,a),leading_zero(base,U32.to_nat(a)))

def nonzero(n: Nat) -> {Bool.not(Nat.is_eq(n,0n)) == Nat.is_lt(0n,n) : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def word_nonzero(+x: U32) -> {Bool.not(U32.is_zero(x)) == Nat.is_lt(0n,U32.to_nat(x)) : Bool}:
  %Equal.sym(Bool,U32.is_zero(x),Nat.is_eq(U32.to_nat(x),0n),L.u32_is_eq_nat(x,0)) :
    {Bool.not(_) == Nat.is_lt(0n,U32.to_nat(x)) : Bool}
  nonzero(U32.to_nat(x))

def drop_one(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,width: {L.pow2(32n) == base : Nat}) ->
    Restore.Restored(base,W.rank(F.W4{a,b,c,d},base),base,F.W4.drop1(F.W4{a,b,c,d})):
  +v = U32.to_nat(d)
  +p = W.push(base,W.push(base,U32.to_nat(a),U32.to_nat(b)),U32.to_nat(c))
  +q = W.rank(F.W4{0,a,b,c},base)
  +eq = Equal.cong(Nat,Nat,x => W.push(base,x,v),q,p,rank3(base,a,b,c))
  (v,(eq,(%width : N.lt(v,_); L.u32_to_nat_lt(d)),word_nonzero(d)))

def slide_one(+base: Nat,+b: U32,+c: U32,+d: U32) ->
    {W.rank(F.W4.slide1(F.W4{0,b,c,d}),base) == Nat.mul(W.rank(F.W4{0,b,c,d},base),base) : Nat}:
  +p = W.push(base,W.push(base,U32.to_nat(b),U32.to_nat(c)),U32.to_nat(d))
  %rank3(base,b,c,d) : {W.push(base,p,0n) == Nat.mul(_,base) : Nat}
  N.add_zero(Nat.mul(p,base))

def group_two(+base: Nat,+hi: Nat,+a: Nat,+b: Nat) ->
    {W.push(base,W.push(base,hi,a),b) == Nat.add(Nat.mul(hi,Nat.mul(base,base)),W.push(base,a,b)) : Nat}:
  +p = Nat.mul(hi,base)
  +q = Nat.mul(hi,Nat.mul(base,base))
  +r = Nat.mul(a,base)
  %Equal.sym(Nat,Nat.mul(Nat.add(p,a),base),Nat.add(Nat.mul(p,base),r),N.add_mul(p,a,base)) :
    {Nat.add(_,b) == Nat.add(q,Nat.add(r,b)) : Nat}
  %Equal.sym(Nat,Nat.mul(p,base),q,N.mul_assoc(hi,base,base)) :
    {Nat.add(Nat.add(_,r),b) == Nat.add(q,Nat.add(r,b)) : Nat}
  N.add_assoc(q,r,b)

def drop_two(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,+width: {L.pow2(32n) == base : Nat},pos: N.lt(0n,base)) ->
    Restore.Restored(base,W.rank(F.W4{a,b,c,d},base),Nat.mul(base,base),F.W4.drop2(F.W4{a,b,c,d})):
  +p = W.push(base,U32.to_nat(a),U32.to_nat(b))
  +r = W.push(base,U32.to_nat(c),U32.to_nat(d))
  +factor = Nat.mul(base,base)
  +v = W.rank(F.W4{a,b,c,d},base)
  +q = W.rank(F.W4{0,0,a,b},base)
  +sum = Nat.add(Nat.mul(p,factor),r)
  +fit_c : N.lt(U32.to_nat(c),base) = (%width : N.lt(U32.to_nat(c),_); L.u32_to_nat_lt(c))
  +fit_d : N.lt(U32.to_nat(d),base) = (%width : N.lt(U32.to_nat(d),_); L.u32_to_nat_lt(d))
  (r,(Equal.trans(Nat,Nat.add(Nat.mul(q,factor),r),sum,v,
      Equal.cong(Nat,Nat,x => Nat.add(Nat.mul(x,factor),r),q,p,rank2(base,a,b)),
      Equal.sym(Nat,v,sum,group_two(base,p,U32.to_nat(c),U32.to_nat(d)))),
    Rem.rem_lt(base,U32.to_nat(c),U32.to_nat(d),base,fit_c,fit_d),
    (%Equal.sym(Bool,Bool.and(U32.is_zero(c),U32.is_zero(d)),Nat.is_eq(r,0n),Pack.zero_rank(c,d,base,pos)) :
      {Bool.not(_) == Nat.is_lt(0n,r) : Bool}; nonzero(r))))

def shr_one(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,width: {L.pow2(32n) == base : Nat}) ->
    Restore.Restored(base,W.rank(F.W4{a,b,c,d},base),base,F.W4.shr(F.W4{a,b,c,d},32)):
  drop_one(base,a,b,c,d,width)

def shr_two(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,width: {L.pow2(32n) == base : Nat},pos: N.lt(0n,base)) ->
    Restore.Restored(base,W.rank(F.W4{a,b,c,d},base),Nat.mul(base,base),F.W4.shr(F.W4{a,b,c,d},64)):
  drop_two(base,a,b,c,d,width,pos)

def shl_one(+base: Nat,+b: U32,+c: U32,+d: U32) ->
    {W.rank(F.W4.shl(F.W4{0,b,c,d},32),base) == Nat.mul(W.rank(F.W4{0,b,c,d},base),base) : Nat}:
  slide_one(base,b,c,d)
