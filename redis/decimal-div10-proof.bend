import Base
import ./pure.bend as R
import ./decimal-limb-proof.bend as Half
import ./decimal-join-proof.bend as Join
import ./decimal-step-proof.bend as S
import ../bits/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def pair(+b: Nat,+hi: Nat,+lo: Nat) -> Nat:
  Nat.add(Nat.mul(hi,b),lo)

def number(+cap: Nat,+hi: U32,+lo: U32) -> Nat:
  pair(cap,U32.to_nat(hi),U32.to_nat(lo))

def divided(+n: Nat,+q: Nat,+r: Nat) -> Data:
  {pair(10n,q,r) == n : Nat}

def compose(+b: Nat,+prefix: Nat,+digit: Nat,+q: Nat,+r: Nat,+next: Nat,+carry: Nat,
    prior: divided(prefix,q,r),one: divided(pair(b,r,digit),next,carry)) -> divided(pair(b,prefix,digit),pair(b,q,next),carry):
  +t = Nat.mul(q,10n)
  +a = Nat.mul(t,b)
  +c = Nat.mul(next,10n)
  +br = Nat.mul(r,b)
  %prior : {pair(10n,pair(b,q,next),carry) == pair(b,_,digit) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.add(t,r),b),Nat.add(a,br),N.add_mul(t,r,b)) : {pair(10n,pair(b,q,next),carry) == Nat.add(_,digit) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(a,br),digit),Nat.add(a,Nat.add(br,digit)),N.add_assoc(a,br,digit)) :
    {pair(10n,pair(b,q,next),carry) == _ : Nat}
  %one : {pair(10n,pair(b,q,next),carry) == Nat.add(a,_) : Nat}
  %N.add_assoc(a,c,carry) : {pair(10n,pair(b,q,next),carry) == _ : Nat}
  %Equal.sym(Nat,a,Nat.mul(q,Nat.mul(10n,b)),N.mul_assoc(q,10n,b)) :
    {pair(10n,pair(b,q,next),carry) == Nat.add(Nat.add(_,c),carry) : Nat}
  %N.mul_comm(b,10n) : {pair(10n,pair(b,q,next),carry) == Nat.add(Nat.add(Nat.mul(q,_),c),carry) : Nat}
  %N.mul_assoc(q,b,10n) : {pair(10n,pair(b,q,next),carry) == Nat.add(Nat.add(_,c),carry) : Nat}
  %N.add_mul(Nat.mul(q,b),next,10n) : {pair(10n,pair(b,q,next),carry) == Nat.add(_,carry) : Nat}
  {==}

def group(+b: Nat,+cap: Nat,+x: Nat,+y: Nat,+z: Nat,square: {Nat.mul(b,b) == cap : Nat}) ->
    {pair(b,pair(b,x,y),z) == pair(cap,x,pair(b,y,z)) : Nat}:
  %square : {pair(b,pair(b,x,y),z) == pair(_,x,pair(b,y,z)) : Nat}
  %N.mul_assoc(x,b,b) :
    {pair(b,pair(b,x,y),z) == Nat.add(_,pair(b,y,z)) : Nat}
  %N.add_assoc(Nat.mul(Nat.mul(x,b),b),Nat.mul(y,b),z) : {pair(b,pair(b,x,y),z) == _ : Nat}
  %N.add_mul(Nat.mul(x,b),y,b) : {pair(b,pair(b,x,y),z) == Nat.add(_,z) : Nat}
  {==}

def reflect(+hi: U32,+lo: U32,+k: U32,+b: Nat,+cap: Nat,+bits: N.le(U32.to_nat(k),32n),+base: {L.pow2(U32.to_nat(k)) == b : Nat},
    square: {Nat.mul(b,b) == cap : Nat}) ->
    {pair(b,pair(b,pair(b,Half.upper(hi,k),Half.lower(hi,k)),Half.upper(lo,k)),Half.lower(lo,k)) == number(cap,hi,lo) : Nat}:
  +h = pair(b,Half.upper(hi,k),Half.lower(hi,k))
  +l = pair(b,Half.upper(lo,k),Half.lower(lo,k))
  %Half.split(hi,k,b,bits,base) : {pair(b,pair(b,h,Half.upper(lo,k)),Half.lower(lo,k)) == pair(cap,_,U32.to_nat(lo)) : Nat}
  %Half.split(lo,k,b,bits,base) : {pair(b,pair(b,h,Half.upper(lo,k)),Half.lower(lo,k)) == pair(cap,h,_) : Nat}
  group(b,cap,h,Half.upper(lo,k),Half.lower(lo,k),square)

def lower(+w: U32,+k: U32) -> U32:
  U32.and(w,Bits.mask(k))

def upper(+w: U32,+k: U32) -> U32:
  U32.shrn(w,U32.to_nat(k))

def quotient(+a: U32,+b: U32,+k: U32) -> U32:
  Join.join(U32.div(a,10),U32.div(b,10),k)

def remainder_join(+word: U32,+digit: U32,+k: U32) -> U32:
  Join.join(U32.mod(word,10),digit,k)

def sub_lt(b: Nat,pos: N.lt(0n,b)) -> N.lt(Nat.sub(b,1n),b):
  match b:
    case 0n: Empty.absurd(N.lt(Nat.sub(0n,1n),0n),N.lt_irrefl(0n)(pos))
    case 1n+ +p:
      %N.sub_zero_sym(p) : N.lt(_,1n+p)
      N.lt_succ_self(p)

def joined_quotient(+a: U32,+c: U32,+k: U32,+b: Nat,+cap: Nat,+base: {L.pow2(U32.to_nat(k)) == b : Nat},
    width: {L.pow2(32n) == cap : Nat},square: {Nat.mul(b,b) == cap : Nat},bits: N.le(U32.to_nat(k),32n),+pos: N.lt(0n,b),
    ah: N.lt(S.Qty(a),b),cl: N.lt(S.Qty(c),b)) ->
    {pair(b,S.Qty(a),S.Qty(c)) == U32.to_nat(quotient(a,c,k)) : Nat}:
  +h = U32.div(a,10)
  +l = U32.div(c,10)
  +x = S.Qty(a)
  +bound : N.lt(Nat.mul(x,b),cap) = (%square : N.lt(Nat.mul(x,b),_);
    N.mul_lt_mul_of_lt_of_lt(x,Nat.sub(b,1n),b,b,ah,sub_lt(b,pos)))
  Join.join_nat(h,l,k,b,base,bits,pos,cl,Join.shift_exact(h,k,b,cap,base,width,bound))

