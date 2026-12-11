import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./add-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def plus.exact(+a: U32,+b: U32,+top: Nat,cap: {top == L.pow2(32n) : Nat},room: N.lt(Nat.add(U32.to_nat(a),U32.to_nat(b)),top)) ->
  {U32.to_nat(U32.add(a,b)) == Nat.add(U32.to_nat(a),U32.to_nat(b)) : Nat}:
  L.u32_add_nat(a,b,(%cap : N.lt(Nat.add(U32.to_nat(a),U32.to_nat(b)),_); room))

def below.sum(+x: Nat,+y: Nat,+a: Nat,+b: Nat,hx: N.lt(x,a),hy: N.lt(y,b)) -> N.lt(Nat.add(x,y),Nat.add(a,b)):
  N.lt_trans(Nat.add(x,y),Nat.add(a,y),Nat.add(a,b),N.add_lt_add_right(x,a,y,hx),N.add_lt_add_left(y,b,a,hy))

def swap_last(+a: Nat,+b: Nat,+c: Nat) -> {Nat.add(Nat.add(a,b),c) == Nat.add(Nat.add(a,c),b) : Nat}:
  %Equal.sym(Nat,Nat.add(Nat.add(a,b),c),Nat.add(a,Nat.add(b,c)),N.add_assoc(a,b,c)) : {_ == Nat.add(Nat.add(a,c),b) : Nat}
  %Equal.sym(Nat,Nat.add(b,c),Nat.add(c,b),N.add_comm(b,c)) : {Nat.add(a,_) == Nat.add(Nat.add(a,c),b) : Nat}
  Equal.sym(Nat,Nat.add(Nat.add(a,c),b),Nat.add(a,Nat.add(c,b)),N.add_assoc(a,c,b))

def add.fold(+radix: Nat,+digit: Nat,+q: Nat,+word: Nat,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+c: Nat,
  dec: {Nat.add(digit,Nat.mul(radix,q)) == word : Nat}, num: {word == Nat.add(Nat.add(x,y),c) : Nat}) ->
  {Nat.add(digit,Nat.mul(radix,Nat.add(Nat.add(a,b),q))) == Nat.add(Nat.add(Nat.add(x,Nat.mul(radix,a)),Nat.add(y,Nat.mul(radix,b))),c) : Nat}:
  +tails = Nat.mul(radix,Nat.add(a,b))
  +w = Nat.add(Nat.add(x,y),c)
  %Equal.sym(Nat,Nat.add(digit,Nat.mul(radix,Nat.add(Nat.add(a,b),q))),Nat.add(word,tails),A.fold_step(radix,q,digit,word,Nat.add(a,b),dec)) : {_ == Nat.add(Nat.add(Nat.add(x,Nat.mul(radix,a)),Nat.add(y,Nat.mul(radix,b))),c) : Nat}
  %Equal.sym(Nat,word,w,num) : {Nat.add(_,tails) == Nat.add(Nat.add(Nat.add(x,Nat.mul(radix,a)),Nat.add(y,Nat.mul(radix,b))),c) : Nat}
  %Equal.sym(Nat,tails,Nat.add(Nat.mul(radix,a),Nat.mul(radix,b)),N.mul_add(radix,a,b)) : {Nat.add(w,_) == Nat.add(Nat.add(Nat.add(x,Nat.mul(radix,a)),Nat.add(y,Nat.mul(radix,b))),c) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(Nat.add(x,Nat.mul(radix,a)),Nat.add(y,Nat.mul(radix,b))),c),Nat.add(Nat.add(Nat.add(x,y),Nat.add(Nat.mul(radix,a),Nat.mul(radix,b))),c),
    Equal.cong(Nat,Nat,v => Nat.add(v,c),Nat.add(Nat.add(x,Nat.mul(radix,a)),Nat.add(y,Nat.mul(radix,b))),Nat.add(Nat.add(x,y),Nat.add(Nat.mul(radix,a),Nat.mul(radix,b))),A.mix(x,Nat.mul(radix,a),y,Nat.mul(radix,b)))) :
    {Nat.add(w,Nat.add(Nat.mul(radix,a),Nat.mul(radix,b))) == _ : Nat}
  swap_last(Nat.add(x,y),c,Nat.add(Nat.mul(radix,a),Nat.mul(radix,b)))

def inc.keep(+b: Nat,+xs: M.Limbs,+c: U32,e: {U32.is_zero(c) == True{} : Bool}) ->
  {M.value(b,B.Mag.inc(xs,True{},c)) == Nat.add(M.value(b,xs),U32.to_nat(c)) : Nat}:
  match xs:
    case Nil{}: Equal.sym(Nat,U32.to_nat(c),0n,M.zero.eq(c,e))
    case x <> t:
      +v = M.value(b,x <> t)
      %Equal.sym(Nat,U32.to_nat(c),0n,M.zero.eq(c,e)) : {v == Nat.add(v,_) : Nat}
      Equal.sym(Nat,Nat.add(v,0n),v,N.add_zero(v))

def div.small(+word: U32,+base: U32,+cap: Nat,+positive: N.lt(0n,U32.to_nat(base)),
  h: N.lt(U32.to_nat(word),Nat.mul(cap,U32.to_nat(base)))) ->
  N.lt(U32.to_nat(U32.div(word,base)),cap):
  +b = U32.to_nat(base)
  +n = U32.to_nat(word)
  +q = Nat.div(n,b)
  %Equal.sym(Nat,U32.to_nat(U32.div(word,base)),q,L.u32_div_nat(word,base,positive)) : N.lt(_,cap)
  N.lt_of_mul_lt_mul_right(q,cap,b,
    N.lt_of_le_of_lt(Nat.mul(q,b),n,Nat.mul(cap,b),N.div_mul_le_self(n,b),h))

def carry_bound(+word: U32,+radix: Nat,+e: {U32.to_nat(10000) == radix : Nat},+pos: N.lt(0n,U32.to_nat(10000)),
  h: N.lt(U32.to_nat(word),Nat.mul(2n,radix))) -> N.lt(U32.to_nat(U32.div(word,10000)),2n):
  div.small(word,10000,2n,pos,(%e : N.lt(U32.to_nat(word),Nat.mul(2n,_)); h))

def inc.fold(+b: Nat,+d: Nat,+q: Nat,+w: Nat,+tail: Nat,+x: Nat,+c: Nat,
  dec: {Nat.add(d,Nat.mul(b,q)) == w : Nat},sum: {w == Nat.add(x,c) : Nat}) ->
  {Nat.add(d,Nat.mul(b,Nat.add(tail,q))) == Nat.add(Nat.add(x,Nat.mul(b,tail)),c) : Nat}:
  +t = Nat.mul(b,tail)
  %Equal.sym(Nat,Nat.add(d,Nat.mul(b,Nat.add(tail,q))),Nat.add(w,t),A.fold_step(b,q,d,w,tail,dec)) : {_ == Nat.add(Nat.add(x,t),c) : Nat}
  %Equal.sym(Nat,w,Nat.add(x,c),sum) : {Nat.add(_,t) == Nat.add(Nat.add(x,t),c) : Nat}
  swap_last(x,c,t)
