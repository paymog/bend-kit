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

def mul_lt_pos_right(+x: Nat,+y: Nat,b: Nat,+less: N.lt(x,y),pos: N.lt(0n,b)) -> N.lt(Nat.mul(x,b),Nat.mul(y,b)):
  match b:
    case 0n: Empty.absurd(N.lt(Nat.mul(x,0n),Nat.mul(y,0n)),N.lt_irrefl(0n)(pos))
    case 1n+ +p:
      %Equal.sym(Nat,Nat.mul(x,1n+p),Nat.add(Nat.mul(x,p),x),N.mul_succ(x,p)) : N.lt(_,Nat.mul(y,1n+p))
      %Equal.sym(Nat,Nat.mul(y,1n+p),Nat.add(Nat.mul(y,p),y),N.mul_succ(y,p)) : N.lt(Nat.add(Nat.mul(x,p),x),_)
      +xp = Nat.mul(x,p)
      +yp = Nat.mul(y,p)
      N.lt_of_le_of_lt(Nat.add(xp,x),Nat.add(yp,x),Nat.add(yp,y),
        N.add_le_add_right(xp,yp,x,N.mul_le_mul_right(x,y,p,N.le_of_lt(x,y,less))),N.add_lt_add_left(x,y,yp,less))

def joined_quotient(+a: U32,+c: U32,+k: U32,+b: Nat,+cap: Nat,+base: {L.pow2(U32.to_nat(k)) == b : Nat},
    width: {L.pow2(32n) == cap : Nat},square: {Nat.mul(b,b) == cap : Nat},bits: N.le(U32.to_nat(k),32n),+pos: N.lt(0n,b),
    ah: N.lt(S.Qty(a),b),cl: N.lt(S.Qty(c),b)) ->
    {pair(b,S.Qty(a),S.Qty(c)) == U32.to_nat(quotient(a,c,k)) : Nat}:
  +h = U32.div(a,10)
  +l = U32.div(c,10)
  +x = S.Qty(a)
  +bound : N.lt(Nat.mul(x,b),cap) = (%square : N.lt(Nat.mul(x,b),_);
    mul_lt_pos_right(x,b,b,ah,pos))
  Join.join_nat(h,l,k,b,base,bits,pos,cl,Join.shift_exact(h,k,b,cap,base,width,bound))


type Radix<-k: U32,-b: Nat,-cap: Nat> is Data:
  Radix{base: {L.pow2(U32.to_nat(k)) == b : Nat},width: {L.pow2(32n) == cap : Nat},
        square: {Nat.mul(b,b) == cap : Nat},bits: N.le(U32.to_nat(k),32n),positive: N.lt(0n,b),large: N.le(10n,b)}

def word_limit(+b: Nat,+cap: Nat,width: {L.pow2(32n) == cap : Nat},square: {Nat.mul(b,b) == cap : Nat}) ->
    {L.pow2(32n) == Nat.mul(b,b) : Nat}:
  Equal.trans(Nat,L.pow2(32n),cap,Nat.mul(b,b),width,Equal.sym(Nat,Nat.mul(b,b),cap,square))

type Stage<-v: Nat,-q: Nat,-last: U32,-b: Nat> is Data:
  Stage{small: N.lt(S.Qty(last),b),relation: divided(v,q,S.Rem(last))}

def advance_of(+word: U32,+digit: U32,+k: U32,+b: Nat,+v: Nat,+q: Nat,
    prior: divided(v,q,S.Rem(word)),
    one: N.lt(S.Qty(remainder_join(word,digit,k)),b) &
      divided(pair(b,S.Rem(word),U32.to_nat(digit)),S.Qty(remainder_join(word,digit,k)),S.Rem(remainder_join(word,digit,k)))) ->
    Stage<pair(b,v,U32.to_nat(digit)),pair(b,q,S.Qty(remainder_join(word,digit,k))),remainder_join(word,digit,k),b>:
  (small,exact) = one
  +next = remainder_join(word,digit,k)
  Stage{small,compose(b,v,U32.to_nat(digit),q,S.Rem(word),S.Qty(next),S.Rem(next),prior,exact)}

def advance(+word: U32,+digit: U32,+k: U32,+b: Nat,+cap: Nat,+v: Nat,+q: Nat,
    env: Radix<k,b,cap>,small: N.lt(U32.to_nat(digit),b),prior: Stage<v,q,word,b>) ->
    Stage<pair(b,v,U32.to_nat(digit)),pair(b,q,S.Qty(remainder_join(word,digit,k))),remainder_join(word,digit,k),b>:
  Radix{base,width,square,bits,pos,large} = env
  Stage{prev,rel} = prior
  advance_of(word,digit,k,b,v,q,rel,S.step(U32.mod(word,10),digit,k,b,cap,base,width,square,bits,pos,large,S.rem_small(word),small))

def initial(+word: U32,+b: Nat,h: N.lt(U32.to_nat(word),b)) -> Stage<U32.to_nat(word),S.Qty(word),word,b>:
  +x = U32.to_nat(word)
  +q = Nat.div(x,10n)
  Stage{(%Equal.sym(Nat,S.Qty(word),q,S.div_exact(word)) : N.lt(_,b);
    N.lt_of_le_of_lt(q,x,b,N.div_le_self(x,10n),h)),S.divide(word)}

def first(+hi: U32,+k: U32,+b: Nat,+cap: Nat,env: Radix<k,b,cap>) ->
    Stage<Half.upper(hi,k),S.Qty(upper(hi,k)),upper(hi,k),b>:
  Radix{base,width,square,bits,pos,large} = env
  initial(upper(hi,k),b,Half.upper_lt(hi,k,b,base,word_limit(b,cap,width,square)))

def next_lower(+w: U32,+k: U32,+b: Nat,+cap: Nat,env: Radix<k,b,cap>) -> N.lt(U32.to_nat(lower(w,k)),b):
  Radix{base,width,square,bits,pos,large} = env
  Half.lower_lt(w,k,b,bits,base,pos)

def next_upper(+w: U32,+k: U32,+b: Nat,+cap: Nat,env: Radix<k,b,cap>) -> N.lt(U32.to_nat(upper(w,k)),b):
  Radix{base,width,square,bits,pos,large} = env
  Half.upper_lt(w,k,b,base,word_limit(b,cap,width,square))

def qpair(+a: U32,+x: U32,+k: U32,+b: Nat,+cap: Nat,env: Radix<k,b,cap>,
    ah: N.lt(S.Qty(a),b),xl: N.lt(S.Qty(x),b)) -> {pair(b,S.Qty(a),S.Qty(x)) == U32.to_nat(quotient(a,x,k)) : Nat}:
  Radix{base,width,square,bits,pos,large} = env
  joined_quotient(a,x,k,b,cap,base,width,square,bits,pos,ah,xl)

def split_square(+k: U32,+b: Nat,+cap: Nat,env: Radix<k,b,cap>) -> {Nat.mul(b,b) == cap : Nat}:
  Radix{base,width,square,bits,pos,large} = env
  square

def value(+hi: U32,+lo: U32,+k: U32,+b: Nat,+cap: Nat,env: Radix<k,b,cap>) ->
    {pair(b,pair(b,pair(b,Half.upper(hi,k),Half.lower(hi,k)),Half.upper(lo,k)),Half.lower(lo,k)) == number(cap,hi,lo) : Nat}:
  Radix{base,width,square,bits,pos,large} = env
  reflect(hi,lo,k,b,cap,bits,base,square)

def A(+hi: U32,+k: U32) -> U32:
  upper(hi,k)

def X(+hi: U32,+k: U32) -> U32:
  remainder_join(A(hi,k),lower(hi,k),k)

def Y(+hi: U32,+lo: U32,+k: U32) -> U32:
  remainder_join(X(hi,k),upper(lo,k),k)

def Z(+hi: U32,+lo: U32,+k: U32) -> U32:
  remainder_join(Y(hi,lo,k),lower(lo,k),k)

def QHi(+hi: U32,+k: U32) -> U32:
  quotient(A(hi,k),X(hi,k),k)

def QLo(+hi: U32,+lo: U32,+k: U32) -> U32:
  quotient(Y(hi,lo,k),Z(hi,lo,k),k)

def stage2(+hi: U32,+k: U32,+b: Nat,+cap: Nat,+env: Radix<k,b,cap>) ->
    Stage<pair(b,Half.upper(hi,k),Half.lower(hi,k)),pair(b,S.Qty(A(hi,k)),S.Qty(X(hi,k))),X(hi,k),b>:
  advance(A(hi,k),lower(hi,k),k,b,cap,Half.upper(hi,k),S.Qty(A(hi,k)),env,next_lower(hi,k,b,cap,env),first(hi,k,b,cap,env))

def stage3(+hi: U32,+lo: U32,+k: U32,+b: Nat,+cap: Nat,+env: Radix<k,b,cap>) ->
    Stage<pair(b,pair(b,Half.upper(hi,k),Half.lower(hi,k)),Half.upper(lo,k)),
      pair(b,pair(b,S.Qty(A(hi,k)),S.Qty(X(hi,k))),S.Qty(Y(hi,lo,k))),Y(hi,lo,k),b>:
  advance(X(hi,k),upper(lo,k),k,b,cap,pair(b,Half.upper(hi,k),Half.lower(hi,k)),pair(b,S.Qty(A(hi,k)),S.Qty(X(hi,k))),
    env,next_upper(lo,k,b,cap,env),stage2(hi,k,b,cap,env))

def stage4(+hi: U32,+lo: U32,+k: U32,+b: Nat,+cap: Nat,+env: Radix<k,b,cap>) ->
    Stage<pair(b,pair(b,pair(b,Half.upper(hi,k),Half.lower(hi,k)),Half.upper(lo,k)),Half.lower(lo,k)),
      pair(b,pair(b,pair(b,S.Qty(A(hi,k)),S.Qty(X(hi,k))),S.Qty(Y(hi,lo,k))),S.Qty(Z(hi,lo,k))),Z(hi,lo,k),b>:
  advance(Y(hi,lo,k),lower(lo,k),k,b,cap,pair(b,pair(b,Half.upper(hi,k),Half.lower(hi,k)),Half.upper(lo,k)),
    pair(b,pair(b,S.Qty(A(hi,k)),S.Qty(X(hi,k))),S.Qty(Y(hi,lo,k))),env,next_lower(lo,k,b,cap,env),stage3(hi,lo,k,b,cap,env))

def stage_bound(+v: Nat,+q: Nat,+word: U32,+b: Nat,h: Stage<v,q,word,b>) -> N.lt(S.Qty(word),b):
  Stage{small,relation} = h
  small

def finish(+hi: U32,+lo: U32,+k: U32,+b: Nat,+cap: Nat,+env: Radix<k,b,cap>,
    complex: Stage<pair(b,pair(b,pair(b,Half.upper(hi,k),Half.lower(hi,k)),Half.upper(lo,k)),Half.lower(lo,k)),
      pair(b,pair(b,pair(b,S.Qty(A(hi,k)),S.Qty(X(hi,k))),S.Qty(Y(hi,lo,k))),S.Qty(Z(hi,lo,k))),Z(hi,lo,k),b>) ->
    divided(number(cap,hi,lo),number(cap,QHi(hi,k),QLo(hi,lo,k)),S.Rem(Z(hi,lo,k))):
  Stage{last,rel} = complex
  +a = A(hi,k)
  +x = X(hi,k)
  +y = Y(hi,lo,k)
  +z = Z(hi,lo,k)
  +p = pair(b,Half.upper(hi,k),Half.lower(hi,k))
  +t = pair(b,p,Half.upper(lo,k))
  +qx = pair(b,S.Qty(a),S.Qty(x))
  +qy = pair(b,qx,S.Qty(y))
  +qz = pair(b,qy,S.Qty(z))
  +v = pair(b,t,Half.lower(lo,k))
  +qh = U32.to_nat(QHi(hi,k))
  +ql = U32.to_nat(QLo(hi,lo,k))
  +r = S.Rem(z)
  +eqx : {qx == qh : Nat} = qpair(a,x,k,b,cap,env,stage_bound(Half.upper(hi,k),S.Qty(a),a,b,first(hi,k,b,cap,env)),
    stage_bound(p,qx,x,b,stage2(hi,k,b,cap,env)))
  +eqz : {pair(b,S.Qty(y),S.Qty(z)) == ql : Nat} = qpair(y,z,k,b,cap,env,stage_bound(t,qy,y,b,stage3(hi,lo,k,b,cap,env)),last)
  %value(hi,lo,k,b,cap,env) : divided(_,number(cap,QHi(hi,k),QLo(hi,lo,k)),r)
  %eqx : divided(v,pair(cap,_,ql),r)
  %eqz : divided(v,pair(cap,qx,_),r)
  %group(b,cap,qx,S.Qty(y),S.Qty(z),split_square(k,b,cap,env)) : divided(v,_,r)
  rel

def Certified(+cap: Nat,+hi: U32,+lo: U32,out: U32 & U32 & U32) -> Type:
  (qh,ql,r) = out
  divided(number(cap,hi,lo),number(cap,qh,ql),U32.to_nat(r)) & N.lt(U32.to_nat(r),10n)

def exact_at(+hi: U32,+lo: U32,+k: U32,+b: Nat,+cap: Nat,+env: Radix<k,b,cap>) ->
    Certified(cap,hi,lo,(QHi(hi,k),QLo(hi,lo,k),U32.mod(Z(hi,lo,k),10))):
  (finish(hi,lo,k,b,cap,env,stage4(hi,lo,k,b,cap,env)),S.rem_small(Z(hi,lo,k)))

def exact(+hi: U32,+lo: U32,+k: U32,+b: Nat,+cap: Nat,width: {k == 16 : U32},env: Radix<k,b,cap>) ->
    Certified(cap,hi,lo,R.u64.div10(hi,lo)):
  %width : Certified(cap,hi,lo,(QHi(hi,_),QLo(hi,lo,_),U32.mod(Z(hi,lo,_),10)))
  exact_at(hi,lo,k,b,cap,env)
