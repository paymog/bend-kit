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

def carry_bound(+word: U32,+base: U32,+radix: Nat,e: {U32.to_nat(base) == radix : Nat},pos: N.lt(0n,U32.to_nat(base)),
  h: N.lt(U32.to_nat(word),Nat.mul(2n,radix))) -> N.lt(U32.to_nat(U32.div(word,base)),2n):
  +b = U32.to_nat(base)
  +same = Equal.cong(Nat,Nat,x => Nat.mul(2n,x),b,radix,e)
  div.small(word,base,2n,pos,(%Equal.sym(Nat,Nat.mul(2n,b),Nat.mul(2n,radix),same) : N.lt(U32.to_nat(word),_); h))

def inc.fold(+b: Nat,+d: Nat,+q: Nat,+w: Nat,+tail: Nat,+x: Nat,+c: Nat,
  dec: {Nat.add(d,Nat.mul(b,q)) == w : Nat},sum: {w == Nat.add(x,c) : Nat}) ->
  {Nat.add(d,Nat.mul(b,Nat.add(tail,q))) == Nat.add(Nat.add(x,Nat.mul(b,tail)),c) : Nat}:
  +t = Nat.mul(b,tail)
  %Equal.sym(Nat,Nat.add(d,Nat.mul(b,Nat.add(tail,q))),Nat.add(w,t),A.fold_step(b,q,d,w,tail,dec)) : {_ == Nat.add(Nat.add(x,t),c) : Nat}
  %Equal.sym(Nat,w,Nat.add(x,c),sum) : {Nat.add(_,t) == Nat.add(Nat.add(x,t),c) : Nat}
  swap_last(x,c,t)

def digit_nat(+radix: Nat,+x: U32,h: N.lt(U32.to_nat(x),U32.to_nat(10000)),e: {U32.to_nat(10000) == radix : Nat}) ->
  N.lt(U32.to_nat(x),radix):
  %e : N.lt(U32.to_nat(x),_)
  h

def twice(+b: Nat) -> {Nat.mul(2n,b) == Nat.add(b,b) : Nat}:
  Equal.cong(Nat,Nat,v => Nat.add(b,v),Nat.add(b,0n),b,N.add_zero(b))

def add_one(+x: Nat) -> {Nat.add(x,1n) == 1n+x : Nat}:
  Equal.trans(Nat,Nat.add(x,1n),1n+Nat.add(x,0n),1n+x,N.add_succ(x,0n),
    Equal.cong(Nat,Nat,n => 1n+n,Nat.add(x,0n),x,N.add_zero(x)))

def add.pos(+a: Nat,+b: Nat,h: N.lt(0n,b)) -> N.lt(a,Nat.add(a,b)):
  %N.add_zero(a) : N.lt(_,Nat.add(a,b))
  N.add_lt_add_left(0n,b,a,h)

def step_bound(+x: Nat,+y: Nat,+b: Nat,+dx: N.lt(x,b),dy: N.lt(y,2n)) ->
  N.lt(Nat.add(x,y),Nat.mul(2n,b)):
  +p = Nat.add(x,1n)
  +py = N.le_of_lt_succ(y,1n,dy)
  +be = N.succ_le_of_lt(x,b,dx)
  +p_le : N.le(p,b) = (%Equal.sym(Nat,p,1n+x,add_one(x)) : N.le(_,b); be)
  +w = Nat.add(x,y)
  +pos = N.lt_of_le_of_lt(0n,x,b,N.zero_le(x),dx)
  %Equal.sym(Nat,Nat.mul(2n,b),Nat.add(b,b),twice(b)) : N.lt(w,_)
  N.lt_of_le_of_lt(w,b,Nat.add(b,b),
    N.le_trans(w,p,b,N.add_le_add_left(y,1n,x,py),p_le),
    add.pos(b,b,pos))

def inc.step(+radix: Nat,+x: U32,+c: U32,+t: M.Limbs,
  eq: {M.value(radix,B.Mag.inc(t,U32.is_zero(U32.div(U32.add(x,c),10000)),U32.div(U32.add(x,c),10000))) ==
      Nat.add(M.value(radix,t),U32.to_nat(U32.div(U32.add(x,c),10000))) : Nat},
  peel: {Nat.add(U32.to_nat(U32.mod(U32.add(x,c),10000)),Nat.mul(radix,U32.to_nat(U32.div(U32.add(x,c),10000)))) == U32.to_nat(U32.add(x,c)) : Nat},
  sum: {U32.to_nat(U32.add(x,c)) == Nat.add(U32.to_nat(x),U32.to_nat(c)) : Nat}) ->
  {M.value(radix,B.Mag.inc(x <> t,False{},c)) == Nat.add(M.value(radix,x <> t),U32.to_nat(c)) : Nat}:
  +v = U32.add(x,c)
  +d = U32.to_nat(U32.mod(v,10000))
  +q = U32.div(v,10000)
  +higher = M.value(radix,t)
  %Equal.sym(Nat,M.value(radix,B.Mag.inc(t,U32.is_zero(q),q)),Nat.add(higher,U32.to_nat(q)),eq) :
    {Nat.add(d,Nat.mul(radix,_)) == Nat.add(M.value(radix,x <> t),U32.to_nat(c)) : Nat}
  inc.fold(radix,d,U32.to_nat(q),U32.to_nat(v),higher,U32.to_nat(x),U32.to_nat(c),peel,sum)

def word_bound(+x: U32,+c: U32,+radix: Nat,
  e: {U32.to_nat(U32.add(x,c)) == Nat.add(U32.to_nat(x),U32.to_nat(c)) : Nat},
  small: N.lt(Nat.add(U32.to_nat(x),U32.to_nat(c)),Nat.mul(2n,radix))) ->
  N.lt(U32.to_nat(U32.add(x,c)),Nat.mul(2n,radix)):
  %Equal.sym(Nat,U32.to_nat(U32.add(x,c)),Nat.add(U32.to_nat(x),U32.to_nat(c)),e) : N.lt(_,Nat.mul(2n,radix))
  small

def inc(+radix: Nat,+top: Nat,+radix_eq: {U32.to_nat(10000) == radix : Nat},+cap: {top == L.pow2(32n) : Nat},
  +fit: N.le(Nat.mul(2n,radix),top),+pos: N.lt(0n,U32.to_nat(10000)),
  +xs: M.Limbs,stop: Bool,+c: U32,dc: N.lt(U32.to_nat(c),2n),flag: {U32.is_zero(c) == stop : Bool},
  digits: M.digits(10000,xs)) ->
  {M.value(radix,B.Mag.inc(xs,stop,c)) == Nat.add(M.value(radix,xs),U32.to_nat(c)) : Nat}:
  match xs stop:
    case s True{}: inc.keep(radix,s,c,flag)
    case Nil{} False{}: M.lone(False{},radix,c,flag)
    case +x <> +t False{}:
      (dx,ds) = digits
      +sum = U32.add(x,c)
      +q = U32.div(sum,10000)
      +small = step_bound(U32.to_nat(x),U32.to_nat(c),radix,digit_nat(radix,x,dx,radix_eq),dc)
      +sum_eq = plus.exact(x,c,top,cap,N.lt_of_lt_of_le(Nat.add(U32.to_nat(x),U32.to_nat(c)),Nat.mul(2n,radix),top,small,fit))
      inc.step(radix,x,c,t,
        inc(radix,top,radix_eq,cap,fit,pos,t,U32.is_zero(q),q,carry_bound(sum,10000,radix,radix_eq,pos,word_bound(x,c,radix,sum_eq,small)),{==},ds),
        A.peel(sum,10000,radix,radix_eq,pos),sum_eq)

def word.lt(+w: U32,+n: Nat,+bound: Nat,e: {U32.to_nat(w) == n : Nat},h: N.lt(n,bound)) -> N.lt(U32.to_nat(w),bound):
  %Equal.sym(Nat,U32.to_nat(w),n,e) : N.lt(_,bound)
  h

def le.rewrite(+x: Nat,+y: Nat,+b: Nat,e: {x == y : Nat},h: N.le(x,b)) -> N.le(y,b):
  %e : N.le(_,b)
  h

def triple_bound(+x: Nat,+y: Nat,+z: Nat,+b: Nat,dx: N.lt(x,b),dy: N.lt(y,b),dz: N.lt(z,2n)) ->
  N.lt(Nat.add(Nat.add(x,y),z),Nat.mul(2n,b)):
  +s = Nat.add(x,y)
  +s1 = Nat.add(s,1n)
  +p = Nat.add(x,1n)
  +q = Nat.add(y,1n)
  +pp : N.le(p,b) = (%Equal.sym(Nat,p,1n+x,add_one(x)) : N.le(_,b); N.succ_le_of_lt(x,b,dx))
  +qq : N.le(q,b) = (%Equal.sym(Nat,q,1n+y,add_one(y)) : N.le(_,b); N.succ_le_of_lt(y,b,dy))
  +form : {Nat.add(p,q) == 1n+s1 : Nat} =
    Equal.trans(Nat,Nat.add(p,q),Nat.add(s,Nat.add(1n,1n)),1n+s1,A.mix(x,1n,y,1n),
      N.add_succ(s,1n))
  +both = le.rewrite(Nat.add(p,q),1n+s1,Nat.add(b,b),form,N.add_le_add(p,q,b,b,pp,qq))
  %Equal.sym(Nat,Nat.mul(2n,b),Nat.add(b,b),twice(b)) : N.lt(Nat.add(s,z),_)
  N.lt_of_le_of_lt(Nat.add(s,z),s1,Nat.add(b,b),
    N.add_le_add_left(z,1n,s,N.le_of_lt_succ(z,1n,dz)),N.lt_of_succ_le(s1,Nat.add(b,b),both))

def add.step(+radix: Nat,+x: U32,+y: U32,+c: U32,+a: M.Limbs,+b: M.Limbs,+q: U32,+d: U32,+word: U32,
  remainder: {U32.mod(U32.add(U32.add(x,y),c),10000) == d : U32},
  quotient: {U32.div(U32.add(U32.add(x,y),c),10000) == q : U32},
  next: {M.value(radix,B.Mag.add(a,b,q)) == Nat.add(Nat.add(M.value(radix,a),M.value(radix,b)),U32.to_nat(q)) : Nat},
  peel: {Nat.add(U32.to_nat(d),Nat.mul(radix,U32.to_nat(q))) == U32.to_nat(word) : Nat},
  total: {U32.to_nat(word) == Nat.add(Nat.add(U32.to_nat(x),U32.to_nat(y)),U32.to_nat(c)) : Nat}) ->
  {M.value(radix,B.Mag.add(x <> a,y <> b,c)) == Nat.add(Nat.add(M.value(radix,x <> a),M.value(radix,y <> b)),U32.to_nat(c)) : Nat}:
  +sum = U32.add(U32.add(x,y),c)
  +target = Nat.add(Nat.add(M.value(radix,x <> a),M.value(radix,y <> b)),U32.to_nat(c))
  %Equal.sym(U32,U32.mod(sum,10000),d,remainder) : {M.value(radix,_ <> B.Mag.add(a,b,U32.div(sum,10000))) == target : Nat}
  %Equal.sym(U32,U32.div(sum,10000),q,quotient) : {M.value(radix,d <> B.Mag.add(a,b,_)) == target : Nat}
  %Equal.sym(Nat,M.value(radix,B.Mag.add(a,b,q)),Nat.add(Nat.add(M.value(radix,a),M.value(radix,b)),U32.to_nat(q)),next) :
    {Nat.add(U32.to_nat(d),Nat.mul(radix,_)) == target : Nat}
  add.fold(radix,U32.to_nat(d),U32.to_nat(q),U32.to_nat(word),M.value(radix,a),M.value(radix,b),U32.to_nat(x),U32.to_nat(y),U32.to_nat(c),peel,total)

def add.left_empty(+radix: Nat,+ys: M.Limbs,+c: U32,h: {M.value(radix,B.Mag.inc(ys,U32.is_zero(c),c)) == Nat.add(M.value(radix,ys),U32.to_nat(c)) : Nat}) ->
  {M.value(radix,B.Mag.add(Nil{},ys,c)) == Nat.add(Nat.add(0n,M.value(radix,ys)),U32.to_nat(c)) : Nat}:
  match ys:
    case Nil{}: h
    case +y <> +t:
      +r : M.Limbs = y <> t
      +v = M.value(radix,r)
      %Equal.sym(Nat,Nat.add(0n,v),v,N.zero_add(v)) : {M.value(radix,B.Mag.inc(r,U32.is_zero(c),c)) == Nat.add(_,U32.to_nat(c)) : Nat}
      h

def add.right_empty(+radix: Nat,+xs: M.Limbs,+c: U32,h: {M.value(radix,B.Mag.inc(xs,U32.is_zero(c),c)) == Nat.add(M.value(radix,xs),U32.to_nat(c)) : Nat}) ->
  {M.value(radix,B.Mag.add(xs,Nil{},c)) == Nat.add(Nat.add(M.value(radix,xs),0n),U32.to_nat(c)) : Nat}:
  match xs:
    case Nil{}: h
    case +x <> +t:
      +l : M.Limbs = x <> t
      %Equal.sym(Nat,Nat.add(M.value(radix,l),0n),M.value(radix,l),N.add_zero(M.value(radix,l))) : {M.value(radix,B.Mag.inc(l,U32.is_zero(c),c)) == Nat.add(_,U32.to_nat(c)) : Nat}
      h

def add_word(+x: U32,+y: U32,+c: U32,+radix: Nat,+top: Nat,+cap: {top == L.pow2(32n) : Nat},+fit: N.le(Nat.mul(2n,radix),top),
  pair: N.lt(Nat.add(U32.to_nat(x),U32.to_nat(y)),Nat.mul(2n,radix)),
  three: N.lt(Nat.add(Nat.add(U32.to_nat(x),U32.to_nat(y)),U32.to_nat(c)),Nat.mul(2n,radix))) ->
  {U32.to_nat(U32.add(U32.add(x,y),c)) == Nat.add(Nat.add(U32.to_nat(x),U32.to_nat(y)),U32.to_nat(c)) : Nat}:
  +s = U32.add(x,y)
  +n = Nat.add(U32.to_nat(x),U32.to_nat(y))
  +e = plus.exact(x,y,top,cap,N.lt_of_lt_of_le(n,Nat.mul(2n,radix),top,pair,fit))
  +room : N.lt(Nat.add(U32.to_nat(s),U32.to_nat(c)),top) =
    (%Equal.sym(Nat,U32.to_nat(s),n,e) : N.lt(Nat.add(_,U32.to_nat(c)),top);
      N.lt_of_lt_of_le(Nat.add(n,U32.to_nat(c)),Nat.mul(2n,radix),top,three,fit))
  Equal.trans(Nat,U32.to_nat(U32.add(s,c)),Nat.add(U32.to_nat(s),U32.to_nat(c)),Nat.add(n,U32.to_nat(c)),
    plus.exact(s,c,top,cap,room),Equal.cong(Nat,Nat,k => Nat.add(k,U32.to_nat(c)),U32.to_nat(s),n,e))

def pair_bound(+x: Nat,+y: Nat,+radix: Nat,dx: N.lt(x,radix),dy: N.lt(y,radix)) ->
  N.lt(Nat.add(x,y),Nat.mul(2n,radix)):
  %Equal.sym(Nat,Nat.mul(2n,radix),Nat.add(radix,radix),twice(radix)) : N.lt(Nat.add(x,y),_)
  below.sum(x,y,radix,radix,dx,dy)

def add(+radix: Nat,+top: Nat,+radix_eq: {U32.to_nat(10000) == radix : Nat},+cap: {top == L.pow2(32n) : Nat},
  +fit: N.le(Nat.mul(2n,radix),top),+pos: N.lt(0n,U32.to_nat(10000)),
  +xs: M.Limbs,+ys: M.Limbs,+c: U32,dc: N.lt(U32.to_nat(c),2n),dx: M.digits(10000,xs),dy: M.digits(10000,ys)) ->
  {M.value(radix,B.Mag.add(xs,ys,c)) == Nat.add(Nat.add(M.value(radix,xs),M.value(radix,ys)),U32.to_nat(c)) : Nat}:
  match xs ys:
    case Nil{} +r:
      add.left_empty(radix,r,c,inc(radix,top,radix_eq,cap,fit,pos,r,U32.is_zero(c),c,dc,{==},dy))
    case +h <> +t Nil{}:
      +l : M.Limbs = h <> t
      add.right_empty(radix,l,c,inc(radix,top,radix_eq,cap,fit,pos,l,U32.is_zero(c),c,dc,{==},dx))
    case +x <> +a +y <> +b:
      (xd,xt) = dx
      (yd,yt) = dy
      +xn = U32.to_nat(x)
      +yn = U32.to_nat(y)
      +cn = U32.to_nat(c)
      +xb = digit_nat(radix,x,xd,radix_eq)
      +yb = digit_nat(radix,y,yd,radix_eq)
      +pair = pair_bound(xn,yn,radix,xb,yb)
      +three = triple_bound(xn,yn,cn,radix,xb,yb,dc)
      +w = U32.add(U32.add(x,y),c)
      +q = U32.div(w,10000)
      +d = U32.mod(w,10000)
      +total = add_word(x,y,c,radix,top,cap,fit,pair,three)
      add.step(radix,x,y,c,a,b,q,d,w,{==},{==},
        add(radix,top,radix_eq,cap,fit,pos,a,b,q,carry_bound(w,10000,radix,radix_eq,pos,word.lt(w,Nat.add(Nat.add(xn,yn),cn),Nat.mul(2n,radix),total,three)),xt,yt),
        A.peel(w,10000,radix,radix_eq,pos),total)
