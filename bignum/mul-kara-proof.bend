import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./add-default-proof.bend as A
import ./add-limbs-proof.bend as Add
import ./sub-limbs-proof.bend as S
import ./sub-model-proof.bend as Sub
import ./digit-proof.bend as D
import ./mul-limb-proof.bend as P
import ./mul-school-proof.bend as School
import ./mul-array-model.bend as Model
import ./mul-array-proof.bend as Arr
import ./mul-array-value-proof.bend as V
import ./norm-top-proof.bend as Disjoint
import ./mul-split-proof.bend as Split
import ./mul-kara-model.bend as K
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Settings<-r: Nat,-top: Nat> is Data:
  Settings{radix: {U32.to_nat(10000) == r : Nat}, cap: {top == L.pow2(32n) : Nat},
    add: N.le(Nat.mul(2n,r),top), mul: N.le(Nat.mul(r,r),top), pos: N.lt(0n,U32.to_nat(10000)), two: N.le(2n,r)}

def digits(+r: Nat,+xs: M.Limbs,n: Nat,h: P.Eval<r,xs,n>) -> M.digits(10000,xs):
  P.Eval{d,e} = h
  d

def value(+r: Nat,+xs: M.Limbs,+n: Nat,h: P.Eval<r,xs,n>) -> {M.value(r,xs) == n : Nat}:
  P.Eval{d,e} = h
  e

def positive(r: Nat,top: Nat,env: Settings<r,top>) -> N.lt(0n,U32.to_nat(10000)):
  Settings{er,cap,a,m,h,two} = env
  h

def add(+r: Nat,+top: Nat,env: Settings<r,top>,+xs: M.Limbs,+ys: M.Limbs,+a: Nat,+b: Nat,
  hx: P.Eval<r,xs,a>,hy: P.Eval<r,ys,b>) -> P.Eval<r,B.Mag.add(xs,ys,0),Nat.add(a,b)>:
  Settings{+er,+cap,+room,mul,+pos,two} = env
  P.Eval{+dx,ex} = hx
  P.Eval{+dy,ey} = hy
  +x = M.value(r,xs)
  +y = M.value(r,ys)
  +out = B.Mag.add(xs,ys,0)
  +sum = Equal.trans(Nat,M.value(r,out),Nat.add(x,y),Nat.add(a,b),A.limbs(r,top,xs,ys,er,cap,room,pos,dx,dy),
    Equal.trans(Nat,Nat.add(x,y),Nat.add(a,y),Nat.add(a,b),Equal.cong(Nat,Nat,v => Nat.add(v,y),x,a,ex),Equal.cong(Nat,Nat,v => Nat.add(a,v),y,b,ey)))
  P.Eval{D.add(r,top,er,cap,room,pos,two,xs,ys,0,{==},dx,dy),sum}

def sub(+r: Nat,+top: Nat,env: Settings<r,top>,+xs: M.Limbs,+ys: M.Limbs,+a: Nat,+b: Nat,
  hx: P.Eval<r,xs,a>,hy: P.Eval<r,ys,b>,h: N.le(b,a)) -> P.Eval<r,B.Mag.norm(B.Mag.sub(xs,ys,0)),Nat.sub(a,b)>:
  Settings{er,cap,room,mul,+pos,two} = env
  P.Eval{+dx,+ex} = hx
  P.Eval{dy,+ey} = hy
  +x = M.value(r,xs)
  +y = M.value(r,ys)
  +out = B.Mag.sub(xs,ys,0)
  +le = Sub.le.right(y,a,x,Equal.sym(Nat,x,a,ex),Add.le.rewrite(b,y,a,Equal.sym(Nat,y,b,ey),h))
  +sum = Equal.trans(Nat,M.value(r,B.Mag.norm(out)),Nat.sub(x,y),Nat.sub(a,b),S.norm.diff(r,top,er,cap,room,pos,xs,ys,dx,dy,le),
    Equal.trans(Nat,Nat.sub(x,y),Nat.sub(a,y),Nat.sub(a,b),Equal.cong(Nat,Nat,v => Nat.sub(v,y),x,a,ex),Equal.cong(Nat,Nat,v => Nat.sub(a,v),y,b,ey)))
  P.Eval{D.norm(10000,out,D.sub(10000,{==},pos,xs,ys,0,dx)),sum}

def shift(+r: Nat,+k: Nat,+xs: M.Limbs,+a: Nat,z: N.lt(0n,U32.to_nat(10000)),h: P.Eval<r,xs,a>) ->
  P.Eval<r,B.Mag.shift(xs,k),Nat.mul(Split.place(r,k),a)>:
  P.Eval{d,e} = h
  +p = Split.place(r,k)
  +v = M.value(r,xs)
  P.Eval{Split.shift.digits(10000,k,xs,z,d),Equal.trans(Nat,M.value(r,B.Mag.shift(xs,k)),Nat.mul(p,v),Nat.mul(p,a),Split.shift(r,k,xs),
    Equal.cong(Nat,Nat,n => Nat.mul(p,n),v,a,e))}

def karatsuba(+r: Nat,+top: Nat,+env: Settings<r,top>,+pos: N.lt(0n,U32.to_nat(10000)),+k: Nat,+lo: M.Limbs,+hi: M.Limbs,+sum: M.Limbs,
  +a: Nat,+b: Nat,+mid: Nat,+s: Nat,+h0: P.Eval<r,lo,a>,+h2: P.Eval<r,hi,b>,hs: P.Eval<r,sum,s>,+es: {s == Nat.add(a,Nat.add(mid,b)) : Nat}) ->
  P.Eval<r,B.Mag.kara(k,lo,hi,sum),Nat.add(a,Nat.mul(Split.place(r,k),Nat.add(mid,Nat.mul(Split.place(r,k),b))))>:
  +tmp = B.Mag.norm(B.Mag.sub(sum,lo,0))
  +out = B.Mag.norm(B.Mag.sub(tmp,hi,0))
  +d = Nat.sub(s,a)
  +p = Split.place(r,k)
  +first = sub(r,top,env,sum,lo,s,a,hs,h0,K.middle.first_le(s,a,b,mid,es))
  +second = sub(r,top,env,tmp,hi,d,b,first,h2,K.middle.second_le(s,a,b,mid,es))
  +cross = School.eval.cast(r,out,Nat.sub(d,b),mid,K.middle.second(s,a,b,mid,es),second)
  +high = B.Mag.shift(hi,k)
  +join = B.Mag.add(out,high,0)
  +pad = Nat.mul(p,b)
  +term = Nat.add(mid,pad)
  +inner = add(r,top,env,out,high,mid,pad,cross,shift(r,k,hi,b,pos,h2))
  add(r,top,env,lo,B.Mag.shift(join,k),a,Nat.mul(p,term),h0,shift(r,k,join,term,pos,inner))

def as_input(+r: Nat,+xs: M.Limbs,h: M.digits(10000,xs)) -> P.Eval<r,xs,M.value(r,xs)>:
  P.Eval{h,{==}}

def product.cast(+a: Nat,+b: Nat,+c: Nat,+d: Nat,x: {a == c : Nat},y: {b == d : Nat}) ->
  {Nat.mul(a,b) == Nat.mul(c,d) : Nat}:
  Equal.trans(Nat,Nat.mul(a,b),Nat.mul(c,b),Nat.mul(c,d),
    Equal.cong(Nat,Nat,n => Nat.mul(n,b),a,c,x),Equal.cong(Nat,Nat,n => Nat.mul(c,n),b,d,y))

def no_wrap(+r: Nat,+top: Nat,env: Settings<r,top>,+xs: M.Limbs,+ys: M.Limbs,dx: M.digits(10000,xs),dy: M.digits(10000,ys)) ->
  P.Eval<r,B.Mag.school(xs,ys),Nat.mul(M.value(r,xs),M.value(r,ys))>:
  Settings{er,cap,a,m,pos,two} = env
  School.school(r,top,er,cap,m,a,pos,two,xs,ys,dx,dy)

def packed(+r: Nat,+top: Nat,env: Settings<r,top>,+xs: M.Limbs,+ys: M.Limbs,dx: M.digits(10000,xs),dy: M.digits(10000,ys)) ->
  P.Eval<r,B.Mag.norm(Model.product(xs,ys)),Nat.mul(M.value(r,xs),M.value(r,ys))>:
  Settings{er,cap,a,m,pos,two} = env
  +rec = V.product(r,top,er,cap,m,pos,xs,ys,dx,dy)
  +p = Model.product(xs,ys)
  +n = Nat.mul(M.value(r,xs),M.value(r,ys))
  +ds = digits(r,p,n,rec)
  +e = value(r,p,n,rec)
  P.Eval{D.norm(10000,p,ds),Equal.trans(Nat,M.value(r,B.Mag.norm(p)),M.value(r,p),Nat.mul(M.value(r,xs),M.value(r,ys)),M.norm(r,p),e)}

def fits(small: Bool,+n: Nat,e: {Bool.and(small,Nat.is_lt(n,256n)) == True{} : Bool}) -> N.lt(n,256n):
  match small:
    case True{}: e
    case False{}: Empty.absurd(N.lt(n,256n),Disjoint.contradiction(Equal.sym(Bool,False{},True{},e)))

def leaf.fit(fit: Bool,+r: Nat,+top: Nat,env: Settings<r,top>,+xs: M.Limbs,+ys: M.Limbs,
  dx: M.digits(10000,xs),dy: M.digits(10000,ys),
  e: {Bool.and(Nat.is_lt(4n,Nat.add(B.Mag.len(xs),B.Mag.len(ys))),Nat.is_lt(Nat.add(B.Mag.len(xs),B.Mag.len(ys)),256n)) == fit : Bool}) ->
  P.Eval<r,B.Mag.leaf.go(fit,B.Mag.len(xs),B.Mag.len(ys),xs,ys),Nat.mul(M.value(r,xs),M.value(r,ys))>:
  match fit:
    case False{}: no_wrap(r,top,env,xs,ys,dx,dy)
    case True{}:
      +n = B.Mag.len(xs)
      +k = B.Mag.len(ys)
      +l = Nat.add(n,k)
      +lim = N.le_of_lt(U32.to_nat(256),L.pow2(32n),L.u32_to_nat_lt(256))
      +eq = Arr.product(8n,xs,ys,({==},lim),fits(Nat.is_lt(4n,l),l,e))
      %Equal.sym(M.Limbs,B.Mag.product(8n,n,k,xs,ys),B.Mag.norm(Model.product(xs,ys)),eq) :
        P.Eval<r,_,Nat.mul(M.value(r,xs),M.value(r,ys))>
      packed(r,top,env,xs,ys,dx,dy)

def leaf(+r: Nat,+top: Nat,env: Settings<r,top>,+xs: M.Limbs,+ys: M.Limbs,dx: M.digits(10000,xs),dy: M.digits(10000,ys)) ->
  P.Eval<r,B.Mag.leaf(xs,ys),Nat.mul(M.value(r,xs),M.value(r,ys))>:
  +l = Nat.add(B.Mag.len(xs),B.Mag.len(ys))
  leaf.fit(Bool.and(Nat.is_lt(4n,l),Nat.is_lt(l,256n)),r,top,env,xs,ys,dx,dy,{==})

def select(+r: Nat,q: Bool,+n: Nat,t: Unit -> M.Limbs,f: Unit -> M.Limbs,
  et: @u:Unit -> P.Eval<r,t(u),n>,ef: @u:Unit -> P.Eval<r,f(u),n>) ->
  P.Eval<r,B.Mag.if(M.Limbs,q,t,f),n>:
  match q:
    case True{}: et(Unit{})
    case False{}: ef(Unit{})

def recombine(+r: Nat,+top: Nat,env: Settings<r,top>,pos: N.lt(0n,U32.to_nat(10000)),+k: Nat,
  +xs: M.Limbs,+ys: M.Limbs,+lo: M.Limbs,+hi: M.Limbs,+s: M.Limbs,
  +a: Nat,+b: Nat,+c: Nat,+d: Nat,
  ex: {M.value(r,xs) == Nat.add(a,Nat.mul(Split.place(r,k),b)) : Nat},
  ey: {M.value(r,ys) == Nat.add(c,Nat.mul(Split.place(r,k),d)) : Nat},
  h0: P.Eval<r,lo,Nat.mul(a,c)>,h2: P.Eval<r,hi,Nat.mul(b,d)>,hs: P.Eval<r,s,Nat.mul(Nat.add(a,b),Nat.add(c,d))>) ->
  P.Eval<r,B.Mag.kara(k,lo,hi,s),Nat.mul(M.value(r,xs),M.value(r,ys))>:
  +p = Split.place(r,k)
  +z0 = Nat.mul(a,c)
  +z2 = Nat.mul(b,d)
  +m = K.cross(a,b,c,d)
  +x = M.value(r,xs)
  +y = M.value(r,ys)
  +u = Nat.add(a,Nat.mul(p,b))
  +v = Nat.add(c,Nat.mul(p,d))
  +model = Nat.add(z0,Nat.mul(p,Nat.add(m,Nat.mul(p,z2))))
  +fitted = Equal.trans(Nat,Nat.mul(x,y),Nat.mul(u,v),model,product.cast(x,y,u,v,ex,ey),K.fitted(p,a,b,c,d))
  School.eval.cast(r,B.Mag.kara(k,lo,hi,s),model,Nat.mul(x,y),Equal.sym(Nat,Nat.mul(x,y),model,fitted),
    karatsuba(r,top,env,pos,k,lo,hi,s,z0,z2,m,Nat.mul(Nat.add(a,b),Nat.add(c,d)),h0,h2,hs,K.expand(a,b,c,d)))

def kmul(+r: Nat,+top: Nat,+env: Settings<r,top>,f: Nat,+xs: M.Limbs,+ys: M.Limbs,+dx: M.digits(10000,xs),+dy: M.digits(10000,ys)) ->
  P.Eval<r,B.Mag.kmul(f,xs,ys),Nat.mul(M.value(r,xs),M.value(r,ys))>:
  match f:
    case 0n: leaf(r,top,env,xs,ys,dx,dy)
    case 1n+ +p:
      +pos = positive(r,top,env)
      +k = Nat.div(Nat.min(B.Mag.len(xs),B.Mag.len(ys)),2n)
      +a0 = B.Mag.lo(xs,k)
      +a1 = List.drop(&2,U32,xs,k)
      +b0 = B.Mag.lo(ys,k)
      +b1 = List.drop(&2,U32,ys,k)
      +a = M.value(r,a0)
      +b = M.value(r,a1)
      +c = M.value(r,b0)
      +d = M.value(r,b1)
      +da0 = Split.low.digits(10000,k,xs,dx)
      +da1 = Split.drop.digits(10000,k,xs,dx)
      +db0 = Split.low.digits(10000,k,ys,dy)
      +db1 = Split.drop.digits(10000,k,ys,dy)
      +aa = B.Mag.add(a0,a1,0)
      +bb = B.Mag.add(b0,b1,0)
      +s0 = B.Mag.kmul(p,a0,b0)
      +s2 = B.Mag.kmul(p,a1,b1)
      +ss = B.Mag.kmul(p,aa,bb)
      +ha : P.Eval<r,aa,Nat.add(a,b)> = add(r,top,env,a0,a1,a,b,as_input(r,a0,da0),as_input(r,a1,da1))
      +hb : P.Eval<r,bb,Nat.add(c,d)> = add(r,top,env,b0,b1,c,d,as_input(r,b0,db0),as_input(r,b1,db1))
      +dxa = digits(r,aa,Nat.add(a,b),ha)
      +dyb = digits(r,bb,Nat.add(c,d),hb)
      +relabel = product.cast(M.value(r,aa),M.value(r,bb),Nat.add(a,b),Nat.add(c,d),value(r,aa,Nat.add(a,b),ha),value(r,bb,Nat.add(c,d),hb))
      select(r,Nat.is_lt(k,56n),Nat.mul(M.value(r,xs),M.value(r,ys)),
        u => B.Mag.leaf(xs,ys),u => B.Mag.kara(k,s0,s2,ss),
        u => leaf(r,top,env,xs,ys,dx,dy),
        u => recombine(r,top,env,pos,k,xs,ys,s0,s2,ss,a,b,c,d,Split.split.lo(r,k,xs),Split.split.lo(r,k,ys),
          kmul(r,top,env,p,a0,b0,da0,db0),kmul(r,top,env,p,a1,b1,da1,db1),
          School.eval.cast(r,ss,Nat.mul(M.value(r,aa),M.value(r,bb)),Nat.mul(Nat.add(a,b),Nat.add(c,d)),relabel,
            kmul(r,top,env,p,aa,bb,dxa,dyb))))
