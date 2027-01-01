import Base
import ./f64.bend as F
import ./decimal-add-proof.bend as Limbs
import ./decimal-fast-div10-proof.bend as D
import ./decimal-nearest-proof.bend as Rank
import ./decimal-mul-columns-proof.bend as Columns
import ./decimal-mul-word-proof.bend as Word
import ./decimal-midpoint-transfer-proof.bend as Eq
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def mid(+p: U32,+q: U32,+r: U32) -> U32:
  U32.add(U32.add(D.high16(p),D.low16(q)),D.low16(r))

def col(+half: Nat,+cap: Nat,+p: U32,+q: U32,+r: U32,+s: U32) -> Nat:
  Columns.column(half,cap,U32.to_nat(p),U32.to_nat(q),U32.to_nat(r),U32.to_nat(s))

def assemble_rank(+cap: Nat,+h: U32,+l: U32,+hi: Nat,+lo: Nat,+out: Nat,
    h_eq: {U32.to_nat(h) == hi : Nat},l_eq: {U32.to_nat(l) == lo : Nat},rank: {out == D.push(cap,hi,lo) : Nat}) ->
    {Rank.rank(cap,F.W2{h,l}) == out : Nat}:
  +a = U32.to_nat(h)
  +b = U32.to_nat(l)
  +c = D.push(cap,hi,lo)
  Equal.trans(Nat,D.push(cap,a,b),c,out,
    Equal.trans(Nat,D.push(cap,a,b),D.push(cap,hi,b),c,Equal.cong(Nat,Nat,j => D.push(cap,j,b),a,hi,h_eq),
      Equal.cong(Nat,Nat,j => D.push(cap,hi,j),b,lo,l_eq)),Equal.sym(Nat,out,c,rank))

def native(+half: Nat,+cap: Nat,+p: U32,+q: U32,+r: U32,+s: U32,
    word: {L.pow2(32n) == cap : Nat},base: {L.pow2(16n) == half : Nat},
    +square: {Nat.mul(half,half) == cap : Nat},bound: N.lt(col(half,cap,p,q,r,s),Nat.mul(cap,cap)),
    a: Limbs.Split(half,p,U32.to_nat(p)),b: Limbs.Split(half,q,U32.to_nat(q)),c: Limbs.Split(half,r,U32.to_nat(r)),
    m: Limbs.Split(half,mid(p,q,r),Columns.middle(U32.to_nat(D.high16(p)),U32.to_nat(D.low16(q)),U32.to_nat(D.low16(r))))) ->
    {Rank.rank(cap,F.mul32.of(p,q,r,s)) == col(half,cap,p,q,r,s) : Nat}:
  (_,lo_ok,e0) = a
  (_,_,e1) = b
  (_,_,e2) = c
  (_,_,em) = m
  +mid0 = mid(p,q,r)
  +hp = U32.to_nat(D.high16(p))
  +lp = U32.to_nat(D.low16(p))
  +hq = U32.to_nat(D.high16(q))
  +lq = U32.to_nat(D.low16(q))
  +hr = U32.to_nat(D.high16(r))
  +lr = U32.to_nat(D.low16(r))
  +hm = U32.to_nat(D.high16(mid0))
  +lm = U32.to_nat(D.low16(mid0))
  +ns = U32.to_nat(s)
  +high = Columns.high_word(ns,hq,hr,hm)
  +low = D.push(half,lm,lp)
  +total = col(half,cap,p,q,r,s)
  +balance = Columns.accumulate(half,cap,U32.to_nat(p),U32.to_nat(q),U32.to_nat(r),ns,hp,lp,hq,lq,hr,lr,hm,lm,square,e0,e1,e2,em)
  +room = Word.high_fit(high,low,cap,total,Equal.sym(Nat,total,D.push(cap,high,low),balance),bound)
  +h = U32.add(U32.add(U32.add(s,D.high16(q)),D.high16(r)),D.high16(mid0))
  +l = U32.or(D.low16(p),U32.shln(mid0,16n))
  assemble_rank(cap,h,l,high,low,total,Word.plus4(s,D.high16(q),D.high16(r),D.high16(mid0),ns,hq,hr,hm,cap,word,{==},{==},{==},{==},room),
    Word.pack16(mid0,D.low16(p),half,base,lo_ok),balance)

def of_parts(+half: Nat,+cap: Nat,+p: U32,+q: U32,+r: U32,+s: U32,+radix: Limbs.Radix<half,cap>,
    bound: N.lt(col(half,cap,p,q,r,s),Nat.mul(cap,cap)),
    a: Limbs.Split(half,p,U32.to_nat(p)),b: Limbs.Split(half,q,U32.to_nat(q)),c: Limbs.Split(half,r,U32.to_nat(r)),
    condition: N.lt(Columns.middle(U32.to_nat(D.high16(p)),U32.to_nat(D.low16(q)),U32.to_nat(D.low16(r))),cap)) ->
    {Rank.rank(cap,F.mul32.of(p,q,r,s)) == col(half,cap,p,q,r,s) : Nat}:
  Limbs.Radix{base,+word,square,_} = radix
  +x = D.high16(p)
  +y = D.low16(q)
  +z = D.low16(r)
  +m = Columns.middle(U32.to_nat(x),U32.to_nat(y),U32.to_nat(z))
  native(half,cap,p,q,r,s,word,base,Equal.sym(Nat,cap,Nat.mul(half,half),square),bound,a,b,c,
    Limbs.split(half,cap,mid(p,q,r),m,radix,Word.plus3(x,y,z,U32.to_nat(x),U32.to_nat(y),U32.to_nat(z),cap,word,{==},{==},{==},condition)))

def of_small(+half: Nat,+cap: Nat,+p: U32,+q: U32,+r: U32,+s: U32,+radix: Limbs.Radix<half,cap>,
    bound: N.lt(col(half,cap,p,q,r,s),Nat.mul(cap,cap)),ph: N.lt(U32.to_nat(D.high16(p)),half),
    ql: N.lt(U32.to_nat(D.low16(q)),half),rl: N.lt(U32.to_nat(D.low16(r)),half),
    a: Limbs.Split(half,p,U32.to_nat(p)),b: Limbs.Split(half,q,U32.to_nat(q)),c: Limbs.Split(half,r,U32.to_nat(r))) ->
    {Rank.rank(cap,F.mul32.of(p,q,r,s)) == col(half,cap,p,q,r,s) : Nat}:
  Limbs.Radix{_,_,square,three} = radix
  +x = U32.to_nat(D.high16(p))
  +y = U32.to_nat(D.low16(q))
  +z = U32.to_nat(D.low16(r))
  +m = Columns.middle(x,y,z)
  +room = Word.transfer(m,Nat.mul(half,half),cap,Equal.sym(Nat,cap,Nat.mul(half,half),square),Limbs.add_bound(x,y,z,half,ph,ql,rl,three))
  of_parts(half,cap,p,q,r,s,radix,bound,a,b,c,room)

def of_entry(+half: Nat,+cap: Nat,+p: U32,+q: U32,+r: U32,+s: U32,radix: Limbs.Radix<half,cap>,
    bound: N.lt(col(half,cap,p,q,r,s),Nat.mul(cap,cap)),a: Limbs.Split(half,p,U32.to_nat(p)),b: Limbs.Split(half,q,U32.to_nat(q)),c: Limbs.Split(half,r,U32.to_nat(r))) ->
    {Rank.rank(cap,F.mul32.of(p,q,r,s)) == col(half,cap,p,q,r,s) : Nat}:
  (+ph,pl,pe) = a
  (qh,+ql,qe) = b
  (rh,+rl,re) = c
  of_small(half,cap,p,q,r,s,radix,bound,ph,ql,rl,(ph,pl,pe),(qh,ql,qe),(rh,rl,re))

def of(+half: Nat,+cap: Nat,+p: U32,+q: U32,+r: U32,+s: U32,+radix: Limbs.Radix<half,cap>,
    bound: N.lt(col(half,cap,p,q,r,s),Nat.mul(cap,cap))) -> {Rank.rank(cap,F.mul32.of(p,q,r,s)) == col(half,cap,p,q,r,s) : Nat}:
  of_entry(half,cap,p,q,r,s,radix,bound,Limbs.split(half,cap,p,U32.to_nat(p),radix,{==}),
    Limbs.split(half,cap,q,U32.to_nat(q),radix,{==}),Limbs.split(half,cap,r,U32.to_nat(r),radix,{==}))

def ordered_product(+half: Nat,+cap: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,square: {Nat.mul(half,half) == cap : Nat}) ->
    {Nat.mul(D.push(half,a,b),D.push(half,c,d)) == Columns.column(half,cap,Nat.mul(b,d),Nat.mul(b,c),Nat.mul(a,d),Nat.mul(a,c)) : Nat}:
  +p = Nat.mul(b,d)
  +q = Nat.mul(a,d)
  +r = Nat.mul(b,c)
  +s = Nat.mul(a,c)
  +v = Nat.mul(D.push(half,a,b),D.push(half,c,d))
  Equal.trans(Nat,v,Columns.column(half,cap,p,q,r,s),Columns.column(half,cap,p,r,q,s),Columns.exact(half,cap,a,b,c,d,square),
    Equal.cong(Nat,Nat,j => Nat.add(Nat.mul(s,cap),D.push(half,j,p)),Nat.add(q,r),Nat.add(r,q),N.add_comm(q,r)))

def col_cong(+half: Nat,+cap: Nat,+p: Nat,+q: Nat,+r: Nat,+s: Nat,+p0: Nat,+q0: Nat,+r0: Nat,+s0: Nat,
    ep: {p == p0 : Nat},eq: {q == q0 : Nat},er: {r == r0 : Nat},es: {s == s0 : Nat}) ->
    {Columns.column(half,cap,p,q,r,s) == Columns.column(half,cap,p0,q0,r0,s0) : Nat}:
  +x = Nat.mul(Nat.add(q,r),half)
  +y = Nat.mul(Nat.add(q0,r0),half)
  Eq.sum_cong(Nat.mul(s,cap),Nat.add(x,p),Nat.mul(s0,cap),Nat.add(y,p0),Equal.cong(Nat,Nat,j => Nat.mul(j,cap),s,s0,es),
    Eq.sum_cong(x,p,y,p0,Equal.cong(Nat,Nat,j => Nat.mul(j,half),Nat.add(q,r),Nat.add(q0,r0),Eq.sum_cong(q,r,q0,r0,eq,er)),ep))

def raw(+half: Nat,+cap: Nat,+x: U32,+y: U32,+radix: Limbs.Radix<half,cap>,
    xs: Limbs.Split(half,x,U32.to_nat(x)),ys: Limbs.Split(half,y,U32.to_nat(y))) ->
    {Rank.rank(cap,F.mul32(x,y)) == Nat.mul(U32.to_nat(x),U32.to_nat(y)) : Nat}:
  Limbs.Radix{_,+word,+square,_} = radix
  (+xh,+xl,xe) = xs
  (+yh,+yl,ye) = ys
  +a = D.high16(x)
  +b = D.low16(x)
  +c = D.high16(y)
  +d = D.low16(y)
  +p = U32.mul(b,d)
  +q = U32.mul(b,c)
  +r = U32.mul(a,d)
  +s = U32.mul(a,c)
  +hi = U32.to_nat(a)
  +lo = U32.to_nat(b)
  +up = U32.to_nat(c)
  +down = U32.to_nat(d)
  +vx = U32.to_nat(x)
  +vy = U32.to_nat(y)
  +total = Nat.mul(vx,vy)
  +left = D.push(half,hi,lo)
  +right = D.push(half,up,down)
  +p0 = Nat.mul(lo,down)
  +q0 = Nat.mul(lo,up)
  +r0 = Nat.mul(hi,down)
  +s0 = Nat.mul(hi,up)
  +cols = Columns.column(half,cap,p0,q0,r0,s0)
  +v = Nat.mul(left,right)
  +in0 = col(half,cap,p,q,r,s)
  +px = Word.product(b,d,half,cap,word,square,xl,yl)
  +qx = Word.product(b,c,half,cap,word,square,xl,yh)
  +rx = Word.product(a,d,half,cap,word,square,xh,yl)
  +sx = Word.product(a,c,half,cap,word,square,xh,yh)
  +product = Equal.trans(Nat,in0,cols,total,col_cong(half,cap,U32.to_nat(p),U32.to_nat(q),U32.to_nat(r),U32.to_nat(s),p0,q0,r0,s0,px,qx,rx,sx),
    Equal.trans(Nat,cols,v,total,Equal.sym(Nat,v,cols,ordered_product(half,cap,hi,lo,up,down,Equal.sym(Nat,cap,Nat.mul(half,half),square))),
      Equal.trans(Nat,v,Nat.mul(vx,right),total,Equal.cong(Nat,Nat,j => Nat.mul(j,right),left,vx,xe),Equal.cong(Nat,Nat,j => Nat.mul(vx,j),right,vy,ye))))
  +fit = D.lt_at(in0,total,Nat.mul(cap,cap),product,Word.product_fit(vx,vy,cap,(%word : N.lt(vx,_); L.u32_to_nat_lt(x)),(%word : N.lt(vy,_); L.u32_to_nat_lt(y))))
  Equal.trans(Nat,Rank.rank(cap,F.mul32(x,y)),in0,total,of(half,cap,p,q,r,s,radix,fit),product)

def exact(+half: Nat,+cap: Nat,+a: U32,+b: U32,+radix: Limbs.Radix<half,cap>) ->
    {Rank.rank(cap,F.mul32(a,b)) == Nat.mul(U32.to_nat(a),U32.to_nat(b)) : Nat}:
  raw(half,cap,a,b,radix,Limbs.split(half,cap,a,U32.to_nat(a),radix,{==}),Limbs.split(half,cap,b,U32.to_nat(b),radix,{==}))
