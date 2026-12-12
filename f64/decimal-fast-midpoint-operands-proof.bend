import Base
import ./f64.bend as F
import ./decimal-fast-floor-join-proof.bend as Join
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-fast-limbs-proof.bend as Limbs
import ./decimal-fast-entry-room-proof.bend as Room
import ./decimal-fast-clamp-proof.bend as Clamp
import ./decimal-fast-sub-proof.bend as Sub
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-div10-proof.bend as D
import ./decimal-nearest-proof.bend as W
import ./decimal-retained-proof.bend as Local
import ./decimal-printer-band-proof.bend as Index
import ./decimal-fast-floor-room-proof.bend as Fit
import ./decimal-estimate-room-proof.bend as Power
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def delta(near: Bool) -> Nat: Bool.pick(Nat,near,1n,2n)

def delta_rank(near: Bool) -> {U32.to_nat(Bool.pick(U32,near,1,2)) == delta(near) : Nat}:
  match near:
    case True{}: {==}
    case False{}: {==}

def delta_fit(near: Bool) -> N.le(delta(near),2n):
  match near:
    case True{}: {==}
    case False{}: {==}

def delta_pos(near: Bool) -> N.lt(0n,delta(near)):
  match near:
    case True{}: {==}
    case False{}: {==}

def lower_rank(+cap: Nat,+m: F.W2,+near: Bool,+word: {L.pow2(32n) == cap : Nat},fit: N.le(delta(near),W.rank(cap,m))) ->
    {Nat.add(W.rank(cap,F.W2.sub(m,F.W2{0,Bool.pick(U32,near,1,2)})),delta(near)) == W.rank(cap,m) : Nat}:
  +x = Bool.pick(U32,near,1,2)
  +a = U32.to_nat(x)
  +b = delta(near)
  +n = W.rank(cap,m)
  +l = W.rank(cap,F.W2.sub(m,F.W2{0,x}))
  +rank = delta_rank(near)
  +room = Cell.le_left_at(a,b,n,rank,fit)
  +small = Cell.le_left_at(a,b,cap,rank,N.le_trans(b,2n,cap,delta_fit(near),N.le_of_lt(2n,cap,Index.word_fit(2n,cap,word,{==}))))
  Equal.trans(Nat,Nat.add(l,b),Nat.add(l,a),n,
    Equal.cong(Nat,Nat,j => Nat.add(l,j),b,a,Equal.sym(Nat,a,b,rank)),Sub.native(cap,m,x,word,room,small))

def inc_rank(+cap: Nat,+m: F.W2,word: {L.pow2(32n) == cap : Nat},room: Clamp.HighRoom(cap,m)) ->
    {W.rank(cap,F.W2.inc(m)) == 1n+W.rank(cap,m) : Nat}:
  Clamp.rank_increment(cap,True{},m,F.W2.inc(m),Clamp.increment(True{},cap,m,Local.local_width(32n,cap,word),room))

def successor_fit(+m: Nat,+s: Nat,fit: N.lt(2n+m,s)) -> N.lt(1n+m,s):
  N.lt_of_le_of_lt(1n+m,2n+m,s,N.le_succ(1n+m),fit)

def positive_at(+a: Nat,+x: Nat,+b: Nat,eq: {Nat.add(a,x) == b : Nat},fit: N.lt(x,b)) -> N.lt(0n,a):
  +s = Nat.add(a,x)
  +r = Floor.lt_right_at(x,b,s,Equal.sym(Nat,s,b,eq),fit)
  N.lt_of_add_lt_add_right(0n,a,x,r)

type Operands<-cap: Nat,-f: F.W2,-near: Bool> is Data:
  Operands{m: Nat,center_rank: {W.rank(cap,Join.center(f)) == m : Nat},scale: {m == Nat.mul(W.rank(cap,f),4n) : Nat},
    lower_rank: {Nat.add(W.rank(cap,Join.lower(f,near)),delta(near)) == m : Nat},upper_rank: {W.rank(cap,Join.upper(f)) == 2n+m : Nat},
    lo_pos: N.lt(0n,W.rank(cap,Join.lower(f,near))),m_pos: N.lt(0n,W.rank(cap,Join.center(f))),hi_pos: N.lt(0n,W.rank(cap,Join.upper(f)))}

def upper_at(+cap: Nat,+hal: Nat,+w: F.W2,+m: Nat,+word: {L.pow2(32n) == cap : Nat},+double: {Nat.add(hal,hal) == cap : Nat},
    +rank: {W.rank(cap,w) == m : Nat},+fit: N.lt(2n+m,Nat.mul(hal,cap)),+pos: N.lt(0n,hal)) -> {W.rank(cap,F.W2.inc(F.W2.inc(w))) == 2n+m : Nat}:
  +n = W.rank(cap,w)
  +b = Nat.mul(hal,cap)
  +one = F.W2.inc(w)
  +r = W.rank(cap,one)
  +le = N.le_trans(m,1n+m,2n+m,N.le_succ(m),N.le_succ(1n+m))
  room = Room.room(cap,hal,w,word,double,D.lt_at(n,m,b,rank,N.lt_of_le_of_lt(m,2n+m,b,le,fit)),pos)
  +step = Equal.trans(Nat,r,1n+n,1n+m,inc_rank(cap,w,word,room),Equal.cong(Nat,Nat,j => 1n+j,n,m,rank))
  next_room = Room.room(cap,hal,one,word,double,D.lt_at(r,1n+m,b,step,successor_fit(m,b,fit)),pos)
  Equal.trans(Nat,W.rank(cap,F.W2.inc(one)),1n+r,2n+m,inc_rank(cap,one,word,next_room),Equal.cong(Nat,Nat,j => 1n+j,r,1n+m,step))

def prepared(+cap: Nat,+hal: Nat,+f: F.W2,+near: Bool,+word: {L.pow2(32n) == cap : Nat},+double: {Nat.add(hal,hal) == cap : Nat},
    +hp: N.lt(0n,hal),+m: Nat,+rank: {W.rank(cap,Join.center(f)) == m : Nat},scale: {m == Nat.mul(W.rank(cap,f),4n) : Nat},
    fit: N.lt(2n+m,Nat.mul(hal,cap)),+pos: N.lt(2n,m)) -> Operands<cap,f,near>:
  +mid = Join.center(f)
  +n = W.rank(cap,mid)
  +l = W.rank(cap,Join.lower(f,near))
  +h = W.rank(cap,Join.upper(f))
  +d = delta(near)
  +small = N.lt_of_le_of_lt(d,2n,m,delta_fit(near),pos)
  +le = Floor.lt_right_at(d,m,n,Equal.sym(Nat,n,m,rank),small)
  +low = Equal.trans(Nat,Nat.add(l,d),n,m,lower_rank(cap,mid,near,word,N.le_of_lt(d,n,le)),rank)
  +high = upper_at(cap,hal,mid,m,word,double,rank,fit,hp)
  Operands{m,rank,scale,low,high,positive_at(l,d,m,low,small),
    Floor.lt_right_at(0n,m,n,Equal.sym(Nat,n,m,rank),N.lt_of_le_of_lt(0n,2n,m,{==},pos)),
    Floor.lt_right_at(0n,2n+m,h,Equal.sym(Nat,h,2n+m,high),{==})}

def basic_fit(+f: Nat,+b: Nat,hi: N.lt(f,L.pow2(b))) -> N.le(2n+Nat.mul(f,4n),L.pow2(Nat.add(b,2n))):
  +p = Nat.mul(L.pow2(b),4n)
  +w = L.pow2(Nat.add(b,2n))
  Cell.le_right_at(2n+Nat.mul(f,4n),p,w,Power.split_power(b,2n,Nat.add(b,2n),{==}),Fit.endpoint_fit(f,Nat.mul(f,4n),L.pow2(b),{==},hi))

def native(+cap: Nat,+hal: Nat,+f: F.W2,+near: Bool,+bits: Nat,+word: {L.pow2(32n) == cap : Nat},double: {Nat.add(hal,hal) == cap : Nat},
    +hp: N.lt(0n,hal),lim: {L.pow2(63n) == Nat.mul(hal,cap) : Nat},
    lim_fit: N.le(Nat.mul(hal,cap),Product.block(cap)),width: N.le(bits,53n),high: N.lt(W.rank(cap,f),L.pow2(bits)),pos: N.lt(0n,W.rank(cap,f))) ->
    Operands<cap,f,near>:
  +x = W.rank(cap,f)
  +m = Nat.mul(x,4n)
  +w = L.pow2(Nat.add(bits,2n))
  +r = Nat.mul(hal,cap)
  +b = Product.block(cap)
  +exp = N.lt_of_le_of_lt(Nat.add(bits,2n),55n,63n,N.add_le_add_right(bits,53n,2n,width),{==})
  +top = Floor.lt_right_at(w,L.pow2(63n),r,lim,Field.pow2_lt(Nat.add(bits,2n),63n,exp))
  +room = N.lt_of_le_of_lt(2n+m,w,r,basic_fit(x,bits,high),top)
  +one = N.succ_le_of_lt(0n,x,pos)
  +nz = N.lt_of_lt_of_le(2n,4n,m,{==},N.mul_le_mul_right(1n,x,4n,one))
  +raw = N.lt_of_le_of_lt(m,2n+m,r,N.le_add_left(m,2n),room)
  prepared(cap,hal,f,near,word,double,hp,m,Limbs.scaled(cap,f,word,N.lt_of_lt_of_le(m,r,b,raw,lim_fit)),{==},room,nz)
