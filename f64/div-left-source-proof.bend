import Base
import ./div-quotient-band-proof.bend as Band
import ./decimal-retained-proof.bend as Strict
import ./decimal-estimate-room-proof.bend as Pow
import ./decimal-cache-product-interval-proof.bend as Order
import ./decimal-fast-floor-proof.bend as Cast
import ./round-forward-ledger-proof.bend as Ledger
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def source(+n: Nat,+d: Nat,+r: Nat,+f: Nat) -> Nat:
  Nat.mul(Nat.add(Nat.mul(n,d),r),f)

def product(+n: Nat,+d: Nat,+f: Nat) -> {Nat.mul(Nat.mul(n,d),f) == Nat.mul(Nat.mul(n,f),d) : Nat}:
  +p = Nat.mul(n,d)
  +q = Nat.mul(n,f)
  Equal.trans(Nat,Nat.mul(p,f),Nat.mul(n,Nat.mul(d,f)),Nat.mul(q,d),N.mul_assoc(n,d,f),
    Equal.trans(Nat,Nat.mul(n,Nat.mul(d,f)),Nat.mul(n,Nat.mul(f,d)),Nat.mul(q,d),
      Equal.cong(Nat,Nat,x => Nat.mul(n,x),Nat.mul(d,f),Nat.mul(f,d),N.mul_comm(d,f)),N.mul_assoc_sym(n,f,d)))

def lower(+n: Nat,+d: Nat,+r: Nat,+f: Nat,+w: Nat,+lo: Nat,
    rank: {w == Nat.mul(n,f) : Nat},bound: N.le(lo,w)) -> N.le(Nat.mul(lo,d),source(n,d,r,f)):
  +nd = Nat.mul(n,d)
  +a = Nat.mul(nd,f)
  +b = Nat.mul(Nat.mul(n,f),d)
  +c = Nat.mul(w,d)
  +le = N.mul_le_mul_right(nd,Nat.add(nd,r),f,N.le_add_right(nd,r))
  +left = Equal.trans(Nat,c,b,a,Equal.cong(Nat,Nat,t => Nat.mul(t,d),w,Nat.mul(n,f),rank),Equal.sym(Nat,a,b,product(n,d,f)))
  N.le_trans(Nat.mul(lo,d),c,source(n,d,r,f),N.mul_le_mul_right(lo,w,d,bound),Order.le_left_at(c,a,source(n,d,r,f),left,le))

def upper(+n: Nat,+d: Nat,+r: Nat,+f: Nat,+w: Nat,+cap: Nat,
    rank: {w == Nat.mul(n,f) : Nat},fit: N.lt(r,d),fp: N.lt(0n,f),edge: N.le(Nat.add(w,f),cap)) -> N.lt(source(n,d,r,f),Nat.mul(cap,d)):
  +x = Nat.add(Nat.mul(n,d),r)
  +y = Nat.mul(1n+n,d)
  +u = Nat.mul(y,f)
  +v = Nat.mul(Nat.mul(1n+n,f),d)
  +p = Nat.add(w,f)
  +q = Nat.mul(p,d)
  +eq = Equal.trans(Nat,u,v,q,product(1n+n,d,f),
    Equal.cong(Nat,Nat,t => Nat.mul(t,d),Nat.mul(1n+n,f),p,Equal.trans(Nat,Nat.mul(1n+n,f),Nat.add(Nat.mul(n,f),f),p,N.succ_mul(n,f),
      Equal.cong(Nat,Nat,t => Nat.add(t,f),Nat.mul(n,f),w,Equal.sym(Nat,w,Nat.mul(n,f),rank)))))
  +lt = Strict.scale_strict(x,y,f,fp,Band.before(n,r,d,x,{==},fit))
  N.lt_of_lt_of_le(source(n,d,r,f),q,Nat.mul(cap,d),Cast.lt_right_at(source(n,d,r,f),u,q,eq,lt),N.mul_le_mul_right(p,cap,d,edge))

def ratio(+n: Nat,+d: Nat,+r: Nat,+x: Nat,+out: Nat,+k: Nat,+C: Nat,+D: Nat,+bias: Nat,
    align: {Nat.add(out,k) == x : Nat},proof: Ledger.Exact(Nat.add(Nat.mul(n,d),r),d,x,C,D,bias)) ->
    Ledger.Exact(source(n,d,r,L.pow2(k)),d,out,C,D,bias):
  +a = Nat.add(Nat.mul(n,d),r)
  +f = L.pow2(k)
  +p = L.pow2(out)
  +q = L.pow2(x)
  +x0 = Nat.mul(a,q)
  +y0 = Nat.mul(Nat.mul(a,f),p)
  +b = Nat.mul(C,Nat.mul(d,L.pow2(bias)))
  +eq = Equal.trans(Nat,Nat.mul(f,p),Nat.mul(p,f),q,N.mul_comm(f,p),Pow.split_power(out,k,x,align))
  +move = Equal.trans(Nat,y0,Nat.mul(a,Nat.mul(f,p)),x0,N.mul_assoc(a,f,p),
    Equal.cong(Nat,Nat,t => Nat.mul(a,t),Nat.mul(f,p),q,eq))
  Equal.trans(Nat,Nat.mul(y0,D),Nat.mul(x0,D),b,Equal.cong(Nat,Nat,t => Nat.mul(t,D),y0,x0,move),proof)

def next_rank(+n: Nat,+f: Nat,+cut: Nat,+w: Nat,+cap: Nat,
    +rank: {w == Nat.mul(n,f) : Nat},+edge: {Nat.mul(cut,f) == cap : Nat},hi: N.lt(w,cap)) -> N.le(Nat.add(w,f),cap):
  +nf = Nat.mul(n,f)
  +cf = Nat.mul(cut,f)
  +x = Nat.add(w,f)
  +y = Nat.mul(1n+n,f)
  +small : N.lt(n,cut) = N.lt_of_mul_lt_mul_right(n,cut,f,
    (%rank : N.lt(_,cf); %Equal.sym(Nat,cf,cap,edge) : N.lt(w,_); hi))
  +eq = Equal.trans(Nat,x,Nat.add(nf,f),y,Equal.cong(Nat,Nat,t => Nat.add(t,f),w,nf,rank),
    Equal.sym(Nat,y,Nat.add(nf,f),N.succ_mul(n,f)))
  Order.le_left_at(x,y,cap,eq,Order.le_right_at(y,cf,cap,edge,N.mul_le_mul_right(1n+n,cut,f,N.succ_le_of_lt(n,cut,small))))

def power_edge(+n: Nat,+w: Nat,+cap: Nat,+k: Nat,+g: Nat,
    size: {Nat.add(g,k) == 117n : Nat},power: {L.pow2(117n) == cap : Nat},
    rank: {w == Nat.mul(n,L.pow2(k)) : Nat},hi: N.lt(w,cap)) -> N.le(Nat.add(w,L.pow2(k)),cap):
  +a = Nat.mul(L.pow2(g),L.pow2(k))
  +eq = Equal.trans(Nat,a,L.pow2(117n),cap,Pow.split_power(g,k,117n,size),power)
  next_rank(n,L.pow2(k),L.pow2(g),w,cap,rank,eq,hi)
