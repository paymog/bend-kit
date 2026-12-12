import Base
import ./myers-clip-proof.bend as C
import ./myers-index-probe-proof.bend as I
import ./myers-match-proof.bend as M
import ./myers-meeting-bound-proof.bend as B
import ./myers-segment-proof.bend as G
import bend-mathlib@0.8.0.0/nat.bend as N

def edge_sum(+d: Nat,+e: Nat,+x: Nat,+y: Nat,+s: Nat,+n: Nat,
  span: {s == 1n+Nat.add(x,y) : Nat},total: {n == Nat.add(Nat.add(d,e),s) : Nat}) ->
  {Nat.add(1n+Nat.add(e,y),Nat.add(d,x)) == n : Nat}:
  +h = Nat.add(d,e)
  +u = Nat.add(x,y)
  +p = Nat.add(e,y)
  +q = Nat.add(d,x)
  %Equal.sym(Nat,n,Nat.add(h,s),total) : {1n+Nat.add(p,q) == _ : Nat}
  %Equal.sym(Nat,s,1n+u,span) : {1n+Nat.add(p,q) == Nat.add(h,_) : Nat}
  %Equal.sym(Nat,Nat.add(h,1n+u),1n+Nat.add(h,u),N.add_succ(h,u)) : {1n+Nat.add(p,q) == _ : Nat}
  Equal.cong(Nat,Nat,z => 1n+z,Nat.add(p,q),Nat.add(h,u),
    Equal.trans(Nat,Nat.add(p,q),Nat.add(q,p),Nat.add(h,u),N.add_comm(p,q),B.zip_sums(d,x,e,y)))

def before(+f: Nat,+r: Nat,+n: Nat,eq: {Nat.add(1n+r,f) == n : Nat}) -> N.lt(f,n):
  %eq : N.lt(f,_)
  N.lt_of_lt_of_le(f,1n+f,Nat.add(1n+r,f),N.lt_succ_self(f),N.succ_le_succ(f,Nat.add(r,f),N.le_add_left(f,r)))

def after(+f: Nat,+r: Nat,+n: Nat,eq: {Nat.add(1n+r,f) == n : Nat}) -> N.lt(r,n):
  %eq : N.lt(r,_)
  N.lt_of_lt_of_le(r,1n+r,Nat.add(1n+r,f),N.lt_succ_self(r),N.le_add_right(1n+r,f))

def reflect(+a: C.Chars(),+f: Nat,+r: Nat,+seed: Char,+eq: {Nat.add(1n+r,f) == I.width(a) : Nat}) ->
  {G.get(seed,G.rev(a),r) == G.get(seed,a,f) : Char}:
  +n = I.width(a)
  +at = Nat.sub(n,1n+r)
  +e : {at == f : Nat} = (%eq : {Nat.sub(_,1n+r) == f : Nat}; N.add_sub_cancel_left(1n+r,f))
  %e : {G.get(seed,G.rev(a),r) == G.get(seed,a,_) : Char}
  G.reverse_at(a,r,seed,after(f,r,n,eq))

def compared(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+p: Nat,+seed: Char,
  ea: N.lt(Nat.add(d,p),I.width(a)),eb: N.lt(Nat.add(i,p),I.width(b))) ->
  {M.test(a,b,d,i,p) == Char.is_eq(G.get(seed,a,Nat.add(d,p)),G.get(seed,b,Nat.add(i,p))) : Bool}:
  +x = Nat.add(d,p)
  +y = Nat.add(i,p)
  +c = Char.is_eq(G.get(seed,a,x),G.get(seed,b,y))
  %Equal.sym(Bool,M.test(a,b,d,i,p),Bool.and(Bool.and(Nat.is_lt(x,I.width(a)),Nat.is_lt(y,I.width(b))),c),I.probe(a,b,d,i,p,seed)) : {_ == c : Bool}
  %Equal.sym(Bool,Nat.is_lt(x,I.width(a)),True{},ea) : {Bool.and(Bool.and(_,Nat.is_lt(y,I.width(b))),c) == c : Bool}
  %Equal.sym(Bool,Nat.is_lt(y,I.width(b)),True{},eb) : {Bool.and(_,c) == c : Bool}
  {==}

def mirror(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+e: Nat,+j: Nat,+f: Nat,+r: Nat,+s: Nat,
  +span: {s == 1n+Nat.add(f,r) : Nat},old: {I.width(a) == Nat.add(Nat.add(d,e),s) : Nat},new: {I.width(b) == Nat.add(Nat.add(i,j),s) : Nat},
  ok: {M.test(a,b,d,i,f) == True{} : Bool}) -> {M.test(G.rev(a),G.rev(b),e,j,r) == True{} : Bool}:
  +x = Nat.add(d,f)
  +y = Nat.add(i,f)
  +u = Nat.add(e,r)
  +v = Nat.add(j,r)
  +ea = edge_sum(d,e,f,r,s,I.width(a),span,old)
  +eb = edge_sum(i,j,f,r,s,I.width(b),span,new)
  +forward = compared(a,b,d,i,f,'a',before(x,u,I.width(a),ea),before(y,v,I.width(b),eb))
  +reverse = compared(G.rev(a),G.rev(b),e,j,r,'a',
    (%Equal.sym(Nat,I.width(G.rev(a)),I.width(a),G.rev_width(a)) : N.lt(u,_); after(x,u,I.width(a),ea)),
    (%Equal.sym(Nat,I.width(G.rev(b)),I.width(b),G.rev_width(b)) : N.lt(v,_); after(y,v,I.width(b),eb)))
  %Equal.sym(Bool,M.test(G.rev(a),G.rev(b),e,j,r),Char.is_eq(G.get('a',G.rev(a),u),G.get('a',G.rev(b),v)),reverse) : {_ == True{} : Bool}
  %Equal.sym(Char,G.get('a',G.rev(a),u),G.get('a',a,x),reflect(a,x,u,'a',ea)) : {Char.is_eq(_,G.get('a',G.rev(b),v)) == True{} : Bool}
  %Equal.sym(Char,G.get('a',G.rev(b),v),G.get('a',b,y),reflect(b,y,v,'a',eb)) : {Char.is_eq(G.get('a',a,x),_) == True{} : Bool}
  %forward : {_ == True{} : Bool}
  ok
