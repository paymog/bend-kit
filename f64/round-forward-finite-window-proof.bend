import Base
import ./decimal-reader-seed-proof.bend as Seed
import ./decimal-neighbors-proof.bend as Near
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-reader-midpoint-transport-proof.bend as Cell
import ./round-forward-midpoint-proof.bend as Move
import ./decimal-reader-grid-transport-proof.bend as Aligned
import ./decimal-reader-grid-proof.bend as Grid
import ./decimal-estimate-room-proof.bend as Pow
import ./round-forward-ledger-proof.bend as Ledger
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def upper_power(+a: Nat,+t: Nat,+D: Nat) -> {Nat.mul(L.pow2(Nat.add(a,t)),D) == Nat.mul(L.pow2(t),Nat.mul(L.pow2(a),D)) : Nat}:
  +x = L.pow2(a)
  +y = L.pow2(t)
  +n = L.pow2(Nat.add(a,t))
  +p = Nat.mul(y,x)
  +eq = Equal.trans(Nat,n,Nat.mul(x,y),p,Field.pow2_add(a,t),N.mul_comm(x,y))
  Equal.trans(Nat,Nat.mul(n,D),Nat.mul(p,D),Nat.mul(y,Nat.mul(x,D)),Equal.cong(Nat,Nat,u => Nat.mul(u,D),n,p,eq),N.mul_assoc(y,x,D))

def center_power(+m: Nat,+a: Nat,+t: Nat,+D: Nat) ->
    {Nat.mul(Nat.mul(m,L.pow2(Nat.add(Nat.add(a,t),1n))),D) == Nat.mul(Nat.mul(m,L.pow2(Nat.add(t,1n))),Nat.mul(L.pow2(a),D)) : Nat}:
  +x = L.pow2(a)
  +y = L.pow2(Nat.add(t,1n))
  +z = L.pow2(Nat.add(Nat.add(a,t),1n))
  +out = Nat.mul(Nat.mul(m,y),Nat.mul(x,D))
  +p = Equal.trans(Nat,z,L.pow2(Nat.add(a,Nat.add(t,1n))),Nat.mul(y,x),
    Equal.cong(Nat,Nat,L.pow2,Nat.add(Nat.add(a,t),1n),Nat.add(a,Nat.add(t,1n)),N.add_assoc(a,t,1n)),
    Equal.trans(Nat,L.pow2(Nat.add(a,Nat.add(t,1n))),Nat.mul(x,y),Nat.mul(y,x),Field.pow2_add(a,Nat.add(t,1n)),N.mul_comm(x,y)))
  Equal.trans(Nat,Nat.mul(Nat.mul(m,z),D),Nat.mul(Nat.mul(m,Nat.mul(y,x)),D),out,Equal.cong(Nat,Nat,j => Nat.mul(Nat.mul(m,j),D),z,Nat.mul(y,x),p),
    Equal.trans(Nat,Nat.mul(Nat.mul(m,Nat.mul(y,x)),D),Nat.mul(Nat.mul(Nat.mul(m,y),x),D),out,
      Equal.cong(Nat,Nat,j => Nat.mul(j,D),Nat.mul(m,Nat.mul(y,x)),Nat.mul(Nat.mul(m,y),x),Equal.sym(Nat,Nat.mul(Nat.mul(m,y),x),Nat.mul(m,Nat.mul(y,x)),N.mul_assoc(m,y,x))),
      N.mul_assoc(Nat.mul(m,y),x,D)))

def reify(+even: Bool,+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+t: Nat,
    inside: Near.Contains(even,Nat.mul(Nat.mul(m,L.pow2(Nat.add(t,1n))),Nat.mul(L.pow2(a),D)),Nat.mul(2n,L.pow2(q)),Nat.mul(L.pow2(a),D),Nat.mul(L.pow2(t),Nat.mul(L.pow2(a),D)),C)) ->
    Mid.rational_at(even,Seed.model(m,a,q,t),C,D):
  +r = Nat.mul(Nat.mul(m,L.pow2(Nat.add(Nat.add(a,t),1n))),D)
  +p = Nat.mul(L.pow2(a),D)
  +u = Nat.mul(L.pow2(Nat.add(a,t)),D)
  +span = L.pow2(Nat.add(q,1n))
  +stride = Equal.trans(Nat,span,Nat.mul(L.pow2(q),2n),Nat.mul(2n,L.pow2(q)),Field.pow2_add(q,1n),N.mul_comm(L.pow2(q),2n))
  %Equal.sym(Nat,r,Nat.mul(Nat.mul(m,L.pow2(Nat.add(t,1n))),p),center_power(m,a,t,D)) : Near.Contains(even,_,span,p,u,C)
  %Equal.sym(Nat,span,Nat.mul(2n,L.pow2(q)),stride) : Near.Contains(even,Nat.mul(Nat.mul(m,L.pow2(Nat.add(t,1n))),p),_,p,u,C)
  %Equal.sym(Nat,u,Nat.mul(L.pow2(t),p),upper_power(a,t,D)) : Near.Contains(even,Nat.mul(Nat.mul(m,L.pow2(Nat.add(t,1n))),p),Nat.mul(2n,L.pow2(q)),p,_,C)
  inside

def exact(+even: Bool,+m: Nat,+n: Nat,+d: Nat,+C: Nat,+D: Nat,+x: Nat,+bias: Nat,+a: Nat,+q: Nat,+t: Nat,+k: Nat,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,x,C,D,bias),
    exp: {Nat.add(a,bias) == Nat.add(k,Nat.add(x,q)) : Nat},
    cell: Cell.Margins(even,Nat.mul(Nat.mul(m,L.pow2(Nat.add(t,1n))),Nat.mul(L.pow2(k),d)),Nat.mul(n,2n),Nat.mul(L.pow2(k),d),Nat.mul(L.pow2(t),Nat.mul(L.pow2(k),d)))) ->
    Mid.rational_at(even,Seed.model(m,a,q,t),C,D):
  +A = L.pow2(a)
  +Q = L.pow2(q)
  +X = L.pow2(x)
  +P = L.pow2(bias)
  +K = L.pow2(k)
  +f = Nat.mul(d,P)
  +hd = Nat.mul(X,D)
  +src = Nat.mul(Nat.mul(n,X),D)
  +dst = Nat.mul(C,f)
  +cross = Equal.trans(Nat,dst,src,Nat.mul(n,hd),Equal.sym(Nat,src,dst,ratio),N.mul_assoc(n,X,D))
  reify(even,m,C,D,a,q,t,Move.aligned(even,m,L.pow2(Nat.add(t,1n)),L.pow2(t),A,Q,C,D,n,d,P,X,K,
    Grid.mul_pos(d,P,dp,Field.pow2_pos(bias)),Grid.mul_pos(hd,Q,Grid.mul_pos(X,D,Field.pow2_pos(x),Dp),Field.pow2_pos(q)),
    cross,Aligned.powered(a,bias,k,x,q,exp),cell))
