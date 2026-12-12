import Base
import ./add-aligned-proof.bend as A
import ./add-aligned-residue-proof.bend as R
import ./add-dyadic-proof.bend as D
import ./decimal-fast-rational-proof.bend as Order
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def target_scaled(same: Bool,+a: Nat,+x: Nat,+d: Nat,ordered: N.le(x,a)) -> {Nat.mul(D.combine(same,a,x),d) == A.target(same,a,Nat.mul(x,d),d) : Nat}:
  match same:
    case True{}: D.scaled_sum(True{},a,x,d,ordered)
    case False{}: D.scaled_sum(False{},a,x,d,ordered)

def remainder_zero(+q: Nat,+r: Nat,+d: Nat,+v: Nat,+C: Nat,+pos: N.lt(0n,d),fit: N.lt(r,d),
    exact: {R.source(q,d,r) == C : Nat},whole: {Nat.mul(v,d) == C : Nat}) -> {r == 0n : Nat}:
  +u = Nat.mul(v,d)
  +multiple = Equal.trans(Nat,R.source(v,d,0n),u,C,N.add_zero(u),whole)
  Equal.trans(Nat,r,Nat.mod(C,d),0n,L.mod_unique(q,r,C,d,fit,exact),Equal.sym(Nat,0n,Nat.mod(C,d),L.mod_unique(v,0n,C,d,pos,multiple)))

def short_gap(+same: Bool,+a: Nat,+m: Nat,+b: Nat,+scale: Nat,+k: Nat,+q: Nat,+r: Nat,
    room: N.le(k,64n),block: {L.pow2(64n) == scale : Nat},rank: {Nat.mul(m,scale) == b : Nat},
    ordered: N.le(b,Nat.mul(a,L.pow2(k))),fit: N.lt(r,L.pow2(k)),exact: {R.source(q,L.pow2(k),r) == A.target(same,a,b,L.pow2(k)) : Nat}) -> {r == 0n : Nat}:
  +c = Nat.sub(64n,k)
  +d = L.pow2(k)
  +x = Nat.mul(m,L.pow2(c))
  +t = A.target(same,a,b,d)
  +v = D.combine(same,a,x)
  +pos = Field.pow2_pos(k)
  +pow = D.exponent_fit(m,64n,k,c,N.sub_add_cancel(64n,k,room))
  +b_eq = Equal.trans(Nat,Nat.mul(x,d),Nat.mul(m,L.pow2(64n)),b,pow,
    (%Equal.sym(Nat,L.pow2(64n),scale,block) : {Nat.mul(m,_) == b : Nat}; rank))
  +le = Order.reduce_le(Nat.is_le(x,a),x,a,d,{==},pos,(%Equal.sym(Nat,Nat.mul(x,d),b,b_eq) : N.le(_,Nat.mul(a,d)); ordered))
  +whole : {Nat.mul(v,d) == t : Nat} = (%b_eq : {Nat.mul(v,d) == A.target(same,a,_,d) : Nat}; target_scaled(same,a,x,d,le))
  remainder_zero(q,r,d,v,t,pos,fit,exact,whole)

def at(wide: Bool,+same: Bool,+a: Nat,+m: Nat,+b: Nat,+scale: Nat,+k: Nat,+q: Nat,+r: Nat,
    flag: {Nat.is_lt(64n,k) == wide : Bool},block: {L.pow2(64n) == scale : Nat},rank: {Nat.mul(m,scale) == b : Nat},
    ordered: N.le(b,Nat.mul(a,L.pow2(k))),fit: N.lt(r,L.pow2(k)),exact: {R.source(q,L.pow2(k),r) == A.target(same,a,b,L.pow2(k)) : Nat},
    loss: N.lt(0n,r)) -> N.lt(64n,k):
  match wide:
    case True{}: flag
    case False{}:
      +zero = short_gap(same,a,m,b,scale,k,q,r,N.le_of_not_lt(64n,k,flag),block,rank,ordered,fit,exact)
      Empty.absurd(N.lt(64n,k),N.lt_irrefl(0n)((%zero : N.lt(0n,_); loss)))