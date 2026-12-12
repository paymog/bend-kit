import Base
import ./f64.bend as F
import ./decimal-fast-div10-proof.bend as Div
import ./decimal-nearest-proof.bend as W
import ./decimal-neighbors-proof.bend as Neighbors
import ./round-remainder-proof.bend as Rem
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def lt_rank(+cap: Nat,+a: Nat,+x: Nat,+b: Nat,+y: Nat,high: N.lt(a,b),room: N.lt(x,cap)) -> N.lt(Div.push(cap,a,x),Div.push(cap,b,y)):
  +lo = Nat.mul(b,cap)
  N.lt_of_lt_of_le(Div.push(cap,a,x),lo,Div.push(cap,b,y),Rem.rem_lt(cap,a,x,b,high,room),N.le_add_right(lo,y))

def natural_ge(+a: U32,+b: U32) -> {U32.is_ge(a,b) == Nat.is_le(U32.to_nat(b),U32.to_nat(a)) : Bool}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +c = Nat.cmp(x,y)
  Equal.trans(Bool,U32.is_ge(a,b),Cmp.is_ge(c),Nat.is_le(y,x),
    Equal.cong(Cmp,Bool,Cmp.is_ge,U32.cmp(a,b),c,L.u32_cmp_nat(a,b)),Neighbors.reversed(x,y,True{}))

def same_high(+m: Nat,+a: Nat,+b: Nat) -> {Nat.is_le(Nat.add(m,a),Nat.add(m,b)) == Nat.is_le(a,b) : Bool}:
  +x = Nat.add(m,a)
  +y = Nat.add(m,b)
  +p = Nat.add(a,m)
  +q = Nat.add(b,m)
  Equal.trans(Bool,Nat.is_le(x,y),Nat.is_le(p,q),Nat.is_le(a,b),
    Equal.trans(Bool,Nat.is_le(x,y),Nat.is_le(p,y),Nat.is_le(p,q),Equal.cong(Nat,Bool,j => Nat.is_le(j,y),x,p,N.add_comm(m,a)),
      Equal.cong(Nat,Bool,j => Nat.is_le(p,j),y,q,N.add_comm(m,b))),
    Equal.sym(Bool,Nat.is_le(a,b),Nat.is_le(p,q),N.add_le_add_iff_right(a,b,m)))

def cmp_bound(c: Cmp,+cap: Nat,+a: U32,+x: U32,+b: U32,+y: U32,
    w_eq: {U32.cmp(a,b) == c : Cmp},n_eq: {Nat.cmp(U32.to_nat(a),U32.to_nat(b)) == c : Cmp},
    x_ok: N.lt(U32.to_nat(x),cap),y_ok: N.lt(U32.to_nat(y),cap)) ->
    {F.W2.ge.hi(Cmp.is_gt(c),Cmp.is_eq(c),x,y) == Nat.is_le(W.rank(cap,F.W2{b,y}),W.rank(cap,F.W2{a,x})) : Bool}:
  match c:
    case LT{}:
      +cmp = Equal.cong(Cmp,Bool,Cmp.is_lt,Nat.cmp(U32.to_nat(a),U32.to_nat(b)),LT{},n_eq)
      +l = W.rank(cap,F.W2{a,x})
      +r = W.rank(cap,F.W2{b,y})
      Equal.sym(Bool,Nat.is_le(r,l),False{},N.not_le_of_lt(l,r,lt_rank(cap,U32.to_nat(a),U32.to_nat(x),U32.to_nat(b),U32.to_nat(y),cmp,x_ok)))
    case EQ{}:
      +eq = Packed.u32_eq_true(a,b,Equal.cong(Cmp,Bool,Cmp.is_eq,U32.cmp(a,b),EQ{},w_eq))
      %eq : {U32.is_ge(x,y) == Nat.is_le(W.rank(cap,F.W2{_,y}),W.rank(cap,F.W2{a,x})) : Bool}
      +h = Nat.mul(U32.to_nat(a),cap)
      +p = U32.to_nat(x)
      +q = U32.to_nat(y)
      Equal.trans(Bool,U32.is_ge(x,y),Nat.is_le(q,p),Nat.is_le(Nat.add(h,q),Nat.add(h,p)),natural_ge(x,y),
        Equal.sym(Bool,Nat.is_le(Nat.add(h,q),Nat.add(h,p)),Nat.is_le(q,p),same_high(h,q,p)))
    case GT{}:
      +xy = Equal.cong(Cmp,Bool,Cmp.is_gt,Nat.cmp(U32.to_nat(a),U32.to_nat(b)),GT{},n_eq)
      +x0 = U32.to_nat(a)
      +y0 = U32.to_nat(b)
      +cmp = Equal.trans(Bool,Nat.is_lt(y0,x0),Cmp.is_gt(Nat.cmp(x0,y0)),True{},
        Equal.sym(Bool,Cmp.is_gt(Nat.cmp(x0,y0)),Nat.is_lt(y0,x0),Neighbors.reversed(x0,y0,False{})),xy)
      +l = W.rank(cap,F.W2{b,y})
      +r = W.rank(cap,F.W2{a,x})
      Equal.sym(Bool,Nat.is_le(l,r),True{},N.le_of_lt(l,r,lt_rank(cap,y0,U32.to_nat(y),x0,U32.to_nat(x),cmp,y_ok)))

def word_ge(+cap: Nat,+a: U32,+x: U32,+b: U32,+y: U32,x_ok: N.lt(U32.to_nat(x),cap),y_ok: N.lt(U32.to_nat(y),cap)) ->
    {F.W2.ge(F.W2{a,x},F.W2{b,y}) == Nat.is_le(W.rank(cap,F.W2{b,y}),W.rank(cap,F.W2{a,x})) : Bool}:
  +c = U32.cmp(a,b)
  cmp_bound(c,cap,a,x,b,y,{==},Equal.sym(Cmp,c,Nat.cmp(U32.to_nat(a),U32.to_nat(b)),L.u32_cmp_nat(a,b)),x_ok,y_ok)

def ge(+cap: Nat,first: F.W2,second: F.W2,+word: {L.pow2(32n) == cap : Nat}) ->
    {F.W2.ge(first,second) == Nat.is_le(W.rank(cap,second),W.rank(cap,first)) : Bool}:
  match first second:
    case F.W2{a,+x} F.W2{b,+y}:
      word_ge(cap,a,x,b,y,(%word : N.lt(U32.to_nat(x),_); L.u32_to_nat_lt(x)),(%word : N.lt(U32.to_nat(y),_); L.u32_to_nat_lt(y)))
