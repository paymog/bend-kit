import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./restoring-word-proof.bend as Word
import ./sqrt-restoring-math-proof.bend as Math
import ./sqrt-restoring-trial-proof.bend as Trial
import ./sqrt-advance-proof.bend as Advance
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def square_le(+x: Nat,+y: Nat,+le: N.le(x,y)) -> N.le(Math.square(x),Math.square(y)):
  +mid = Nat.mul(x,y)
  N.le_trans(Math.square(x),mid,Math.square(y),N.mul_le_mul_left(x,y,x,le),N.mul_le_mul_right(x,y,y,le))

def root_at(small: Bool,+q: Nat,+r: Nat,+p: Nat,+bound: Nat,
    test: {Nat.is_lt(q,bound) == small : Bool},ledger: {Nat.add(Math.square(q),r) == p : Nat},fit: N.lt(p,Math.square(bound))) ->
    N.lt(q,bound):
  match small:
    case True{}: test
    case False{}:
      +low = Math.square(bound)
      +hi = Math.square(q)
      +step : N.le(hi,p) = (%ledger : N.le(hi,_); N.le_add_right(hi,r))
      Empty.absurd(N.lt(q,bound),N.lt_irrefl(low)(N.lt_of_le_of_lt(low,p,low,
        N.le_trans(low,hi,p,square_le(bound,q,N.le_of_not_lt(q,bound,test)),step),fit)))

def high_room(+q: Nat,+r: Nat,+b: Nat,small: N.lt(q,b),rem: N.lt(r,Math.trial(q))) -> N.lt(r,Nat.double(b)):
  +two = Nat.double(q)
  +mid = Nat.double(1n+q)
  +top = Nat.double(b)
  +rank = N.succ_le_of_lt(q,b,small)
  N.lt_of_lt_of_le(r,1n+two,top,rem,N.le_trans(1n+two,mid,top,N.le_succ(1n+two),N.double_le_double(1n+q,b,rank)))

def fit_at(+n: Nat,+bound: Nat,+limit: Nat,fit: N.lt(n,bound),room: N.le(Nat.double(bound),limit)) -> N.lt(n,limit):
  +top = Nat.double(bound)
  +mid = Nat.add(bound,bound)
  +le : N.le(bound,top) = (%Equal.sym(Nat,top,mid,N.double_eq_add(bound)) : N.le(bound,_); N.le_add_right(bound,bound))
  N.lt_of_lt_of_le(n,bound,limit,fit,N.le_trans(bound,top,limit,le,room))

def lt_left(+x: Nat,+y: Nat,+top: Nat,eq: {x == y : Nat},fit: N.lt(y,top)) -> N.lt(x,top):
  %Equal.sym(Nat,x,y,eq) : N.lt(_,top)
  fit

def shift_room(+base: Nat,+half: Nat,+bound: Nat,+w: F.W2,+word: {L.pow2(32n) == base : Nat},+halfword: {L.pow2(31n) == half : Nat},
    +fit: N.lt(W.rank(base,w),bound),+room: N.le(Nat.double(bound),Nat.mul(half,base))) ->
    N.lt(W.rank(base,w),Nat.mul(half,base)) & N.lt(W.rank(base,F.W2.shl1(w,0)),Nat.mul(half,base)):
  +n = W.rank(base,w)
  +limit = Nat.mul(half,base)
  +next = W.rank(base,F.W2.shl1(w,0))
  +current = fit_at(n,bound,limit,fit,room)
  +hi = N.lt_of_lt_of_le(Nat.double(n),Nat.double(bound),limit,N.double_lt_double(n,bound,fit),room)
  (current,lt_left(next,Nat.double(n),limit,Word.shift(w,False{},base,half,word,halfword,current),hi))

def from_rooms(+base: Nat,+half: Nat,+w: F.W4,+rem: F.W2,+root: F.W2,+prefix: Nat,
    word: {L.pow2(32n) == base : Nat},halfword: {L.pow2(31n) == half : Nat},
    qr: N.lt(W.rank(base,root),Nat.mul(half,base)) & N.lt(W.rank(base,F.W2.shl1(root,0)),Nat.mul(half,base)),
    rr: N.lt(W.rank(base,rem),Nat.mul(half,base)) & N.lt(W.rank(base,F.W2.shl1(rem,0)),Nat.mul(half,base)),
    state: Trial.State(base,prefix,F.SqrtStep{rem,root})) ->
    Trial.State(base,Math.append(prefix,Advance.digit(w)),F.sqrt.advance(w,rem,root)):
  (q0,q1) = qr
  (r0,r1) = rr
  Advance.exact(base,half,w,rem,root,prefix,word,halfword,r0,r1,q0,q1,state)

def advance_from(+base: Nat,+half: Nat,+bound: Nat,+w: F.W4,+rem: F.W2,+root: F.W2,+prefix: Nat,
    +word: {L.pow2(32n) == base : Nat},+halfword: {L.pow2(31n) == half : Nat},
    limit: N.lt(prefix,Math.square(bound)),+room: N.le(Math.quad(bound),Nat.mul(half,base)),
    +ledger: {Nat.add(Math.square(W.rank(base,root)),W.rank(base,rem)) == prefix : Nat},
    +rem_fit: N.lt(W.rank(base,rem),Math.trial(W.rank(base,root)))) ->
    Trial.State(base,Math.append(prefix,Advance.digit(w)),F.sqrt.advance(w,rem,root)):
  +q = W.rank(base,root)
  +r = W.rank(base,rem)
  +q_fit = root_at(Nat.is_lt(q,bound),q,r,prefix,bound,{==},ledger,limit)
  +r_fit = high_room(q,r,bound,q_fit,rem_fit)
  +c = Nat.double(bound)
  +end = Nat.mul(half,base)
  +lo : N.le(c,Math.quad(bound)) =
    (%Equal.sym(Nat,Nat.double(c),Nat.add(c,c),N.double_eq_add(c)) : N.le(c,_); N.le_add_right(c,c))
  from_rooms(base,half,w,rem,root,prefix,word,halfword,
    shift_room(base,half,bound,root,word,halfword,q_fit,N.le_trans(c,Math.quad(bound),end,lo,room)),
    shift_room(base,half,c,rem,word,halfword,r_fit,room),(ledger,rem_fit))

def advance(+base: Nat,+half: Nat,+bound: Nat,+w: F.W4,+rem: F.W2,+root: F.W2,+prefix: Nat,
    word: {L.pow2(32n) == base : Nat},halfword: {L.pow2(31n) == half : Nat},
    limit: N.lt(prefix,Math.square(bound)),room: N.le(Math.quad(bound),Nat.mul(half,base)),
    state: Math.State(W.rank(base,root),W.rank(base,rem),prefix)) ->
    Trial.State(base,Math.append(prefix,Advance.digit(w)),F.sqrt.advance(w,rem,root)):
  (ledger,rem_fit) = state
  advance_from(base,half,bound,w,rem,root,prefix,word,halfword,limit,room,ledger,rem_fit)
