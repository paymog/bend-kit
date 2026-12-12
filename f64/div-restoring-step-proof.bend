import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-quotient-word-proof.bend as Q
import ./decimal-fast-order-proof.bend as Order
import ./restoring-word-proof.bend as WordOps
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def rem(st: F.Step) -> F.W2:
  match st:
    case F.Step{r,q}: r

def quo(st: F.Step) -> F.W4:
  match st:
    case F.Step{r,q}: q

def State(+base: Nat,+divisor: Nat,+prefix: Nat,st: F.Step) -> Data:
  match st:
    case F.Step{+r,+q}:
      +Sigma<{Nat.add(Nat.mul(Q.rank(q,base),divisor),W.rank(base,r)) == prefix : Nat},_ => N.lt(W.rank(base,r),divisor)>

def from_ranks(+base: Nat,+D: Nat,+goal: Nat,+nr: Nat,+nq: Nat,+r: F.W2,+q: F.W4,
    qe: {Q.rank(q,base) == nq : Nat},+re: {W.rank(base,r) == nr : Nat},balance: {Nat.add(Nat.mul(nq,D),nr) == goal : Nat},bound: N.lt(nr,D)) ->
    State(base,D,goal,F.Step{r,q}):
  ((%Equal.sym(Nat,Q.rank(q,base),nq,qe) : {Nat.add(Nat.mul(_,D),W.rank(base,r)) == goal : Nat};
    %Equal.sym(Nat,W.rank(base,r),nr,re) : {Nat.add(Nat.mul(nq,D),_) == goal : Nat}; balance),
   (%Equal.sym(Nat,W.rank(base,r),nr,re) : N.lt(_,D); bound))

def prefix_step(+b: Bool,+c: Bool,+q: Nat,+d: Nat,+r: Nat,+s: Nat,+prefix: Nat,
    ledger: {Nat.add(Nat.mul(q,d),r) == prefix : Nat},rem_eq: {Nat.add(L.scale(b,d),s) == L.bit(c,r) : Nat}) ->
    {Nat.add(Nat.mul(L.bit(b,q),d),s) == L.bit(c,prefix) : Nat}:
  +p = Nat.add(Nat.mul(q,d),r)
  Equal.trans(Nat,Nat.add(Nat.mul(L.bit(b,q),d),s),L.bit(c,p),L.bit(c,prefix),L.divmod_step_eq(b,c,q,d,r,s,rem_eq),
    Equal.cong(Nat,Nat,z => L.bit(c,z),p,prefix,ledger))

def emitted(flag: Bool,+base: Nat,+half: Nat,+r: F.W2,+q: F.W4,+d: F.W2,+inbit: Bool,+n: Nat,
    +width: {L.pow2(32n) == base : Nat},+halfword: {L.pow2(31n) == half : Nat},
    clear: {Q.top_u32(Q.high_word(q)) == False{} : Bool},+room: N.lt(W.rank(base,r),Nat.mul(half,base)),
    +test: {Nat.is_le(W.rank(base,d),W.rank(base,F.W2.shl1(r,F.u01(inbit)))) == flag : Bool},
    +ledger: {Nat.add(Nat.mul(Q.rank(q,base),W.rank(base,d)),W.rank(base,r)) == n : Nat},small: N.lt(W.rank(base,r),W.rank(base,d))) ->
    State(base,W.rank(base,d),L.bit(inbit,n),F.div.ge(flag,F.W2.shl1(r,F.u01(inbit)),F.W4.shl1(q),d)):
  match flag:
    case False{}:
      +R = W.rank(base,r)
      +A = Q.rank(q,base)
      +D = W.rank(base,d)
      +r1 = F.W2.shl1(r,F.u01(inbit))
      +v = W.rank(base,r1)
      +v1 = L.bit(inbit,R)
      +re = WordOps.shift(r,inbit,base,half,width,halfword,room)
      +s0 : {Nat.add(L.scale(False{},D),v1) == L.bit(inbit,R) : Nat} = {==}
      +balance = prefix_step(False{},inbit,A,D,R,v1,n,ledger,s0)
      +bound : N.lt(v1,D) = (%re : N.lt(_,D); N.lt_of_not_le(D,v,test))
      from_ranks(base,D,L.bit(inbit,n),v1,L.bit(False{},A),r1,F.W4.shl1(q),Q.append_exact(q,False{},base,width,clear),re,balance,bound)
    case True{}:
      +R = W.rank(base,r)
      +A = Q.rank(q,base)
      +D = W.rank(base,d)
      +r1 = F.W2.shl1(r,F.u01(inbit))
      +r2 = F.W2.sub(r1,d)
      +v = W.rank(base,r1)
      +v2 = W.rank(base,r2)
      +v1 = L.bit(inbit,R)
      +re = WordOps.shift(r,inbit,base,half,width,halfword,room)
      +s0 : {Nat.add(D,v2) == v1 : Nat} =
        Equal.trans(Nat,Nat.add(D,v2),Nat.add(v2,D),v1,N.add_comm(D,v2),
          Equal.trans(Nat,Nat.add(v2,D),v,v1,WordOps.subtract(base,r1,d,width,test),re))
      +balance = prefix_step(True{},inbit,A,D,R,v2,n,ledger,s0)
      from_ranks(base,D,L.bit(inbit,n),v2,L.bit(True{},A),r2,F.W4.set0(F.W4.shl1(q)),Q.append_exact(q,True{},base,width,clear),{==},balance,
        L.remainder_lt(D,v2,inbit,R,s0,small))

def advance_at(+base: Nat,+half: Nat,+r: F.W2,+q: F.W4,+d: F.W2,+inbit: Bool,+n: Nat,
    +width: {L.pow2(32n) == base : Nat},+halfword: {L.pow2(31n) == half : Nat},
    clear: {Q.top_u32(Q.high_word(q)) == False{} : Bool},room: N.lt(W.rank(base,r),Nat.mul(half,base)),
    ledger: {Nat.add(Nat.mul(Q.rank(q,base),W.rank(base,d)),W.rank(base,r)) == n : Nat},small: N.lt(W.rank(base,r),W.rank(base,d))) ->
    State(base,W.rank(base,d),L.bit(inbit,n),F.div.rem(F.W2.shl1(r,F.u01(inbit)),F.W4.shl1(q),d)):
  +r1 = F.W2.shl1(r,F.u01(inbit))
  +test = Equal.sym(Bool,F.W2.ge(r1,d),Nat.is_le(W.rank(base,d),W.rank(base,r1)),Order.ge(base,r1,d,width))
  emitted(F.W2.ge(r1,d),base,half,r,q,d,inbit,n,width,halfword,clear,room,test,ledger,small)

def step(+base: Nat,+half: Nat,st: F.Step,+d: F.W2,+ma: F.W2,+p: Nat,+inbit: Bool,+n: Nat,
    +width: {L.pow2(32n) == base : Nat},+halfword: {L.pow2(31n) == half : Nat},
    bit: {F.div.bit(p,ma) == F.u01(inbit) : U32},clear: {Q.top_u32(Q.high_word(quo(st))) == False{} : Bool},
    +small_d: N.le(W.rank(base,d),Nat.mul(half,base)),valid: State(base,W.rank(base,d),n,st)) ->
    State(base,W.rank(base,d),L.bit(inbit,n),F.div.advance(p,st,d,ma)):
  match st:
    case F.Step{+r,+q}:
      (+balance,+small) = valid
      +room = N.lt_of_lt_of_le(W.rank(base,r),W.rank(base,d),Nat.mul(half,base),small,small_d)
      %Equal.sym(U32,F.div.bit(p,ma),F.u01(inbit),bit) :
        State(base,W.rank(base,d),L.bit(inbit,n),F.div.rem(F.W2.shl1(r,_),F.W4.shl1(q),d))
      advance_at(base,half,r,q,d,inbit,n,width,halfword,clear,room,balance,small)
