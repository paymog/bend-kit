import Base
import ./f64.bend as F
import ./sqrt-restoring-math-proof.bend as Math
import ./decimal-nearest-proof.bend as W
import ./decimal-fast-order-proof.bend as Order
import ./restoring-word-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def State(+base: Nat,+prefix: Nat,st: F.SqrtStep) -> Type:
  match st:
    case F.SqrtStep{r,q}: Math.State(W.rank(base,q),W.rank(base,r),prefix)

def ranked(+base: Nat,+r: F.W2,+q: F.W2,+p: Nat,+u: Nat,+v: Nat,
    rr: {W.rank(base,r) == u : Nat},qq: {W.rank(base,q) == v : Nat},pr: Math.State(v,u,p)) -> State(base,p,F.SqrtStep{r,q}):
  %Equal.sym(Nat,W.rank(base,r),u,rr) : Math.State(W.rank(base,q),_,p)
  %Equal.sym(Nat,W.rank(base,q),v,qq) : Math.State(_,u,p)
  pr

def run(ge: Bool,+base: Nat,+p: Nat,+q: Nat,+r: Nat,+digit: Nat,+rem: F.W2,+root: F.W2,+trial: F.W2,
    word: {L.pow2(32n) == base : Nat},inc_rank: {W.rank(base,F.W2.inc(root)) == 1n+W.rank(base,root) : Nat},
    +qr: {W.rank(base,root) == Nat.double(q) : Nat},+rr: {W.rank(base,rem) == Math.append(r,digit) : Nat},
    tr: {W.rank(base,trial) == Math.trial(Nat.double(q)) : Nat},
    test: {Nat.is_le(W.rank(base,trial),W.rank(base,rem)) == ge : Bool},
    ledger: {Nat.add(Math.square(q),r) == p : Nat},fit: N.lt(r,Math.trial(q)),digits: N.lt(digit,4n)) ->
    State(base,Math.append(p,digit),F.sqrt.step(ge,rem,root,trial)):
  match ge:
    case False{}:
      +a = Math.append(r,digit)
      +t = Math.trial(Nat.double(q))
      +small : N.lt(a,t) = (%rr : N.lt(_,t); %tr : N.lt(W.rank(base,rem),_);
        N.lt_of_not_le(W.rank(base,trial),W.rank(base,rem),test))
      ranked(base,rem,root,Math.append(p,digit),a,Nat.double(q),rr,qr,Math.unchanged(q,r,p,digit,ledger,small))
    case True{}:
      +rem2 = F.W2.sub(rem,trial)
      +root2 = F.W2.inc(root)
      +a = W.rank(base,rem2)
      +t = W.rank(base,trial)
      +x = W.rank(base,rem)
      +tt = Math.trial(Nat.double(q))
      +n = W.rank(base,root)
      +b = Nat.double(q)
      +sub : {Nat.add(a,tt) == Math.append(r,digit) : Nat} =
        (%tr : {Nat.add(a,_) == Math.append(r,digit) : Nat};
         Equal.trans(Nat,Nat.add(a,t),x,Math.append(r,digit),Word.subtract(base,rem,trial,word,test),rr))
      +inc = Equal.trans(Nat,W.rank(base,root2),1n+n,1n+b,inc_rank,Equal.cong(Nat,Nat,k => 1n+k,n,b,qr))
      ranked(base,rem2,root2,Math.append(p,digit),a,1n+b,{==},inc,Math.bumped(q,r,p,digit,a,ledger,fit,digits,sub))

def exact(+base: Nat,+p: Nat,+q: Nat,+r: Nat,+digit: Nat,+rem: F.W2,+root: F.W2,+trial: F.W2,
    +word: {L.pow2(32n) == base : Nat},inc_rank: {W.rank(base,F.W2.inc(root)) == 1n+W.rank(base,root) : Nat},
    qr: {W.rank(base,root) == Nat.double(q) : Nat},rr: {W.rank(base,rem) == Math.append(r,digit) : Nat},
    tr: {W.rank(base,trial) == Math.trial(Nat.double(q)) : Nat},state: Math.State(q,r,p),digits: N.lt(digit,4n)) ->
    State(base,Math.append(p,digit),F.sqrt.trial(rem,root,trial)):
  (ledger,fit) = state
  run(F.W2.ge(rem,trial),base,p,q,r,digit,rem,root,trial,word,inc_rank,qr,rr,tr,
    Equal.sym(Bool,F.W2.ge(rem,trial),Nat.is_le(W.rank(base,trial),W.rank(base,rem)),Order.ge(base,rem,trial,word)),ledger,fit,digits)
