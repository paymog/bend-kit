import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./sqrt-advance-proof.bend as Advance
import ./sqrt-loop-bound-proof.bend as Bound
import ./sqrt-loop-ledger-proof.bend as Ledger
import ./sqrt-restoring-math-proof.bend as Math
import ./sqrt-restoring-trial-proof.bend as Trial
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type RootFinished<-base: Nat,-e: U32,-target: Nat,-out: F.F64> is Data:
  RootFinished{+p: Nat,+w: F.W4,+rem: F.W2,+root: F.W2,ledger: {Ledger.total(base,p,w) == target : Nat},
    square: {Nat.add(Math.square(W.rank(base,root)),W.rank(base,rem)) == p : Nat},
    bound: N.lt(W.rank(base,rem),Math.trial(W.rank(base,root))),step: {out == F.sqrt.finish(e,rem,root) : F.F64}}

def finish(+base: Nat,+p: Nat,+w: F.W4,+rem: F.W2,+root: F.W2,+e: U32,+target: Nat,
    ledger: {Ledger.total(base,p,w) == target : Nat},state: Math.State(W.rank(base,root),W.rank(base,rem),p)) ->
    RootFinished<base,e,target,F.sqrt.finish(e,rem,root)>:
  (square,bound) = state
  RootFinished{p,w,rem,root,ledger,square,bound,{==}}

def advance_total(+remaining: Nat,+old: Nat,+next: Nat,+goal: Nat,
    step: {next == Math.quad(old) : Nat},prev: {Ledger.scaled(1n+remaining,old) == goal : Nat}) ->
    {Ledger.scaled(remaining,next) == goal : Nat}:
  %Equal.sym(Nat,next,Math.quad(old),step) : {Ledger.scaled(remaining,_) == goal : Nat}
  prev

def exact(n: Nat,+base: Nat,+half: Nat,+bound: Nat,+w: F.W4,st: F.SqrtStep,+e: U32,+p: Nat,+target: Nat,
    +word: {L.pow2(32n) == base : Nat},+halfword: {L.pow2(31n) == half : Nat},
    +fit: N.lt(p,Math.square(bound)),+room: N.le(Ledger.width(n,Math.quad(bound)),Nat.mul(half,base)),
    fuel: {Ledger.scaled(n,Ledger.total(base,p,w)) == target : Nat},state: Trial.State(base,p,st)) ->
    RootFinished<base,e,target,F.sqrt.go(n,w,st,e)>:
  match n st:
    case 0n F.SqrtStep{+rem,+root}: finish(base,p,w,rem,root,e,target,fuel,state)
    case 1n+ +k F.SqrtStep{+rem,+root}:
      +next = Math.append(p,Advance.digit(w))
      +tail = Ledger.tail(w)
      +size = Math.quad(bound)
      +limit = Nat.mul(half,base)
      +current = N.le_trans(size,Ledger.width(1n+k,size),limit,Ledger.le_width(1n+k,size),room)
      +fuel2 = advance_total(k,Ledger.total(base,p,w),Ledger.total(base,next,tail),target,Ledger.step(base,p,w,word),fuel)
      exact(k,base,half,Nat.double(bound),tail,F.sqrt.advance(w,rem,root),e,next,target,word,halfword,
        Ledger.next_fit(p,bound,Advance.digit(w),fit,Ledger.digit_lt(w)),room,fuel2,
        Bound.advance(base,half,bound,w,rem,root,p,word,halfword,fit,current,state))
