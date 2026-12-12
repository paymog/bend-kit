import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-quotient-word-proof.bend as Q
import ./decimal-large-shift-proof.bend as Large
import ./round-remainder-proof.bend as Rem
import ./sqrt-loop-proof.bend as Loop
import ./sqrt-loop-ledger-proof.bend as Ledger
import ./sqrt-restoring-math-proof.bend as Root
import ./sqrt-stream-shift-proof.bend as Stream
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def rank_room(+base: Nat,w: F.W4,+word: {L.pow2(32n) == base : Nat}) -> N.lt(Q.rank(w,base),Stream.capacity(base)):
  match w:
    case F.W4{+a,+b,+c,+d}:
      +ab = Q.push(base,U32.to_nat(a),U32.to_nat(b))
      +abc = Q.push(base,ab,U32.to_nat(c))
      +span = Nat.mul(base,base)
      +cube = Nat.mul(span,base)
      +two = Large.push_room(base,a,b,word)
      +three = Rem.rem_lt(base,ab,U32.to_nat(c),span,two,Large.limb_room(base,c,word))
      Rem.rem_lt(base,abc,U32.to_nat(d),cube,three,Large.limb_room(base,d,word))

def quotient(+cap: Nat,+p: Nat,+tail: Nat,+n: Nat,+pos: N.lt(0n,cap),fit: N.lt(tail,cap),ledger: {Q.push(cap,p,tail) == Nat.mul(n,cap) : Nat}) -> {p == n : Nat}:
  +x = Nat.mul(n,cap)
  +q = Nat.div(x,cap)
  +plain = N.add_zero(Nat.mul(n,cap))
  Equal.trans(Nat,p,q,n,L.div_unique(cap,p,tail,x,pos,fit,ledger),Equal.sym(Nat,n,q,L.div_unique(cap,n,0n,x,pos,pos,plain)))

type Projected<-base: Nat,-e: U32,-n: Nat,-out: F.F64> is Data:
  Projected{+rem: F.W2,+root: F.W2,square: {Nat.add(Root.square(W.rank(base,root)),W.rank(base,rem)) == n : Nat},
    bound: N.lt(W.rank(base,rem),Root.trial(W.rank(base,root))),step: {out == F.sqrt.finish(e,rem,root) : F.F64}}

def project(+base: Nat,+e: U32,+n: Nat,+out: F.F64,word: {L.pow2(32n) == base : Nat},+pos: N.lt(0n,Stream.capacity(base)),
    proof: Loop.RootFinished<base,e,Nat.mul(n,Stream.capacity(base)),out>) -> Projected<base,e,n,out>:
  Loop.RootFinished{p,w,rem,root,ledger,square,bound,step} = proof
  +cap = Stream.capacity(base)
  +rank = Nat.add(Root.square(W.rank(base,root)),W.rank(base,rem))
  Projected{rem,root,Equal.trans(Nat,rank,p,n,square,quotient(cap,p,Q.rank(w,base),n,pos,rank_room(base,w,word),ledger)),bound,step}
