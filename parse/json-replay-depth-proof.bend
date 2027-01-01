import Base
import ./json-parser-context-proof.bend as State
import ./json-replay-progress-proof.bend as Ledger
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-input-cursor-proof.bend as Input
import ./json-root-proof.bend as Root
import ../encoding/utf8-spec.bend as Utf8
import ../json/value-step-proof.bend as Packed
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def inc(+d: U32,+k: Nat,+m: Nat,+eq: {U32.to_nat(d) == k : Nat},fit: N.le(1n+k,m),cap: N.lt(m,L.pow2(32n))) -> {U32.to_nat(U32.add(d,1)) == 1n+k : Nat}:
  +a = U32.to_nat(d)
  +bound : N.le(1n+a,m) = (%Equal.sym(Nat,a,k,eq) : N.le(1n+_,m); fit)
  Equal.trans(Nat,U32.to_nat(U32.add(d,1)),1n+a,1n+k,Packed.depth.inc(d,m,bound,cap),Equal.cong(Nat,Nat,v => 1n+v,a,k,eq))

def exact(+frames: State.Frames,+m: Nat,+fit: N.le(State.level(frames),m),+cap: N.lt(m,L.pow2(32n))) -> {U32.to_nat(State.depth(frames)) == State.level(frames) : Nat}:
  match frames:
    case State.Top{}: {==}
    case State.ArrayFrame{_,_,_,+up}:
      +d = State.level(up)
      +parent = N.le_trans(d,1n+d,m,N.le_succ(d),fit)
      inc(State.depth(up),d,m,exact(up,m,parent,cap),fit,cap)
    case State.ObjectFrame{_,_,_,_,_,_,+up}:
      +d = State.level(up)
      +parent = N.le_trans(d,1n+d,m,N.le_succ(d),fit)
      inc(State.depth(up),d,m,exact(up,m,parent,cap),fit,cap)

def at_least_one(+p: String,written: N.le(1n,String.length(p))) -> N.le(1n,Scan.len(Wire.bytes(p))):
  +chars = String.length(p)
  +bytes = String.length(Utf8.encode(p))
  +w = Scan.len(Wire.bytes(p))
  %Equal.sym(Nat,w,bytes,Input.code_count(Utf8.encode(p))) : N.le(1n,_)
  N.le_trans(1n,chars,bytes,written,Root.char_bound(p))

def bumped(+p: String,+s: String,+t: Tree.Tree<U32>,+n: U32,+i: U32,+j: U32,+d: Nat,
    cur: Scan.Cur(Wire.bytes(p ++ s),t,n,i),post: Scan.Cur(Wire.bytes(s),t,n,j),dep: N.le(d,U32.to_nat(i)),used: N.le(1n,String.length(p))) ->
    N.le(1n+d,U32.to_nat(j)):
  +a = U32.to_nat(i)
  +b = U32.to_nat(j)
  +cost = Scan.len(Wire.bytes(p))
  %Equal.sym(Nat,b,Nat.add(cost,a),Ledger.advance(p,s,t,n,i,j,cur,post)) : N.le(1n+d,_)
  N.le_trans(1n+d,1n+a,Nat.add(cost,a),N.succ_le_succ(d,a,dep),N.add_le_add_right(1n,cost,a,at_least_one(p,used)))

def can_push(+frames: State.Frames,+i: U32,+n: U32,+inv: N.le(State.level(frames),U32.to_nat(i)),room: N.le(1n+State.level(frames),U32.to_nat(n))) ->
    {U32.is_lt(State.depth(frames),n) == True{} : Bool}:
  +level = State.level(frames)
  +d = State.depth(frames)
  %Equal.sym(Bool,U32.is_lt(d,n),Nat.is_lt(U32.to_nat(d),U32.to_nat(n)),L.u32_is_lt_nat(d,n)) : {_ == True{} : Bool}
  %Equal.sym(Nat,U32.to_nat(d),level,exact(frames,U32.to_nat(i),inv,L.u32_to_nat_lt(i))) : {Nat.is_lt(_,U32.to_nat(n)) == True{} : Bool}
  N.lt_of_succ_le(level,U32.to_nat(n),room)
