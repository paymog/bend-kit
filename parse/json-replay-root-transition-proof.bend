import Base
import ./json.bend as J
import ./json-reference.bend as Project
import ./json-parser-context-proof.bend as State
import ./json-key-transition-proof.bend as Cursor
import ./json-recursive-driver-proof.bend as Driver
import ./json-recursive-budget-proof.bend as Budget
import ./json-replay-values-proof.bend as V
import ./json-replay-end-proof.bend as End
import ./json-valid.bend as Domain
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Family(r: Nat) -> Type:
  State.State<r>

def Step(+r: Nat,-s: State.State<r>) -> Type:
  Driver.Transition<Family,State.packed,State.text,r,s>

def text_room(+s: String,+r: Nat,+f: Nat,eq: {String.length(s) == r : Nat},ok: N.le(2n+r,f)) -> N.le(2n+String.length(s),f):
  %Equal.sym(Nat,String.length(s),r,eq) : N.le(2n+_,f)
  ok

def domain_scalars(+s: String,+lim: Nat,dom: Domain.Text(s,lim)) -> Utf8.scalars(s):
  (scalars,_) = dom
  scalars

def finish(+rank: Nat,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,
    +rv: V.Value,+v: J.Val,+proj: {Project.value(V.emit(rv,True{})) == v : J.Val},
    +sz: {String.length(s) == rank : Nat},+dom: Domain.Text(s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(s)),lim),
    +cur: Scan.Cur(Wire.bytes(s),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(2n+rank,sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(s))),pf),+depth: N.le(0n,U32.to_nat(i))) ->
    Step(rank,State.State{s,o,i,t,n,lim,g,sf,pf,State.After{rv,v,proj},State.Top{},sz,Cursor.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  Driver.Finished{End.root(s,o,sf,pf,g,t,n,i,V.emit(rv,True{}),v,cur,room,domain_scalars(s,lim,dom),proj,text_room(s,rank,sf,sz,sr),pr)}
