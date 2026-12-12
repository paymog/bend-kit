import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-reference.bend as Project
import ./json-parser-context-proof.bend as State
import ./json-replay-root-transition-proof.bend as Replay
import ./json-replay-leaf-proof.bend as Leaf
import ./json-key-transition-proof.bend as Input
import ./json-recursive-budget-proof.bend as Budget
import ./json-replay-progress-proof.bend as Ledger
import ./json-replay-depth-proof.bend as Depth
import ./json-replay-values-proof.bend as V
import ./json-replay-keyword-cursor-proof.bend as Pos
import ./json-keyword-context-proof.bend as Word
import ./json-keyword-proof.bend as Root
import ./json-whitespace-proof.bend as Space
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-number-string-proof.bend as Size
import ../json/parser-proof.bend as K
import ../json/hub/parser-proof.bend as HK
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def value(lit: K.Literal) -> V.Value:
  match lit:
    case K.NullWord{}: V.Null{}
    case K.TrueWord{}: V.Flag{True{}}
    case K.FalseWord{}: V.Flag{False{}}

def same(lit: K.Literal) -> {HK.literal.value(lit) == V.emit(value(lit),True{}) : Ref.Val}:
  match lit:
    case K.NullWord{}: {==}
    case K.TrueWord{}: {==}
    case K.FalseWord{}: {==}

def nonempty(+p: String,+lit: K.Literal) -> N.le(1n,String.length(Pos.head(p,lit))):
  +s = K.literal.text(lit)
  +a = String.length(p)
  +b = String.length(s)
  +width : N.lt(0n,b) = (%Root.size(lit) : N.lt(0n,_); Root.positive(lit))
  %Equal.sym(Nat,String.length(Pos.head(p,lit)),Nat.add(a,b),Size.length_append(p,s)) : N.le(1n,_)
  N.le_trans(1n,b,Nat.add(a,b),N.succ_le_of_lt(0n,b,width),N.le_add_left(b,a))

def text(+w: String,+lit: K.Literal,+s: String,+o: U32,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    fit: N.lt(Nat.add(U32.to_nat(o),String.length(Pos.head(w,lit) ++ s)),lim),white: Scan.Oks(~J.is_ws,Domain.codes(w))) ->
    {J.open(Leaf.src(Pos.head(w,lit),s,o)) == P.Ok{P.Leaf{Project.value(HK.literal.value(lit))},Leaf.dest(Pos.head(w,lit),s,o)} : P.Res<P.Step<J.Val,J.Fr>>}:
  +p = Pos.head(w,lit)
  +v = Project.value(HK.literal.value(lit))
  +j = P.off(Word.text_end(w,lit,s,o))
  %Equal.sym(String,p ++ s,Root.source(w,lit,s),Pos.split(w,lit,s)) :
    {J.open(P.Cur{_,o,String.length(_)}) == P.Ok{P.Leaf{v},Leaf.dest(p,s,o)} : P.Res<P.Step<J.Val,J.Fr>>}
  %Equal.sym(U32,Leaf.offset(p,s,o),j,Pos.offset(w,lit,s,o,lim,cap,fit)) :
    {J.open(P.Cur{Root.source(w,lit,s),o,String.length(Root.source(w,lit,s))}) == P.Ok{P.Leaf{v},P.Cur{s,_,String.length(s)}} : P.Res<P.Step<J.Val,J.Fr>>}
  Word.string(w,lit,s,o,white)

def accept_at(+w: String,+lit: K.Literal,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Pos.head(w,lit) ++ s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(Pos.head(w,lit) ++ s)),lim),+cur: Scan.Cur(Wire.bytes(Pos.head(w,lit) ++ s),t,n,i),
    +cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(1n+String.length(Pos.head(w,lit) ++ s),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(Pos.head(w,lit) ++ s))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),
    bill: {pf == 1n+Nat.sub(pf,1n) : Nat} & N.le(Budget.budget(Scan.len(Wire.bytes(s))),Nat.sub(pf,1n)),
    worked: {Space.run(1n+Nat.sub(pf,1n),g,t,n,Ref.BValue{i,State.packed_stack(up)},State.depth(up)) ==
      Space.run(Nat.sub(pf,1n),g,t,n,Ref.BAfter{HK.literal.value(lit),Word.byte_end(w,lit,i),State.packed_stack(up)},State.depth(up)) : Maybe<&1,Ref.Val>}
      & Scan.Cur(Wire.bytes(s),t,n,Word.byte_end(w,lit,i))) ->
    Replay.Step(String.length(Pos.head(w,lit) ++ s),State.State{Pos.head(w,lit) ++ s,o,i,t,n,lim,g,sf,pf,State.Value{},up,{==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  (paid,pLeft) = bill
  (routed,post) = worked
  +j = Word.byte_end(w,lit,i)
  +d = State.depth(up)
  +p = Pos.head(w,lit)
  +out = value(lit)
  +v = Project.value(HK.literal.value(lit))
  -start : Ref.Sb = Ref.BValue{i,State.packed_stack(up)}
  +aligned : {Project.value(V.emit(out,True{})) == v : J.Val} =
    Equal.cong(Ref.Val,J.Val,Project.value,V.emit(out,True{}),HK.literal.value(lit),Equal.sym(Ref.Val,HK.literal.value(lit),V.emit(out,True{}),same(lit)))
  Leaf.accept(p,s,o,i,j,t,n,lim,g,sf,pf,Nat.sub(pf,1n),up,dom,fit,cur,cap,size,room,sr,pr,depth,out,v,aligned,nonempty(w,lit),post,pLeft,
    (%Equal.sym(Nat,pf,1n+Nat.sub(pf,1n),paid) : {Space.run(_,g,t,n,start,d) == Space.run(Nat.sub(pf,1n),g,t,n,Ref.BAfter{V.emit(out,True{}),j,State.packed_stack(up)},d) : Maybe<&1,Ref.Val>}
     %same(lit) : {Space.run(1n+Nat.sub(pf,1n),g,t,n,start,d) == Space.run(Nat.sub(pf,1n),g,t,n,Ref.BAfter{_,j,State.packed_stack(up)},d) : Maybe<&1,Ref.Val>}
     routed),text(w,lit,s,o,lim,cap,fit,white))

def accept(+w: String,+lit: K.Literal,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Pos.head(w,lit) ++ s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(Pos.head(w,lit) ++ s)),lim),+cur: Scan.Cur(Wire.bytes(Pos.head(w,lit) ++ s),t,n,i),
    +cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(1n+String.length(Pos.head(w,lit) ++ s),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(Pos.head(w,lit) ++ s))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w))) ->
    Replay.Step(String.length(Pos.head(w,lit) ++ s),State.State{Pos.head(w,lit) ++ s,o,i,t,n,lim,g,sf,pf,State.Value{},up,{==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  +p = Pos.head(w,lit)
  +done = nonempty(w,lit)
  +byte_charge = Ledger.prefix_cost(p,1n,N.lt_of_succ_le(0n,String.length(p),done),{==})
  accept_at(w,lit,s,o,i,t,n,lim,g,sf,pf,up,dom,fit,cur,cap,size,room,sr,pr,depth,white,
    Ledger.packed(p,s,1n,pf,pr,byte_charge),Word.packed(w,lit,s,Nat.sub(pf,1n),g,t,n,i,State.depth(up),State.packed_stack(up),white,room,
      (%Pos.split(w,lit,s) : Scan.Cur(Wire.bytes(_),t,n,i); cur)))
