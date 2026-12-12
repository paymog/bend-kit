import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-parser-context-proof.bend as State
import ./json-replay-root-transition-proof.bend as Replay
import ./json-recursive-budget-proof.bend as Budget
import ./json-key-transition-proof.bend as Input
import ./json-replay-shape-proof.bend as Shape
import ./json-quoted-context-proof.bend as Good
import ./json-quote-document-reject-proof.bend as Rejected
import ./json-quote-derived-agreement-proof.bend as Agreement
import ./json-replay-quote-reject-proof.bend as Bad
import ./json-replay-leaf-proof.bend as Leaf
import ./json-replay-progress-proof.bend as Ledger
import ./json-replay-trace-cost-proof.bend as Cost
import ./json-replay-values-proof.bend as V
import ./json-number-string-proof.bend as Length
import ./json-key-agreement-proof.bend as Key
import ./json-quoted-prefix-proof.bend as Quote
import ./json-quote-recognize-proof.bend as Read
import ./json-quote-packed-partition-proof.bend as Split
import ./json-quote-grammar-copy-proof.bend as Copy
import ./json-string-grammar-proof.bend as G
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-whitespace-proof.bend as Space
import ./json-string-spans-proof.bend as Span
import ../json/scan-proof.bend as Scan
import ./json-reference.bend as Project
import ./json-quote-payload-size-proof.bend as Size
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def normalize(+s: String,+next: String,+o: U32,+v: J.Val,+a: P.Cur,+b: P.Cur,
    eq: {next == s : String},at: {a == b : P.Cur},
    parsed: {J.open(P.Cur{next,o,String.length(next)}) == P.Ok{P.Leaf{v},a} : P.Res<P.Step<J.Val,J.Fr>>}) ->
    {J.open(P.Cur{s,o,String.length(s)}) == P.Ok{P.Leaf{v},b} : P.Res<P.Step<J.Val,J.Fr>>}:
  %eq : {J.open(P.Cur{_,o,String.length(_)}) == P.Ok{P.Leaf{v},b} : P.Res<P.Step<J.Val,J.Fr>>}
  %at : {J.open(P.Cur{next,o,String.length(next)}) == P.Ok{P.Leaf{v},_} : P.Res<P.Step<J.Val,J.Fr>>}
  parsed

def positive(+w: String,+ps: List<&2,G.ScalarPiece>) -> N.le(1n,String.length(Good.head(w,ps))):
  +q = Quote.quote(ps)
  +a = String.length(q)
  +b = String.length(w)
  %Equal.sym(Nat,String.length(w ++ q),Nat.add(b,a),Length.length_append(w,q)) : N.le(1n,_)
  +r = String.length(Span.spelling(G.glyphs(ps),"\""))
  N.le_trans(1n,a,Nat.add(b,a),N.succ_le_succ(0n,r,N.zero_le(r)),N.le_add_left(a,b))

def accept_paid(+w: String,+ps: List<&2,G.ScalarPiece>,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Good.head(w,ps) ++ s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(Good.head(w,ps) ++ s)),lim),
    +cur: Scan.Cur(Wire.bytes(Good.head(w,ps) ++ s),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(Good.head(w,ps) ++ s),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(Good.head(w,ps) ++ s))),pf),
    +depth: N.le(State.level(up),U32.to_nat(i)),+cost: Nat,+key: V.Name,+v: J.Val,+j: U32,+post: Scan.Cur(Wire.bytes(s),t,n,j),
    +proj: {Project.value(Ref.Str{V.name(key)}) == v : J.Val},
    parsed: {J.open(P.Cur{Good.source(w,ps,s),o,String.length(Good.source(w,ps,s))}) == P.Ok{P.Leaf{v},Good.string_end(w,ps,s,o)} : P.Res<P.Step<J.Val,J.Fr>>},
    move: {Space.run(Nat.add(cost,Nat.sub(pf,cost)),g,t,n,Ref.BValue{i,State.packed_stack(up)},State.depth(up)) ==
      Space.run(Nat.sub(pf,cost),g,t,n,Ref.BAfter{Ref.Str{V.name(key)},j,State.packed_stack(up)},State.depth(up)) : Maybe<&1,Ref.Val>},
    bill: {pf == Nat.add(cost,Nat.sub(pf,cost)) : Nat} & N.le(Budget.budget(Scan.len(Wire.bytes(s))),Nat.sub(pf,cost))) ->
    Replay.Step(String.length(Good.head(w,ps) ++ s),State.State{Good.head(w,ps) ++ s,o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  (paid,enough) = bill
  +h = Good.head(w,ps)
  +src = h ++ s
  +left = Nat.sub(pf,cost)
  +rv : V.Value = V.Str{key}
  +d = State.depth(up)
  -stack = State.packed_stack(up)
  -from : Ref.Sb = Ref.BValue{i,stack}
  -to : Ref.Sb = Ref.BAfter{V.emit(rv,True{}),j,stack}
  Leaf.accept(h,s,o,i,j,t,n,lim,g,sf,pf,left,up,dom,fit,cur,cap,size,room,sr,pr,depth,rv,v,proj,positive(w,ps),post,enough,
    (%Equal.sym(Nat,pf,Nat.add(cost,left),paid) : {Space.run(_,g,t,n,from,d) == Space.run(left,g,t,n,to,d) : Maybe<&1,Ref.Val>}; move),
    normalize(src,Good.source(w,ps,s),o,v,Good.string_end(w,ps,s,o),Leaf.dest(h,s,o),Equal.sym(String,src,Good.source(w,ps,s),Good.head_form(w,ps,s)),Good.cursor(w,ps,s,o),parsed))

def accept(+w: String,+ps: List<&2,G.ScalarPiece>,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Good.head(w,ps) ++ s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(Good.head(w,ps) ++ s)),lim),
    +cur: Scan.Cur(Wire.bytes(Good.head(w,ps) ++ s),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(Good.head(w,ps) ++ s),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(Good.head(w,ps) ++ s))),pf),
    +depth: N.le(State.level(up),U32.to_nat(i)),
    leaf: Good.QuotedLeaf<Good.source(w,ps,s),Good.head(w,ps),s,o,pf,g,t,n,i,State.depth(up),State.packed_stack(up),Good.string_end(w,ps,s,o)>) ->
    Replay.Step(String.length(Good.head(w,ps) ++ s),State.State{Good.head(w,ps) ++ s,o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  Good.QuotedLeaf{+cost,charge,+key,+v,+j,post,proj,parsed,move} = leaf
  accept_paid(w,ps,s,o,i,t,n,lim,g,sf,pf,up,dom,fit,cur,cap,size,room,sr,pr,depth,cost,key,v,j,post,proj,parsed,move,
    Ledger.packed(Good.head(w,ps),s,cost,pf,pr,Cost.boost(cost,Scan.len(Wire.bytes(Good.head(w,ps))),charge)))

def with_decoded(+w: String,+ps: List<&2,G.ScalarPiece>,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+pf: Nat,+up: State.Frames,
    +cap: N.le(lim,L.pow2(32n)),+room: N.le(U32.to_nat(n),g),white: Scan.Oks(~J.is_ws,Domain.codes(w)),reader: G.valid(ps,SCon{Chr{34},s}),
    fit: N.lt(Nat.add(U32.to_nat(o),String.length(Good.source(w,ps,s))),lim),cur: Scan.Cur(Wire.bytes(Good.source(w,ps,s)),t,n,i),
    decoded: Domain.Text(Size.output(ps),lim) & Split.Partition<ps,s>) ->
    Good.QuotedLeaf<Good.source(w,ps,s),Good.head(w,ps),s,o,pf,g,t,n,i,State.depth(up),State.packed_stack(up),Good.string_end(w,ps,s,o)>:
  (out,parts) = decoded
  Good.replay(w,ps,s,o,pf,g,t,n,i,State.depth(up),State.packed_stack(up),lim,cap,room,white,reader,fit,cur,out,parts)

def with_source(+w: String,+ps: List<&2,G.ScalarPiece>,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+pf: Nat,+up: State.Frames,
    +cap: N.le(lim,L.pow2(32n)),+room: N.le(U32.to_nat(n),g),white: Scan.Oks(~J.is_ws,Domain.codes(w)),
    reader: G.valid(ps,SCon{Chr{34},s}),rest: G.valid(ps,SCon{Chr{34},s}),
    fit: N.lt(Nat.add(U32.to_nat(o),String.length(Good.source(w,ps,s))),lim),cur: Scan.Cur(Wire.bytes(Good.source(w,ps,s)),t,n,i),
    decoded: Domain.Text(Agreement.source(w,Read.body(ps,s)),lim)) ->
    Good.QuotedLeaf<Good.source(w,ps,s),Good.head(w,ps),s,o,pf,g,t,n,i,State.depth(up),State.packed_stack(up),Good.string_end(w,ps,s,o)>:
  (+chars,+bound) = decoded
  +raw = Wire.scalar_tail(34,Read.body(ps,s),Split.drop_scalars(w,SCon{Chr{34},Read.body(ps,s)},chars))
  with_decoded(w,ps,s,o,i,t,n,lim,g,pf,up,cap,room,white,reader,fit,cur,
    Key.decoded(w,ps,s,lim,raw,bound,Copy.valid(ps,SCon{Chr{34},s},rest)))

def good_leaf(+w: String,+ps: List<&2,G.ScalarPiece>,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Good.head(w,ps) ++ s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(Good.head(w,ps) ++ s)),lim),
    +cur: Scan.Cur(Wire.bytes(Good.head(w,ps) ++ s),t,n,i),+cap: N.le(lim,L.pow2(32n)),+room: N.le(U32.to_nat(n),g),white: Scan.Oks(~J.is_ws,Domain.codes(w)),
    grammar: Copy.Dup(G.valid(ps,SCon{Chr{34},s}))) ->
    Good.QuotedLeaf<Good.source(w,ps,s),Good.head(w,ps),s,o,pf,g,t,n,i,State.depth(up),State.packed_stack(up),Good.string_end(w,ps,s,o)>:
  (reader,rest) = grammar
  +next = Good.source(w,ps,s)
  +src = Agreement.source(w,Read.body(ps,s))
  +spoken : {src == next : String} = Equal.cong(String,String,x => w ++ x,SCon{Chr{34},Read.body(ps,s)},Quote.quote(ps) ++ s,Equal.sym(String,Quote.quote(ps) ++ s,SCon{Chr{34},Read.body(ps,s)},Quote.spelling(ps,s)))
  +e = Good.head_form(w,ps,s)
  with_source(w,ps,s,o,i,t,n,lim,g,pf,up,cap,room,white,reader,rest,
    (%e : N.lt(Nat.add(U32.to_nat(o),String.length(_)),lim); fit),(%e : Scan.Cur(Wire.bytes(_),t,n,i); cur),
    (%Equal.sym(String,src,next,spoken) : Domain.Text(_,lim); (%e : Domain.Text(_,lim); dom)))

def decide(+w: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Agreement.source(w,s),lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(Agreement.source(w,s))),lim),
    +cur: Scan.Cur(Wire.bytes(Agreement.source(w,s)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(Agreement.source(w,s)),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(Agreement.source(w,s)))),pf),
    +depth: N.le(State.level(up),U32.to_nat(i)),+white: Scan.Oks(~J.is_ws,Domain.codes(w)),view: Read.Decision<s>) ->
    Replay.Step(String.length(Agreement.source(w,s)),State.State{Agreement.source(w,s),o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  match view:
    case Read.Rejected{path}: Bad.reject(w,s,o,i,t,n,lim,g,sf,pf,up,dom,fit,cur,cap,size,room,sr,pr,depth,white,
      Rejected.copy_path(1n+String.length(s),s,path,N.lt_succ_self(String.length(s))))
    case Read.Recognized{+ps,+tail,form,grammar}:
      +src = Agreement.source(w,s)
      +h = Good.head(w,ps)
      +out = h ++ tail
      +text = Good.source(w,ps,tail)
      +raw : String = SCon{Chr{34},Read.body(ps,tail)}
      +m = Agreement.source(w,Read.body(ps,tail))
      +eq = Equal.trans(String,src,m,out,Equal.cong(String,String,x => Agreement.source(w,x),s,Read.body(ps,tail),form),
        Equal.trans(String,m,text,out,Equal.cong(String,String,x => w ++ x,raw,Quote.quote(ps) ++ tail,Equal.sym(String,Quote.quote(ps) ++ tail,raw,Quote.spelling(ps,tail))),
          Equal.sym(String,out,text,Good.head_form(w,ps,tail))))
      Shape.apply(src,out,String.length(src),State.Value{},up,o,i,t,n,lim,g,sf,pf,eq,{==},dom,fit,cur,cap,size,room,sr,pr,depth,
        +nd => +nf => +nc => +ns => +np => accept(w,ps,tail,o,i,t,n,lim,g,sf,pf,up,nd,nf,nc,cap,size,room,ns,np,depth,
          good_leaf(w,ps,tail,o,i,t,n,lim,g,pf,up,nd,nf,nc,cap,room,white,Copy.valid(ps,SCon{Chr{34},tail},grammar))))
