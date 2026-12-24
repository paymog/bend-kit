import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-reference.bend as Project
import ./json-parser-context-proof.bend as State
import ./json-replay-root-transition-proof.bend as Replay
import ./json-replay-shape-proof.bend as Shape
import ./json-replay-leaf-proof.bend as Leaf
import ./json-replay-progress-proof.bend as Ledger
import ./json-replay-depth-proof.bend as Depth
import ./json-replay-array-open-proof.bend as ArrayOpen
import ./json-replay-array-proof.bend as ArrayStep
import ./json-recursive-budget-proof.bend as Budget
import ./json-replay-container-pair-proof.bend as Pair
import ./json-replay-delimiter-proof.bend as Mark
import ./json-empty-container-agreement-proof.bend as EmptyContainer
import ./json-context-cursor-proof.bend as Cursor
import ./json-key-transition-proof.bend as Input
import ./json-key-reject-agreement-proof.bend as Key
import ./json-replay-values-proof.bend as V
import ./json-whitespace-proof.bend as Space
import ./json-packed-container-space-proof.bend as White
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def opener(obj: Bool) -> U32:
  match obj:
    case False{}: 91
    case True{}: 123

def closer(obj: Bool) -> U32:
  match obj:
    case False{}: 93
    case True{}: 125

def reified(obj: Bool) -> V.Value:
  match obj:
    case False{}: V.Arr{Nil{}}
    case True{}: V.Obj{Nil{}}

def leaf(+obj: Bool) -> J.Val:
  Project.value(V.emit(reified(obj),True{}))

def literal_open(obj: Bool) -> {U32.is_lt(opener(obj),128) == True{} : Bool}:
  match obj:
    case False{}: {==}
    case True{}: {==}

def literal_close(obj: Bool) -> {U32.is_lt(closer(obj),128) == True{} : Bool}:
  match obj:
    case False{}: {==}
    case True{}: {==}

def string(obj: Bool,+p: String,+q: String,+s: String,+o: U32,
    white: Scan.Oks(~J.is_ws,Domain.codes(p)),post: Scan.Oks(~J.is_ws,Domain.codes(q))) ->
    {J.open(P.Cur{Pair.source(p,q,opener(obj),closer(obj),s),o,String.length(Pair.source(p,q,opener(obj),closer(obj),s))}) ==
      P.Ok{P.Leaf{leaf(obj)},EmptyContainer.text_end(opener(obj),closer(obj),p,q,s,o,String.length(Pair.source(p,q,opener(obj),closer(obj),s)))} : P.Res<P.Step<J.Val,J.Fr>>}:
  match obj:
    case False{}: EmptyContainer.string_array(p,q,s,o,String.length(Pair.source(p,q,91,93,s)),Space.chars_ok(p,white),Space.chars_ok(q,post))
    case True{}: EmptyContainer.string_object(p,q,s,o,String.length(Pair.source(p,q,123,125,s)),Space.chars_ok(p,white),Space.chars_ok(q,post))

def normalized(+obj: Bool,+p: String,+q: String,+s: String,+o: U32,
    white: Scan.Oks(~J.is_ws,Domain.codes(p)),post: Scan.Oks(~J.is_ws,Domain.codes(q))) ->
    {J.open(Leaf.src(Pair.head(p,q,opener(obj),closer(obj)),s,o)) == P.Ok{P.Leaf{leaf(obj)},Leaf.dest(Pair.head(p,q,opener(obj),closer(obj)),s,o)} : P.Res<P.Step<J.Val,J.Fr>>}:
  +a = opener(obj)
  +b = closer(obj)
  +h = Pair.head(p,q,a,b)
  +src = Pair.source(p,q,a,b,s)
  +c = EmptyContainer.text_end(a,b,p,q,s,o,String.length(src))
  +d = Leaf.dest(h,s,o)
  %Equal.sym(String,h ++ s,src,Pair.shape(p,q,a,b,s)) : {J.open(P.Cur{_,o,String.length(_)}) == P.Ok{P.Leaf{leaf(obj)},d} : P.Res<P.Step<J.Val,J.Fr>>}
  Equal.trans(P.Res<P.Step<J.Val,J.Fr>>,J.open(P.Cur{src,o,String.length(src)}),P.Ok{P.Leaf{leaf(obj)},c},P.Ok{P.Leaf{leaf(obj)},d},string(obj,p,q,s,o,white,post),
    Equal.cong(P.Cur,P.Res<P.Step<J.Val,J.Fr>>,x => P.Ok{P.Leaf{leaf(obj)},x},c,d,Pair.cursor(p,q,a,b,s,o)))

def packed(obj: Bool,+p: List<&2,U32>,+q: List<&2,U32>,+s: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    cur: Scan.Cur(List.append(&2,U32,p,opener(obj) <> List.append(&2,U32,q,closer(obj) <> s)),t,n,i),white: Scan.Oks(~Ref.is_ws,p),post: Scan.Oks(~Ref.is_ws,q),
    room: N.le(U32.to_nat(n),g),dep: {U32.is_lt(d,n) == True{} : Bool}) ->
    {Space.run(2n+f,g,t,n,Ref.BValue{i,up},d) == Space.run(f,g,t,n,Ref.BAfter{V.emit(reified(obj),True{}),EmptyContainer.byte_end(p,q,i),up},d) : Maybe<&1,Ref.Val>}:
  match obj:
    case False{}: EmptyContainer.packed_array(p,q,s,f,g,t,n,i,d,up,cur,white,post,room,dep)
    case True{}: EmptyContainer.packed_object(p,q,s,f,g,t,n,i,d,up,cur,white,post,room,dep)

def wire_at(+a: U32,+b: U32,+p: String,+q: String,+s: String,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),+post: Scan.Oks(~J.is_ws,Domain.codes(q)),
    sa: {U32.is_lt(a,128) == True{} : Bool},sb: {U32.is_lt(b,128) == True{} : Bool},
    cur: Scan.Cur(Wire.bytes(Pair.source(p,q,a,b,s)),t,n,i)) ->
    Scan.Cur(List.append(&2,U32,Domain.codes(p),a <> List.append(&2,U32,Domain.codes(q),b <> Wire.bytes(s))),t,n,i):
  +r = Mark.source(q,b,s)
  +ws = Domain.codes(p)
  +post_ws = Domain.codes(q)
  +h : String = SCon{Chr{a},r}
  +start = Key.ready(p,h,t,n,i,Space.chars_ok(p,white),cur)
  +rest : {Wire.bytes(r) == List.append(&2,U32,post_ws,b <> Wire.bytes(s)) : List<&2,U32>} =
    Equal.trans(List<&2,U32>,Wire.bytes(r),List.append(&2,U32,post_ws,Wire.bytes(SCon{Chr{b},s})),List.append(&2,U32,post_ws,b <> Wire.bytes(s)),
      Space.codes(q,SCon{Chr{b},s},Space.chars_ok(q,post)),
      Equal.cong(List<&2,U32>,List<&2,U32>,x => List.append(&2,U32,post_ws,x),Wire.bytes(SCon{Chr{b},s}),b <> Wire.bytes(s),Cursor.byte_lit(b,s,sb)))
  +eq = Cursor.byte_lit(a,r,sa)
  +next : Scan.Cur(List.append(&2,U32,ws,a <> Wire.bytes(r)),t,n,i) = (%eq : Scan.Cur(List.append(&2,U32,ws,_),t,n,i); start)
  %rest : Scan.Cur(List.append(&2,U32,ws,a <> _),t,n,i)
  next

def finish(+obj: Bool,+p: String,+q: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Pair.head(p,q,opener(obj),closer(obj)) ++ s,lim),
    +fit: N.lt(Nat.add(U32.to_nat(o),String.length(Pair.head(p,q,opener(obj),closer(obj)) ++ s)),lim),
    +cur: Scan.Cur(Wire.bytes(Pair.head(p,q,opener(obj),closer(obj)) ++ s),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(Pair.head(p,q,opener(obj),closer(obj)) ++ s),sf),
    +pr: N.le(Budget.budget(Scan.len(Wire.bytes(Pair.head(p,q,opener(obj),closer(obj)) ++ s))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),+post: Scan.Oks(~J.is_ws,Domain.codes(q)),
    +cur1: Scan.Cur(Wire.bytes(Mark.source(q,closer(obj),s)),t,n,U32.add(White.after(Domain.codes(p),i),1)),
    +cur2: Scan.Cur(Wire.bytes(s),t,n,EmptyContainer.byte_end(Domain.codes(p),Domain.codes(q),i)),
    bill: {pf == 2n+Nat.sub(pf,2n) : Nat} & N.le(Budget.budget(Scan.len(Wire.bytes(s))),Nat.sub(pf,2n))) ->
    Replay.Step(String.length(Pair.head(p,q,opener(obj),closer(obj)) ++ s),State.State{Pair.head(p,q,opener(obj),closer(obj)) ++ s,o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  (paid,p_left) = bill
  +a = opener(obj)
  +b = closer(obj)
  +h = Pair.head(p,q,a,b)
  +j = U32.add(White.after(Domain.codes(p),i),1)
  +end = EmptyContainer.byte_end(Domain.codes(p),Domain.codes(q),i)
  +r = Mark.source(q,b,s)
  +initial : Scan.Cur(Wire.bytes(Pair.source(p,q,a,b,s)),t,n,i) = (%Pair.shape(p,q,a,b,s) : Scan.Cur(Wire.bytes(_),t,n,i); cur)
  +down = Mark.push_room(p,a,r,t,n,i,j,State.level(up),initial,cur1,depth)
  +dep = Depth.can_push(up,i,n,depth,N.le_trans(1n+State.level(up),U32.to_nat(j),U32.to_nat(n),down,ArrayOpen.byte_le(r,t,n,j,cur1)))
  +l = Nat.sub(pf,2n)
  +out = reified(obj)
  +d = State.depth(up)
  -start : Ref.Sb = Ref.BValue{i,State.packed_stack(up)}
  -next : Ref.Sb = Ref.BAfter{V.emit(out,True{}),end,State.packed_stack(up)}
  Leaf.accept(h,s,o,i,end,t,n,lim,g,sf,pf,l,up,dom,fit,cur,cap,size,room,sr,pr,depth,out,leaf(obj),{==},
    Pair.positive(Mark.head(p,a),Mark.head(q,b),Mark.filled(p,a)),cur2,p_left,
    (%Equal.sym(Nat,pf,2n+l,paid) : {Space.run(_,g,t,n,start,d) == Space.run(l,g,t,n,next,d) : Maybe<&1,Ref.Val>};
      packed(obj,Domain.codes(p),Domain.codes(q),Wire.bytes(s),l,g,t,n,i,d,State.packed_stack(up),
        wire_at(a,b,p,q,s,t,n,i,white,post,literal_open(obj),literal_close(obj),initial),Space.bytes_ok(p,Space.chars_ok(p,white)),Space.bytes_ok(q,Space.chars_ok(q,post)),room,dep)),
    normalized(obj,p,q,s,o,white,post))

def canonical(+obj: Bool,+p: String,+q: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Pair.head(p,q,opener(obj),closer(obj)) ++ s,lim),
    +fit: N.lt(Nat.add(U32.to_nat(o),String.length(Pair.head(p,q,opener(obj),closer(obj)) ++ s)),lim),
    +cur: Scan.Cur(Wire.bytes(Pair.head(p,q,opener(obj),closer(obj)) ++ s),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(Pair.head(p,q,opener(obj),closer(obj)) ++ s),sf),
    +pr: N.le(Budget.budget(Scan.len(Wire.bytes(Pair.head(p,q,opener(obj),closer(obj)) ++ s))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),+post: Scan.Oks(~J.is_ws,Domain.codes(q))) ->
    Replay.Step(String.length(Pair.head(p,q,opener(obj),closer(obj)) ++ s),State.State{Pair.head(p,q,opener(obj),closer(obj)) ++ s,o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  +a = opener(obj)
  +b = closer(obj)
  +h = Pair.head(p,q,a,b)
  +r = Mark.source(q,b,s)
  +src = Pair.source(p,q,a,b,s)
  +form = Pair.shape(p,q,a,b,s)
  +dom0 : Domain.Text(src,lim) = (%form : Domain.Text(_,lim); dom)
  +fit0 : N.lt(Nat.add(U32.to_nat(o),String.length(src)),lim) = (%form : N.lt(Nat.add(U32.to_nat(o),String.length(_)),lim); fit)
  +cur0 : Scan.Cur(Wire.bytes(src),t,n,i) = (%form : Scan.Cur(Wire.bytes(_),t,n,i); cur)
  +j = U32.add(White.after(Domain.codes(p),i),1)
  +k = EmptyContainer.byte_end(Domain.codes(p),Domain.codes(q),i)
  +o1 = P.off(Cursor.str_end(p,a,r,o))
  +o2 = P.off(Cursor.str_end(q,b,s,o1))
  +part : Input.SourceAt<r,o1,lim,t,n,j> = Cursor.step(p,a,r,o,lim,t,n,i,cap,white,literal_open(obj),Input.SourceAt{dom0,fit0,cur0})
  +end : Input.SourceAt<s,o2,lim,t,n,k> = Cursor.step(q,b,s,o1,lim,t,n,j,cap,post,literal_close(obj),part)
  +positive = Pair.positive(Mark.head(p,a),Mark.head(q,b),Mark.filled(p,a))
  +charge = Ledger.prefix_cost(h,2n,N.lt_of_succ_le(0n,String.length(h),positive),{==})
  finish(obj,p,q,s,o,i,t,n,lim,g,sf,pf,up,dom,fit,cur,cap,size,room,sr,pr,depth,white,post,
    ArrayStep.at_cursor(r,o1,lim,t,n,j,part),ArrayStep.at_cursor(s,o2,lim,t,n,k,end),Ledger.packed(h,s,2n,pf,pr,charge))

def empty(+obj: Bool,+p: String,+q: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Pair.source(p,q,opener(obj),closer(obj),s),lim),
    +fit: N.lt(Nat.add(U32.to_nat(o),String.length(Pair.source(p,q,opener(obj),closer(obj),s))),lim),
    +cur: Scan.Cur(Wire.bytes(Pair.source(p,q,opener(obj),closer(obj),s)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(Pair.source(p,q,opener(obj),closer(obj),s)),sf),
    +pr: N.le(Budget.budget(Scan.len(Wire.bytes(Pair.source(p,q,opener(obj),closer(obj),s)))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),+post: Scan.Oks(~J.is_ws,Domain.codes(q))) ->
    Replay.Step(String.length(Pair.source(p,q,opener(obj),closer(obj),s)),State.State{Pair.source(p,q,opener(obj),closer(obj),s),o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  +a = opener(obj)
  +b = closer(obj)
  +src = Pair.source(p,q,a,b,s)
  +spell = Pair.head(p,q,a,b) ++ s
  Shape.apply(src,spell,String.length(src),State.Value{},up,o,i,t,n,lim,g,sf,pf,Equal.sym(String,spell,src,Pair.shape(p,q,a,b,s)),{==},
    dom,fit,cur,cap,size,room,sr,pr,depth,
    +d => +r => +c => +ts => +tp => canonical(obj,p,q,s,o,i,t,n,lim,g,sf,pf,up,d,r,c,cap,size,room,ts,tp,depth,white,post))
