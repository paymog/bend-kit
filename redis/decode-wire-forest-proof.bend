import Base
import ./pure.bend as R
import ./encode-view.bend as V
import ./roundtrip-wire.bend as W
import ./delimiter-proof.bend as D
import ./aggregate-finish-proof.bend as Agg
import ./decode-wire-cursor-proof.bend as C
import ./decode-wire-path-proof.bend as P
import ./decode-wire-split-proof.bend as Split
import ../bytes/append-proof.bend as Text
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def value(v: V.V) -> R.Val:
  match v:
    case V.Simple{b}: R.Simple{V.pack(b)}
    case V.Error{b}: R.Error{V.pack(b)}
    case V.Int{h,l}: R.Int{h,l}
    case V.Bulk{b}: R.Bulk{V.pack(b)}
    case V.Arr{xs}: R.Arr{V.unpack(xs)}
    case V.Null{}: R.Null{}
    case V.Boolean{b}: R.Boolean{b}
    case V.Double{b}: R.Double{V.pack(b)}
    case V.BigNum{b}: R.BigNum{V.pack(b)}
    case V.BulkError{b}: R.BulkError{V.pack(b)}
    case V.Verbatim{f,b}: R.Verbatim{V.pack(f),V.pack(b)}
    case V.Dict{xs}: R.Dict{V.unpack(xs)}
    case V.Set{xs}: R.Set{V.unpack(xs)}
    case V.Attr{xs}: R.Attr{V.unpack(xs)}
    case V.Push{xs}: R.Push{V.unpack(xs)}

def unpack(v: V.V,+t: List<&2,V.V>) -> {V.unpack(Con{v,t}) == Con{value(v),V.unpack(t)} : V.Values}:
  match v:
    case V.Simple{b}: {==}
    case V.Error{b}: {==}
    case V.Int{h,l}: {==}
    case V.Bulk{b}: {==}
    case V.Arr{xs}: {==}
    case V.Null{}: {==}
    case V.Boolean{b}: {==}
    case V.Double{b}: {==}
    case V.BigNum{b}: {==}
    case V.BulkError{b}: {==}
    case V.Verbatim{f,b}: {==}
    case V.Dict{xs}: {==}
    case V.Set{xs}: {==}
    case V.Attr{xs}: {==}
    case V.Push{xs}: {==}

def Road(-a: P.Phase,-b: P.Phase) -> Type:
  &steps: Nat -> P.Reached(steps,a,b)

def then(-a: P.Phase,-b: P.Phase,-c: P.Phase,ab: Road(a,b),bc: Road(b,c)) -> Road(a,c):
  (+n,p) = ab
  (+m,q) = bc
  (Nat.add(n,m),P.join(n,m,a,b,c,p,q))

def reached_as(-a: P.Phase,-b: P.Phase,-c: P.Phase,eq: {b == c : P.Phase},path: Road(a,b)) -> Road(a,c):
  %eq : Road(a,_)
  path

type Saved is Data:
  Root{}
  Pending{kind: U32,left: U32,seen: List<&2,V.V>,rest: Saved}

def runtime(saved: Saved) -> List<&1,R.Frame>:
  match saved:
    case Root{}: Nil{}
    case Pending{k,n,xs,t}: Con{R.Frame{k,n,V.unpack(xs)},runtime(t)}

def Item(+prefix: String,+suffix: String,+v: V.V,+len: U32,+a: Tree.Tree<U32>) -> Type:
  @+stack: Saved -> Road((D.Buf(len,a),R.SHead{C.pos(prefix),runtime(stack)}),
    (D.Buf(len,a),R.SDone{value(v),C.pos(suffix),runtime(stack)}))

def Paths(xs: List<&2,V.V>,+prefix: String,+len: U32,+a: Tree.Tree<U32>) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{v,t}: Item(prefix,prefix ++ Split.node(v),v,len,a) & Paths(t,prefix ++ Split.node(v),len,a)

def recur_state(xs: List<&2,V.V>,+kind: U32,+i: U32,acc: V.Values,stack: List<&1,R.Frame>) -> R.St:
  match xs:
    case Nil{}: R.SDone{R.kind.val(kind,List.reverse(&1,R.Val,acc)),i,stack}
    case Con{v,t}: R.SHead{i,Con{R.Frame{kind,W.count(xs),acc},stack}}

def Last(xs: List<&2,V.V>,+total: U32) -> Type:
  match xs:
    case Nil{}: {U32.is_eq(total,1) == True{} : Bool}
    case Con{v,t}: {U32.is_eq(total,1) == False{} : Bool} & {U32.sub(total,1) == W.count(xs) : U32}

def Counts(xs: List<&2,V.V>) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{v,t}: Last(t,W.count(xs)) & Counts(t)

def step_done(t: List<&2,V.V>,+kind: U32,+total: U32,+j: U32,-v: R.Val,acc: V.Values,-stack: List<&1,R.Frame>,h: Last(t,total)) ->
    {R.done(Con{R.Frame{kind,total,acc},stack},v,j) == recur_state(t,kind,j,Con{v,acc},stack) : R.St}:
  match t:
    case Nil{}:
      %Equal.sym(Bool,U32.is_eq(total,1),True{},h) : {R.done.last(_,kind,total,Con{v,acc},j,stack) == recur_state(t,kind,j,Con{v,acc},stack) : R.St}
      {==}
    case Con{w,z}:
      (more,left) = h
      %Equal.sym(Bool,U32.is_eq(total,1),False{},more) : {R.done.last(_,kind,total,Con{v,acc},j,stack) == recur_state(t,kind,j,Con{v,acc},stack) : R.St}
      %Equal.sym(U32,U32.sub(total,1),W.count(t),left) : {R.SHead{j,Con{R.Frame{kind,_,Con{v,acc}},stack}} == recur_state(t,kind,j,Con{v,acc},stack) : R.St}
      {==}

def rolled(xs: List<&2,V.V>,acc: V.Values) -> V.Values:
  match xs:
    case Nil{}: List.reverse(&1,R.Val,acc)
    case Con{v,t}: rolled(t,Con{value(v),acc})

def point(+prefix: String,+v: V.V,+tail: List<&2,V.V>) ->
    {(prefix ++ Split.node(v)) ++ W.wire(tail) == prefix ++ W.wire(Con{v,tail}) : String}:
  %Equal.sym(String,(prefix ++ Split.node(v)) ++ W.wire(tail),prefix ++ (Split.node(v) ++ W.wire(tail)),Text.append_assoc(prefix,Split.node(v),W.wire(tail))) :
    {_ == prefix ++ W.wire(Con{v,tail}) : String}
  Equal.cong(String,String,String.append(prefix),Split.node(v) ++ W.wire(tail),W.wire(Con{v,tail}),Split.cons(v,tail))

def collect(+xs: List<&2,V.V>,+prefix: String,+len: U32,+a: Tree.Tree<U32>,+kind: U32,+acc: List<&2,V.V>,+stack: Saved,
    items: Paths(xs,prefix,len,a),counts: Counts(xs)) -> Road((D.Buf(len,a),recur_state(xs,kind,C.pos(prefix),V.unpack(acc),runtime(stack))),
      (D.Buf(len,a),R.SDone{R.kind.val(kind,rolled(xs,V.unpack(acc))),C.pos(prefix ++ W.wire(xs)),runtime(stack)})):
  match xs:
    case Nil{}:
      %Equal.sym(String,prefix ++ "",prefix,Text.append_nil(prefix)) : Road((D.Buf(len,a),recur_state(xs,kind,C.pos(prefix),V.unpack(acc),runtime(stack))),
        (D.Buf(len,a),R.SDone{R.kind.val(kind,rolled(xs,V.unpack(acc))),C.pos(_),runtime(stack)}))
      (0n,f => {==})
    case Con{+v,+t}:
      (first,rest) = items
      (last,more) = counts
      +p = prefix ++ Split.node(v)
      +j = C.pos(p)
      +total = W.count(xs)
      +saved : Saved = Pending{kind,total,acc,stack}
      +acc1 : List<&2,V.V> = Con{v,acc}
      -frames : List<&1,R.Frame> = runtime(saved)
      -next : R.St = recur_state(t,kind,j,V.unpack(acc1),runtime(stack))
      -b : Bytes.Bytes = D.Buf(len,a)
      -a0 : P.Phase = (b,R.SHead{C.pos(prefix),frames})
      -a1 : P.Phase = (b,R.SDone{value(v),j,frames})
      -a2 : P.Phase = (b,next)
      -a3 : P.Phase = (b,R.SDone{R.kind.val(kind,rolled(t,V.unpack(acc1))),C.pos(p ++ W.wire(t)),runtime(stack)})
      -a4 : P.Phase = (b,R.SDone{R.kind.val(kind,rolled(t,Con{value(v),V.unpack(acc)})),C.pos(prefix ++ W.wire(xs)),runtime(stack)})
      same : {a3 == a4 : P.Phase} = (
        %Equal.sym(String,p ++ W.wire(t),prefix ++ W.wire(xs),point(prefix,v,t)) :
          {(b,R.SDone{R.kind.val(kind,rolled(t,V.unpack(acc1))),C.pos(_),runtime(stack)}) == a4 : P.Phase}
        Equal.cong(V.Values,P.Phase,ys => (D.Buf(len,a),R.SDone{R.kind.val(kind,rolled(t,ys)),C.pos(prefix ++ W.wire(xs)),runtime(stack)}),
          V.unpack(acc1),Con{value(v),V.unpack(acc)},unpack(v,acc)))
      reached_as(a0,a3,a4,same,then(a0,a1,a3,first(saved),
        then(a1,a2,a3,
          reached_as(a1,(b,R.done(frames,value(v),j)),a2,
            Equal.cong(R.St,P.Phase,s => (D.Buf(len,a),s),R.done(frames,value(v),j),next,
              (%Equal.sym(V.Values,V.unpack(acc1),Con{value(v),V.unpack(acc)},unpack(v,acc)) : {R.done(frames,value(v),j) == recur_state(t,kind,j,_,runtime(stack)) : R.St}
                step_done(t,kind,total,j,value(v),V.unpack(acc),runtime(stack),last))),
            (1n,P.settle(D.Buf(len,a),value(v),j,runtime(saved)))),
          collect(t,p,len,a,kind,acc1,stack,rest,more))))

def values(xs: List<&2,V.V>,+view: List<&2,V.V>) ->
    {rolled(xs,V.unpack(view)) == List.append(&1,R.Val,List.reverse(&1,R.Val,V.unpack(view)),V.unpack(xs)) : V.Values}:
  match xs:
    case Nil{}: Agg.reverse_append(V.unpack(view),Nil{},Nil{})
    case Con{+v,+t}:
      -acc : V.Values = V.unpack(view)
      %Equal.sym(V.Values,V.unpack(xs),Con{value(v),V.unpack(t)},unpack(v,t)) :
        {rolled(t,Con{value(v),acc}) == List.append(&1,R.Val,List.reverse(&1,R.Val,acc),_) : V.Values}
      %Agg.reverse_append(V.unpack(view),Nil{},Con{value(v),V.unpack(t)}) : {rolled(t,Con{value(v),acc}) == _ : V.Values}
      %Equal.sym(V.Values,List.reverse.go(&1,R.Val,acc,Con{value(v),V.unpack(t)}),
        List.append(&1,R.Val,List.reverse.go(&1,R.Val,acc,Con{value(v),Nil{}}),V.unpack(t)),
        Agg.reverse_append(V.unpack(view),Con{value(v),Nil{}},V.unpack(t))) :
        {rolled(t,Con{value(v),acc}) == _ : V.Values}
      %unpack(v,view) : {rolled(t,_) == List.append(&1,R.Val,List.reverse(&1,R.Val,_),V.unpack(t)) : V.Values}
      values(t,Con{v,view})
