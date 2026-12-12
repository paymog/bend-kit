import Base
import ./json-encoder-origin-proof.bend as Origin
import ./json-encoder-utf8-proof.bend as Image
import ./json-encoder-utf8-ascii-proof.bend as Ascii
import ./json-encoder-quote-proof.bend as Quote
import ../json/structure-proof.bend as Tree
import ../json/hub/list-proof.bend as Layout
import ../json/hub/value-lead-proof.bend as Shape
import ../json/hub/value-model.bend as Model
import ../json/hub-proof.bend as Hub
import ../json/value-model.bend as Raw
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def first(-A: Data,-B: Data,items: +Sigma<A,_ => B>) -> A:
  (a,_) = items
  a

def second(-A: Data,-B: Data,items: +Sigma<A,_ => B>) -> B:
  (_,b) = items
  b

def array(+h: Tree.Value,+t: List<&2,Tree.Value>,+lim: Nat,src: Origin.Sources(Model.reify(Tree.ArrayOf{h <> t}),lim)) ->
    +Sigma<Origin.Sources(Model.reify(h),lim),_ => Origin.Sources(Model.reify(Tree.ArrayOf{t}),lim)>:
  -p = Origin.Sources(Model.reify(h),lim)
  -q = Origin.Sources(Model.reify(Tree.ArrayOf{t}),lim)
  -r = Origin.Sources(Json.Arr{Shape.vals(t)},lim)
  +fields : Origin.Sources(Json.Arr{Shape.vals(h <> t)},lim) =
    Origin.transport(Model.reify(Tree.ArrayOf{h <> t}),Json.Arr{Shape.vals(h <> t)},lim,Shape.reify.array(h <> t),src)
  (first(p,r,fields),Origin.transport(Json.Arr{Shape.vals(t)},Model.reify(Tree.ArrayOf{t}),lim,
    Equal.sym(Json.Val,Model.reify(Tree.ArrayOf{t}),Json.Arr{Shape.vals(t)},Shape.reify.array(t)),second(p,r,fields)))

def object(+k: List<&2,U32>,+h: Tree.Value,+t: List<&2,Tree.Field>,+lim: Nat,src: Origin.Sources(Model.reify(Tree.ObjectOf{Tree.Field{k,h} <> t}),lim)) ->
    +Sigma<Origin.Source<Raw.pack(k),lim>,_ => +Sigma<Origin.Sources(Model.reify(h),lim),_ => Origin.Sources(Model.reify(Tree.ObjectOf{t}),lim)>>:
  +full : List<&2,Tree.Field> = Tree.Field{k,h} <> t
  -key = Origin.Source<Raw.pack(k),lim>
  -child = Origin.Sources(Model.reify(h),lim)
  -rest = Origin.Sources(Json.Obj{Shape.fields(t)},lim)
  -pair = +Sigma<child,_ => rest>
  +fields : Origin.Sources(Json.Obj{Shape.fields(full)},lim) =
    Origin.transport(Model.reify(Tree.ObjectOf{full}),Json.Obj{Shape.fields(full)},lim,Shape.reify.object(full),src)
  +members = second(key,pair,fields)
  (first(key,pair,fields),first(child,rest,members),Origin.transport(Json.Obj{Shape.fields(t)},Model.reify(Tree.ObjectOf{t}),lim,
    Equal.sym(Json.Val,Model.reify(Tree.ObjectOf{t}),Json.Obj{Shape.fields(t)},Shape.reify.object(t)),second(child,rest,members)))

def array_lead(first: Bool,+xs: List<&2,U32>,im: Image.Utf8Image<xs>) -> Image.Utf8Image<Layout.emit.token(Tree.punct(first,Tree.BeginArray{}),xs)>:
  match first:
    case True{}: Ascii.put(91,xs,{==},im)
    case False{}: Ascii.put(44,xs,{==},im)

def object_lead(first: Bool,+xs: List<&2,U32>,im: Image.Utf8Image<xs>) -> Image.Utf8Image<Layout.emit.token(Tree.punct(first,Tree.BeginObject{}),xs)>:
  match first:
    case True{}: Ascii.put(123,xs,{==},im)
    case False{}: Ascii.put(44,xs,{==},im)

def array_empty(first: Bool,+tail: List<&2,Tree.Token>,im: Image.Utf8Image<Layout.render(tail)>) ->
    Image.Utf8Image<Layout.render(Tree.close(first,Tree.BeginArray{},Tree.EndArray{},tail))>:
  match first:
    case True{}: Ascii.put(91,93 <> Layout.render(tail),{==},Ascii.put(93,Layout.render(tail),{==},im))
    case False{}: Ascii.put(93,Layout.render(tail),{==},im)

def object_empty(first: Bool,+tail: List<&2,Tree.Token>,im: Image.Utf8Image<Layout.render(tail)>) ->
    Image.Utf8Image<Layout.render(Tree.close(first,Tree.BeginObject{},Tree.EndObject{},tail))>:
  match first:
    case True{}: Ascii.put(123,125 <> Layout.render(tail),{==},Ascii.put(125,Layout.render(tail),{==},im))
    case False{}: Ascii.put(125,Layout.render(tail),{==},im)

def render(m: Tree.Value,+head: Bool,+tail: List<&2,Tree.Token>,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    small: Hub.Small(m,lim),pay: Model.payloads(m),origin: Origin.Sources(Model.reify(m),lim),suffix: Image.Utf8Image<Layout.render(tail)>) ->
    Image.Utf8Image<Layout.render(Tree.emit(m,head,tail))>:
  match m:
    case Tree.Leaf{Tree.SNull{}}:
      +xs = Layout.render(tail)
      Ascii.put(110,117 <> 108 <> 108 <> xs,{==},Ascii.put(117,108 <> 108 <> xs,{==},Ascii.put(108,108 <> xs,{==},Ascii.put(108,xs,{==},suffix))))
    case Tree.Leaf{Tree.SFlag{True{}}}:
      +xs = Layout.render(tail)
      Ascii.put(116,114 <> 117 <> 101 <> xs,{==},Ascii.put(114,117 <> 101 <> xs,{==},Ascii.put(117,101 <> xs,{==},Ascii.put(101,xs,{==},suffix))))
    case Tree.Leaf{Tree.SFlag{False{}}}:
      +xs = Layout.render(tail)
      Ascii.put(102,97 <> 108 <> 115 <> 101 <> xs,{==},Ascii.put(97,108 <> 115 <> 101 <> xs,{==},
        Ascii.put(108,115 <> 101 <> xs,{==},Ascii.put(115,101 <> xs,{==},Ascii.put(101,xs,{==},suffix)))))
    case Tree.Leaf{Tree.SNumber{+s}}:
      Image.concat(s,Layout.render(tail),Origin.image(s,lim,cap,small,pay,origin),suffix)
    case Tree.Leaf{Tree.SText{+s}}:
      (octets,_) = pay
      Quote.quote(s,Layout.render(tail),Origin.image(s,lim,cap,small,octets,origin),suffix)
    case Tree.ArrayOf{Nil{}}: array_empty(head,tail,suffix)
    case Tree.ArrayOf{Con{+h,+t}}:
      (hs,ts) = small
      (hp,tp) = pay
      +src = array(h,t,lim,origin)
      -a = Origin.Sources(Model.reify(h),lim)
      -b = Origin.Sources(Model.reify(Tree.ArrayOf{t}),lim)
      +out = Tree.emit(Tree.ArrayOf{t},False{},tail)
      array_lead(head,Layout.render(Tree.emit(h,True{},out)),render(h,True{},out,lim,cap,hs,hp,first(a,b,src),
        render(Tree.ArrayOf{t},False{},tail,lim,cap,ts,tp,second(a,b,src),suffix)))
    case Tree.ObjectOf{Nil{}}: object_empty(head,tail,suffix)
    case Tree.ObjectOf{Con{Tree.Field{+k,+h},+t}}:
      (ks,hs,ts) = small
      ((ko,_),hp,tp) = pay
      +src = object(k,h,t,lim,origin)
      -a = Origin.Source<Raw.pack(k),lim>
      -b = Origin.Sources(Model.reify(h),lim)
      -c = Origin.Sources(Model.reify(Tree.ObjectOf{t}),lim)
      +tail_sources = second(a,+Sigma<b,_ => c>,src)
      +next = Tree.emit(Tree.ObjectOf{t},False{},tail)
      +chars = Layout.render(Tree.emit(h,True{},next))
      +child = render(h,True{},next,lim,cap,hs,hp,first(b,c,tail_sources),
        render(Tree.ObjectOf{t},False{},tail,lim,cap,ts,tp,second(b,c,tail_sources),suffix))
      object_lead(head,Layout.render(Tree.ScalarOf{Tree.SText{k}} <> Tree.Colon{} <> Tree.emit(h,True{},next)),
        Quote.quote(k,58 <> chars,Origin.image(k,lim,cap,ks,ko,first(a,+Sigma<b,_ => c>,src)),Ascii.put(58,chars,{==},child)))
