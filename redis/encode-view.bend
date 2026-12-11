import Base
import ./pure.bend as R
import ../lemmas/array.bend as A
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

type Buf is Data:
  Buf{len: U32, tree: A.Tree<U32>}

def pack(b: Buf) -> Bytes.Bytes:
  Buf{n,t} = b
  Bytes.Bytes{n,A.reify(U32,t)}

def BufView(-b: Bytes.Bytes) -> Type:
  &v: Buf -> {pack(v) == b : Bytes.Bytes}

def buf_view.of(+n: U32, -a: Array<U32>, r: A.Snapshot(U32,a)) -> BufView(Bytes.Bytes{n,a}):
  (t,eq,unit) = r
  (Buf{n,t},Equal.cong(Array<U32>,Bytes.Bytes,x => Bytes.Bytes{n,x},A.reify(U32,t),a,eq))

def buf_view(b: Bytes.Bytes) -> BufView(b):
  Bytes.Bytes{+n,a} = b
  buf_view.of(n,a,A.snapshot(U32,a))

type V is Data:
  Simple{v: Buf}
  Error{v: Buf}
  Int{hi: U32, lo: U32}
  Bulk{v: Buf}
  Arr{items: List<&2,V>}
  Null{}
  Boolean{v: Bool}
  Double{v: Buf}
  BigNum{v: Buf}
  BulkError{v: Buf}
  Verbatim{format: Buf, text: Buf}
  Dict{items: List<&2,V>}
  Set{items: List<&2,V>}
  Attr{items: List<&2,V>}
  Push{items: List<&2,V>}

def unpack(xs: List<&2,V>) -> List<&1,R.Val>:
  match xs:
    case Nil{}: Nil{}
    case Con{Simple{v},tail}: Con{R.Simple{pack(v)},unpack(tail)}
    case Con{Error{v},tail}: Con{R.Error{pack(v)},unpack(tail)}
    case Con{Int{hi,lo},tail}: Con{R.Int{hi,lo},unpack(tail)}
    case Con{Bulk{v},tail}: Con{R.Bulk{pack(v)},unpack(tail)}
    case Con{Arr{items},tail}: Con{R.Arr{unpack(items)},unpack(tail)}
    case Con{Null{},tail}: Con{R.Null{},unpack(tail)}
    case Con{Boolean{v},tail}: Con{R.Boolean{v},unpack(tail)}
    case Con{Double{v},tail}: Con{R.Double{pack(v)},unpack(tail)}
    case Con{BigNum{v},tail}: Con{R.BigNum{pack(v)},unpack(tail)}
    case Con{BulkError{v},tail}: Con{R.BulkError{pack(v)},unpack(tail)}
    case Con{Verbatim{f,v},tail}: Con{R.Verbatim{pack(f),pack(v)},unpack(tail)}
    case Con{Dict{items},tail}: Con{R.Dict{unpack(items)},unpack(tail)}
    case Con{Set{items},tail}: Con{R.Set{unpack(items)},unpack(tail)}
    case Con{Attr{items},tail}: Con{R.Attr{unpack(items)},unpack(tail)}
    case Con{Push{items},tail}: Con{R.Push{unpack(items)},unpack(tail)}

def View(-xs: List<&1,R.Val>) -> Type:
  &v: List<&2,V> -> {unpack(v) == xs : List<&1,R.Val>}

def Values() -> Type:
  List<&1,R.Val>

def prepend(one: Values, rest: Values) -> Values:
  match one:
    case Nil{}: rest
    case Con{v,t}: Con{v,rest}

def unpack_cons(+v: V, +vs: List<&2,V>) ->
    {unpack(Con{v,vs}) == prepend(unpack(Con{v,Nil{}}),unpack(vs)) : Values}:
  match v:
    case Simple{x}: {==}
    case Error{x}: {==}
    case Int{hi,lo}: {==}
    case Bulk{x}: {==}
    case Arr{xs}: {==}
    case Null{}: {==}
    case Boolean{x}: {==}
    case Double{x}: {==}
    case BigNum{x}: {==}
    case BulkError{x}: {==}
    case Verbatim{f,b}: {==}
    case Dict{xs}: {==}
    case Set{xs}: {==}
    case Attr{xs}: {==}
    case Push{xs}: {==}

def view_cons(+v: V, -a: R.Val, -xs: Values, tail: View(xs),
    eq: {unpack(Con{v,Nil{}}) == Con{a,Nil{}} : Values}) -> View(Con{a,xs}):
  (+rest,p) = tail
  (Con{v,rest},
    %p : {unpack(Con{v,rest}) == Con{a,_} : Values}
    %eq : {unpack(Con{v,rest}) == prepend(_,unpack(rest)) : Values}
    unpack_cons(v,rest))

def view_leaf(~mk: Buf -> V, ~val: Bytes.Bytes -> R.Val,
    ~one: @v: Buf -> {unpack(Con{mk(v),Nil{}}) == Con{val(pack(v)),Nil{}} : Values},
    -b: Bytes.Bytes, -xs: Values, head: BufView(b), tail: View(xs)) -> View(Con{val(b),xs}):
  (+v,e) = head
  view_cons(mk(v),val(b),xs,tail,
    %e : {unpack(Con{mk(v),Nil{}}) == Con{val(_),Nil{}} : Values}
    one(v))

def view_agg(~mk: List<&2,V> -> V, ~val: Values -> R.Val,
    ~one: @v: List<&2,V> -> {unpack(Con{mk(v),Nil{}}) == Con{val(unpack(v)),Nil{}} : Values},
    -items: Values, -xs: Values, child: View(items), tail: View(xs)) -> View(Con{val(items),xs}):
  (+v,e) = child
  view_cons(mk(v),val(items),xs,tail,
    %e : {unpack(Con{mk(v),Nil{}}) == Con{val(_),Nil{}} : Values}
    one(v))

def view_verb(-f: Bytes.Bytes, -b: Bytes.Bytes, -xs: Values,
    fview: BufView(f), bview: BufView(b), tail: View(xs)) -> View(Con{R.Verbatim{f,b},xs}):
  (+vf,ef) = fview
  (+vb,eb) = bview
  view_cons(Verbatim{vf,vb},R.Verbatim{f,b},xs,tail,
    %ef : {unpack(Con{Verbatim{vf,vb},Nil{}}) == Con{R.Verbatim{_,b},Nil{}} : Values}
    %eb : {unpack(Con{Verbatim{vf,vb},Nil{}}) == Con{R.Verbatim{pack(vf),_},Nil{}} : Values}
    {==})

def view(xs: Values) -> View(xs):
  match xs:
    case Nil{}: (Nil{}, {==})
    case Con{R.Simple{b},t}: view_leaf(~(x => Simple{x}),~(x => R.Simple{x}),~(x => {==}),b,t,buf_view(b),view(t))
    case Con{R.Error{b},t}: view_leaf(~(x => Error{x}),~(x => R.Error{x}),~(x => {==}),b,t,buf_view(b),view(t))
    case Con{R.Int{+hi,+lo},t}: view_cons(Int{hi,lo},R.Int{hi,lo},t,view(t),{==})
    case Con{R.Bulk{b},t}: view_leaf(~(x => Bulk{x}),~(x => R.Bulk{x}),~(x => {==}),b,t,buf_view(b),view(t))
    case Con{R.Arr{items},t}: view_agg(~(x => Arr{x}),~(x => R.Arr{x}),~(x => {==}),items,t,view(items),view(t))
    case Con{R.Null{},t}: view_cons(Null{},R.Null{},t,view(t),{==})
    case Con{R.Boolean{+x},t}: view_cons(Boolean{x},R.Boolean{x},t,view(t),{==})
    case Con{R.Double{b},t}: view_leaf(~(x => Double{x}),~(x => R.Double{x}),~(x => {==}),b,t,buf_view(b),view(t))
    case Con{R.BigNum{b},t}: view_leaf(~(x => BigNum{x}),~(x => R.BigNum{x}),~(x => {==}),b,t,buf_view(b),view(t))
    case Con{R.BulkError{b},t}: view_leaf(~(x => BulkError{x}),~(x => R.BulkError{x}),~(x => {==}),b,t,buf_view(b),view(t))
    case Con{R.Verbatim{f,b},t}: view_verb(f,b,t,buf_view(f),buf_view(b),view(t))
    case Con{R.Dict{items},t}: view_agg(~(x => Dict{x}),~(x => R.Dict{x}),~(x => {==}),items,t,view(items),view(t))
    case Con{R.Set{items},t}: view_agg(~(x => Set{x}),~(x => R.Set{x}),~(x => {==}),items,t,view(items),view(t))
    case Con{R.Attr{items},t}: view_agg(~(x => Attr{x}),~(x => R.Attr{x}),~(x => {==}),items,t,view(items),view(t))
    case Con{R.Push{items},t}: view_agg(~(x => Push{x}),~(x => R.Push{x}),~(x => {==}),items,t,view(items),view(t))

type State is Data:
  State{buf: Buf, ok: Bool, count: U32}

def state(s: State) -> R.E:
  State{b,ok,n} = s
  R.E{pack(b),ok,n}

def StateView(-st: R.E) -> Type:
  &s: State -> {state(s) == st : R.E}

def state_view.of(+ok: Bool, +n: U32, -b: Bytes.Bytes, v: BufView(b)) -> StateView(R.E{b,ok,n}):
  (buf,e) = v
  (State{buf,ok,n},Equal.cong(Bytes.Bytes,R.E,x => R.E{x,ok,n},pack(buf),b,e))

def state_view(st: R.E) -> StateView(st):
  R.E{b,ok,n} = st
  state_view.of(ok,n,b,buf_view(b))
