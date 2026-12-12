import Base
import ./pure.bend as R
import ./encode-view.bend as V
import ./roundtrip-wire.bend as W
import ../bytes/append-proof.bend as P

def node(+v: V.V) -> String:
  W.wire(Con{v,Nil{}})

def line(+tag: String,+body: String,+tail: String) -> {W.line(tag,body,"") ++ tail == W.line(tag,body,tail) : String}:
  +end : String = "\r\n"
  %Equal.sym(String,end ++ "",end,P.append_nil(end)) : {(tag ++ (body ++ _)) ++ tail == W.line(tag,body,tail) : String}
  %Equal.sym(String,(tag ++ (body ++ end)) ++ tail,tag ++ ((body ++ end) ++ tail),P.append_assoc(tag,body ++ end,tail)) : {_ == W.line(tag,body,tail) : String}
  Equal.cong(String,String,String.append(tag),(body ++ end) ++ tail,body ++ (end ++ tail),P.append_assoc(body,end,tail))

def agg(+kind: U32,+n: U32,+body: String,+tail: String) -> {W.aggregate(kind,n,body,"") ++ tail == W.aggregate(kind,n,body,tail) : String}:
  +head = R.kind.tag(kind) ++ U32.show(R.agg.count(kind,n)) ++ "\r\n"
  %Equal.sym(String,body ++ "",body,P.append_nil(body)) : {(head ++ _) ++ tail == head ++ (body ++ tail) : String}
  P.append_assoc(head,body,tail)

def cons(v: V.V,+xs: List<&2,V.V>) -> {node(v) ++ W.wire(xs) == W.wire(Con{v,xs}) : String}:
  match v:
    case V.Simple{b}: line("+",W.content(b),W.wire(xs))
    case V.Error{b}: line("-",W.content(b),W.wire(xs))
    case V.Double{b}: line(",",W.content(b),W.wire(xs))
    case V.BigNum{b}: line("(",W.content(b),W.wire(xs))
    case V.Int{h,l}: line(":" ++ R.i64.show(h,l),"",W.wire(xs))
    case V.Null{}: line("_","",W.wire(xs))
    case V.Boolean{b}: line("#" ++ R.boolean(b),"",W.wire(xs))
    case V.Bulk{+b}: line("$" ++ U32.show(W.size(b)) ++ "\r\n",W.content(b),W.wire(xs))
    case V.BulkError{+b}: line("!" ++ U32.show(W.size(b)) ++ "\r\n",W.content(b),W.wire(xs))
    case V.Verbatim{f,+b}: line("=" ++ U32.show(U32.add(W.size(b),4)) ++ "\r\n",(W.content(f) ++ ":") ++ W.content(b),W.wire(xs))
    case V.Arr{+items}: agg(0,W.count(items),W.wire(items),W.wire(xs))
    case V.Dict{+items}: agg(1,W.count(items),W.wire(items),W.wire(xs))
    case V.Set{+items}: agg(2,W.count(items),W.wire(items),W.wire(xs))
    case V.Attr{+items}: agg(3,W.count(items),W.wire(items),W.wire(xs))
    case V.Push{+items}: agg(4,W.count(items),W.wire(items),W.wire(xs))

def suffix(+prefix: String,+v: V.V,+xs: List<&2,V.V>,+tail: String) ->
    {(prefix ++ node(v)) ++ (W.wire(xs) ++ tail) == prefix ++ (W.wire(Con{v,xs}) ++ tail) : String}:
  +item = node(v)
  +siblings = W.wire(xs)
  %Equal.sym(String,(prefix ++ item) ++ (siblings ++ tail),prefix ++ (item ++ (siblings ++ tail)),P.append_assoc(prefix,item,siblings ++ tail)) :
    {_ == prefix ++ (W.wire(Con{v,xs}) ++ tail) : String}
  %cons(v,xs) : {prefix ++ (item ++ (siblings ++ tail)) == prefix ++ (_ ++ tail) : String}
  Equal.cong(String,String,String.append(prefix),item ++ (siblings ++ tail),(item ++ siblings) ++ tail,
    Equal.sym(String,(item ++ siblings) ++ tail,item ++ (siblings ++ tail),P.append_assoc(item,siblings,tail)))
