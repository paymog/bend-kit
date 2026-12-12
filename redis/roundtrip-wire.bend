import Base
import ./pure.bend as R
import ./encode-view.bend as V
import ./trace-buffer-proof.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def content(b: V.Buf) -> String:
  V.Buf{n,t} = b
  B.Text(n,t)

def size(b: V.Buf) -> U32:
  V.Buf{n,t} = b
  n

def line(+tag: String,+body: String,+tail: String) -> String:
  tag ++ (body ++ ("\r\n" ++ tail))

def blob(+tag: String,+len: U32,+body: String,+tail: String) -> String:
  line(tag,U32.show(len),body ++ ("\r\n" ++ tail))

def aggregate(+kind: U32,+count: U32,+items: String,+tail: String) -> String:
  line(R.kind.tag(kind),U32.show(R.agg.count(kind,count)),items ++ tail)

def count(xs: List<&2,V.V>) -> U32:
  match xs:
    case Nil{}: 0
    case Con{v,t}: U32.add(1,count(t))

def wire(xs: List<&2,V.V>) -> String:
  match xs:
    case Nil{}: ""
    case Con{V.Simple{b},t}: line("+",content(b),wire(t))
    case Con{V.Error{b},t}: line("-",content(b),wire(t))
    case Con{V.Int{hi,lo},t}: line(":",R.i64.show(hi,lo),wire(t))
    case Con{V.Bulk{+b},t}: blob("$",size(b),content(b),wire(t))
    case Con{V.Arr{+items},t}: aggregate(0,count(items),wire(items),wire(t))
    case Con{V.Null{},t}: line("_","",wire(t))
    case Con{V.Boolean{b},t}: line("#",R.boolean(b),wire(t))
    case Con{V.Double{b},t}: line(",",content(b),wire(t))
    case Con{V.BigNum{b},t}: line("(",content(b),wire(t))
    case Con{V.BulkError{+b},t}: blob("!",size(b),content(b),wire(t))
    case Con{V.Verbatim{f,+b},t}: blob("=",U32.add(size(b),4),content(f) ++ (":" ++ content(b)),wire(t))
    case Con{V.Dict{+items},t}: aggregate(1,count(items),wire(items),wire(t))
    case Con{V.Set{+items},t}: aggregate(2,count(items),wire(items),wire(t))
    case Con{V.Attr{+items},t}: aggregate(3,count(items),wire(items),wire(t))
    case Con{V.Push{+items},t}: aggregate(4,count(items),wire(items),wire(t))

def Payload(b: V.Buf,+limit: Nat) -> Data:
  V.Buf{n,t} = b
  B.Valid<n,t,limit>

def Header(+n: U32) -> Data:
  {U32.is_lt(n,2147483648) == True{} : Bool}

def Count(+kind: U32,+items: List<&2,V.V>) -> Data:
  Header(R.agg.count(kind,count(items)))

def Domain(xs: List<&2,V.V>,+limit: Nat) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{V.Simple{b},t}: Payload(b,limit) & Domain(t,limit)
    case Con{V.Error{b},t}: Payload(b,limit) & Domain(t,limit)
    case Con{V.Int{hi,lo},t}: Domain(t,limit)
    case Con{V.Bulk{b},t}: Payload(b,limit) & Header(size(b)) & Domain(t,limit)
    case Con{V.Arr{items},t}: Count(0,items) & Domain(items,limit) & Domain(t,limit)
    case Con{V.Null{},t}: Domain(t,limit)
    case Con{V.Boolean{b},t}: Domain(t,limit)
    case Con{V.Double{b},t}: Payload(b,limit) & Domain(t,limit)
    case Con{V.BigNum{b},t}: Payload(b,limit) & Domain(t,limit)
    case Con{V.BulkError{b},t}: Payload(b,limit) & Header(size(b)) & Domain(t,limit)
    case Con{V.Verbatim{f,b},t}: Payload(f,limit) & Payload(b,limit) & Header(U32.add(size(b),4)) & Domain(t,limit)
    case Con{V.Dict{items},t}: Count(1,items) & Domain(items,limit) & Domain(t,limit)
    case Con{V.Set{items},t}: Count(2,items) & Domain(items,limit) & Domain(t,limit)
    case Con{V.Attr{items},t}: Count(3,items) & Domain(items,limit) & Domain(t,limit)
    case Con{V.Push{items},t}: Count(4,items) & Domain(items,limit) & Domain(t,limit)

def Fits(+xs: List<&2,V.V>,+limit: Nat) -> Data:
  N.lt(Nat.add(String.length(wire(xs)),3n),limit)
