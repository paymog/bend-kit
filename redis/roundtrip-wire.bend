import Base
import ./pure.bend as R
import ./encode-view.bend as V
import ./trace-buffer-proof.bend as B
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def reply(buf: Bytes.Bytes,v: R.Val) -> Bytes.Bytes & R.Step:
  Bytes.Bytes{+len,a} = buf
  (Bytes.Bytes{len,a},R.Reply{v,len})

def content(b: V.Buf) -> String:
  V.Buf{n,t} = b
  B.Text(n,t)

def size(b: V.Buf) -> U32:
  V.Buf{n,t} = b
  n

def line(+tag: String,+body: String,+tail: String) -> String:
  tag ++ (body ++ ("\r\n" ++ tail))

def blob(+tag: String,+len: U32,+body: String,+tail: String) -> String:
  line(tag ++ U32.show(len) ++ "\r\n",body,tail)

def aggregate(+kind: U32,+count: U32,+items: String,+tail: String) -> String:
  (R.kind.tag(kind) ++ U32.show(R.agg.count(kind,count)) ++ "\r\n") ++ (items ++ tail)

def count_from(xs: List<&2,V.V>,+n: U32) -> U32:
  match xs:
    case Nil{}: n
    case Con{v,t}: count_from(t,U32.add(n,1))

def count(xs: List<&2,V.V>) -> U32:
  count_from(xs,0)

def wire(xs: List<&2,V.V>) -> String:
  match xs:
    case Nil{}: ""
    case Con{V.Simple{b},t}: line("+",content(b),wire(t))
    case Con{V.Error{b},t}: line("-",content(b),wire(t))
    case Con{V.Int{hi,lo},t}: line(":" ++ R.i64.show(hi,lo),"",wire(t))
    case Con{V.Bulk{+b},t}: blob("$",size(b),content(b),wire(t))
    case Con{V.Arr{+items},t}: aggregate(0,count(items),wire(items),wire(t))
    case Con{V.Null{},t}: line("_","",wire(t))
    case Con{V.Boolean{b},t}: line("#" ++ R.boolean(b),"",wire(t))
    case Con{V.Double{b},t}: line(",",content(b),wire(t))
    case Con{V.BigNum{b},t}: line("(",content(b),wire(t))
    case Con{V.BulkError{+b},t}: blob("!",size(b),content(b),wire(t))
    case Con{V.Verbatim{f,+b},t}: blob("=",U32.add(size(b),4),(content(f) ++ ":") ++ content(b),wire(t))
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

def Both(-a: Data,-b: Data) -> Data:
  +Sigma<a,_ => b>

def Domain(xs: List<&2,V.V>,+limit: Nat) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{V.Simple{b},t}: Both(Payload(b,limit),Domain(t,limit))
    case Con{V.Error{b},t}: Both(Payload(b,limit),Domain(t,limit))
    case Con{V.Int{hi,lo},t}: Domain(t,limit)
    case Con{V.Bulk{b},t}: Both(Payload(b,limit),Both(Header(size(b)),Domain(t,limit)))
    case Con{V.Arr{items},t}: Both(Count(0,items),Both(Domain(items,limit),Domain(t,limit)))
    case Con{V.Null{},t}: Domain(t,limit)
    case Con{V.Boolean{b},t}: Domain(t,limit)
    case Con{V.Double{b},t}: Both(Payload(b,limit),Domain(t,limit))
    case Con{V.BigNum{b},t}: Both(Payload(b,limit),Domain(t,limit))
    case Con{V.BulkError{b},t}: Both(Payload(b,limit),Both(Header(size(b)),Domain(t,limit)))
    case Con{V.Verbatim{f,b},t}: Both(Payload(f,limit),Both(Payload(b,limit),Both(Header(U32.add(size(b),4)),Domain(t,limit))))
    case Con{V.Dict{items},t}: Both(Count(1,items),Both(Domain(items,limit),Domain(t,limit)))
    case Con{V.Set{items},t}: Both(Count(2,items),Both(Domain(items,limit),Domain(t,limit)))
    case Con{V.Attr{items},t}: Both(Count(3,items),Both(Domain(items,limit),Domain(t,limit)))
    case Con{V.Push{items},t}: Both(Count(4,items),Both(Domain(items,limit),Domain(t,limit)))

def Fits(+xs: List<&2,V.V>,+limit: Nat) -> Data:
  N.lt(Nat.add(String.length(wire(xs)),3n),limit)
