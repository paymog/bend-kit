import Base
import ./pure.bend as R
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def line_ok(r: Bytes.Bytes & Bool) -> Bool:
  (b,ok) = r
  ok

def absent(x: Maybe<&2,U32>) -> Bool:
  match x:
    case None{}: True{}
    case Some{i}: False{}

def no_lf(r: Bytes.Bytes & Maybe<&2,U32>) -> Bool:
  (b,m) = r
  absent(m)

def no_eol.after(r: Bytes.Bytes & Maybe<&2,U32>) -> Bool:
  (b,cr) = r
  Bool.and(absent(cr),no_lf(Bytes.find(b,"\n")))

def no_eol(b: Bytes.Bytes) -> Bool:
  no_eol.after(Bytes.find(b,"\r"))

def size(b: Bytes.Bytes) -> U32:
  Bytes.Bytes{n,a} = b
  n

def Flags() -> Data:
  +Sigma<Bool, _ => U32>

def mark(+good: Bool, state: Flags) -> Flags:
  (ok,n) = state
  (Bool.and(ok,good),U32.add(n,1))

def count_ok(+k: U32, +n: U32) -> Bool:
  +odd = U32.is_eq((n .&. 1 : U32),1)
  Bool.pick(Bool,U32.is_eq(k,1),Bool.not(odd),Bool.pick(Bool,U32.is_eq(k,3),odd,True{}))

def aggregate(+k: U32, state: Flags, child: Flags) -> Flags:
  (ok,n) = child
  mark(Bool.and(ok,count_ok(k,n)),state)

def scan(xs: List<&1,R.Val>, st: Flags) -> Flags:
  match xs:
    case Nil{}: st
    case Con{R.Simple{b},t}: scan(t,mark(no_eol(b),st))
    case Con{R.Error{b},t}: scan(t,mark(no_eol(b),st))
    case Con{R.Double{b},t}: scan(t,mark(no_eol(b),st))
    case Con{R.BigNum{b},t}: scan(t,mark(no_eol(b),st))
    case Con{R.Verbatim{f,b},t}: scan(t,mark(U32.is_eq(size(f),3),st))
    case Con{R.Arr{items},t}: scan(t,aggregate(0,st,scan(items,(True{},0))))
    case Con{R.Dict{items},t}: scan(t,aggregate(1,st,scan(items,(True{},0))))
    case Con{R.Set{items},t}: scan(t,aggregate(2,st,scan(items,(True{},0))))
    case Con{R.Attr{items},t}: scan(t,aggregate(3,st,scan(items,(True{},0))))
    case Con{R.Push{items},t}: scan(t,aggregate(4,st,scan(items,(True{},0))))
    case Con{x,t}: scan(t,mark(True{},st))

def valid(st: Flags) -> Bool:
  (ok,n) = st
  ok

def encodable(v: R.Val) -> Bool:
  valid(scan(Con{v,Nil{}},(True{},0)))

def present(b: Maybe<&1,Bytes.Bytes>) -> Bool:
  match b:
    case None{}: False{}
    case Some{x}: True{}
