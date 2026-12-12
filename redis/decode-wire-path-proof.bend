import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./head-phase-proof.bend as Head
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N

def Phase() -> Type:
  Bytes.Bytes & R.St

def Reached(+n: Nat,-a: Phase,-b: Phase) -> Type:
  @f: Nat -> {R.run.state(Nat.add(n,f),a) == R.run.state(f,b) : Phase}

def join(+n: Nat,+m: Nat,-a: Phase,-b: Phase,-c: Phase,ab: Reached(n,a,b),bc: Reached(m,b,c)) -> Reached(Nat.add(n,m),a,c):
  f0 =>
    +f = f0
    %Equal.sym(Nat,Nat.add(Nat.add(n,m),f),Nat.add(n,Nat.add(m,f)),N.add_assoc(n,m,f)) : {R.run.state(_,a) == R.run.state(f,c) : Phase}
    Equal.trans(Phase,R.run.state(Nat.add(n,Nat.add(m,f)),a),R.run.state(Nat.add(m,f),b),R.run.state(f,c),ab(Nat.add(m,f)),bc(f))

def head(+tag: U32,+len: U32,+t: Tree.Tree<U32>,+i: U32,+e: U32,-stack: List<&1,R.Frame>,-expect: Phase,
    +inside: N.lt(U32.to_nat(i),U32.to_nat(len)),+byte: {P.peek(t,i) == tag : U32},+known: {R.known(tag) == True{} : Bool},
    +delim: {Bytes.find.from(D.Buf(len,t),"\r\n",U32.add(i,1)) == (D.Buf(len,t),Some{e}) : Bytes.Bytes & Maybe<&2,U32>},
    +parsed: {R.item(tag,U32.add(i,1),e,D.Buf(len,t),stack) == expect : Phase}) ->
    Reached(1n,(D.Buf(len,t),R.SHead{i,stack}),expect):
  f0 =>
    +f = f0
    +s = U32.add(i,1)
    %Equal.sym(Phase,R.run.state(1n+f,(D.Buf(len,t),R.SHead{i,stack})),R.run.state(1n+f,(D.Buf(len,t),R.SLine{tag,i,s,stack})),
      Head.head_enters(f,tag,i,len,t,stack,inside,byte,known)) : {_ == R.run.state(f,expect) : Phase}
    %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.find.from(D.Buf(len,t),"\r\n",s),(D.Buf(len,t),Some{e}),delim) :
      {R.run.state(f,R.head.eol(tag,i,stack,_)) == R.run.state(f,expect) : Phase}
    Equal.cong(Phase,Phase,R.run.state(f),R.item(tag,s,e,D.Buf(len,t),stack),expect,parsed)

def settle(-b: Bytes.Bytes,-v: R.Val,+i: U32,-stack: List<&1,R.Frame>) -> Reached(1n,(b,R.SDone{v,i,stack}),(b,R.done(stack,v,i))):
  f => {==}

type Scalar is Data:
  Simple{}
  Error{}
  Double{}
  BigNum{}

def scalar_tag(k: Scalar) -> U32:
  match k:
    case Simple{}: 43
    case Error{}: 45
    case Double{}: 44
    case BigNum{}: 40

def scalar_val(k: Scalar,b: Bytes.Bytes) -> R.Val:
  match k:
    case Simple{}: R.Simple{b}
    case Error{}: R.Error{b}
    case Double{}: R.Double{b}
    case BigNum{}: R.BigNum{b}

def scalar_item(k: Scalar,+s: U32,+e: U32,-b: Bytes.Bytes,-data: Bytes.Bytes,-stack: List<&1,R.Frame>,
    slice: {Bytes.slice(b,s,U32.sub(e,s)) == (b,data) : Bytes.Bytes & Bytes.Bytes}) ->
    {R.item(scalar_tag(k),s,e,b,stack) == (b,R.SDone{scalar_val(k,data),U32.add(e,2),stack}) : Phase}:
  match k:
    case Simple{}:
      %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(b,s,U32.sub(e,s)),(b,data),slice) :
        {R.line.st(0,U32.add(e,2),stack,_) == (b,R.SDone{R.Simple{data},U32.add(e,2),stack}) : Phase}
      {==}
    case Error{}:
      %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(b,s,U32.sub(e,s)),(b,data),slice) :
        {R.line.st(1,U32.add(e,2),stack,_) == (b,R.SDone{R.Error{data},U32.add(e,2),stack}) : Phase}
      {==}
    case Double{}:
      %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(b,s,U32.sub(e,s)),(b,data),slice) :
        {R.line.st(2,U32.add(e,2),stack,_) == (b,R.SDone{R.Double{data},U32.add(e,2),stack}) : Phase}
      {==}
    case BigNum{}:
      %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(b,s,U32.sub(e,s)),(b,data),slice) :
        {R.line.st(3,U32.add(e,2),stack,_) == (b,R.SDone{R.BigNum{data},U32.add(e,2),stack}) : Phase}
      {==}
