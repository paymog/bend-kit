import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./trace-buffer-proof.bend as B
import ./blob-prefix-proof.bend as Blob
import ./decode-wire-line-proof.bend as Line
import ./decode-wire-cursor-proof.bend as C
import ./decode-wire-slice-proof.bend as Slice
import ./decode-wire-path-proof.bend as Path
import ./decode-wire-reads-proof.bend as Read
import ./item-prefix-proof.bend as Item
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as P
import ../bytes/canonical-model.bend as Model
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def framed(+prefix: String,+tag: U32,+body: String,+len: U32,+a: Tree.Tree<U32>,-stack: List<&1,R.Frame>,-out: Path.Phase,
    known: {R.known(tag) == True{} : Bool},seen: C.LineWindow<prefix,tag,body,len,a>,
    parsed: {R.item(tag,C.pos(C.after_tag(prefix,tag)),C.pos(C.after_body(prefix,tag,body)),D.Buf(len,a),stack) == out : Path.Phase}) ->
    Path.Reached(1n,(D.Buf(len,a),R.SHead{C.pos(prefix),stack}),out):
  C.LineWindow{inside,byte,+start,width,delim,stop} = seen
  +i = C.pos(prefix)
  +s = C.pos(C.after_tag(prefix,tag))
  +e = C.pos(C.after_body(prefix,tag,body))
  Path.head(tag,len,a,i,e,stack,out,inside,byte,known,
    (%Equal.sym(U32,U32.add(i,1),s,start) : {Bytes.find.from(D.Buf(len,a),"\r\n",_) == (D.Buf(len,a),Some{e}) : Bytes.Bytes & Maybe<&2,U32>}; delim),
    (%Equal.sym(U32,U32.add(i,1),s,start) : {R.item(tag,_,e,D.Buf(len,a),stack) == out : Path.Phase}; parsed))

def scalar_known(k: Path.Scalar) -> {R.known(Path.scalar_tag(k)) == True{} : Bool}:
  match k:
    case Path.Simple{}: {==}
    case Path.Error{}: {==}
    case Path.Double{}: {==}
    case Path.BigNum{}: {==}

def read_field(+prefix: String,+body: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+n: U32,+b: Tree.Tree<U32>,+limit: Nat,
    env: C.Buffer<len,a,limit>,data: B.Valid<n,b,limit>,+body_eq: {body == B.Text(n,b) : String},
    +split: {prefix ++ (body ++ tail) == B.Text(len,a) : String}) ->
    {Bytes.slice(D.Buf(len,a),C.pos(prefix),n) == (D.Buf(len,a),D.Buf(n,b)) : Bytes.Bytes & Bytes.Bytes}:
  C.Buffer{+valid,+cap,+needle} = env
  B.Valid{+bc,+bs} = data
  +i = C.pos(prefix)
  +j : {U32.to_nat(i) == String.length(prefix) : Nat} = C.exact(prefix,len,a,limit,C.Buffer{valid,cap,needle},C.within(prefix,body ++ tail,len,a,limit,C.Buffer{valid,cap,needle},split))
  +nr : {String.length(body) == U32.to_nat(n) : Nat} = (
    %Equal.sym(String,body,B.Text(n,b),body_eq) : {String.length(_) == U32.to_nat(n) : Nat}
    D.linked_length(n,b,limit,Blob.shape(n,b,bc),bs,Line.capacity(limit,cap))
  )
  Slice.payload_slice(len,a,i,n,b,limit,Line.capacity(limit,cap),valid,B.Valid{bc,bs},
    (%body_eq : {String.take(String.drop(B.Text(len,a),U32.to_nat(i)),U32.to_nat(n)) == _ : String}
      Slice.extract(B.Text(len,a),prefix,body,tail,U32.to_nat(i),U32.to_nat(n),Equal.sym(Nat,U32.to_nat(i),String.length(prefix),j),nr,split)))

def scalar_after(+k: Path.Scalar,+prefix: String,+body: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+n: U32,+b: Tree.Tree<U32>,+limit: Nat,
    +env: C.Buffer<len,a,limit>,+data: B.Valid<n,b,limit>,-stack: List<&1,R.Frame>,
    +split: {prefix ++ SCon{Chr{Path.scalar_tag(k)},body ++ ("\r\n" ++ tail)} == B.Text(len,a) : String},
    +body_eq: {body == B.Text(n,b) : String},+window: C.LineWindow<prefix,Path.scalar_tag(k),body,len,a>) ->
    Path.Reached(1n,(D.Buf(len,a),R.SHead{C.pos(prefix),stack}),
      (D.Buf(len,a),R.SDone{Path.scalar_val(k,D.Buf(n,b)),C.pos(C.after_line(prefix,Path.scalar_tag(k),body)),stack})):
  C.Buffer{+valid,+cap,+needle} = env
  B.Valid{+bc,+bs} = data
  C.LineWindow{inside,byte,start,+width,delim,+stop} = window
  +tag = Path.scalar_tag(k)
  +p = C.after_tag(prefix,tag)
  +s = C.pos(p)
  +e = C.pos(C.after_body(prefix,tag,body))
  +j = C.pos(C.after_line(prefix,tag,body))
  +env1 : C.Buffer<len,a,limit> = C.Buffer{valid,cap,needle}
  +data1 : B.Valid<n,b,limit> = B.Valid{bc,bs}
  +body_size : {String.length(body) == U32.to_nat(n) : Nat} = (
    %Equal.sym(String,body,B.Text(n,b),body_eq) : {String.length(_) == U32.to_nat(n) : Nat}
    D.linked_length(n,b,limit,Blob.shape(n,b,bc),bs,Line.capacity(limit,cap)))
  +take = L.u32_to_nat_inj(U32.sub(e,s),n,Equal.trans(Nat,U32.to_nat(U32.sub(e,s)),String.length(body),U32.to_nat(n),width,body_size))
  part : {Bytes.slice(D.Buf(len,a),s,U32.sub(e,s)) == (D.Buf(len,a),D.Buf(n,b)) : Bytes.Bytes & Bytes.Bytes} = (
    %Equal.sym(U32,U32.sub(e,s),n,take) : {Bytes.slice(D.Buf(len,a),s,_) == (D.Buf(len,a),D.Buf(n,b)) : Bytes.Bytes & Bytes.Bytes}
    read_field(p,body,"\r\n" ++ tail,len,a,n,b,limit,env1,data1,body_eq,C.body_split(prefix,tag,body,tail,len,a,split)))
  -v = Path.scalar_val(k,D.Buf(n,b))
  -out : Path.Phase = (D.Buf(len,a),R.SDone{v,j,stack})
  framed(prefix,tag,body,len,a,stack,out,scalar_known(k),C.LineWindow{inside,byte,start,width,delim,stop},
    (%stop : {R.item(tag,s,e,D.Buf(len,a),stack) == (D.Buf(len,a),R.SDone{v,_,stack}) : Path.Phase}
      Path.scalar_item(k,s,e,D.Buf(len,a),D.Buf(n,b),stack,part)))

def eq_flag(+a: U32,+b: U32,h: {a == b : U32}) -> {U32.is_eq(a,b) == True{} : Bool}:
  %Equal.sym(U32,a,b,h) : {U32.is_eq(_,b) == True{} : Bool}
  Equal.trans(Bool,U32.is_eq(b,b),Nat.is_eq(U32.to_nat(b),U32.to_nat(b)),True{},L.u32_is_eq_nat(b,b),N.is_eq_refl(U32.to_nat(b)))

def null_item(+s: U32,+e: U32,+j: U32,-b: Bytes.Bytes,-stack: List<&1,R.Frame>,eq: {s == e : U32},end: {U32.add(e,2) == j : U32}) ->
    {R.item(95,s,e,b,stack) == (b,R.SDone{R.Null{},j,stack}) : Path.Phase}:
  %Equal.sym(Bool,U32.is_eq(s,e),True{},eq_flag(s,e,eq)) : {(b,R.null.st(_,U32.add(e,2),stack)) == (b,R.SDone{R.Null{},j,stack}) : Path.Phase}
  %end : {(b,R.SDone{R.Null{},U32.add(e,2),stack}) == (b,R.SDone{R.Null{},_,stack}) : Path.Phase}
  {==}

def bool_byte(v: Bool) -> U32:
  match v:
    case True{}: 116
    case False{}: 102

def bool_finish(v: Bool,+j: U32,-b: Bytes.Bytes,-stack: List<&1,R.Frame>) ->
    {R.boolean.st(j,stack,True{},(b,bool_byte(v))) == (b,R.SDone{R.Boolean{v},j,stack}) : Path.Phase}:
  match v:
    case True{}: {==}
    case False{}: {==}

def bool_item(+v: Bool,+s: U32,+e: U32,+j: U32,+len: U32,+a: Tree.Tree<U32>,-stack: List<&1,R.Frame>,
    +seen: {R.byte(D.Buf(len,a),s) == (D.Buf(len,a),bool_byte(v)) : Bytes.Bytes & U32},
    one: {e == U32.add(s,1) : U32},end: {U32.add(e,2) == j : U32}) ->
    {R.item(35,s,e,D.Buf(len,a),stack) == (D.Buf(len,a),R.SDone{R.Boolean{v},j,stack}) : Path.Phase}:
  %Equal.sym(Bool,U32.is_eq(e,U32.add(s,1)),True{},eq_flag(e,U32.add(s,1),one)) :
    {R.boolean.st(U32.add(e,2),stack,_,R.byte(D.Buf(len,a),s)) == (D.Buf(len,a),R.SDone{R.Boolean{v},j,stack}) : Path.Phase}
  %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(len,a),s),(D.Buf(len,a),bool_byte(v)),seen) :
    {R.boolean.st(U32.add(e,2),stack,True{},_) == (D.Buf(len,a),R.SDone{R.Boolean{v},j,stack}) : Path.Phase}
  %Equal.sym(U32,U32.add(e,2),j,end) :
    {R.boolean.st(_,stack,True{},(D.Buf(len,a),bool_byte(v))) == (D.Buf(len,a),R.SDone{R.Boolean{v},j,stack}) : Path.Phase}
  bool_finish(v,j,D.Buf(len,a),stack)

def leading_byte(+prefix: String,+c: U32,+tail: String,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,env0: C.Buffer<len,a,limit>,
    +split: {prefix ++ SCon{Chr{c},tail} == B.Text(len,a) : String}) ->
    {R.byte(D.Buf(len,a),C.pos(prefix)) == (D.Buf(len,a),c) : Bytes.Bytes & U32}:
  C.Buffer{+valid,+cap,+needle} = env0
  +env : C.Buffer<len,a,limit> = C.Buffer{valid,cap,needle}
  +p = C.pos(prefix)
  +pos = C.offset(prefix,SCon{Chr{c},tail},len,a,limit,env,split)
  +length : {String.length(prefix ++ SCon{Chr{c},tail}) == U32.to_nat(len) : Nat} = (
    %Equal.sym(String,prefix ++ SCon{Chr{c},tail},B.Text(len,a),split) : {String.length(_) == U32.to_nat(len) : Nat}
    C.length(len,a,limit,env))
  +inside = Read.ahead(prefix,c,tail,U32.to_nat(p),U32.to_nat(len),pos,length)
  +at : {Model.byte_at(B.Text(len,a),U32.to_nat(p)) == c : U32} = (
    %split : {Model.byte_at(_,U32.to_nat(p)) == c : U32}
    %pos : {Model.byte_at(prefix ++ SCon{Chr{c},tail},_) == c : U32}
    Line.tag_at(prefix,c,tail))
  Equal.trans(Bytes.Bytes & U32,R.byte(D.Buf(len,a),p),(D.Buf(len,a),P.peek(a,p)),(D.Buf(len,a),c),
    Item.byte_pair(len,a,p,inside),Equal.cong(U32,Bytes.Bytes & U32,x => (D.Buf(len,a),x),P.peek(a,p),c,Line.peek_tag(len,a,p,c,limit,valid,cap,inside,at)))
