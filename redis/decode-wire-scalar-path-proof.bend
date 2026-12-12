import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./trace-buffer-proof.bend as B
import ./decode-wire-line-proof.bend as Line
import ./decode-wire-cursor-proof.bend as C
import ./decode-wire-path-proof.bend as Path
import ./decode-wire-leaf-proof.bend as Leaf
import ./decode-wire-forest-proof.bend as Walk
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def scalar(+k: Path.Scalar,+prefix: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+n: U32,+b: Tree.Tree<U32>,+limit: Nat,+env: C.Buffer<len,a,limit>,
    data: B.Valid<n,b,limit>,+stk: Walk.Saved,clean: Line.NoCR(B.Text(n,b)),
    +split: {prefix ++ SCon{Chr{Path.scalar_tag(k)},B.Text(n,b) ++ ("\r\n" ++ tail)} == B.Text(len,a) : String}) ->
    Walk.Road((D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stk)}),
      (D.Buf(len,a),R.SDone{Path.scalar_val(k,D.Buf(n,b)),C.pos(C.after_line(prefix,Path.scalar_tag(k),B.Text(n,b))),Walk.runtime(stk)})):
  +c = Path.scalar_tag(k)
  +body = B.Text(n,b)
  (1n,Leaf.scalar_after(k,prefix,body,tail,len,a,n,b,limit,env,data,Walk.runtime(stk),split,{==},C.observe(prefix,c,body,tail,len,a,limit,env,split,clean)))

def null_after(+prefix: String,+len: U32,+a: Tree.Tree<U32>,+stack: Walk.Saved,window: C.LineWindow<prefix,95,"",len,a>) ->
    Walk.Road((D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stack)}),
      (D.Buf(len,a),R.SDone{R.Null{},C.pos(C.after_line(prefix,95,"")),Walk.runtime(stack)})):
  C.LineWindow{inside,byte,start,size,delim,+stop} = window
  +p = C.after_tag(prefix,95)
  +s = C.pos(p)
  +e = C.pos(C.after_body(prefix,95,""))
  +j = C.pos(C.after_line(prefix,95,""))
  (1n,Leaf.framed(prefix,95,"",len,a,Walk.runtime(stack),(D.Buf(len,a),R.SDone{R.Null{},j,Walk.runtime(stack)}),{==},
    C.LineWindow{inside,byte,start,size,delim,stop},Leaf.null_item(s,e,j,D.Buf(len,a),Walk.runtime(stack),
      Equal.cong(String,U32,x => C.pos(x),p,p ++ "",Equal.sym(String,p ++ "",p,P.append_nil(p))),stop)))

def null(+prefix: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,env: C.Buffer<len,a,limit>,+stack: Walk.Saved,
    split: {prefix ++ SCon{Chr{95},"\r\n" ++ tail} == B.Text(len,a) : String}) ->
    Walk.Road((D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stack)}),
      (D.Buf(len,a),R.SDone{R.Null{},C.pos(C.after_line(prefix,95,"")),Walk.runtime(stack)})):
  null_after(prefix,len,a,stack,C.observe(prefix,95,"",tail,len,a,limit,env,split,Unit{}))

def bool_text(v: Bool) -> {R.boolean(v) == SCon{Chr{Leaf.bool_byte(v)},SNil{}} : String}:
  match v:
    case True{}: {==}
    case False{}: {==}

def bool_clean(v: Bool) -> Line.NoCR(R.boolean(v)):
  match v:
    case True{}: ({==},Unit{})
    case False{}: ({==},Unit{})

def bool_after(+v: Bool,+prefix: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+env: C.Buffer<len,a,limit>,+stack: Walk.Saved,
    +split: {prefix ++ SCon{Chr{35},R.boolean(v) ++ ("\r\n" ++ tail)} == B.Text(len,a) : String},
    window: C.LineWindow<prefix,35,R.boolean(v),len,a>) ->
    Walk.Road((D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stack)}),
      (D.Buf(len,a),R.SDone{R.Boolean{v},C.pos(C.after_line(prefix,35,R.boolean(v))),Walk.runtime(stack)})):
  C.LineWindow{inside,byte,start,size,delim,+stop} = window
  +body = R.boolean(v)
  +p = C.after_tag(prefix,35)
  +s = C.pos(p)
  +e = C.pos(C.after_body(prefix,35,body))
  +j = C.pos(C.after_line(prefix,35,body))
  +c = Leaf.bool_byte(v)
  +rest = "\r\n" ++ tail
  +joined = C.body_split(prefix,35,body,tail,len,a,split)
  +here : {p ++ SCon{Chr{c},rest} == B.Text(len,a) : String} = (%bool_text(v) : {p ++ (_ ++ rest) == B.Text(len,a) : String}; joined)
  +width : {1n == String.length(body) : Nat} = (%Equal.sym(String,body,SCon{Chr{c},SNil{}},bool_text(v)) : {1n == String.length(_) : Nat}; {==})
  +one = C.append_position(p,body,rest,len,a,1,limit,env,joined,width)
  -out : Path.Phase = (D.Buf(len,a),R.SDone{R.Boolean{v},j,Walk.runtime(stack)})
  (1n,Leaf.framed(prefix,35,body,len,a,Walk.runtime(stack),out,{==},C.LineWindow{inside,byte,start,size,delim,stop},
    Leaf.bool_item(v,s,e,j,len,a,Walk.runtime(stack),Leaf.leading_byte(p,c,rest,len,a,limit,env,here),Equal.sym(U32,U32.add(s,1),e,one),stop)))

def boolean(+v: Bool,+prefix: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+env: C.Buffer<len,a,limit>,+stack: Walk.Saved,
    +split: {prefix ++ SCon{Chr{35},R.boolean(v) ++ ("\r\n" ++ tail)} == B.Text(len,a) : String}) ->
    Walk.Road((D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stack)}),
      (D.Buf(len,a),R.SDone{R.Boolean{v},C.pos(C.after_line(prefix,35,R.boolean(v))),Walk.runtime(stack)})):
  bool_after(v,prefix,tail,len,a,limit,env,stack,split,C.observe(prefix,35,R.boolean(v),tail,len,a,limit,env,split,bool_clean(v)))
