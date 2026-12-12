import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./trace-buffer-proof.bend as B
import ./blob-prefix-proof.bend as Addr
import ./decode-wire-line-proof.bend as Line
import ./decode-wire-cursor-proof.bend as C
import ./decode-wire-path-proof.bend as Path
import ./decode-wire-forest-proof.bend as Walk
import ./decode-wire-leaf-proof.bend as Leaf
import ./decode-wire-num-proof.bend as Parse
import ./decode-wire-number-proof.bend as Num
import ./decode-wire-blob-proof.bend as Blob
import ../bytes/append-proof.bend as Text
import ../lemmas/array.bend as Tree
import ../lemmas/word-arithmetic-proof.bend as Word
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Shape is Data:
  Bulk{}
  BulkError{}
  Verbatim{}

def kind(k: Shape) -> U32:
  match k:
    case Bulk{}: 0
    case BulkError{}: 1
    case Verbatim{}: 2

def tag(k: Shape) -> U32:
  match k:
    case Bulk{}: 36
    case BulkError{}: 33
    case Verbatim{}: 61

def known(k: Shape) -> {R.known(tag(k)) == True{} : Bool}:
  match k:
    case Bulk{}: {==}
    case BulkError{}: {==}
    case Verbatim{}: {==}

def item(k: Shape,+s: U32,+e: U32,-b: Bytes.Bytes,-stack: List<&1,R.Frame>) ->
    {R.item(tag(k),s,e,b,stack) == R.blob.st(kind(k),U32.add(e,2),stack,R.num(b,s,e)) : Path.Phase}:
  match k:
    case Bulk{}: {==}
    case BulkError{}: {==}
    case Verbatim{}: {==}

def after(+prefix: String,+k: Shape,+n: U32) -> String:
  C.after_line(prefix,tag(k),U32.show(n))

def complete(+k: Shape,+n: U32,+prefix: String,+payload: String,+len: U32,+a: Tree.Tree<U32>,+stack: Walk.Saved,-v: R.Val,
    small: {U32.is_lt(n,2147483648) == True{} : Bool},
    head: Num.NumberLine<prefix,tag(k),U32.show(n),len,a,R.Num{False{},0,n,True{}}>,
    frame: Blob.PayloadWindow<after(prefix,k,n),payload,len,a,n>,
    value: {R.blob.val(kind(k),n,C.pos(after(prefix,k,n)),Walk.runtime(stack),D.Buf(len,a)) ==
      (D.Buf(len,a),R.SDone{v,U32.add(U32.add(C.pos(after(prefix,k,n)),n),2),Walk.runtime(stack)}) : Path.Phase}) ->
    Walk.Road((D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stack)}),
      (D.Buf(len,a),R.SDone{v,C.pos((after(prefix,k,n) ++ payload) ++ "\r\n"),Walk.runtime(stack)})):
  Num.NumberLine{window,decoded} = head
  C.LineWindow{inside,seen,start,width,delim,+hstop} = window
  Blob.PayloadWindow{room,ending,stop} = frame
  +t = tag(k)
  +kid = kind(k)
  +digits = U32.show(n)
  +s = C.pos(C.after_tag(prefix,t))
  +e = C.pos(C.after_body(prefix,t,digits))
  +p = after(prefix,k,n)
  +j = C.pos(p)
  +end = C.pos((p ++ payload) ++ "\r\n")
  -b : Bytes.Bytes = D.Buf(len,a)
  -frames : List<&1,R.Frame> = Walk.runtime(stack)
  -out : Path.Phase = (b,R.SDone{v,end,frames})
  step : {R.item(t,s,e,b,frames) == out : Path.Phase} = (
    %Equal.sym(Path.Phase,R.item(t,s,e,b,frames),R.blob.st(kid,U32.add(e,2),frames,R.num(b,s,e)),item(k,s,e,D.Buf(len,a),Walk.runtime(stack))) : {_ == out : Path.Phase}
    %Equal.sym(U32,U32.add(e,2),j,hstop) : {R.blob.st(kid,_,frames,R.num(b,s,e)) == out : Path.Phase}
    %Equal.sym(Parse.Digits,R.num(b,s,e),(b,R.Num{False{},0,n,True{}}),decoded) : {R.blob.st(kid,j,frames,_) == out : Path.Phase}
    Blob.header(kid,n,j,len,a,Walk.runtime(stack),out,small,
      Blob.body(kid,len,a,j,n,Walk.runtime(stack),out,room,ending,
        (%stop : {R.blob.val(kid,n,j,frames,b) == (b,R.SDone{v,_,frames}) : Path.Phase}; value))))
  (1n,Leaf.framed(prefix,t,digits,len,a,Walk.runtime(stack),out,known(k),C.LineWindow{inside,seen,start,width,delim,hstop},step))

def plain_kind(error: Bool) -> Shape:
  match error:
    case False{}: Bulk{}
    case True{}: BulkError{}

def plain_relation(error: Bool) -> {kind(plain_kind(error)) == Bool.pick(U32,error,1,0) : U32}:
  match error:
    case False{}: {==}
    case True{}: {==}

def plain(+error: Bool,+prefix: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+n: U32,+b: Tree.Tree<U32>,+limit: Nat,+stack: Walk.Saved,
    env0: C.Buffer<len,a,limit>,data0: B.Valid<n,b,limit>,small: {U32.is_lt(n,2147483648) == True{} : Bool},
    +split: {after(prefix,plain_kind(error),n) ++ (B.Text(n,b) ++ ("\r\n" ++ tail)) == B.Text(len,a) : String},
    head: Num.NumberLine<prefix,tag(plain_kind(error)),U32.show(n),len,a,R.Num{False{},0,n,True{}}>) ->
    Walk.Road((D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stack)}),
      (D.Buf(len,a),R.SDone{R.blob.mk(kind(plain_kind(error)),D.Buf(n,b)),C.pos((after(prefix,plain_kind(error),n) ++ B.Text(n,b)) ++ "\r\n"),Walk.runtime(stack)})):
  C.Buffer{+valid,+cap,+needle} = env0
  B.Valid{+canon,+sz} = data0
  +env : C.Buffer<len,a,limit> = C.Buffer{valid,cap,needle}
  +data : B.Valid<n,b,limit> = B.Valid{canon,sz}
  +k = plain_kind(error)
  +p = after(prefix,k,n)
  +text = B.Text(n,b)
  +rest = "\r\n" ++ tail
  +j = C.pos(p)
  +length = D.linked_length(n,b,limit,Addr.shape(n,b,canon),sz,Line.capacity(limit,cap))
  -buf : Bytes.Bytes = D.Buf(len,a)
  -body : Bytes.Bytes = D.Buf(n,b)
  -frames : List<&1,R.Frame> = Walk.runtime(stack)
  complete(k,n,prefix,text,len,a,stack,R.blob.mk(kind(k),body),small,head,
    Blob.payload_window(p,text,tail,len,a,n,limit,env,Equal.sym(Nat,String.length(text),U32.to_nat(n),length),split),
    (%Equal.sym(U32,kind(k),Bool.pick(U32,error,1,0),plain_relation(error)) :
      {R.blob.val(_,n,j,frames,buf) == (buf,R.SDone{R.blob.mk(_,body),U32.add(U32.add(j,n),2),frames}) : Path.Phase}
      Blob.plain(error,j,n,D.Buf(len,a),D.Buf(n,b),Walk.runtime(stack),Leaf.read_field(p,text,rest,len,a,n,b,limit,env,data,{==},split))))

def verbatim_value(+n: U32,+start: U32,+len: U32,+a: Tree.Tree<U32>,+nf: U32,+f: Tree.Tree<U32>,+nt: U32,+t: Tree.Tree<U32>,+stack: Walk.Saved,
    big: {U32.is_le(4,n) == True{} : Bool},byte: {R.byte(D.Buf(len,a),U32.add(start,3)) == (D.Buf(len,a),58) : Bytes.Bytes & U32},
    fmt: {Bytes.slice(D.Buf(len,a),start,3) == (D.Buf(len,a),D.Buf(nf,f)) : Bytes.Bytes & Bytes.Bytes},
    text: {Bytes.slice(D.Buf(len,a),U32.add(start,4),U32.sub(n,4)) == (D.Buf(len,a),D.Buf(nt,t)) : Bytes.Bytes & Bytes.Bytes}) ->
    {R.blob.val(2,n,start,Walk.runtime(stack),D.Buf(len,a)) ==
      (D.Buf(len,a),R.SDone{R.Verbatim{D.Buf(nf,f),D.Buf(nt,t)},U32.add(U32.add(start,n),2),Walk.runtime(stack)}) : Path.Phase}:
  -b : Bytes.Bytes = D.Buf(len,a)
  -frames : List<&1,R.Frame> = Walk.runtime(stack)
  +j = U32.add(U32.add(start,n),2)
  -out : Path.Phase = (b,R.SDone{R.Verbatim{D.Buf(nf,f),D.Buf(nt,t)},j,frames})
  %Equal.sym(Bool,U32.is_le(4,n),True{},big) : {R.verb.len(_,n,start,frames,b) == out : Path.Phase}
  %Equal.sym(Bytes.Bytes & U32,R.byte(D.Buf(len,a),U32.add(start,3)),(b,58),byte) : {R.verb.colon(n,start,frames,_) == out : Path.Phase}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(D.Buf(len,a),start,3),(b,D.Buf(nf,f)),fmt) : {R.verb.fmt(n,start,frames,_) == out : Path.Phase}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(D.Buf(len,a),U32.add(start,4),U32.sub(n,4)),(b,D.Buf(nt,t)),text) :
    {R.verb.text(D.Buf(nf,f),j,frames,_) == out : Path.Phase}
  {==}

def verbatim_text(+f: String,+t: String) -> String:
  (f ++ ":") ++ t

def verbatim(+prefix: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+nf: U32,+f: Tree.Tree<U32>,+nt: U32,+t: Tree.Tree<U32>,
    +limit: Nat,+stack: Walk.Saved,env0: C.Buffer<len,a,limit>,fmt0: B.Valid<nf,f,limit>,txt0: B.Valid<nt,t,limit>,
    +nf3: {nf == 3 : U32},small: {U32.is_lt(U32.add(nt,4),2147483648) == True{} : Bool},
    +split: {after(prefix,Verbatim{},U32.add(nt,4)) ++ (verbatim_text(B.Text(nf,f),B.Text(nt,t)) ++ ("\r\n" ++ tail)) == B.Text(len,a) : String},
    head: Num.NumberLine<prefix,61,U32.show(U32.add(nt,4)),len,a,R.Num{False{},0,U32.add(nt,4),True{}}>) ->
    Walk.Road((D.Buf(len,a),R.SHead{C.pos(prefix),Walk.runtime(stack)}),
      (D.Buf(len,a),R.SDone{R.Verbatim{D.Buf(nf,f),D.Buf(nt,t)},C.pos((after(prefix,Verbatim{},U32.add(nt,4)) ++ verbatim_text(B.Text(nf,f),B.Text(nt,t))) ++ "\r\n"),Walk.runtime(stack)})):
  C.Buffer{+valid,+cap,+needle} = env0
  B.Valid{+fc,+fs} = fmt0
  B.Valid{+tc,+ts} = txt0
  +env : C.Buffer<len,a,limit> = C.Buffer{valid,cap,needle}
  +n = U32.add(nt,4)
  +p = after(prefix,Verbatim{},n)
  +i = C.pos(p)
  +fmt = B.Text(nf,f)
  +txt = B.Text(nt,t)
  +rest = "\r\n" ++ tail
  +fmt_tail = ":" ++ (txt ++ rest)
  +fmt_colon = fmt ++ ":"
  +body = verbatim_text(fmt,txt)
  +wire = B.Text(len,a)
  +first : {p ++ (fmt_colon ++ (txt ++ rest)) == wire : String} = (
    %Text.append_assoc(fmt_colon,txt,rest) : {p ++ _ == wire : String}
    split)
  +fmt_split : {p ++ (fmt ++ fmt_tail) == wire : String} = (
    %Text.append_assoc(fmt,":",txt ++ rest) : {p ++ _ == wire : String}
    first)
  +colon_split = C.trailing(p,fmt,fmt_tail,len,a,fmt_split)
  +txt_split = C.trailing(p,fmt_colon,txt ++ rest,len,a,first)
  +nf_eq = D.linked_length(nf,f,limit,Addr.shape(nf,f,fc),fs,Line.capacity(limit,cap))
  +nt_eq = D.linked_length(nt,t,limit,Addr.shape(nt,t,tc),ts,Line.capacity(limit,cap))
  +size3 : {3n == String.length(fmt) : Nat} = (
    %nf3 : {U32.to_nat(_) == String.length(fmt) : Nat}
    Equal.sym(Nat,String.length(fmt),U32.to_nat(nf),nf_eq))
  +size4 : {4n == String.length(fmt_colon) : Nat} = (
    %Equal.sym(Nat,String.length(fmt_colon),Nat.add(String.length(fmt),1n),Text.length_append(fmt,":")) : {4n == _ : Nat}
    %size3 : {4n == Nat.add(_,1n) : Nat}
    {==})
  +width : {Nat.add(U32.to_nat(nt),4n) == String.length(body) : Nat} = (
    %Equal.sym(Nat,String.length(body),Nat.add(String.length(fmt_colon),String.length(txt)),Text.length_append(fmt_colon,txt)) : {Nat.add(U32.to_nat(nt),4n) == _ : Nat}
    %size4 : {Nat.add(U32.to_nat(nt),4n) == Nat.add(_,String.length(txt)) : Nat}
    %Equal.sym(Nat,String.length(txt),U32.to_nat(nt),nt_eq) : {Nat.add(U32.to_nat(nt),4n) == Nat.add(4n,_) : Nat}
    N.add_comm(U32.to_nat(nt),4n))
  +safe : N.le(Nat.add(U32.to_nat(nt),4n),U32.to_nat(len)) =
    (%Equal.sym(Nat,Nat.add(U32.to_nat(nt),4n),String.length(body),width) : N.le(_,U32.to_nat(len)); C.field_within(p,body,rest,len,a,limit,env,split))
  +add_nat = Addr.add_bounded(nt,4,len,safe)
  +wide : {U32.is_le(4,n) == True{} : Bool} = (
    %Equal.sym(Bool,U32.is_le(4,n),Nat.is_le(4n,U32.to_nat(n)),L.u32_is_le_nat(4,n)) : {_ == True{} : Bool}
    %Equal.sym(Nat,U32.to_nat(n),Nat.add(U32.to_nat(nt),4n),add_nat) : N.le(4n,_)
    N.le_add_left(4n,U32.to_nat(nt)))
  +p3 = C.append_position(p,fmt,fmt_tail,len,a,3,limit,env,fmt_split,size3)
  +p4 = C.append_position(p,fmt_colon,txt ++ rest,len,a,4,limit,env,first,size4)
  -buf : Bytes.Bytes = D.Buf(len,a)
  -fv : Bytes.Bytes = D.Buf(nf,f)
  -tv : Bytes.Bytes = D.Buf(nt,t)
  complete(Verbatim{},n,prefix,body,len,a,stack,R.Verbatim{fv,tv},small,head,
    Blob.payload_window(p,body,tail,len,a,n,limit,env,Equal.trans(Nat,U32.to_nat(n),Nat.add(U32.to_nat(nt),4n),String.length(body),add_nat,width),split),
    verbatim_value(n,i,len,a,nf,f,nt,t,stack,wide,
      (%Equal.sym(U32,U32.add(i,3),C.pos(p ++ fmt),p3) : {R.byte(buf,_) == (buf,58) : Bytes.Bytes & U32}
        Leaf.leading_byte(p ++ fmt,58,txt ++ rest,len,a,limit,env,colon_split)),
      (%nf3 : {Bytes.slice(buf,i,_) == (buf,fv) : Bytes.Bytes & Bytes.Bytes}
        Leaf.read_field(p,fmt,fmt_tail,len,a,nf,f,limit,env,B.Valid{fc,fs},{==},fmt_split)),
      (%Equal.sym(U32,U32.add(i,4),C.pos(p ++ fmt_colon),p4) : {Bytes.slice(buf,_,U32.sub(n,4)) == (buf,tv) : Bytes.Bytes & Bytes.Bytes}
        %Equal.sym(U32,U32.sub(n,4),nt,Word.u32_add_sub(nt,4)) : {Bytes.slice(buf,C.pos(p ++ fmt_colon),_) == (buf,tv) : Bytes.Bytes & Bytes.Bytes}
        Leaf.read_field(p ++ fmt_colon,txt,rest,len,a,nt,t,limit,env,B.Valid{tc,ts},{==},txt_split))))
