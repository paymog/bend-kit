import Base
import ./delimiter-proof.bend as D
import ./trace-buffer-proof.bend as B
import ./decode-wire-line-proof.bend as Line
import ./decode-wire-reads-proof.bend as Read
import ./blob-prefix-proof.bend as Blob
import ./roundtrip-packed-proof.bend as Pack
import ../bytes/append-proof.bend as P
import ../bytes/bytes.bend as Local
import ../bytes/canonical-model.bend as Model
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def pos(+s: String) -> U32:
  Local.count(s,0)

def prefix_len(+prefix: String,+tail: String,+n: Nat,e: {String.length(prefix ++ tail) == n : Nat}) -> N.le(String.length(prefix),n):
  %e : N.le(String.length(prefix),_)
  %Equal.sym(Nat,String.length(prefix ++ tail),Nat.add(String.length(prefix),String.length(tail)),P.length_append(prefix,tail)) : N.le(String.length(prefix),_)
  N.le_add_right(String.length(prefix),String.length(tail))

def part_room(+s: String,+n: Nat,+limit: Nat,small: N.le(String.length(s),n),room: N.lt(Nat.add(n,3n),limit)) -> Pack.Room(s,limit):
  N.lt_of_le_of_lt(Nat.add(String.length(s),3n),Nat.add(n,3n),limit,N.add_le_add_right(String.length(s),n,3n,small),room)

def advance(+i: U32,+j: U32,+delta: U32,+len: U32,+end: {Nat.add(U32.to_nat(i),U32.to_nat(delta)) == U32.to_nat(j) : Nat},safe: N.le(U32.to_nat(j),U32.to_nat(len))) ->
    {U32.add(i,delta) == j : U32}:
  +w = Nat.add(U32.to_nat(i),U32.to_nat(delta))
  +bound : N.le(w,U32.to_nat(len)) = (%Equal.sym(Nat,w,U32.to_nat(j),end) : N.le(_,U32.to_nat(len)); safe)
  L.u32_to_nat_inj(U32.add(i,delta),j,Equal.trans(Nat,U32.to_nat(U32.add(i,delta)),w,U32.to_nat(j),Blob.add_bounded(i,delta,len,bound),end))

def after_tag(+prefix: String,+tag: U32) -> String:
  prefix ++ SCon{Chr{tag},SNil{}}

def after_body(+prefix: String,+tag: U32,+body: String) -> String:
  after_tag(prefix,tag) ++ body

def after_line(+prefix: String,+tag: U32,+body: String) -> String:
  after_body(prefix,tag,body) ++ "\r\n"

type Buffer<-len: U32,-a: Tree.Tree<U32>,-limit: Nat> is Data:
  Buffer{valid: B.Valid<len,a,limit>,cap: Line.Capacity<limit>,needle: N.lt(2n,limit)}

def length(+len: U32,+a: Tree.Tree<U32>,+limit: Nat,env: Buffer<len,a,limit>) -> {String.length(B.Text(len,a)) == U32.to_nat(len) : Nat}:
  Buffer{valid,cap,needle} = env
  B.Valid{canon,size} = valid
  D.linked_length(len,a,limit,Blob.shape(len,a,canon),size,Line.capacity(limit,cap))

def within(+prefix: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+env: Buffer<len,a,limit>,split: {prefix ++ tail == B.Text(len,a) : String}) -> N.le(String.length(prefix),U32.to_nat(len)):
  prefix_len(prefix,tail,U32.to_nat(len),Equal.trans(Nat,String.length(prefix ++ tail),String.length(B.Text(len,a)),U32.to_nat(len),
    Equal.cong(String,Nat,String.length,prefix ++ tail,B.Text(len,a),split),length(len,a,limit,env)))

def exact(+s: String,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,env: Buffer<len,a,limit>,safe: N.le(String.length(s),U32.to_nat(len))) ->
    {U32.to_nat(pos(s)) == String.length(s) : Nat}:
  Buffer{valid,cap,needle} = env
  B.Valid{canon,size} = valid
  P.canonical_length(s,limit,part_room(s,U32.to_nat(len),limit,safe,size),Line.capacity(limit,cap))

def span(+a: String,+b: String,+x: U32,+y: U32,+z: U32,
    ex: {U32.to_nat(x) == String.length(a) : Nat},ey: {U32.to_nat(y) == String.length(b) : Nat},ez: {U32.to_nat(z) == String.length(a ++ b) : Nat}) ->
    {Nat.add(U32.to_nat(x),U32.to_nat(y)) == U32.to_nat(z) : Nat}:
  %Equal.sym(Nat,U32.to_nat(x),String.length(a),ex) : {Nat.add(_,U32.to_nat(y)) == U32.to_nat(z) : Nat}
  %Equal.sym(Nat,U32.to_nat(y),String.length(b),ey) : {Nat.add(String.length(a),_) == U32.to_nat(z) : Nat}
  %Equal.sym(Nat,U32.to_nat(z),String.length(a ++ b),ez) : {Nat.add(String.length(a),String.length(b)) == _ : Nat}
  Equal.sym(Nat,String.length(a ++ b),Nat.add(String.length(a),String.length(b)),P.length_append(a,b))

def sub_length(+a: U32,+b: U32,+m: Nat,+span: {Nat.add(U32.to_nat(a),m) == U32.to_nat(b) : Nat}) -> {U32.to_nat(U32.sub(b,a)) == m : Nat}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +room : N.le(x,y) = (%span : N.le(x,_); N.le_add_right(x,m))
  Equal.trans(Nat,U32.to_nat(U32.sub(b,a)),Nat.sub(y,x),m,L.u32_sub_nat(b,a,room),
    (%span : {Nat.sub(_,x) == m : Nat}; N.add_sub_cancel_left(x,m)))

type LineWindow<-prefix: String,-tag: U32,-body: String,-len: U32,-a: Tree.Tree<U32>> is Data:
  LineWindow{inside: N.lt(U32.to_nat(pos(prefix)),U32.to_nat(len)),seen: {P.peek(a,pos(prefix)) == tag : U32},
    start: {U32.add(pos(prefix),1) == pos(after_tag(prefix,tag)) : U32},
    width: {U32.to_nat(U32.sub(pos(after_body(prefix,tag,body)),pos(after_tag(prefix,tag)))) == String.length(body) : Nat},
    delim: {Bytes.find.from(D.Buf(len,a),"\r\n",pos(after_tag(prefix,tag))) == (D.Buf(len,a),Some{pos(after_body(prefix,tag,body))}) : Bytes.Bytes & Maybe<&2,U32>},
    stop: {U32.add(pos(after_body(prefix,tag,body)),2) == pos(after_line(prefix,tag,body)) : U32}}

def frame_split(+prefix: String,+tag: U32,+body: String,+tail: String) ->
    {after_line(prefix,tag,body) ++ tail == prefix ++ SCon{Chr{tag},body ++ ("\r\n" ++ tail)} : String}:
  +p = after_tag(prefix,tag)
  +q = after_body(prefix,tag,body)
  +rest = "\r\n" ++ tail
  %Equal.sym(String,after_line(prefix,tag,body) ++ tail,q ++ rest,P.append_assoc(q,"\r\n",tail)) :
    {_ == prefix ++ SCon{Chr{tag},body ++ rest} : String}
  %Equal.sym(String,q ++ rest,p ++ (body ++ rest),P.append_assoc(p,body,rest)) :
    {_ == prefix ++ SCon{Chr{tag},body ++ rest} : String}
  P.append_assoc(prefix,SCon{Chr{tag},SNil{}},body ++ rest)

def frame_union(+prefix: String,+tag: U32,+body: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,
    split: {prefix ++ SCon{Chr{tag},body ++ ("\r\n" ++ tail)} == B.Text(len,a) : String}) ->
    {after_line(prefix,tag,body) ++ tail == B.Text(len,a) : String}:
  Equal.trans(String,after_line(prefix,tag,body) ++ tail,prefix ++ SCon{Chr{tag},body ++ ("\r\n" ++ tail)},B.Text(len,a),frame_split(prefix,tag,body,tail),split)

def body_split(+prefix: String,+tag: U32,+body: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,
    split: {prefix ++ SCon{Chr{tag},body ++ ("\r\n" ++ tail)} == B.Text(len,a) : String}) ->
    {after_tag(prefix,tag) ++ (body ++ ("\r\n" ++ tail)) == B.Text(len,a) : String}:
  +rest = body ++ ("\r\n" ++ tail)
  Equal.trans(String,after_tag(prefix,tag) ++ rest,prefix ++ SCon{Chr{tag},rest},B.Text(len,a),P.append_assoc(prefix,SCon{Chr{tag},SNil{}},rest),split)

def observe(+prefix: String,+tag: U32,+body: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,env0: Buffer<len,a,limit>,
    +split: {prefix ++ SCon{Chr{tag},body ++ ("\r\n" ++ tail)} == B.Text(len,a) : String},clean: Line.NoCR(body)) -> LineWindow<prefix,tag,body,len,a>:
  Buffer{+valid,+cap,+needle} = env0
  +env : Buffer<len,a,limit> = Buffer{valid,cap,needle}
  +rest = "\r\n" ++ tail
  +p = after_tag(prefix,tag)
  +q = after_body(prefix,tag,body)
  +z = after_line(prefix,tag,body)
  +wire = B.Text(len,a)
  +sx = within(prefix,SCon{Chr{tag},body ++ rest},len,a,limit,env,split)
  +eqp = body_split(prefix,tag,body,tail,len,a,split)
  +eqe : {q ++ rest == wire : String} = Equal.trans(String,q ++ rest,p ++ (body ++ rest),wire,P.append_assoc(p,body,rest),eqp)
  +sy = within(p,body ++ rest,len,a,limit,env,eqp)
  +se = within(q,rest,len,a,limit,env,eqe)
  +sz = within(z,tail,len,a,limit,env,frame_union(prefix,tag,body,tail,len,a,split))
  +x = pos(prefix)
  +y = pos(p)
  +e = pos(q)
  +ex = exact(prefix,len,a,limit,env,sx)
  +ey = exact(p,len,a,limit,env,sy)
  +ee = exact(q,len,a,limit,env,se)
  +ez = exact(z,len,a,limit,env,sz)
  +at = Equal.sym(Nat,U32.to_nat(x),String.length(prefix),ex)
  +size : {String.length(prefix ++ SCon{Chr{tag},body ++ rest}) == U32.to_nat(len) : Nat} = (
    %Equal.sym(String,prefix ++ SCon{Chr{tag},body ++ rest},wire,split) : {String.length(_) == U32.to_nat(len) : Nat}
    length(len,a,limit,env))
  +inside = Read.ahead(prefix,tag,body ++ rest,U32.to_nat(x),U32.to_nat(len),at,size)
  +seen : {Model.byte_at(wire,U32.to_nat(x)) == tag : U32} = (
    %split : {Model.byte_at(_,U32.to_nat(x)) == tag : U32}
    %at : {Model.byte_at(prefix ++ SCon{Chr{tag},body ++ rest},_) == tag : U32}
    Line.tag_at(prefix,tag,body ++ rest))
  +body_width : {Nat.add(U32.to_nat(y),String.length(body)) == U32.to_nat(e) : Nat} = (
    %Equal.sym(Nat,U32.to_nat(y),String.length(p),ey) : {Nat.add(_,String.length(body)) == U32.to_nat(e) : Nat}
    %Equal.sym(Nat,U32.to_nat(e),String.length(q),ee) : {Nat.add(String.length(p),String.length(body)) == _ : Nat}
    Equal.sym(Nat,String.length(q),Nat.add(String.length(p),String.length(body)),P.length_append(p,body)))
  LineWindow{inside,Line.peek_tag(len,a,x,tag,limit,valid,cap,inside,seen),
    advance(x,y,1,len,span(prefix,SCon{Chr{tag},SNil{}},x,1,y,ex,{==},ey),
      (%Equal.sym(Nat,U32.to_nat(y),String.length(p),ey) : N.le(_,U32.to_nat(len)); sy)),sub_length(y,e,String.length(body),body_width),
    Line.scan(len,a,y,e,limit,valid,Line.capacity(limit,cap),needle,
      Line.seek_at(wire,p,body,tail,U32.to_nat(y),U32.to_nat(e),eqp,Equal.sym(Nat,U32.to_nat(y),String.length(p),ey),
        (%ey : {Nat.add(_,String.length(body)) == U32.to_nat(e) : Nat}; body_width),clean)),
    advance(e,pos(z),2,len,span(q,"\r\n",e,2,pos(z),ee,{==},ez),
      (%Equal.sym(Nat,U32.to_nat(pos(z)),String.length(z),ez) : N.le(_,U32.to_nat(len)); sz))}

def append_position(+prefix: String,+body: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+w: U32,+limit: Nat,+env: Buffer<len,a,limit>,
    +joined: {prefix ++ (body ++ tail) == B.Text(len,a) : String},size: {U32.to_nat(w) == String.length(body) : Nat}) ->
    {U32.add(pos(prefix),w) == pos(prefix ++ body) : U32}:
  +p = prefix ++ body
  +x = pos(prefix)
  +j = pos(p)
  +safe = within(prefix,body ++ tail,len,a,limit,env,joined)
  +tail_split = Equal.trans(String,p ++ tail,prefix ++ (body ++ tail),B.Text(len,a),P.append_assoc(prefix,body,tail),joined)
  +end = within(p,tail,len,a,limit,env,tail_split)
  +pos_end = exact(p,len,a,limit,env,end)
  advance(x,j,w,len,span(prefix,body,x,w,j,exact(prefix,len,a,limit,env,safe),size,pos_end),
    (%Equal.sym(Nat,U32.to_nat(j),String.length(p),pos_end) : N.le(_,U32.to_nat(len)); end))

def offset(+prefix: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+env: Buffer<len,a,limit>,
    joined: {prefix ++ tail == B.Text(len,a) : String}) -> {String.length(prefix) == U32.to_nat(pos(prefix)) : Nat}:
  Equal.sym(Nat,U32.to_nat(pos(prefix)),String.length(prefix),exact(prefix,len,a,limit,env,within(prefix,tail,len,a,limit,env,joined)))

def trailing(+prefix: String,+body: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,
    split: {prefix ++ (body ++ tail) == B.Text(len,a) : String}) -> {(prefix ++ body) ++ tail == B.Text(len,a) : String}:
  Equal.trans(String,(prefix ++ body) ++ tail,prefix ++ (body ++ tail),B.Text(len,a),P.append_assoc(prefix,body,tail),split)

def field_within(+prefix: String,+body: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,env: Buffer<len,a,limit>,
    split: {prefix ++ (body ++ tail) == B.Text(len,a) : String}) -> N.le(String.length(body),U32.to_nat(len)):
  +rest = body ++ tail
  +w = String.length(B.Text(len,a))
  +n = String.length(body)
  +m = String.length(rest)
  %Equal.sym(Nat,w,U32.to_nat(len),length(len,a,limit,env)) : N.le(n,_)
  %split : N.le(n,String.length(_))
  %Equal.sym(Nat,String.length(prefix ++ rest),Nat.add(String.length(prefix),m),P.length_append(prefix,rest)) : N.le(n,_)
  N.le_trans(n,m,Nat.add(String.length(prefix),m),
    (%Equal.sym(Nat,m,Nat.add(n,String.length(tail)),P.length_append(body,tail)) : N.le(n,_); N.le_add_right(n,String.length(tail))),
    N.le_add_left(m,String.length(prefix)))

def field_width(+prefix: String,+body: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+env: Buffer<len,a,limit>,
    +split: {prefix ++ (body ++ tail) == B.Text(len,a) : String}) ->
    {U32.to_nat(U32.sub(pos(prefix ++ body),pos(prefix))) == String.length(body) : Nat}:
  +p = pos(prefix)
  +q = pos(prefix ++ body)
  +p_at = offset(prefix,body ++ tail,len,a,limit,env,split)
  +q_at = offset(prefix ++ body,tail,len,a,limit,env,trailing(prefix,body,tail,len,a,split))
  sub_length(p,q,String.length(body),
    (%p_at : {Nat.add(_,String.length(body)) == U32.to_nat(q) : Nat}
      %q_at : {Nat.add(String.length(prefix),String.length(body)) == _ : Nat}
      Equal.sym(Nat,String.length(prefix ++ body),Nat.add(String.length(prefix),String.length(body)),P.length_append(prefix,body))))
