import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./roundtrip-packed-proof.bend as P
import ./trace-buffer-proof.bend as B
import ./encode-admission-proof.bend as Admission
import ./encode-count-proof.bend as Count
import ../bytes/hub-proof.bend as Hub
import ../bytes/find-proof.bend as Block
import ../bytes/append-proof.bend as Text
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def output(st: R.E) -> Bytes.Bytes:
  R.E{o,ok,n} = st
  o

def Written(-st: R.E,+s: String,+limit: Nat) -> Type:
  P.TextOf(output(st),s,limit)

def fresh(+limit: Nat,empty: N.lt(3n,limit)) -> Written(R.fresh(),"",limit):
  (0,Tree.Leaf{0},B.Valid{{==},empty},{==},{==})

def empty(+limit: Nat,room: P.Room("",limit)) -> P.TextOf(Bytes.new(0),"",limit):
  (0,Tree.Leaf{0},B.Valid{{==},room},{==},{==})

def put_finish(-p: Bytes.Bytes,-b: Bytes.Bytes,+prefix: String,+head: String,+body: String,+limit: Nat,+fits: N.le(limit,L.pow2(32n)),
    +room: P.Room(((prefix ++ head) ++ body) ++ "\r\n",limit),past: P.TextOf(p,prefix,limit),data: P.TextOf(b,body,limit),
    tag: P.TextOf(R.text(head),head,limit),crlf: P.TextOf(R.text("\r\n"),"\r\n",limit)) ->
    P.TextOf(Bytes.append(Bytes.append(Bytes.append(p,R.text(head)),b),R.text("\r\n")),((prefix ++ head) ++ body) ++ "\r\n",limit):
  +pre = prefix ++ head
  +item = pre ++ body
  +body_room = P.left_room(item,"\r\n",limit,room)
  +prefix_room = P.left_room(pre,body,limit,body_room)
  -p1 = Bytes.append(p,R.text(head))
  -p2 = Bytes.append(p1,b)
  P.join(item,"\r\n",p2,R.text("\r\n"),limit,fits,room,
    P.join(pre,body,p1,b,limit,fits,body_room,P.join(prefix,head,p,R.text(head),limit,fits,prefix_room,past,tag),data),crlf)

def payload(+n: U32,+t: Tree.Tree<U32>,+limit: Nat,v: B.Valid<n,t,limit>) -> P.TextOf(D.Buf(n,t),B.Text(n,t),limit):
  (n,t,v,{==},{==})

def put_at(-p: Bytes.Bytes,-b: Bytes.Bytes,+prefix: String,+head: String,+body: String,+limit: Nat,+fits: N.le(limit,L.pow2(32n)),
    +room: P.Room(((prefix ++ head) ++ body) ++ "\r\n",limit),octets: {Text.mask(head) == head : String},past: P.TextOf(p,prefix,limit),data: P.TextOf(b,body,limit)) ->
    P.TextOf(Bytes.append(Bytes.append(Bytes.append(p,R.text(head)),b),R.text("\r\n")),((prefix ++ head) ++ body) ++ "\r\n",limit):
  +pre = prefix ++ head
  +item = pre ++ body
  +body_room = P.left_room(item,"\r\n",limit,room)
  +prefix_room = P.left_room(pre,body,limit,body_room)
  put_finish(p,b,prefix,head,body,limit,fits,room,past,data,
    P.from_text(head,limit,P.right_room(prefix,head,limit,prefix_room),fits,octets),
    P.from_text("\r\n",limit,P.right_room(item,"\r\n",limit,room),fits,{==}))

def put(st: R.E,-body: Bytes.Bytes,+prefix: String,+tag: String,+s: String,+limit: Nat,+fits: N.le(limit,L.pow2(32n)),-good: Bool,
    room: P.Room(((prefix ++ tag) ++ s) ++ "\r\n",limit),octets: {Text.mask(tag) == tag : String},past: Written(st,prefix,limit),p: P.TextOf(body,s,limit)) ->
    Written(R.put(st,tag,body,good),((prefix ++ tag) ++ s) ++ "\r\n",limit):
  match st:
    case R.E{o,ok,n}: put_at(o,body,prefix,tag,s,limit,fits,room,octets,past,p)

def clean_flag(+n: U32,+t: Tree.Tree<U32>) -> Bool:
  Bool.and(R.none(Hub.find_from_tree(n,t,"\r",0)),R.none(Hub.find_from_tree(n,t,"\n",0)))

def clean_body(+n: U32,+t: Tree.Tree<U32>) -> {R.clean(D.Buf(n,t)) == (D.Buf(n,t),clean_flag(n,t)) : Bytes.Bytes & Bool}:
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.find(D.Buf(n,t),"\r"),
    (D.Buf(n,t),Hub.find_from_tree(n,t,"\r",0)),Block.find_bridge(n,t,"\r")) :
    {R.clean.cr(_) == (D.Buf(n,t),clean_flag(n,t)) : Bytes.Bytes & Bool}
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.find(D.Buf(n,t),"\n"),
    (D.Buf(n,t),Hub.find_from_tree(n,t,"\n",0)),Block.find_bridge(n,t,"\n")) :
    {R.clean.lf(R.none(Hub.find_from_tree(n,t,"\r",0)),_) == (D.Buf(n,t),clean_flag(n,t)) : Bytes.Bytes & Bool}
  {==}

def line(st: R.E,+n: U32,+t: Tree.Tree<U32>,+prefix: String,+tag: String,+limit: Nat,+fits: N.le(limit,L.pow2(32n)),
    room: P.Room(((prefix ++ tag) ++ B.Text(n,t)) ++ "\r\n",limit),octets: {Text.mask(tag) == tag : String},
    past: Written(st,prefix,limit),v: B.Valid<n,t,limit>) -> Written(R.line(st,tag,R.clean(D.Buf(n,t))),((prefix ++ tag) ++ B.Text(n,t)) ++ "\r\n",limit):
  %Equal.sym(Bytes.Bytes & Bool,R.clean(D.Buf(n,t)),(D.Buf(n,t),clean_flag(n,t)),clean_body(n,t)) :
    Written(R.line(st,tag,_),((prefix ++ tag) ++ B.Text(n,t)) ++ "\r\n",limit)
  put(st,D.Buf(n,t),prefix,tag,B.Text(n,t),limit,fits,clean_flag(n,t),room,octets,past,payload(n,t,limit,v))

def after_put(+prefix: String,+tag: String,+body: String) -> String:
  ((prefix ++ tag) ++ body) ++ "\r\n"

def put_prefix(+prefix: String,+tag: String,+body: String,+tail: String) ->
    {after_put(prefix,tag,body) ++ tail == prefix ++ (tag ++ (body ++ ("\r\n" ++ tail))) : String}:
  +suffix = "\r\n" ++ tail
  +ab = prefix ++ tag
  +abc = ab ++ body
  %Text.append_assoc(prefix,tag,body ++ suffix) : {after_put(prefix,tag,body) ++ tail == _ : String}
  %Text.append_assoc(ab,body,suffix) : {after_put(prefix,tag,body) ++ tail == _ : String}
  Text.append_assoc(abc,"\r\n",tail)

def put_room(+prefix: String,+tag: String,+body: String,+tail: String,+limit: Nat,
    room: P.Room(prefix ++ (tag ++ (body ++ ("\r\n" ++ tail))),limit)) -> P.Room(after_put(prefix,tag,body) ++ tail,limit):
  %Equal.sym(String,after_put(prefix,tag,body) ++ tail,prefix ++ (tag ++ (body ++ ("\r\n" ++ tail))),put_prefix(prefix,tag,body,tail)) : P.Room(_,limit)
  room

def chunk(st: R.E,+prefix: String,+tag: String,+limit: Nat,+fits: N.le(limit,L.pow2(32n)),
    +room: P.Room(after_put(prefix,tag,""),limit),octets: {Text.mask(tag) == tag : String},past: Written(st,prefix,limit)) ->
    Written(R.put(st,tag,Bytes.new(0),True{}),after_put(prefix,tag,""),limit):
  +r = P.left_room((prefix ++ tag) ++ "","\r\n",limit,room)
  put(st,Bytes.new(0),prefix,tag,"",limit,fits,True{},room,octets,past,empty(limit,P.right_room(prefix ++ tag,"",limit,r)))

def blob(st: R.E,+n: U32,+t: Tree.Tree<U32>,+prefix: String,+tag: String,+limit: Nat,+fits: N.le(limit,L.pow2(32n)),
    room: P.Room(after_put(prefix,tag ++ U32.show(n) ++ "\r\n",B.Text(n,t)),limit),
    octets: {Text.mask(tag ++ U32.show(n) ++ "\r\n") == (tag ++ U32.show(n) ++ "\r\n") : String},
    past: Written(st,prefix,limit),v: B.Valid<n,t,limit>) ->
    Written(R.blob(st,tag,D.Buf(n,t)),after_put(prefix,tag ++ U32.show(n) ++ "\r\n",B.Text(n,t)),limit):
  put(st,D.Buf(n,t),prefix,tag ++ U32.show(n) ++ "\r\n",B.Text(n,t),limit,fits,True{},room,octets,past,payload(n,t,limit,v))

def verbatim(st: R.E,+fn: U32,+ft: Tree.Tree<U32>,+n: U32,+t: Tree.Tree<U32>,+prefix: String,+limit: Nat,+fits: N.le(limit,L.pow2(32n)),
    +room: P.Room(after_put(prefix,"=" ++ U32.show(U32.add(n,4)) ++ "\r\n",(B.Text(fn,ft) ++ ":") ++ B.Text(n,t)),limit),
    octets: {Text.mask("=" ++ U32.show(U32.add(n,4)) ++ "\r\n") == ("=" ++ U32.show(U32.add(n,4)) ++ "\r\n") : String},
    past: Written(st,prefix,limit),vf: B.Valid<fn,ft,limit>,vt: B.Valid<n,t,limit>) ->
    Written(R.verbatim(st,D.Buf(fn,ft),D.Buf(n,t)),after_put(prefix,"=" ++ U32.show(U32.add(n,4)) ++ "\r\n",(B.Text(fn,ft) ++ ":") ++ B.Text(n,t)),limit):
  +a = B.Text(fn,ft)
  +b = B.Text(n,t)
  +head = "=" ++ U32.show(U32.add(n,4)) ++ "\r\n"
  +p = (a ++ ":") ++ b
  +body_room = P.right_room(prefix ++ head,p,limit,P.left_room((prefix ++ head) ++ p,"\r\n",limit,room))
  +format_room = P.left_room(a ++ ":",b,limit,body_room)
  -format = Bytes.append(D.Buf(fn,ft),R.text(":"))
  -data = Bytes.append(format,D.Buf(n,t))
  put(st,data,prefix,head,p,limit,fits,U32.is_eq(fn,3),room,octets,past,
    P.join(a ++ ":",b,format,D.Buf(n,t),limit,fits,body_room,
      P.join(a,":",D.Buf(fn,ft),R.text(":"),limit,fits,format_room,payload(fn,ft,limit,vf),
        P.from_text(":",limit,P.right_room(a,":",limit,format_room),fits,{==})),
      payload(n,t,limit,vt)))

def agg_bytes(-a: Bytes.Bytes,-b: Bytes.Bytes,+prefix: String,+head: String,+items: String,+limit: Nat,+fits: N.le(limit,L.pow2(32n)),
    +room: P.Room((prefix ++ head) ++ items,limit),octets: {Text.mask(head) == head : String},
    past: P.TextOf(a,prefix,limit),child: P.TextOf(b,items,limit)) ->
    P.TextOf(Bytes.append(Bytes.append(a,R.text(head)),b),(prefix ++ head) ++ items,limit):
  +left = P.left_room(prefix ++ head,items,limit,room)
  P.join(prefix ++ head,items,Bytes.append(a,R.text(head)),b,limit,fits,room,
    P.join(prefix,head,a,R.text(head),limit,fits,left,past,
      P.from_text(head,limit,P.right_room(prefix,head,limit,left),fits,octets)),child)

def agg_head(+kind: U32,+n: U32) -> String:
  R.kind.tag(kind) ++ U32.show(R.agg.count(kind,n)) ++ "\r\n"

def agg(st: R.E,sub: R.E,+kind: U32,+n: U32,+prefix: String,+items: String,+limit: Nat,fits: N.le(limit,L.pow2(32n)),
    count: {Count.counter(Admission.info(sub)) == n : U32},room: P.Room((prefix ++ agg_head(kind,n)) ++ items,limit),
    octets: {Text.mask(agg_head(kind,n)) == agg_head(kind,n) : String},past: Written(st,prefix,limit),child: Written(sub,items,limit)) ->
    Written(R.agg(st,kind,sub),(prefix ++ agg_head(kind,n)) ++ items,limit):
  match st sub:
    case R.E{a,ok,k} R.E{b,subok,+m}:
      %Equal.sym(U32,m,n,count) : P.TextOf(Bytes.append(Bytes.append(a,R.text(agg_head(kind,_))),b),(prefix ++ agg_head(kind,n)) ++ items,limit)
      agg_bytes(a,b,prefix,agg_head(kind,n),items,limit,fits,room,octets,past,child)

def Emitted(m: Maybe<&1,Bytes.Bytes>,+s: String,+limit: Nat) -> Type:
  match m:
    case Some{b}: P.TextOf(b,s,limit)
    case None{}: Unit

def checked_at(st: R.E,+s: String,+limit: Nat,out: Written(st,s,limit)) -> Emitted(R.encode.done(st),s,limit):
  match st:
    case R.E{b,True{},n}: out
    case R.E{b,False{},n}: Unit{}

def checked(st: R.E,-input: Bytes.Bytes,+s: String,+limit: Nat,out: Written(st,s,limit),
    eq: {R.encode.done(st) == Some{input} : Maybe<&1,Bytes.Bytes>}) -> P.TextOf(input,s,limit):
  %eq : Emitted(_,s,limit)
  checked_at(st,s,limit,out)
