import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cut-proof.bend as Cut
import ./decode-fields-proof.bend as D
import ./cursor-fault-proof.bend as Fault
import ./decode-finish-proof.bend as End
import ./decode-slice-image-proof.bend as Slice
import ./back-wire-proof.bend as Back
import ./feed-proof.bend as F
import ./frame-body-proof.bend as Finish
import ../bytes/append-proof.bend as P
import ./encode-image-proof.bend as I
import ./frame-next-proof.bend as Next
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

type Rebuilt<-tag: U32,-len: U32,-t: T.Tree<U32>,-i: U32,-end: U32,-pos: U32,-p: String,-lim: Nat> is Type:
  BadBody{reader: C.Reader,bad: {C.next.body(pos,C.back(tag,K.cur(len,t,i,end,True{}))) == (reader,C.Bad{}) : C.Reader & C.Next}}
  GoodBody{msg: C.Back,n: U32,u: T.Tree<U32>,
    got: {C.next.body(pos,C.back(tag,K.cur(len,t,i,end,True{}))) == (Next.reader(len,t,end),C.Got{msg}) : C.Reader & C.Next},
    frame: {C.encode.back(msg) == C.frame(tag,K.bytes(n,u)) : B.Bytes},store: K.Store<n,u,lim>,text: {F.octets(n,u) == p : String}}

def raw_finish(+tag: U32,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,+n: U32,+u: T.Tree<U32>,
  form: {C.back.form(tag) == C.BUnknown{} : C.BackForm},
  built: D.Read<B.Bytes,l,t,e,True{},C.rest(K.cur(l,t,i,e,True{})),K.bytes(n,u),SNil{}> & I.Encoded<K.bytes(n,u),p,lim>) ->
  Rebuilt<tag,l,t,i,e,pos,p,lim>:
  (read,image) = built
  I.Encoded{+m,+v,shape,store,text} = image
  b = K.bytes(n,u)
  GoodBody{C.Other{tag,b},m,v,
    (%Equal.sym(C.BackForm,C.back.form(tag),C.BUnknown{},form) :
       {C.next.body(pos,C.back.of(_,tag,K.cur(l,t,i,e,True{}))) == (Next.reader(l,t,e),C.Got{C.Other{tag,b}}) : C.Reader & C.Next};
     End.back(l,t,pos,e,C.one(B.Bytes,z => C.Other{tag,z},C.rest(K.cur(l,t,i,e,True{}))),C.Other{tag,b},
       Back.one(B.Bytes,l,t,e,C.rest(K.cur(l,t,i,e,True{})),b,z => C.Other{tag,z},read))),
    Equal.cong(B.Bytes,B.Bytes,z => C.frame(tag,z),b,K.bytes(m,v),shape),store,text}

def raw(+tag: U32,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,
  form: {C.back.form(tag) == C.BUnknown{} : C.BackForm},store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,p>) ->
  Rebuilt<tag,l,t,i,e,pos,p,lim>:
  +n = U32.sub(e,i)
  raw_finish(tag,l,t,i,e,pos,p,lim,Cut.count(l,i,n),Cut.tree(l,t,i,n),form,Slice.read_rest(l,t,i,e,True{},p,lim,store,span))

def failed(+tag: U32,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,
  proof: &buf: B.Bytes -> {C.next.body(pos,C.back(tag,K.cur(l,t,i,e,True{}))) == (C.Reader{buf,pos},C.Bad{}) : C.Reader & C.Next}) ->
  Rebuilt<tag,l,t,i,e,pos,p,lim>:
  (buf,eq) = proof
  BadBody{C.Reader{buf,pos},eq}

def from_fault(+tag: U32,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,
  proof: Fault.Fault<C.Back,C.back(tag,K.cur(l,t,i,e,True{}))>) -> Rebuilt<tag,l,t,i,e,pos,p,lim>:
  failed(tag,l,t,i,e,pos,p,lim,Fault.next(pos,C.back(tag,K.cur(l,t,i,e,True{})),proof))

def finished(+tag: U32,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,m: C.Back,-b: B.Bytes,
  read: D.Read<C.Back,l,t,e,True{},C.back(tag,K.cur(l,t,i,e,True{})),m,SNil{}>,
  wire: {C.encode.back(m) == C.frame(tag,b) : B.Bytes},image: I.Encoded<b,p,lim>) -> Rebuilt<tag,l,t,i,e,pos,p,lim>:
  I.Encoded{+n,+u,shape,store,text} = image
  GoodBody{m,n,u,End.back(l,t,pos,e,C.back(tag,K.cur(l,t,i,e,True{})),m,read),
    Equal.trans(B.Bytes,C.encode.back(m),C.frame(tag,b),C.frame(tag,K.bytes(n,u)),wire,
      Equal.cong(B.Bytes,B.Bytes,z => C.frame(tag,z),b,K.bytes(n,u),shape)),store,text}

def trailing(+tag: U32,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,+c: Char,+tail: String,m: C.Back,
  read: D.Read<C.Back,l,t,e,True{},C.back(tag,K.cur(l,t,i,e,True{})),m,SCon{c,tail}>) -> Rebuilt<tag,l,t,i,e,pos,p,lim>:
  D.Read{+j,step,span} = read
  BadBody{Next.reader(l,t,pos),Finish.finish_one(l,t,j,e,pos,SCon{c,tail},True{},m,C.back(tag,K.cur(l,t,i,e,True{})),step,span)}

def finish(+tag: U32,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,+prefix: String,+suffix: String,m: C.Back,-b: B.Bytes,
  read: D.Read<C.Back,l,t,e,True{},C.back(tag,K.cur(l,t,i,e,True{})),m,suffix>,eq: {p == prefix ++ suffix : String},
  wire: {C.encode.back(m) == C.frame(tag,b) : B.Bytes},image: I.Encoded<b,prefix,lim>) -> Rebuilt<tag,l,t,i,e,pos,p,lim>:
  match suffix:
    case SNil{}:
      finished(tag,l,t,i,e,pos,p,lim,m,b,read,wire,
        (%Equal.sym(String,p,prefix,Equal.trans(String,p,prefix ++ SNil{},prefix,eq,P.append_nil(prefix))) : I.Encoded<b,_,lim>; image))
    case SCon{+c,+tail}: trailing(tag,l,t,i,e,pos,p,lim,c,tail,m,read)

def prefix_room(+p: String,+q: String,+lim: Nat,+pad: Nat,room: N.lt(Nat.add(String.length(p ++ q),pad),lim)) ->
  N.lt(Nat.add(String.length(p),pad),lim):
  +a = String.length(p)
  +b = String.length(q)
  N.lt_of_le_of_lt(Nat.add(a,pad),Nat.add(Nat.add(a,b),pad),lim,N.add_le_add_right(a,Nat.add(a,b),pad,N.le_add_right(a,b)),
    (%P.length_append(p,q) : N.lt(Nat.add(_,pad),lim); room))

def suffix_room(+p: String,+q: String,+lim: Nat,+pad: Nat,room: N.lt(Nat.add(String.length(p ++ q),pad),lim)) ->
  N.lt(Nat.add(String.length(q),pad),lim):
  +a = String.length(p)
  +b = String.length(q)
  N.lt_of_le_of_lt(Nat.add(b,pad),Nat.add(Nat.add(a,b),pad),lim,N.add_le_add_right(b,Nat.add(a,b),pad,N.le_add_left(b,a)),
    (%P.length_append(p,q) : N.lt(Nat.add(_,pad),lim); room))

def split_room(+s: String,+part: String,+tail: String,+lim: Nat,+pad: Nat,eq: {s == part ++ tail : String},room: N.lt(Nat.add(String.length(s),pad),lim)) ->
  N.lt(Nat.add(String.length(part ++ tail),pad),lim):
  %eq : N.lt(Nat.add(String.length(_),pad),lim)
  room

def join(+s: String,+a: String,+middle: String,+b: String,+tail: String,head: {s == a ++ middle : String},rest: {middle == b ++ tail : String}) ->
  {s == (a ++ b) ++ tail : String}:
  Equal.trans(String,s,a ++ middle,(a ++ b) ++ tail,head,
    Equal.trans(String,a ++ middle,a ++ (b ++ tail),(a ++ b) ++ tail,Equal.cong(String,String,z => a ++ z,middle,b ++ tail,rest),
      Equal.sym(String,(a ++ b) ++ tail,a ++ (b ++ tail),P.append_assoc(a,b,tail))))
