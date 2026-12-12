import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./feed-proof.bend as F
import ./feed-shape-proof.bend as Shape
import ./feed-view-proof.bend as View
import ./encode-word-proof.bend as Ws
import ./encode-lanes-proof.bend as E
import ./encode-value-proof.bend as Value
import ./encode-concat-proof.bend as Cat
import ../bytes/append-proof.bend as P
import ../bytes/bytes.bend as Local
import ../bytes/buffer-contract.bend as Laws
import ../bytes/buffer-proof.bend as Buffer
import ../bytes/hub-proof.bend as H
import ../bytes/ops-proof.bend as Ops
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Encoded<-out: B.Bytes,-s: String,-lim: Nat> is Type:
  Encoded{len: U32,tree: T.Tree<U32>,shape: {out == K.bytes(len,tree) : B.Bytes},store: K.Store<len,tree,lim>,text: {F.octets(len,tree) == s : String}}

def pure(+n: U32,+t: T.Tree<U32>,+lim: Nat,store: K.Store<n,t,lim>) -> Encoded<K.bytes(n,t),F.octets(n,t),lim>:
  Encoded{n,t,{==},store,{==}}

def empty(+lim: Nat,room: N.lt(3n,lim),cap: N.le(lim,L.pow2(32n))) -> Encoded<B.new(0),SNil{},lim>:
  Encoded{0,Ws.seed(),{==},K.Store{{==},room,cap},{==}}

def byte(+v: U32,+lim: Nat,+room: N.lt(4n,lim),+cap: N.le(lim,L.pow2(32n))) -> Encoded<C.byte1(v),Value.one(v),lim>:
  +t = Ws.byte_tree(v)
  Encoded{1,t,Ws.byte(v),K.Store{(%P.poke_bridge(Ws.seed(),0,v) : {Local.canonical(Local.Bytes{1,_}) == True{} : Bool};
    Ops.canonical_set.tree(1,Ws.seed(),0,v,{==},lim,room,cap)),room,cap},E.byte(v)}

def be16(+v: U32,+lim: Nat,room: N.lt(5n,lim),cap: N.le(lim,L.pow2(32n))) -> Encoded<C.be16(v),E.m16(v),lim>:
  Encoded{2,Ws.big_tree(2,v),Ws.big16(v),Ws.store16(v,lim,room,cap),E.word2(v)}

def be32(+v: U32,+lim: Nat,room: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) -> Encoded<C.be32(v),E.m32(v),lim>:
  Encoded{4,Ws.big_tree(4,v),Ws.big32(v),Ws.store32(v,lim,room,cap),E.word4(v)}

def length(+n: U32,+t: T.Tree<U32>,+s: String,e: {F.octets(n,t) == s : String}) -> {String.length(s) == U32.to_nat(n) : Nat}:
  %e : {String.length(_) == U32.to_nat(n) : Nat}
  View.size(n,t)

def budget(+ln: Nat,+rn: Nat,+a: String,+b: String,+lim: Nat,al: {String.length(a) == ln : Nat},bl: {String.length(b) == rn : Nat},
  fit: N.lt(Nat.add(String.length(a ++ b),3n),lim)) -> N.lt(Nat.add(Nat.add(ln,rn),3n),lim):
  %al : N.lt(Nat.add(Nat.add(_,rn),3n),lim)
  %bl : N.lt(Nat.add(Nat.add(String.length(a),_),3n),lim)
  %P.length_append(a,b) : N.lt(Nat.add(_,3n),lim)
  fit

def joined(+la: U32,+a: T.Tree<U32>,+lb: U32,+b: T.Tree<U32>,+p: String,+q: String,+lim: Nat,
  sa: K.Store<la,a,lim>,sb: K.Store<lb,b,lim>,+av: {F.octets(la,a) == p : String},+bv: {F.octets(lb,b) == q : String},fit: N.lt(Nat.add(String.length(p ++ q),3n),lim)) ->
  Encoded<B.append(K.bytes(la,a),K.bytes(lb,b)),p ++ q,lim>:
  K.Store{+ca,_,+cap} = sa
  K.Store{+cb,_,_} = sb
  +n = U32.add(la,lb)
  +t = P.append(la,a,lb,b)
  +room = budget(U32.to_nat(la),U32.to_nat(lb),p,q,lim,length(la,a,p,av),length(lb,b,q,bv),fit)
  +eq = H.append_bridge(la,a,lb,b)
  Encoded{n,t,eq,Shape.appended(la,a,lb,b,lim,ca,cb,room,cap),
    (%av : {F.octets(n,t) == _ ++ q : String}; %bv : {F.octets(n,t) == F.octets(la,a) ++ _ : String};
     %eq : {B.to_string(_) == F.octets(la,a) ++ F.octets(lb,b) : String}; F.joined(la,a,lb,b,ca,cb,lim,room,cap))}

def append(-a: B.Bytes,-b: B.Bytes,+p: String,+q: String,+lim: Nat,
  ai: Encoded<a,p,lim>,bi: Encoded<b,q,lim>,fit: N.lt(Nat.add(String.length(p ++ q),3n),lim)) -> Encoded<B.append(a,b),p ++ q,lim>:
  Encoded{+la,+ta,ea,sa,pa} = ai
  Encoded{+lb,+tb,eb,sb,pb} = bi
  %Equal.sym(B.Bytes,a,K.bytes(la,ta),ea) : Encoded<B.append(_,b),p ++ q,lim>
  %Equal.sym(B.Bytes,b,K.bytes(lb,tb),eb) : Encoded<B.append(K.bytes(la,ta),_),p ++ q,lim>
  joined(la,ta,lb,tb,p,q,lim,sa,sb,pa,pb,fit)

type Pieces<-xs: List<&1,B.Bytes>,-s: String,-lim: Nat> is Type:
  Pieces{packed: Cat.Chunks(),shape: {xs == Cat.wire(packed) : List<&1,B.Bytes>},
    canon: Laws.all_canonical(Buffer.rl(packed)),text: {Laws.cat(Buffer.rl(packed)) == s : String},width: {Laws.total(Buffer.rl(packed)) == String.length(s) : Nat}}

def nil(+lim: Nat) -> Pieces<Nil{},SNil{},lim>: Pieces{Nil{},{==},Unit{},{==},{==}}

def cons(-b: B.Bytes,-xs: List<&1,B.Bytes>,+p: String,+q: String,+lim: Nat,head: Encoded<b,p,lim>,tail: Pieces<xs,q,lim>) -> Pieces<Con{b,xs},p ++ q,lim>:
  Encoded{+n,+t,be,store,+pe} = head
  K.Store{canon,_,_} = store
  Pieces{+ys,ye,valid,qe,qty} = tail
  +zs : Cat.Chunks() = Con{(n,t),ys}
  +a = Local.to_string(Local.Bytes{n,T.reify(U32,t)})
  +b_text = Laws.cat(Buffer.rl(ys))
  +same = Equal.trans(String,a,F.octets(n,t),p,Equal.sym(String,F.octets(n,t),a,H.to_string.same(n,t)),pe)
  Pieces{zs,(%Equal.sym(B.Bytes,b,K.bytes(n,t),be) : {Con{_,xs} == Cat.wire(zs) : List<&1,B.Bytes>};
    %Equal.sym(List<&1,B.Bytes>,xs,Cat.wire(ys),ye) : {Con{K.bytes(n,t),_} == Cat.wire(zs) : List<&1,B.Bytes>}; {==}),
    (canon,valid),(%Equal.sym(String,a,p,same) : {_ ++ b_text == p ++ q : String}; %Equal.sym(String,b_text,q,qe) : {p ++ _ == p ++ q : String}; {==}),
    Equal.trans(Nat,Nat.add(U32.to_nat(n),Laws.total(Buffer.rl(ys))),Nat.add(String.length(p),String.length(q)),String.length(p ++ q),
      (%Equal.sym(Nat,String.length(p),U32.to_nat(n),length(n,t,p,pe)) : {Nat.add(U32.to_nat(n),Laws.total(Buffer.rl(ys))) == Nat.add(_,String.length(q)) : Nat};
       %qty : {Nat.add(U32.to_nat(n),Laws.total(Buffer.rl(ys))) == Nat.add(U32.to_nat(n),_) : Nat}; {==}),
      Equal.sym(Nat,String.length(p ++ q),Nat.add(String.length(p),String.length(q)),P.length_append(p,q)))}

def singleton(-b: B.Bytes,+s: String,+lim: Nat,part: Encoded<b,s,lim>) -> Pieces<[b],s,lim>:
  %P.append_nil(s) : Pieces<[b],_,lim>
  cons(b,Nil{},s,SNil{},lim,part,nil(lim))

def closed(+zs: Cat.Chunks(),+s: String,+lim: Nat,e: {Laws.cat(Buffer.rl(zs)) == s : String},
  result: K.Store<Cat.count(zs),Cat.tree(zs),lim> & {F.octets(Cat.count(zs),Cat.tree(zs)) == Laws.cat(Buffer.rl(zs)) : String}) -> Encoded<B.concat(Cat.wire(zs)),s,lim>:
  (store,view) = result
  Encoded{Cat.count(zs),Cat.tree(zs),Cat.concat(zs),store,(%e : {F.octets(Cat.count(zs),Cat.tree(zs)) == _ : String}; view)}

def concat(-xs: List<&1,B.Bytes>,+s: String,+lim: Nat,pieces: Pieces<xs,s,lim>,room: N.lt(Nat.add(String.length(s),3n),lim),cap: N.le(lim,L.pow2(32n))) -> Encoded<B.concat(xs),s,lim>:
  Pieces{+zs,shape,valid,e,w} = pieces
  %Equal.sym(List<&1,B.Bytes>,xs,Cat.wire(zs),shape) : Encoded<B.concat(_),s,lim>
  closed(zs,s,lim,e,Cat.proven(zs,lim,valid,(%Equal.sym(Nat,Laws.total(Buffer.rl(zs)),String.length(s),w) : N.lt(Nat.add(_,3n),lim); room),cap))
