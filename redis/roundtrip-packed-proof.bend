import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./blob-prefix-proof.bend as Blob
import ./trace-buffer-proof.bend as B
import ./wire-buffer-proof.bend as Wire
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../bytes/append-proof.bend as P
import ../bytes/reverse-proof.bend as Reverse
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Room(+s: String,+limit: Nat) -> Data:
  N.lt(Nat.add(String.length(s),3n),limit)

def TextOf(-b: Bytes.Bytes,+s: String,+limit: Nat) -> Type:
  &n: U32 -> &t: Tree.Tree<U32> ->
    B.Valid<n,t,limit> & {B.Text(n,t) == s : String} & {b == D.Buf(n,t) : Bytes.Bytes}

def room_of(+n: U32,+s: String,+limit: Nat,sz: Room(s,limit),count: {U32.to_nat(n) == String.length(s) : Nat}) -> B.Size(n,limit):
  %Equal.sym(Nat,U32.to_nat(n),String.length(s),count) : N.lt(Nat.add(_,3n),limit)
  sz

def from_canon(+s: String,+limit: Nat,room: Room(s,limit),fits: N.le(limit,L.pow2(32n))) ->
    B.Canon(Local.count(s,0),P.from_string(s)):
  %P.from_bridge(s) :
    {Local.canonical(_) == True{} : Bool}
  Reverse.canonical_from_string(s,limit,room,fits)

def from_text(+s: String,+limit: Nat,+room: Room(s,limit),+fits: N.le(limit,L.pow2(32n)),octets: {P.mask(s) == s : String}) ->
    TextOf(R.text(s),s,limit):
  +n = Local.count(s,0)
  +t = P.from_string(s)
  canon : B.Canon(n,t) = from_canon(s,limit,room,fits)
  size : B.Size(n,limit) = room_of(n,s,limit,room,P.canonical_length(s,limit,room,fits))
  text : {B.Text(n,t) == s : String} = Equal.trans(String,B.Text(n,t),Local.to_string(Local.Bytes{n,Tree.reify(U32,t)}),s,
    Hub.to_string.same(n,t),
    (%P.from_bridge(s) : {Local.to_string(_) == s : String};
      Equal.trans(String,Local.to_string(Local.from_string(s)),P.mask(s),s,P.canonical_roundtrip(s,limit,room,fits),octets)))
  (n,t,B.Valid{canon,size},text,Hub.from_string.tree(s))

def span(+x: String,+y: String,+limit: Nat,room: Room(x ++ y,limit)) ->
    N.lt(Nat.add(Nat.add(String.length(x),String.length(y)),3n),limit):
  %P.length_append(x,y) : N.lt(Nat.add(_,3n),limit)
  room

def left_room(+x: String,+y: String,+limit: Nat,room: Room(x ++ y,limit)) -> Room(x,limit):
  +a = String.length(x)
  +b = String.length(y)
  N.lt_of_le_of_lt(Nat.add(a,3n),Nat.add(Nat.add(a,b),3n),limit,
    N.add_le_add_right(a,Nat.add(a,b),3n,N.le_add_right(a,b)),span(x,y,limit,room))

def right_room(+x: String,+y: String,+limit: Nat,room: Room(x ++ y,limit)) -> Room(y,limit):
  +a = String.length(x)
  +b = String.length(y)
  N.lt_of_le_of_lt(Nat.add(b,3n),Nat.add(Nat.add(a,b),3n),limit,
    N.add_le_add_right(b,Nat.add(a,b),3n,N.le_add_left(b,a)),span(x,y,limit,room))

def append_room(+n: U32,+m: U32,+x: String,+y: String,+limit: Nat,room: Room(x ++ y,limit),
    lx: {String.length(x) == U32.to_nat(n) : Nat},ly: {String.length(y) == U32.to_nat(m) : Nat}) ->
    N.lt(Nat.add(Nat.add(U32.to_nat(n),U32.to_nat(m)),3n),limit):
  %lx : N.lt(Nat.add(Nat.add(_,U32.to_nat(m)),3n),limit)
  %ly : N.lt(Nat.add(Nat.add(String.length(x),_),3n),limit)
  span(x,y,limit,room)

def joined_at(+n: U32,+a: Tree.Tree<U32>,+m: U32,+b: Tree.Tree<U32>,+x: String,+y: String,+limit: Nat,
    wx: {B.Text(n,a) == x : String},wy: {B.Text(m,b) == y : String},
    e: Blob.Extension<n,a,U32.add(n,m),P.append(n,a,m,b),B.Text(m,b),limit>) -> TextOf(Bytes.append(D.Buf(n,a),D.Buf(m,b)),x ++ y,limit):
  Blob.Extension{prior,canon,old,sz,cap,grows,joined} = e
  +len = U32.add(n,m)
  +t = P.append(n,a,m,b)
  (len,t,B.Valid{canon,sz},(%wx : {B.Text(len,t) == _ ++ y : String}; %wy : {B.Text(len,t) == B.Text(n,a) ++ _ : String}; joined),
    Hub.append_bridge(n,a,m,b))

def join_at(+n: U32,+a: Tree.Tree<U32>,+m: U32,+b: Tree.Tree<U32>,+x: String,+y: String,+limit: Nat,
    ca: B.Canon(n,a),cb: B.Canon(m,b),fits: N.le(limit,L.pow2(32n)),
    wx: {B.Text(n,a) == x : String},wy: {B.Text(m,b) == y : String},
    room: N.lt(Nat.add(Nat.add(U32.to_nat(n),U32.to_nat(m)),3n),limit)) -> TextOf(Bytes.append(D.Buf(n,a),D.Buf(m,b)),x ++ y,limit):
  joined_at(n,a,m,b,x,y,limit,wx,wy,Wire.append_extension(n,a,m,b,limit,ca,cb,room,fits))

def join_valid(+n: U32,+ta: Tree.Tree<U32>,+m: U32,+tb: Tree.Tree<U32>,+x: String,+y: String,+limit: Nat,
    +ha: B.Valid<n,ta,limit>,+hb: B.Valid<m,tb,limit>,+wx: {B.Text(n,ta) == x : String},+wy: {B.Text(m,tb) == y : String},
    +fits: N.le(limit,L.pow2(32n)),room: Room(x ++ y,limit)) -> TextOf(Bytes.append(D.Buf(n,ta),D.Buf(m,tb)),x ++ y,limit):
  B.Valid{ca,sa} = ha
  B.Valid{cb,sb} = hb
  lx : {String.length(x) == U32.to_nat(n) : Nat} = (%wx : {String.length(_) == U32.to_nat(n) : Nat}; B.length(n,ta,limit,ha,fits))
  ly : {String.length(y) == U32.to_nat(m) : Nat} = (%wy : {String.length(_) == U32.to_nat(m) : Nat}; B.length(m,tb,limit,hb,fits))
  join_at(n,ta,m,tb,x,y,limit,ca,cb,fits,wx,wy,append_room(n,m,x,y,limit,room,lx,ly))

def join(+x: String,+y: String,-a: Bytes.Bytes,-b: Bytes.Bytes,+limit: Nat,+fits: N.le(limit,L.pow2(32n)),room: Room(x ++ y,limit),
    va: TextOf(a,x,limit),vb: TextOf(b,y,limit)) -> TextOf(Bytes.append(a,b),x ++ y,limit):
  match va vb:
    case Tuple{+n,Tuple{+ta,Tuple{+ha,Tuple{+wx,ea}}}} Tuple{+m,Tuple{+tb,Tuple{+hb,Tuple{+wy,eb}}}}:
      %Equal.sym(Bytes.Bytes,a,D.Buf(n,ta),ea) : TextOf(Bytes.append(_,b),x ++ y,limit)
      %Equal.sym(Bytes.Bytes,b,D.Buf(m,tb),eb) : TextOf(Bytes.append(D.Buf(n,ta),_),x ++ y,limit)
      join_valid(n,ta,m,tb,x,y,limit,ha,hb,wx,wy,fits,room)
