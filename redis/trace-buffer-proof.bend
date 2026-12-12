import Base
import ./delimiter-proof.bend as D
import ./blob-prefix-proof.bend as Blob
import ./head-invariant-proof.bend as Head
import ./wire-buffer-proof.bend as Wire
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Text(+n: U32,+a: Tree.Tree<U32>) -> String:
  Bytes.to_string(D.Buf(n,a))

def Canon(+n: U32,+a: Tree.Tree<U32>) -> Data:
  {Local.canonical(Local.Bytes{n,Tree.reify(U32,a)}) == True{} : Bool}

def Size(+n: U32,+limit: Nat) -> Data:
  N.lt(Nat.add(U32.to_nat(n),3n),limit)

type Valid<-n: U32,-a: Tree.Tree<U32>,-limit: Nat> is Data:
  Valid{canonical: Canon(n,a),size: Size(n,limit)}

def env(+n: U32,+a: Tree.Tree<U32>,+limit: Nat,h: Valid<n,a,limit>,fits: N.le(limit,L.pow2(32n)),width: N.lt(2n,limit)) -> Head.Env<n,a,limit>:
  Valid{ca,sa} = h
  Head.Env{Blob.shape(n,a,ca),sa,fits,width}

def length(+n: U32,+a: Tree.Tree<U32>,+limit: Nat,h: Valid<n,a,limit>,fits: N.le(limit,L.pow2(32n))) -> {String.length(Text(n,a)) == U32.to_nat(n) : Nat}:
  Valid{ca,sa} = h
  D.linked_length(n,a,limit,Blob.shape(n,a,ca),sa,fits)

def joined_length(+x: String,+y: String,+tail: String,+m: Nat,+n: Nat,+a: {String.length(x) == m : Nat},
    +b: {String.length(y) == n : Nat},h: {y == x ++ tail : String}) -> {n == Nat.add(m,String.length(tail)) : Nat}:
  %b : {_ == Nat.add(m,String.length(tail)) : Nat}
  %a : {String.length(y) == Nat.add(_,String.length(tail)) : Nat}
  Equal.trans(Nat,String.length(y),String.length(x ++ tail),Nat.add(String.length(x),String.length(tail)),
    Equal.cong(String,Nat,String.length,y,x ++ tail,h),Packed.length_append(x,tail))

def grows(+m: Nat,+n: Nat,+tail: String,joined: {n == Nat.add(m,String.length(tail)) : Nat}) -> N.le(m,n):
  %Equal.sym(Nat,n,Nat.add(m,String.length(tail)),joined) : N.le(m,_)
  N.le_add_right(m,String.length(tail))

def extension(+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    +va: Valid<old,a,limit>,+vb: Valid<len,b,limit>,+fits: N.le(limit,L.pow2(32n)),+joined: {Text(len,b) == Text(old,a) ++ tail : String}) ->
    Blob.Extension<old,a,len,b,tail,limit>:
  Valid{ca,sa} = va
  Valid{cb,sb} = vb
  +n = U32.to_nat(old)
  +m = U32.to_nat(len)
  Blob.Extension{ca,cb,sa,sb,fits,grows(n,m,tail,joined_length(Text(old,a),Text(len,b),tail,n,m,
    length(old,a,limit,va,fits),length(len,b,limit,vb,fits),joined)),joined}

def room_for(+m: Nat,+n: Nat,+new: Nat,+limit: Nat,h: {n == Nat.add(m,new) : Nat},bound: N.lt(Nat.add(n,3n),limit)) ->
    N.lt(Nat.add(m,3n),limit):
  +span : N.le(m,n) = (%Equal.sym(Nat,n,Nat.add(m,new),h) : N.le(m,_); N.le_add_right(m,new))
  N.lt_of_le_of_lt(Nat.add(m,3n),Nat.add(n,3n),limit,N.add_le_add_right(m,n,3n,span),bound)

def append_room(+seen: String,+chunk: String,+tail: String,+whole: String,+a: Nat,+b: Nat,+n: Nat,+limit: Nat,
    +sa: {String.length(seen) == a : Nat},+sb: {String.length(chunk) == b : Nat},+sw: {String.length(whole) == n : Nat},
    joined: {whole == seen ++ (chunk ++ tail) : String},bound: N.lt(Nat.add(n,3n),limit)) ->
    N.lt(Nat.add(Nat.add(a,b),3n),limit):
  +txt = seen ++ chunk
  +j = Equal.trans(String,whole,seen ++ (chunk ++ tail),txt ++ tail,joined,
    Equal.sym(String,txt ++ tail,seen ++ (chunk ++ tail),Packed.append_assoc(seen,chunk,tail)))
  +l : {String.length(txt) == Nat.add(a,b) : Nat} = (
    %sa : {String.length(txt) == Nat.add(_,b) : Nat}
    %sb : {String.length(txt) == Nat.add(String.length(seen),_) : Nat}
    Packed.length_append(seen,chunk))
  room_for(Nat.add(a,b),n,String.length(tail),limit,joined_length(txt,whole,tail,Nat.add(a,b),n,l,sw,j),bound)

def after_append(+seen: String,+chunk: String,+tail: String,+whole: String,+next: String,
    joined: {whole == seen ++ (chunk ++ tail) : String},wire: {next == seen ++ chunk : String}) ->
    {whole == next ++ tail : String}:
  Equal.trans(String,whole,seen ++ (chunk ++ tail),next ++ tail,joined,
    Equal.trans(String,seen ++ (chunk ++ tail),(seen ++ chunk) ++ tail,next ++ tail,
      Equal.sym(String,(seen ++ chunk) ++ tail,seen ++ (chunk ++ tail),Packed.append_assoc(seen,chunk,tail)),
      Equal.cong(String,String,x => x ++ tail,seen ++ chunk,next,Equal.sym(String,next,seen ++ chunk,wire))))

def append(+old: U32,+a: Tree.Tree<U32>,+chunk: U32,+b: Tree.Tree<U32>,+len: U32,+whole: Tree.Tree<U32>,+tail: String,+limit: Nat,
    +va: Valid<old,a,limit>,+vb: Valid<chunk,b,limit>,+vw: Valid<len,whole,limit>,+fits: N.le(limit,L.pow2(32n)),
    joined: {Text(len,whole) == Text(old,a) ++ (Text(chunk,b) ++ tail) : String}) ->
    Blob.Extension<old,a,U32.add(old,chunk),Packed.append(old,a,chunk,b),Text(chunk,b),limit>:
  Valid{ca,sa} = va
  Valid{cb,sb} = vb
  Valid{cw,sw} = vw
  +bound = append_room(Text(old,a),Text(chunk,b),tail,Text(len,whole),U32.to_nat(old),U32.to_nat(chunk),U32.to_nat(len),limit,
    length(old,a,limit,va,fits),length(chunk,b,limit,vb,fits),length(len,whole,limit,vw,fits),joined,sw)
  Wire.append_extension(old,a,chunk,b,limit,ca,cb,bound,fits)
