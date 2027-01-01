import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./feed-proof.bend as F
import ./uint-proof.bend as U
import ./window-proof.bend as W
import ./window-rest-proof.bend as R
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N

# The five exact octets shared by two otherwise unrelated readers.
type Header is Data:
  Header{tag: U32,b0: U32,b1: U32,b2: U32,b3: U32}

def length_bytes(h: Header) -> String:
  Header{_,a,b,c,d} = h
  SCon{Chr{a},SCon{Chr{b},SCon{Chr{c},SCon{Chr{d},SNil{}}}}}

def tag(h: Header) -> U32:
  Header{t,_,_,_,_} = h
  t

def text(+h: Header) -> String: SCon{Chr{tag(h)},length_bytes(h)}
def size(+h: Header) -> U32: U.word(length_bytes(h),0)
def wire_tag(+h: Header) -> U32: U.word(SCon{Chr{tag(h)},SNil{}},0)
def legal(+n: U32) -> Bool: Bool.and(U32.is_le(4,n),U32.is_le(n,1073741824))

def wide(h: Header) -> {String.length(text(h)) == 5n : Nat}:
  Header{_,_,_,_,_} = h
  {==}

def length_width(h: Header) -> {String.length(length_bytes(h)) == 4n : Nat}:
  Header{_,_,_,_,_} = h
  {==}

def room(+p: String,+q: String,+n: Nat,e: {String.length(p) == n : Nat}) -> N.le(n,String.length(p ++ q)):
  %Equal.sym(Nat,String.length(p ++ q),Nat.add(String.length(p),String.length(q)),P.length_append(p,q)) : N.le(n,_)
  %Equal.sym(Nat,String.length(p),n,e) : N.le(n,Nat.add(_,String.length(q)))
  N.le_add_right(n,String.length(q))

def prefix(+wire: String,+i: U32,+p: String,+q: String,+n: Nat,+e: {String.length(p) == n : Nat},view: {W.after(wire,i,String.length(p ++ q)) == p ++ q : String}) ->
  {W.after(wire,i,n) == p : String}:
  +first = String.take(p ++ q,n)
  Equal.trans(String,W.after(wire,i,n),first,p,K.prefix(wire,i,p ++ q,n,view,room(p,q,n,e)),
    (%e : {String.take(p ++ q,_) == p : String}; R.take_prefix(p,q)))

def words(+h: Header,+len: U32,+t: Tree.Tree<U32>,+i: U32,+fit: N.le(Nat.add(U32.to_nat(i),5n),U32.to_nat(len)),read: P.Reads(text(h),t,i)) ->
  {C.next(C.Reader{K.bytes(len,t),i}) == C.next.size(legal(size(h)),wire_tag(h),i,len,size(h),K.bytes(len,t)) : C.Reader & C.Next}:
  (+lane,tail) = read
  U.sized(t,len,i,wire_tag(h),size(h),U.fits(len,i,5,fit),U.fits(len,i,1,U.tag_room(U32.to_nat(i),U32.to_nat(len),fit)),
    U.size_room(len,i,fit),K.uint_prefix(t,i,1,SCon{Chr{tag(h)},SNil{}},{==},(lane,Unit{})),
    U.length_word(t,i,tag(h),length_bytes(h),size(h),length_width(h),(lane,tail),{==}))

def dispatch(+h: Header,+len: U32,+t: Tree.Tree<U32>,+i: U32,+rest: String,+lim: Nat,
  store: K.Store<len,t,lim>,span: K.Span<len,t,i,len,text(h) ++ rest>) ->
  {C.next(C.Reader{K.bytes(len,t),i}) == C.next.size(legal(size(h)),wire_tag(h),i,len,size(h),K.bytes(len,t)) : C.Reader & C.Next}:
  K.Store{canon,bound,cap} = store
  K.Span{edge,loaded,view} = span
  +fit = K.size_fit(i,len,len,5n,String.length(text(h) ++ rest),edge,loaded,room(text(h),rest,5n,wide(h)))
  words(h,len,t,i,fit,
    (%prefix(F.octets(len,t),i,text(h),rest,5n,wide(h),view) : P.Reads(_,t,i);
     W.window(len,t,i,5n,lim,canon,bound,cap,fit)))
