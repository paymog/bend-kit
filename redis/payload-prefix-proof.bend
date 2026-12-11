import Base
import ./delimiter-proof.bend as D
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def link(b: Local.Bytes) -> Bytes.Bytes:
  match b:
    case Local.Bytes{len,tree}: Bytes.Bytes{len,tree}

def linked_from(+s: String) -> {link(Local.from_string(s)) == Bytes.from_string(s) : Bytes.Bytes}:
  %Equal.sym(Local.Bytes,Local.from_string(s),Local.Bytes{Local.count(s,0),Tree.reify(U32,Packed.from_string(s))},Packed.from_bridge(s)) :
    {link(_) == Bytes.from_string(s) : Bytes.Bytes}
  Equal.sym(Bytes.Bytes,Bytes.from_string(s),D.Buf(Local.count(s,0),Packed.from_string(s)),Hub.from_string.tree(s))

def canonical_linked(+len: U32,+t: Tree.Tree<U32>,+limit: Nat,
    shape: {Local.canonical(Local.Bytes{len,Tree.reify(U32,t)}) == True{} : Bool},
    bound: N.lt(Nat.add(U32.to_nat(len),3n),limit), fits: N.le(limit,L.pow2(32n))) ->
    {Bytes.from_string(Bytes.to_string(D.Buf(len,t))) == D.Buf(len,t) : Bytes.Bytes}:
  +s = Local.to_string(Local.Bytes{len,Tree.reify(U32,t)})
  %Equal.sym(String,Bytes.to_string(D.Buf(len,t)),s,Hub.to_string.same(len,t)) :
    {Bytes.from_string(_) == D.Buf(len,t) : Bytes.Bytes}
  %linked_from(s) : {_ == D.Buf(len,t) : Bytes.Bytes}
  Equal.cong(Local.Bytes,Bytes.Bytes,link,Local.from_string(s),Local.Bytes{len,Tree.reify(U32,t)},
    Reverse.reverse.tree(len,t,shape,limit,bound,fits))

def slice_within(+i: U32,+n: U32,+len: U32) -> N.le(U32.to_nat(Slice.slice_count(i,n,len)),U32.to_nat(len)):
  +m = Slice.slice_start(i,len)
  +p = U32.to_nat(len)
  +q = U32.to_nat(m)
  +rest = U32.sub(len,m)
  +k = U32.to_nat(Slice.slice_count(i,n,len))
  +after : N.le(U32.to_nat(rest),p) = (
    %Equal.sym(Nat,U32.to_nat(rest),Nat.sub(p,q),L.u32_sub_nat(len,m,Slice.min_le(i,len))) : N.le(_,p)
    N.sub_le(p,q))
  N.le_trans(k,U32.to_nat(rest),p,Slice.min_le(n,rest),after)

def slice_bound(+i: U32,+n: U32,+len: U32,+limit: Nat,h: N.lt(Nat.add(U32.to_nat(len),3n),limit)) ->
    N.lt(Nat.add(U32.to_nat(Slice.slice_count(i,n,len)),3n),limit):
  +m = U32.to_nat(Slice.slice_count(i,n,len))
  +k = U32.to_nat(len)
  N.lt_of_le_of_lt(Nat.add(m,3n),Nat.add(k,3n),limit,N.add_le_add_right(m,k,3n,slice_within(i,n,len)),h)

def exact_text(+len: U32,+t: Tree.Tree<U32>,+s: String,+limit: Nat,
    shape: {Local.canonical(Local.Bytes{len,Tree.reify(U32,t)}) == True{} : Bool},
    bound: N.lt(Nat.add(U32.to_nat(len),3n),limit), fits: N.le(limit,L.pow2(32n)),
    obs: {Bytes.to_string(D.Buf(len,t)) == s : String}) ->
    {D.Buf(len,t) == Bytes.from_string(s) : Bytes.Bytes}:
  %obs : {D.Buf(len,t) == Bytes.from_string(_) : Bytes.Bytes}
  Equal.sym(Bytes.Bytes,Bytes.from_string(Bytes.to_string(D.Buf(len,t))),D.Buf(len,t),canonical_linked(len,t,limit,shape,bound,fits))

def slice_shape(+i: U32,+n: U32,+len: U32,+t: Tree.Tree<U32>,+limit: Nat,
    shape: {Local.canonical(Local.Bytes{len,Tree.reify(U32,t)}) == True{} : Bool},
    bound: N.lt(Nat.add(U32.to_nat(len),3n),limit), fits: N.le(limit,L.pow2(32n))) ->
    {Local.canonical(Local.Bytes{Slice.slice_count(i,n,len),Tree.reify(U32,Slice.slice_tree(i,n,len,t))}) == True{} : Bool}:
  Slice.slice_canonical.tree(len,t,i,n,shape,limit,bound,fits)

def slice_obs(+i: U32,+n: U32,+len: U32,+t: Tree.Tree<U32>,+limit: Nat,
    shape: {Local.canonical(Local.Bytes{len,Tree.reify(U32,t)}) == True{} : Bool},
    bound: N.lt(Nat.add(U32.to_nat(len),3n),limit), fits: N.le(limit,L.pow2(32n))) ->
    {Bytes.to_string(D.Buf(Slice.slice_count(i,n,len),Slice.slice_tree(i,n,len,t))) ==
      String.take(String.drop(Bytes.to_string(D.Buf(len,t)),U32.to_nat(i)),U32.to_nat(n)) : String}:
  Hub.slice.string(len,t,i,n,shape,limit,bound,fits)

def slice_from_text(+i: U32,+n: U32,+len: U32,+t: Tree.Tree<U32>,+limit: Nat,
    +shape: {Local.canonical(Local.Bytes{len,Tree.reify(U32,t)}) == True{} : Bool},
    +bound: N.lt(Nat.add(U32.to_nat(len),3n),limit), +fits: N.le(limit,L.pow2(32n))) ->
    {D.Buf(Slice.slice_count(i,n,len),Slice.slice_tree(i,n,len,t)) ==
      Bytes.from_string(String.take(String.drop(Bytes.to_string(D.Buf(len,t)),U32.to_nat(i)),U32.to_nat(n))) : Bytes.Bytes}:
  +m = Slice.slice_count(i,n,len)
  +tree = Slice.slice_tree(i,n,len,t)
  exact_text(m,tree,String.take(String.drop(Bytes.to_string(D.Buf(len,t)),U32.to_nat(i)),U32.to_nat(n)),limit,
    slice_shape(i,n,len,t,limit,shape,bound,fits),slice_bound(i,n,len,limit,bound),fits,
    slice_obs(i,n,len,t,limit,shape,bound,fits))

def copied(+i: U32,+n: U32,+len: U32,+t: Tree.Tree<U32>,+limit: Nat,
    shape: {Local.canonical(Local.Bytes{len,Tree.reify(U32,t)}) == True{} : Bool},
    bound: N.lt(Nat.add(U32.to_nat(len),3n),limit), fits: N.le(limit,L.pow2(32n))) ->
    {Bytes.snd(Bytes.slice(D.Buf(len,t),i,n)) ==
      Bytes.from_string(String.take(String.drop(Bytes.to_string(D.Buf(len,t)),U32.to_nat(i)),U32.to_nat(n))) : Bytes.Bytes}:
  -w = D.Buf(Slice.slice_count(i,n,len),Slice.slice_tree(i,n,len,t))
  +want = String.take(String.drop(Bytes.to_string(D.Buf(len,t)),U32.to_nat(i)),U32.to_nat(n))
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(D.Buf(len,t),i,n),(D.Buf(len,t),w),Hub.slice_bridge(len,t,i,n)) :
    {Bytes.snd(_) == Bytes.from_string(want) : Bytes.Bytes}
  slice_from_text(i,n,len,t,limit,shape,bound,fits)

def text_window(+prefix: String,+tail: String,+i: Nat,+n: Nat,h: N.le(Nat.add(i,n),String.length(prefix))) ->
    {String.take(String.drop(prefix,i),n) == String.take(String.drop(prefix ++ tail,i),n) : String}:
  %Equal.sym(String,String.take(String.drop(prefix,i),n),Model.take_s(n,Lane.drop_s(i,prefix)),Slice.window_bridge(prefix,i,n)) :
    {_ == String.take(String.drop(prefix ++ tail,i),n) : String}
  %Equal.sym(String,String.take(String.drop(prefix ++ tail,i),n),Model.take_s(n,Lane.drop_s(i,prefix ++ tail)),Slice.window_bridge(prefix ++ tail,i,n)) :
    {Model.take_s(n,Lane.drop_s(i,prefix)) == _ : String}
  %Model.take_append_len(prefix,tail) :
    {Model.take_s(n,Lane.drop_s(i,_)) == Model.take_s(n,Lane.drop_s(i,prefix ++ tail)) : String}
  Slice.window_prefix(i,n,String.length(prefix),prefix ++ tail,h)

def append_window(+p: String,+q: String,+tail: String,+x: Nat,+y: Nat,
    joined: {q == p ++ tail : String}, room: N.le(Nat.add(x,y),String.length(p))) ->
    {String.take(String.drop(p,x),y) == String.take(String.drop(q,x),y) : String}:
  %Equal.sym(String,q,p ++ tail,joined) : {String.take(String.drop(p,x),y) == String.take(String.drop(_,x),y) : String}
  text_window(p,tail,x,y,room)

def equal_text(+s: String,+t: String,-left: Bytes.Bytes,-right: Bytes.Bytes,
    left_obs: {left == Bytes.from_string(s) : Bytes.Bytes},
    right_obs: {right == Bytes.from_string(t) : Bytes.Bytes},
    text: {s == t : String}) -> {left == right : Bytes.Bytes}:
  Equal.trans(Bytes.Bytes,left,Bytes.from_string(s),right,left_obs,
    Equal.trans(Bytes.Bytes,Bytes.from_string(s),Bytes.from_string(t),right,
      Equal.cong(String,Bytes.Bytes,rest => Bytes.from_string(rest),s,t,text),
      Equal.sym(Bytes.Bytes,right,Bytes.from_string(t),right_obs)))

def stable(+i: U32,+n: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    ca: {Local.canonical(Local.Bytes{old,Tree.reify(U32,a)}) == True{} : Bool},
    cb: {Local.canonical(Local.Bytes{len,Tree.reify(U32,b)}) == True{} : Bool},
    sa: N.lt(Nat.add(U32.to_nat(old),3n),limit), sb: N.lt(Nat.add(U32.to_nat(len),3n),limit), +fits: N.le(limit,L.pow2(32n)),
    joined: {Bytes.to_string(D.Buf(len,b)) == Bytes.to_string(D.Buf(old,a)) ++ tail : String},
    room: N.le(Nat.add(U32.to_nat(i),U32.to_nat(n)),String.length(Bytes.to_string(D.Buf(old,a))))) ->
    {Bytes.snd(Bytes.slice(D.Buf(old,a),i,n)) == Bytes.snd(Bytes.slice(D.Buf(len,b),i,n)) : Bytes.Bytes}:
  +p = Bytes.to_string(D.Buf(old,a))
  +q = Bytes.to_string(D.Buf(len,b))
  +x = U32.to_nat(i)
  +y = U32.to_nat(n)
  -left = Bytes.snd(Bytes.slice(D.Buf(old,a),i,n))
  -right = Bytes.snd(Bytes.slice(D.Buf(len,b),i,n))
  +s = String.take(String.drop(p,x),y)
  +t = String.take(String.drop(q,x),y)
  equal_text(s,t,left,right,copied(i,n,old,a,limit,ca,sa,fits),copied(i,n,len,b,limit,cb,sb,fits),
    append_window(p,q,tail,x,y,joined,room))

def slice_pair(+i: U32,+n: U32,+len: U32,+t: Tree.Tree<U32>) ->
    {Bytes.slice(D.Buf(len,t),i,n) == (D.Buf(len,t),Bytes.snd(Bytes.slice(D.Buf(len,t),i,n))) : Bytes.Bytes & Bytes.Bytes}:
  -b = D.Buf(len,t)
  -s = Bytes.slice(b,i,n)
  -w = D.Buf(Slice.slice_count(i,n,len),Slice.slice_tree(i,n,len,t))
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,s,(b,w),Hub.slice_bridge(len,t,i,n)) : {_ == (b,Bytes.snd(_)) : Bytes.Bytes & Bytes.Bytes}
  {==}
