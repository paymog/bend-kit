import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./feed-proof.bend as F
import ./window-proof.bend as W
import ./take-proof.bend as Take
import ../bytes/hub-proof.bend as Hub
import ../bytes/slice-proof.bend as S
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def count(+len: U32,+i: U32,+n: U32) -> U32: S.slice_count(i,n,len)
def tree(+len: U32,+t: Tree.Tree<U32>,+i: U32,+n: U32) -> Tree.Tree<U32>: S.slice_tree(i,n,len,t)

def slice_store(+len: U32,+t: Tree.Tree<U32>,+i: U32,+n: U32,+lim: Nat,store: K.Store<len,t,lim>) -> K.Store<count(len,i,n),tree(len,t,i,n),lim>:
  K.Store{canon,+bound,+cap} = store
  +m = U32.to_nat(count(len,i,n))
  +q = U32.to_nat(len)
  +fit = N.lt_of_le_of_lt(Nat.add(m,3n),Nat.add(q,3n),lim,N.add_le_add_right(m,q,3n,F.dropped(n,i,len)),bound)
  K.Store{S.slice_canonical.tree(len,t,i,n,canon,lim,bound,cap),fit,cap}

def slice_view(+len: U32,+t: Tree.Tree<U32>,+i: U32,+n: U32,+lim: Nat,store: K.Store<len,t,lim>) ->
  {F.octets(count(len,i,n),tree(len,t,i,n)) == W.after(F.octets(len,t),i,U32.to_nat(n)) : String}:
  K.Store{canon,bound,cap} = store
  Hub.slice.string(len,t,i,n,canon,lim,bound,cap)

def same_store(+la: U32,+a: Tree.Tree<U32>,+lb: U32,+b: Tree.Tree<U32>,+lim: Nat,sa: K.Store<la,a,lim>,sb: K.Store<lb,b,lim>,
  e: {F.octets(la,a) == F.octets(lb,b) : String}) -> {K.bytes(la,a) == K.bytes(lb,b) : Bytes.Bytes}:
  K.Store{ca,ba,cap} = sa
  K.Store{cb,bb,_} = sb
  W.ext(la,a,lb,b,lim,ca,cb,ba,bb,cap,e)

def same_slice(+la: U32,+a: Tree.Tree<U32>,+i: U32,+na: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+nb: U32,+lim: Nat,
  +sa: K.Store<la,a,lim>,+sb: K.Store<lb,b,lim>,e: {W.after(F.octets(la,a),i,U32.to_nat(na)) == W.after(F.octets(lb,b),j,U32.to_nat(nb)) : String}) ->
  {K.bytes(count(la,i,na),tree(la,a,i,na)) == K.bytes(count(lb,j,nb),tree(lb,b,j,nb)) : Bytes.Bytes}:
  +x = count(la,i,na)
  +y = count(lb,j,nb)
  +at = tree(la,a,i,na)
  +bt = tree(lb,b,j,nb)
  +left = W.after(F.octets(la,a),i,U32.to_nat(na))
  +right = W.after(F.octets(lb,b),j,U32.to_nat(nb))
  same_store(x,at,y,bt,lim,slice_store(la,a,i,na,lim,sa),slice_store(lb,b,j,nb,lim,sb),
    Equal.trans(String,F.octets(x,at),left,F.octets(y,bt),slice_view(la,a,i,na,lim,sa),
      Equal.trans(String,left,right,F.octets(y,bt),e,Equal.sym(String,F.octets(y,bt),right,slice_view(lb,b,j,nb,lim,sb)))))

def take_fail(+len: U32,+t: Tree.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+n: U32,fail: {Bytes.fits(end,i,n) == False{} : Bool}) ->
  {C.take(K.cur(len,t,i,end,ok),n) == (K.cur(len,t,i,end,False{}),Bytes.new(0)) : C.Cur & Bytes.Bytes}:
  %Equal.sym(Bool,Bytes.fits(end,i,n),False{},fail) : {C.take.at(_,K.bytes(len,t),i,n,end,ok) == (K.cur(len,t,i,end,False{}),Bytes.new(0)) : C.Cur & Bytes.Bytes}
  {==}

def take(+len: U32,+t: Tree.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+n: U32,+s: String,span: K.Span<len,t,i,end,s>,fit: N.le(U32.to_nat(n),String.length(s))) ->
  {C.take(K.cur(len,t,i,end,ok),n) == (K.cur(len,t,U32.add(i,n),end,ok),K.bytes(count(len,i,n),tree(len,t,i,n))) : C.Cur & Bytes.Bytes}:
  K.Span{edge,_,_} = span
  Take.take(t,len,i,end,n,ok,Equal.trans(Bool,Bytes.fits(end,i,n),Nat.is_le(U32.to_nat(n),String.length(s)),True{},K.span_fits(i,end,n,String.length(s),edge),fit))
