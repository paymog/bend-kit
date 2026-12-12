import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-shift-proof.bend as Shift
import ./cut-proof.bend as Cut
import ./uint-proof.bend as Uint
import ./feed-proof.bend as F
import ./window-proof.bend as W
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

type Layout<-la: U32,-a: Tree.Tree<U32>,-lb: U32,-b: Tree.Tree<U32>,-lim: Nat> is Data:
  Layout{a_store: K.Store<la,a,lim>, b_store: K.Store<lb,b,lim>}

type Windows<-la: U32,-a: Tree.Tree<U32>,-i: U32,-ae: U32,-lb: U32,-b: Tree.Tree<U32>,-j: U32,-be: U32,-s: String> is Data:
  Windows{a_span: K.Span<la,a,i,ae,s>, b_span: K.Span<lb,b,j,be,s>}

type Related<-A: Type,-la: U32,-a: Tree.Tree<U32>,-ae: U32,-lb: U32,-b: Tree.Tree<U32>,-be: U32,-left: C.Cur & A,-right: C.Cur & A> is Type:
  Related{ai: U32, bi: U32, rest: String, ok: Bool, item: A,
    left_out: {left == (K.cur(la,a,ai,ae,ok),item) : C.Cur & A},
    right_out: {right == (K.cur(lb,b,bi,be,ok),item) : C.Cur & A},
    windows: Windows<la,a,ai,ae,lb,b,bi,be,rest>}

def at_fits(+la: U32,+a: Tree.Tree<U32>,+i: U32,+end: U32,+s: String,+n: U32,span: K.Span<la,a,i,end,s>,e: {Nat.is_le(U32.to_nat(n),String.length(s)) == False{} : Bool}) ->
  {Bytes.fits(end,i,n) == False{} : Bool}:
  K.Span{edge,_,_} = span
  Equal.trans(Bool,Bytes.fits(end,i,n),Nat.is_le(U32.to_nat(n),String.length(s)),False{},K.span_fits(i,end,n,String.length(s),edge),e)

def uint_at(fits: Bool,+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+n: U32,+s: String,+lim: Nat,
  stores: Layout<la,a,lb,b,lim>,+views: Windows<la,a,i,ae,lb,b,j,be,s>,+e: {Nat.is_le(U32.to_nat(n),String.length(s)) == fits : Bool}) ->
  Related<U32,la,a,ae,lb,b,be,C.uint(K.cur(la,a,i,ae,ok),n),C.uint(K.cur(lb,b,j,be,ok),n)>:
  match fits:
    case True{}:
      Layout{sa,sb} = stores
      Windows{+va,+vb} = views
      +num = U32.to_nat(n)
      +body = String.drop(s,num)
      Related{U32.add(i,n),U32.add(j,n),body,ok,Uint.word(String.take(s,num),0),
        K.uint(la,a,i,ae,ok,n,s,lim,sa,va,e),K.uint(lb,b,j,be,ok,n,s,lim,sb,vb,e),
        Windows{Shift.shift(la,a,i,ae,s,n,va,e),Shift.shift(lb,b,j,be,s,n,vb,e)}}
    case False{}:
      Windows{+va,+vb} = views
      Related{i,j,s,False{},0,K.uint_fail(la,a,i,ae,ok,n,at_fits(la,a,i,ae,s,n,va,e)),K.uint_fail(lb,b,j,be,ok,n,at_fits(lb,b,j,be,s,n,vb,e)),views}

def uint(+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+n: U32,+s: String,+lim: Nat,
  stores: Layout<la,a,lb,b,lim>,views: Windows<la,a,i,ae,lb,b,j,be,s>) ->
  Related<U32,la,a,ae,lb,b,be,C.uint(K.cur(la,a,i,ae,ok),n),C.uint(K.cur(lb,b,j,be,ok),n)>:
  uint_at(Nat.is_le(U32.to_nat(n),String.length(s)),la,a,i,ae,lb,b,j,be,ok,n,s,lim,stores,views,{==})

def read_prefix(+la: U32,+a: Tree.Tree<U32>,+i: U32,+end: U32,+s: String,+n: Nat,span: K.Span<la,a,i,end,s>,h: N.le(n,String.length(s))) ->
  {W.after(F.octets(la,a),i,n) == String.take(s,n) : String}:
  K.Span{_,_,contents} = span
  K.prefix(F.octets(la,a),i,s,n,contents,h)

def uniform_item(-A: Type,-out: C.Cur & A,-c: C.Cur,-x: A,-y: A,same: {x == y : A},e: {out == (c,y) : C.Cur & A}) ->
  {out == (c,x) : C.Cur & A}:
  %Equal.sym(A,x,y,same) : {out == (c,_) : C.Cur & A}
  e

def take_at(fits: Bool,+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+n: U32,+s: String,+lim: Nat,
  stores: Layout<la,a,lb,b,lim>,+views: Windows<la,a,i,ae,lb,b,j,be,s>,+e: {Nat.is_le(U32.to_nat(n),String.length(s)) == fits : Bool}) ->
  Related<Bytes.Bytes,la,a,ae,lb,b,be,C.take(K.cur(la,a,i,ae,ok),n),C.take(K.cur(lb,b,j,be,ok),n)>:
  match fits:
    case True{}:
      Layout{sa,sb} = stores
      Windows{+va,+vb} = views
      +num = U32.to_nat(n)
      +body = String.drop(s,num)
      +av = W.after(F.octets(la,a),i,num)
      +bv = W.after(F.octets(lb,b),j,num)
      +prefix = String.take(s,num)
      +text = Equal.trans(String,av,prefix,bv,read_prefix(la,a,i,ae,s,num,va,e),Equal.sym(String,bv,prefix,read_prefix(lb,b,j,be,s,num,vb,e)))
      Related{U32.add(i,n),U32.add(j,n),body,ok,K.bytes(Cut.count(la,i,n),Cut.tree(la,a,i,n)),Cut.take(la,a,i,ae,ok,n,s,va,e),
        uniform_item(Bytes.Bytes,C.take(K.cur(lb,b,j,be,ok),n),K.cur(lb,b,U32.add(j,n),be,ok),
          K.bytes(Cut.count(la,i,n),Cut.tree(la,a,i,n)),K.bytes(Cut.count(lb,j,n),Cut.tree(lb,b,j,n)),
          Cut.same_slice(la,a,i,n,lb,b,j,n,lim,sa,sb,text),Cut.take(lb,b,j,be,ok,n,s,vb,e)),
        Windows{Shift.shift(la,a,i,ae,s,n,va,e),Shift.shift(lb,b,j,be,s,n,vb,e)}}
    case False{}:
      Windows{+va,+vb} = views
      Related{i,j,s,False{},Bytes.new(0),Cut.take_fail(la,a,i,ae,ok,n,at_fits(la,a,i,ae,s,n,va,e)),Cut.take_fail(lb,b,j,be,ok,n,at_fits(lb,b,j,be,s,n,vb,e)),views}

def take(+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+n: U32,+s: String,+lim: Nat,
  stores: Layout<la,a,lb,b,lim>,views: Windows<la,a,i,ae,lb,b,j,be,s>) ->
  Related<Bytes.Bytes,la,a,ae,lb,b,be,C.take(K.cur(la,a,i,ae,ok),n),C.take(K.cur(lb,b,j,be,ok),n)>:
  take_at(Nat.is_le(U32.to_nat(n),String.length(s)),la,a,i,ae,lb,b,j,be,ok,n,s,lim,stores,views,{==})
