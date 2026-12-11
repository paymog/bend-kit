import Base
import ../bytes/append-proof.bend as P
import ../bytes/b64rt-proof.bend as R
import ../http2/frame-header-proof.bend as H
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def at(+n: U32, +t: Tree.Tree<U32>, i: U32) -> B.Cursor:
  B.Cursor{H.buf(n,t),i,0,n}

def lower(+a: U32,+b: U32, h: N.le(U32.to_nat(a),U32.to_nat(b))) -> {U32.is_le(a,b) == True{} : Bool}:
  %Equal.sym(Bool,U32.is_le(a,b),Nat.is_le(U32.to_nat(a),U32.to_nat(b)),L.u32_is_le_nat(a,b)) : {_ == True{} : Bool}
  h

def fit(+n: U32, +i: U32, +w: U32, room: N.le(Nat.add(U32.to_nat(i),U32.to_nat(w)),U32.to_nat(n))) ->
  {B.Cursor.fits(n,i,0,n,w) == True{} : Bool}:
  %Equal.sym(Bool,U32.is_le(0,i),True{},lower(0,i,N.zero_le(U32.to_nat(i)))) : {Bool.and(Bool.and(_,U32.is_le(n,n)),B.fits(n,i,w)) == True{} : Bool}
  %Equal.sym(Bool,U32.is_le(n,n),True{},lower(n,n,N.le_refl(U32.to_nat(n)))) : {Bool.and(_,B.fits(n,i,w)) == True{} : Bool}
  H.fits(n,i,w,room)

def skip(+n: U32, +t: Tree.Tree<U32>, +i: U32, +w: U32, e: {B.Cursor.fits(n,i,0,n,w) == True{} : Bool}) ->
  {B.Cursor.skip(at(n,t,i),w) == (at(n,t,U32.add(i,w)),True{}) : B.Cursor & Bool}:
  %Equal.sym(Bool,B.Cursor.fits(n,i,0,n,w),True{},e) : {B.Cursor.seek.if(_,at(n,t,i),U32.add(i,w)) == (at(n,t,U32.add(i,w)),True{}) : B.Cursor & Bool}
  {==}

def u8(+n: U32, +t: Tree.Tree<U32>, +i: U32, +c: U32, e: {B.Cursor.fits(n,i,0,n,1) == True{} : Bool},
  h: {U32.is_lt(i,n) == True{} : Bool}, value: {P.peek(t,i) == c : U32}) ->
  {B.Cursor.u8(at(n,t,i)) == (at(n,t,U32.add(i,1)),Some{c}) : B.Cursor & Maybe<&2,U32>}:
  %Equal.sym(Bool,B.Cursor.fits(n,i,0,n,1),True{},e) : {B.Cursor.read.if(~U32,~B.get,_,at(n,t,i),1) == (at(n,t,U32.add(i,1)),Some{c}) : B.Cursor & Maybe<&2,U32>}
  %Equal.sym(B.Bytes & Maybe<&2,U32>,B.get(H.buf(n,t),i),(H.buf(n,t),Some{P.peek(t,i)}),H.get(n,t,i,h)) :
    {B.Cursor.read.done(~U32,i,0,n,1,_) == (at(n,t,U32.add(i,1)),Some{c}) : B.Cursor & Maybe<&2,U32>}
  Equal.cong(U32,B.Cursor & Maybe<&2,U32>,x => (at(n,t,U32.add(i,1)),Some{x}),P.peek(t,i),c,value)

def fold(s: String, +acc: U32) -> U32:
  match s:
    case SNil{}: acc
    case SCon{Chr{c}, tail}: fold(tail,U32.or(U32.shln(acc,8n),c))

def word(+pre: String, +rest: String, +t: Tree.Tree<U32>, +i: U32, +acc: U32, reads: P.Reads(pre ++ rest,t,i)) ->
  {R.ugo(String.length(pre),t,i,True{},acc,P.peek(t,i)) == fold(pre,acc) : U32}:
  match pre:
    case SNil{}: {==}
    case SCon{Chr{+c},+tail}:
      (head,rs) = reads
      +acc2 = U32.or(U32.shln(acc,8n),c)
      +i2 = U32.add(i,1)
      %Equal.sym(U32,P.peek(t,i),c,head) : {R.ugo(String.length(tail),t,i2,True{},U32.or(U32.shln(acc,8n),_),P.peek(t,i2)) == fold(tail,acc2) : U32}
      word(tail,rest,t,i2,acc2,rs)

def number(~read: B.Bytes -> @+j:U32 -> B.Bytes & Maybe<&2,U32>, +n: U32, +t: Tree.Tree<U32>, +i: U32, +w: U32,
  e: {B.Cursor.fits(n,i,0,n,w) == True{} : Bool}, +v: U32, value: {read(H.buf(n,t),i) == (H.buf(n,t),Some{v}) : B.Bytes & Maybe<&2,U32>}) ->
  {B.Cursor.read(~U32,~read,at(n,t,i),w) == (at(n,t,U32.add(i,w)),Some{v}) : B.Cursor & Maybe<&2,U32>}:
  %Equal.sym(Bool,B.Cursor.fits(n,i,0,n,w),True{},e) :
    {B.Cursor.read.if(~U32,~read,_,at(n,t,i),w) == (at(n,t,U32.add(i,w)),Some{v}) : B.Cursor & Maybe<&2,U32>}
  %Equal.sym(B.Bytes & Maybe<&2,U32>, read(H.buf(n,t),i),(H.buf(n,t),Some{v}),value) :
    {B.Cursor.read.done(~U32,i,0,n,w,_) == (at(n,t,U32.add(i,w)),Some{v}) : B.Cursor & Maybe<&2,U32>}
  {==}

def after(+pre: String,+rest: String,+t: Tree.Tree<U32>,+i: U32, reads: P.Reads(pre ++ rest,t,i)) -> P.Reads(rest,t,P.advance(String.length(pre),i)):
  match pre:
    case SNil{}: reads
    case SCon{Chr{h},+tail}:
      (head,rs) = reads
      after(tail,rest,t,U32.add(i,1),rs)
