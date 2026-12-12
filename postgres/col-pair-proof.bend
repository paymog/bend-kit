import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as P
import ./cursor-compose-proof.bend as Join
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def some(+la: U32,+a: Tree.Tree<U32>,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+be: U32,
  -ra: C.Cur & Bytes.Bytes,-rb: C.Cur & Bytes.Bytes,r: P.Related<Bytes.Bytes,la,a,ae,lb,b,be,ra,rb>) ->
  P.Related<Maybe<&1,Bytes.Bytes>,la,a,ae,lb,b,be,C.col.some(ra),C.col.some(rb)>:
  Join.bind(Bytes.Bytes,Maybe<&1,Bytes.Bytes>,la,a,ae,lb,b,be,ra,rb,C.col.some,r,
    i => j => s => ok => x => views => Join.same(Maybe<&1,Bytes.Bytes>,la,a,i,ae,lb,b,j,be,ok,s,Some{x},views))

def at(null: Bool,+len: U32,+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<Maybe<&1,Bytes.Bytes>,la,a,ae,lb,b,be,C.col.of(null,len,K.cur(la,a,i,ae,ok)),C.col.of(null,len,K.cur(lb,b,j,be,ok))>:
  match null:
    case True{}: Join.same(Maybe<&1,Bytes.Bytes>,la,a,i,ae,lb,b,j,be,ok,s,None{},views)
    case False{}: some(la,a,ae,lb,b,be,C.take(K.cur(la,a,i,ae,ok),len),C.take(K.cur(lb,b,j,be,ok),len),
      P.take(la,a,i,ae,lb,b,j,be,ok,len,s,lim,stores,views))

def decode(+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  +stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<Maybe<&1,Bytes.Bytes>,la,a,ae,lb,b,be,C.col(K.cur(la,a,i,ae,ok)),C.col(K.cur(lb,b,j,be,ok))>:
  Join.bind(U32,Maybe<&1,Bytes.Bytes>,la,a,ae,lb,b,be,C.uint(K.cur(la,a,i,ae,ok),4),C.uint(K.cur(lb,b,j,be,ok),4),C.col.len,
    P.uint(la,a,i,ae,lb,b,j,be,ok,4,s,lim,stores,views),
    u => v => body => valid => +n => proof => at(U32.is_eq(n,4294967295),n,la,a,u,ae,lb,b,v,be,valid,body,lim,stores,proof))
