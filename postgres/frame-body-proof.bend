import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as P
import ./back-window-proof.bend as B
import ../lemmas/array.bend as Tree

def finish_one(+len: U32,+t: Tree.Tree<U32>,+i: U32,+end: U32,+pos: U32,+s: String,+ok: Bool,-m: C.Back,-r: C.Cur & C.Back,
  value: {r == (K.cur(len,t,i,end,ok),m) : C.Cur & C.Back},view: K.Span<len,t,i,end,s>) ->
  {C.next.body(pos,r) == C.next.done(Bool.and(ok,Nat.is_eq(0n,String.length(s))),pos,end,K.bytes(len,t),m) : C.Reader & C.Next}:
  %Equal.sym(C.Cur & C.Back,r,(K.cur(len,t,i,end,ok),m),value) : {C.next.body(pos,_) == C.next.done(Bool.and(ok,Nat.is_eq(0n,String.length(s))),pos,end,K.bytes(len,t),m) : C.Reader & C.Next}
  %Equal.sym(Bool,U32.is_eq(i,end),Nat.is_eq(0n,String.length(s)),B.empty_window(len,t,i,end,s,view)) :
    {C.next.done(Bool.and(ok,_),pos,end,K.bytes(len,t),m) == C.next.done(Bool.and(ok,Nat.is_eq(0n,String.length(s))),pos,end,K.bytes(len,t),m) : C.Reader & C.Next}
  {==}

type Receipt<-la: U32,-a: Tree.Tree<U32>,-p: U32,-ae: U32,-lb: U32,-b: Tree.Tree<U32>,-q: U32,-be: U32,-left: C.Reader & C.Next,-right: C.Reader & C.Next> is Type:
  Receipt{ok: Bool,m: C.Back,left_out: {left == C.next.done(ok,p,ae,K.bytes(la,a),m) : C.Reader & C.Next},
    right_out: {right == C.next.done(ok,q,be,K.bytes(lb,b),m) : C.Reader & C.Next}}

def finish_pair(+la: U32,+a: Tree.Tree<U32>,+p: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+q: U32,+be: U32,-ra: C.Cur & C.Back,-rb: C.Cur & C.Back,
  related: P.Related<C.Back,la,a,ae,lb,b,be,ra,rb>) -> Receipt<la,a,p,ae,lb,b,q,be,C.next.body(p,ra),C.next.body(q,rb)>:
  P.Related{i,j,+s,+ok,m,ea,eb,views} = related
  P.Windows{va,vb} = views
  Receipt{Bool.and(ok,Nat.is_eq(0n,String.length(s))),m,
    finish_one(la,a,i,ae,p,s,ok,m,ra,ea,va),finish_one(lb,b,j,be,q,s,ok,m,rb,eb,vb)}

def decode(+tag: U32,+la: U32,+a: Tree.Tree<U32>,+p: U32,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+q: U32,+j: U32,+be: U32,+s: String,+lim: Nat,
  stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  Receipt<la,a,p,ae,lb,b,q,be,C.next.body(p,C.back(tag,K.cur(la,a,i,ae,True{}))),C.next.body(q,C.back(tag,K.cur(lb,b,j,be,True{})))>:
  finish_pair(la,a,p,ae,lb,b,q,be,C.back(tag,K.cur(la,a,i,ae,True{})),C.back(tag,K.cur(lb,b,j,be,True{})),
    B.back(tag,la,a,i,ae,lb,b,j,be,True{},s,lim,stores,views))
