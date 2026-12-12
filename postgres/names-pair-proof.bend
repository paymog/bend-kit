import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as P
import ./cursor-compose-proof.bend as J
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def on_length(+fuel: Nat,+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,
  -acc: List<&1,Bytes.Bytes>,r: Bytes.Bytes & U32,
  go: @stop:Bool -> @m:Bytes.Bytes -> P.Related<List<&1,Bytes.Bytes>,la,a,ae,lb,b,be,
    C.strs(fuel,C.loop.pick(Bytes.Bytes,Bytes.Bytes,stop,K.cur(la,a,i,ae,ok),m,acc)),
    C.strs(fuel,C.loop.pick(Bytes.Bytes,Bytes.Bytes,stop,K.cur(lb,b,j,be,ok),m,acc))>) ->
  P.Related<List<&1,Bytes.Bytes>,la,a,ae,lb,b,be,C.strs(fuel,C.strs.len(K.cur(la,a,i,ae,ok),acc,r)),C.strs(fuel,C.strs.len(K.cur(lb,b,j,be,ok),acc,r))>:
  (m,+n) = r
  go(U32.is_eq(n,0),m)

def names_loop(fuel: Nat,+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  +stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>,acc: List<&1,Bytes.Bytes>,stop: Bool,value: Bytes.Bytes) ->
  P.Related<List<&1,Bytes.Bytes>,la,a,ae,lb,b,be,
    C.strs(fuel,C.loop.pick(Bytes.Bytes,Bytes.Bytes,stop,K.cur(la,a,i,ae,ok),value,acc)),
    C.strs(fuel,C.loop.pick(Bytes.Bytes,Bytes.Bytes,stop,K.cur(lb,b,j,be,ok),value,acc))>:
  match fuel stop:
    case 0n True{}: J.same(List<&1,Bytes.Bytes>,la,a,i,ae,lb,b,j,be,ok,s,List.reverse(&1,Bytes.Bytes,acc),views)
    case 0n False{}: J.same(List<&1,Bytes.Bytes>,la,a,i,ae,lb,b,j,be,False{},s,List.reverse(&1,Bytes.Bytes,acc),views)
    case 1n+k True{}: J.same(List<&1,Bytes.Bytes>,la,a,i,ae,lb,b,j,be,ok,s,List.reverse(&1,Bytes.Bytes,acc),views)
    case 1n+ +k False{}:
      J.cstr(List<&1,Bytes.Bytes>,la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views,r => C.strs(k,C.strs.read(Con{value,acc},r)),
        +u => +v => body => +valid => m => w => on_length(k,la,a,u,ae,lb,b,v,be,valid,Con{value,acc},Bytes.length(m),
          stop1 => m1 => names_loop(k,la,a,u,ae,lb,b,v,be,valid,body,lim,stores,w,Con{value,acc},stop1,m1)))

def names_len(fuel: Nat,+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>,acc: List<&1,Bytes.Bytes>,r: Bytes.Bytes & U32) ->
  P.Related<List<&1,Bytes.Bytes>,la,a,ae,lb,b,be,
    C.strs(fuel,C.strs.len(K.cur(la,a,i,ae,ok),acc,r)),C.strs(fuel,C.strs.len(K.cur(lb,b,j,be,ok),acc,r))>:
  (m,+n) = r
  names_loop(fuel,la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views,acc,U32.is_eq(n,0),m)

def names_start(+f: Nat,+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  +stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<List<&1,Bytes.Bytes>,la,a,ae,lb,b,be,C.strs.start((K.cur(la,a,i,ae,ok),f)),C.strs.start((K.cur(lb,b,j,be,ok),f))>:
  J.cstr(List<&1,Bytes.Bytes>,la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views,r => C.strs(f,C.strs.read(Nil{},r)),
    u => v => body => valid => m => w => names_len(f,la,a,u,ae,lb,b,v,be,valid,body,lim,stores,w,Nil{},Bytes.length(m)))

def names(+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<List<&1,Bytes.Bytes>,la,a,ae,lb,b,be,C.names.dec(K.cur(la,a,i,ae,ok)),C.names.dec(K.cur(lb,b,j,be,ok))>:
  J.bind(Nat,List<&1,Bytes.Bytes>,la,a,ae,lb,b,be,C.left(K.cur(la,a,i,ae,ok)),C.left(K.cur(lb,b,j,be,ok)),C.strs.start,
    J.left(la,a,i,ae,lb,b,j,be,ok,s,views),u => v => body => valid => f => w => names_start(f,la,a,u,ae,lb,b,v,be,valid,body,lim,stores,w))
