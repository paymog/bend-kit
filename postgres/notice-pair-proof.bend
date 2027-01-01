import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as P
import ./cursor-compose-proof.bend as J
import ../lemmas/array.bend as Tree

def notices_loop(fuel: Nat,+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  +stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>,acc: List<&1,C.Notice>,stop: Bool,+code: U32) ->
  P.Related<List<&1,C.Notice>,la,a,ae,lb,b,be,
    C.notices(fuel,C.loop.pick(U32,C.Notice,stop,K.cur(la,a,i,ae,ok),code,acc)),
    C.notices(fuel,C.loop.pick(U32,C.Notice,stop,K.cur(lb,b,j,be,ok),code,acc))>:
  match fuel stop:
    case 0n True{}: J.same(List<&1,C.Notice>,la,a,i,ae,lb,b,j,be,ok,s,List.reverse(&1,C.Notice,acc),views)
    case 0n False{}: J.same(List<&1,C.Notice>,la,a,i,ae,lb,b,j,be,False{},s,List.reverse(&1,C.Notice,acc),views)
    case 1n+k True{}: J.same(List<&1,C.Notice>,la,a,i,ae,lb,b,j,be,ok,s,List.reverse(&1,C.Notice,acc),views)
    case 1n+ +k False{}:
      J.cstr(List<&1,C.Notice>,la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views,r => C.notices(k,C.notice.push(code,acc,r)),
        u => v => body => valid => m => w =>
          J.uint(List<&1,C.Notice>,la,a,u,ae,lb,b,v,be,valid,1,body,lim,stores,w,
            r => C.notices(k,C.notice.code(Con{C.Notice{code,m},acc},r)),
            u1 => v1 => body1 => ok1 => +next => w1 =>
              notices_loop(k,la,a,u1,ae,lb,b,v1,be,ok1,body1,lim,stores,w1,Con{C.Notice{code,m},acc},U32.is_eq(next,0),next)))

def notices_start(+f: Nat,+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  +stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<List<&1,C.Notice>,la,a,ae,lb,b,be,C.notices.start((K.cur(la,a,i,ae,ok),f)),C.notices.start((K.cur(lb,b,j,be,ok),f))>:
  J.uint(List<&1,C.Notice>,la,a,i,ae,lb,b,j,be,ok,1,s,lim,stores,views,r => C.notices(f,C.notice.code(Nil{},r)),
    u => v => body => valid => +code => w => notices_loop(f,la,a,u,ae,lb,b,v,be,valid,body,lim,stores,w,Nil{},U32.is_eq(code,0),code))

def notices(+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<List<&1,C.Notice>,la,a,ae,lb,b,be,C.notices.dec(K.cur(la,a,i,ae,ok)),C.notices.dec(K.cur(lb,b,j,be,ok))>:
  J.bind(Nat,List<&1,C.Notice>,la,a,ae,lb,b,be,C.left(K.cur(la,a,i,ae,ok)),C.left(K.cur(lb,b,j,be,ok)),C.notices.start,
    J.left(la,a,i,ae,lb,b,j,be,ok,s,views),u => v => body => valid => f => w => notices_start(f,la,a,u,ae,lb,b,v,be,valid,body,lim,stores,w))
