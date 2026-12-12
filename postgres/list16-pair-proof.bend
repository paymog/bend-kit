import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as P
import ./cursor-compose-proof.bend as Join
import ../lemmas/array.bend as Tree

def Step(-A: Type,-item: C.Cur -> C.Cur & A) -> Type:
  @+la:U32 -> @+a:Tree.Tree<U32> -> @+i:U32 -> @+ae:U32 -> @+lb:U32 -> @+b:Tree.Tree<U32> -> @+j:U32 -> @+be:U32 -> @+ok:Bool -> @+s:String -> @+lim:Nat ->
  @+stores:P.Layout<la,a,lb,b,lim> -> P.Windows<la,a,i,ae,lb,b,j,be,s> ->
  P.Related<A,la,a,ae,lb,b,be,item(K.cur(la,a,i,ae,ok)),item(K.cur(lb,b,j,be,ok))>

def many(~A: Type,~item: C.Cur -> C.Cur & A,~step: Step(A,item),fuel: Nat,+la: U32,+a: Tree.Tree<U32>,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+be: U32,+lim: Nat,
  +stores: P.Layout<la,a,lb,b,lim>,acc: List<&1,A>,-ra: C.Cur & A,-rb: C.Cur & A,r: P.Related<A,la,a,ae,lb,b,be,ra,rb>) ->
  P.Related<List<&1,A>,la,a,ae,lb,b,be,C.many(~A,~item,fuel,ra,acc),C.many(~A,~item,fuel,rb,acc)>:
  match fuel:
    case 0n:
      Join.bind(A,List<&1,A>,la,a,ae,lb,b,be,ra,rb,v => C.many(~A,~item,0n,v,acc),r,
        i => j => s => ok => x => views => Join.same(List<&1,A>,la,a,i,ae,lb,b,j,be,ok,s,List.reverse(&1,A,Con{x,acc}),views))
    case 1n+ +n:
      Join.bind(A,List<&1,A>,la,a,ae,lb,b,be,ra,rb,v => C.many(~A,~item,1n+n,v,acc),r,
        i => j => s => ok => x => views => many(~A,~item,~step,n,la,a,ae,lb,b,be,lim,stores,Con{x,acc},
          item(K.cur(la,a,i,ae,ok)),item(K.cur(lb,b,j,be,ok)),step(la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views)))

def at(~A: Type,~item: C.Cur -> C.Cur & A,~step: Step(A,item),zero: Bool,+n: U32,+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  +stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<List<&1,A>,la,a,ae,lb,b,be,C.n16.go(~A,~item,zero,n,K.cur(la,a,i,ae,ok)),C.n16.go(~A,~item,zero,n,K.cur(lb,b,j,be,ok))>:
  match zero:
    case True{}: Join.same(List<&1,A>,la,a,i,ae,lb,b,j,be,ok,s,Nil{},views)
    case False{}:
      many(~A,~item,~step,U32.to_nat(U32.sub(n,1)),la,a,ae,lb,b,be,lim,stores,Nil{},
        item(K.cur(la,a,i,ae,ok)),item(K.cur(lb,b,j,be,ok)),step(la,a,i,ae,lb,b,j,be,ok,s,lim,stores,views))

def list16(~A: Type,~item: C.Cur -> C.Cur & A,~step: Step(A,item),+la: U32,+a: Tree.Tree<U32>,+i: U32,+ae: U32,+lb: U32,+b: Tree.Tree<U32>,+j: U32,+be: U32,+ok: Bool,+s: String,+lim: Nat,
  +stores: P.Layout<la,a,lb,b,lim>,views: P.Windows<la,a,i,ae,lb,b,j,be,s>) ->
  P.Related<List<&1,A>,la,a,ae,lb,b,be,C.list16(~A,~item,K.cur(la,a,i,ae,ok)),C.list16(~A,~item,K.cur(lb,b,j,be,ok))>:
  Join.bind(U32,List<&1,A>,la,a,ae,lb,b,be,C.uint(K.cur(la,a,i,ae,ok),2),C.uint(K.cur(lb,b,j,be,ok),2),r => C.n16.dec(~A,~item,r),
    P.uint(la,a,i,ae,lb,b,j,be,ok,2,s,lim,stores,views),
    u => v => body => valid => +n => proof => at(~A,~item,~step,U32.is_eq(n,0),n,la,a,u,ae,lb,b,v,be,valid,body,lim,stores,proof))
