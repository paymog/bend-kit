import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as P
import ./feed-proof.bend as Bytes
import ./feed-span-proof.bend as Fed
import ./frame-next-proof.bend as Step
import ./frame-prefix-proof.bend as F
import ./stream-schedule.bend as S
import ./stream-budget-proof.bend as B
import ./stream-drain-proof.bend as D
import ../bytes/append-proof.bend as A
import ../lemmas/array.bend as T

# One continuation theorem, valid after either a cursor advance or compaction.
def Again(+acts: S.Actions(),+lb: U32,+b: T.Tree<U32>,+lim: Nat) -> Type:
  @+fuel: Nat -> @+la: U32 -> @+a: T.Tree<U32> -> @+p: U32 -> @+q: U32 -> @+s: String ->
    K.Span<la,a,p,la,s> -> K.Span<lb,b,q,lb,s ++ S.future(acts)> -> P.Layout<la,a,lb,b,lim> -> B.Budget(la,S.future(acts),lim) ->
    {S.run(acts,fuel,Step.reader(la,a,p)) == S.drain(fuel,Step.reader(lb,b,q)) : S.Trace}

def pulled(+acts: S.Actions(),+fuel: Nat,-ra: C.Reader & C.Next,-rb: C.Reader & C.Next,-x: C.Reader & C.Next,-y: C.Reader & C.Next,
  ax: {ra == x : C.Reader & C.Next},by: {rb == y : C.Reader & C.Next},
  h: {S.pull(x,fuel,k => r => S.run(acts,k,r)) == S.drain_step(y,r => S.drain(fuel,r)) : S.Trace}) ->
  {S.pull(ra,fuel,k => r => S.run(acts,k,r)) == S.drain_step(rb,r => S.drain(fuel,r)) : S.Trace}:
  %Equal.sym(C.Reader & C.Next,ra,x,ax) : {S.pull(_,fuel,k => r => S.run(acts,k,r)) == S.drain_step(rb,r => S.drain(fuel,r)) : S.Trace}
  %Equal.sym(C.Reader & C.Next,rb,y,by) : {S.pull(x,fuel,k => r => S.run(acts,k,r)) == S.drain_step(_,r => S.drain(fuel,r)) : S.Trace}
  h

def pull_prefix(+acts: S.Actions(),+fuel: Nat,+la: U32,+a: T.Tree<U32>,+p: U32,+lb: U32,+b: T.Tree<U32>,+q: U32,+s: String,+lim: Nat,
  -ra: C.Reader & C.Next,-rb: C.Reader & C.Next,whole: {rb == C.next(Step.reader(lb,b,q)) : C.Reader & C.Next},res: F.Prefix<la,a,p,lb,b,q,S.future(acts),ra,rb>,
  u: K.Span<la,a,p,la,s>,v: K.Span<lb,b,q,lb,s ++ S.future(acts)>,stores: P.Layout<la,a,lb,b,lim>,budget: B.Budget(la,S.future(acts),lim),again: Again(acts,lb,b,lim)) ->
  {S.pull(ra,fuel,k => r => S.run(acts,k,r)) == S.drain_step(rb,r => S.drain(fuel,r)) : S.Trace}:
  match res:
    case F.Waiting{x,_}:
      %Equal.sym(C.Reader & C.Next,ra,(Step.reader(la,a,p),C.Want{}),x) : {S.pull(_,fuel,k => r => S.run(acts,k,r)) == S.drain_step(rb,r => S.drain(fuel,r)) : S.Trace}
      # Keep rb abstract until the original next result is restored.
      %Equal.sym(C.Reader & C.Next,rb,C.next(Step.reader(lb,b,q)),whole) : {S.run(acts,1n+fuel,Step.reader(la,a,p)) == S.drain_step(_,r => S.drain(fuel,r)) : S.Trace}
      again(1n+fuel,la,a,p,q,s,u,v,stores,budget)
    case F.Failed{x,y}:
      pulled(acts,fuel,ra,rb,(Step.reader(la,a,p),C.Bad{}),(Step.reader(lb,b,q),C.Bad{}),x,y,{==})
    case F.Message{m,+i,+j,+rest,x,y,u2,v2}:
      -l = Step.reader(la,a,i)
      -r = Step.reader(lb,b,j)
      pulled(acts,fuel,ra,rb,(l,C.Got{m}),(r,C.Got{m}),x,y,
        D.lift(S.run(acts,fuel,l),S.drain(fuel,r),m,again(fuel,la,a,i,j,rest,u2,v2,stores,budget)))

def pull_step(fuel: Nat,+acts: S.Actions(),+la: U32,+a: T.Tree<U32>,+p: U32,+lb: U32,+b: T.Tree<U32>,+q: U32,+s: String,+lim: Nat,
  +u: K.Span<la,a,p,la,s>,+v: K.Span<lb,b,q,lb,s ++ S.future(acts)>,+stores: P.Layout<la,a,lb,b,lim>,budget: B.Budget(la,S.future(acts),lim),again: Again(acts,lb,b,lim)) ->
  {S.run(S.Pull{} <> acts,fuel,Step.reader(la,a,p)) == S.drain(fuel,Step.reader(lb,b,q)) : S.Trace}:
  match fuel:
    case 0n: {==}
    case 1n+ +f: pull_prefix(acts,f,la,a,p,lb,b,q,s,lim,C.next(Step.reader(la,a,p)),C.next(Step.reader(lb,b,q)),{==},
      F.extend(la,a,p,lb,b,q,s,S.future(acts),lim,stores,u,v),u,v,stores,budget,again)

def fed(+acts: S.Actions(),+fuel: Nat,+la: U32,+a: T.Tree<U32>,+p: U32,+lb: U32,+b: T.Tree<U32>,+q: U32,+s: String,+lim: Nat,+n: U32,+t: T.Tree<U32>,
  +u: K.Span<la,a,p,la,s>,v: K.Span<lb,b,q,lb,s ++ (Bytes.octets(n,t) ++ S.future(acts))>,right: K.Store<lb,b,lim>,
  budget: B.Budget(la,Bytes.octets(n,t) ++ S.future(acts),lim),receipt: Fed.Fed<C.feed(Step.reader(la,a,p),K.bytes(n,t)),lim,s ++ Bytes.octets(n,t)>,
  again: Again(acts,lb,b,lim)) ->
  {S.run(S.Feed{n,t} <> acts,fuel,Step.reader(la,a,p)) == S.drain(fuel,Step.reader(lb,b,q)) : S.Trace}:
  Fed.Fed{+len,+o,eq,store,+view} = receipt
  +chunk = Bytes.octets(n,t)
  +rest = S.future(acts)
  +x = (s ++ chunk) ++ rest
  +y = s ++ (chunk ++ rest)
  %Equal.sym(C.Reader,C.feed(Step.reader(la,a,p),K.bytes(n,t)),Step.reader(len,o,0),eq) : {S.run(acts,fuel,_) == S.drain(fuel,Step.reader(lb,b,q)) : S.Trace}
  again(fuel,len,o,0,q,s ++ chunk,view,F.transport(lb,b,q,y,x,Equal.sym(String,x,y,A.append_assoc(s,chunk,rest)),v),
    P.Layout{store,right},B.feed_next(la,a,p,s,n,t,len,o,rest,lim,u,view,budget))

def feed_step(+acts: S.Actions(),+fuel: Nat,+la: U32,+a: T.Tree<U32>,+p: U32,+lb: U32,+b: T.Tree<U32>,+q: U32,+s: String,+lim: Nat,+n: U32,+t: T.Tree<U32>,
  +u: K.Span<la,a,p,la,s>,v: K.Span<lb,b,q,lb,s ++ (Bytes.octets(n,t) ++ S.future(acts))>,stores: P.Layout<la,a,lb,b,lim>,
  +budget: B.Budget(la,Bytes.octets(n,t) ++ S.future(acts),lim),canon: Bytes.Canon(n,t),again: Again(acts,lb,b,lim)) ->
  {S.run(S.Feed{n,t} <> acts,fuel,Step.reader(la,a,p)) == S.drain(fuel,Step.reader(lb,b,q)) : S.Trace}:
  P.Layout{left,right} = stores
  K.Store{old,_,cap} = left
  fed(acts,fuel,la,a,p,lb,b,q,s,lim,n,t,u,v,right,budget,
    Fed.feed(la,a,p,s,n,t,lim,old,canon,B.feed_room(U32.to_nat(la),n,t,S.future(acts),lim,budget),cap,u),again)

def agree(acts: S.Actions(),+fuel: Nat,+la: U32,+a: T.Tree<U32>,+p: U32,+lb: U32,+b: T.Tree<U32>,+q: U32,+s: String,+lim: Nat,
  u: K.Span<la,a,p,la,s>,v: K.Span<lb,b,q,lb,s ++ S.future(acts)>,stores: P.Layout<la,a,lb,b,lim>,budget: B.Budget(la,S.future(acts),lim),canon: B.Canon(acts)) ->
  {S.run(acts,fuel,Step.reader(la,a,p)) == S.drain(fuel,Step.reader(lb,b,q)) : S.Trace}:
  match acts:
    case Nil{}: D.agree(fuel,la,a,p,lb,b,q,s,lim,stores,u,F.transport(lb,b,q,s ++ SNil{},s,A.append_nil(s),v))
    case Con{S.Pull{},+rest}:
      pull_step(fuel,rest,la,a,p,lb,b,q,s,lim,u,v,stores,budget,
        +f => +n => +t => +i => +j => +text => x => y => env => room => agree(rest,f,n,t,i,lb,b,j,text,lim,x,y,env,room,canon))
    case Con{S.Feed{+n,+t},+rest}:
      (current,tail) = canon
      feed_step(rest,fuel,la,a,p,lb,b,q,s,lim,n,t,u,v,stores,budget,current,
        +f => +o => +tree => +i => +j => +text => x => y => env => room => agree(rest,f,o,tree,i,lb,b,j,text,lim,x,y,env,room,tail))
