import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as P
import ./frame-next-proof.bend as Step
import ./frame-prefix-proof.bend as F
import ./stream-schedule.bend as S
import ../lemmas/array.bend as T
import ../bytes/append-proof.bend as A

def lift(-x: S.Trace,-y: S.Trace,-m: C.Back,e: {x == y : S.Trace}) -> {S.Decoded{m,x} == S.Decoded{m,y} : S.Trace}:
  %e : {S.Decoded{m,x} == S.Decoded{m,_} : S.Trace}
  {==}

def steps(+fuel: Nat,-a: C.Reader & C.Next,-b: C.Reader & C.Next,-x: C.Reader & C.Next,-y: C.Reader & C.Next,
  ea: {a == x : C.Reader & C.Next},eb: {b == y : C.Reader & C.Next},
  result: {S.drain_step(x,r => S.drain(fuel,r)) == S.drain_step(y,r => S.drain(fuel,r)) : S.Trace}) ->
  {S.drain_step(a,r => S.drain(fuel,r)) == S.drain_step(b,r => S.drain(fuel,r)) : S.Trace}:
  %Equal.sym(C.Reader & C.Next,a,x,ea) : {S.drain_step(_,r => S.drain(fuel,r)) == S.drain_step(b,r => S.drain(fuel,r)) : S.Trace}
  %Equal.sym(C.Reader & C.Next,b,y,eb) : {S.drain_step(x,r => S.drain(fuel,r)) == S.drain_step(_,r => S.drain(fuel,r)) : S.Trace}
  result

def Advance(-fuel: Nat,-la: U32,-a: T.Tree<U32>,-lb: U32,-b: T.Tree<U32>,-lim: Nat) -> Type:
  @+p: U32 -> @+q: U32 -> @+s: String -> K.Span<la,a,p,la,s> -> K.Span<lb,b,q,lb,s> -> P.Layout<la,a,lb,b,lim> ->
    {S.drain(fuel,Step.reader(la,a,p)) == S.drain(fuel,Step.reader(lb,b,q)) : S.Trace}

def agree_step(+fuel: Nat,+la: U32,+a: T.Tree<U32>,+p: U32,+lb: U32,+b: T.Tree<U32>,+q: U32,+lim: Nat,-ra: C.Reader & C.Next,-rb: C.Reader & C.Next,
  res: F.Prefix<la,a,p,lb,b,q,SNil{},ra,rb>,stores: P.Layout<la,a,lb,b,lim>,again: Advance(fuel,la,a,lb,b,lim)) ->
  {S.drain_step(ra,r => S.drain(fuel,r)) == S.drain_step(rb,r => S.drain(fuel,r)) : S.Trace}:
  match res:
    case F.Waiting{x,y}:
      steps(fuel,ra,rb,(Step.reader(la,a,p),C.Want{}),(Step.reader(lb,b,q),C.Want{}),x,y({==}),{==})
    case F.Failed{x,y}:
      steps(fuel,ra,rb,(Step.reader(la,a,p),C.Bad{}),(Step.reader(lb,b,q),C.Bad{}),x,y,{==})
    case F.Message{m,+i,+j,+rest,x,y,u,v}:
      -r = Step.reader(la,a,i)
      -s = Step.reader(lb,b,j)
      steps(fuel,ra,rb,(r,C.Got{m}),(s,C.Got{m}),x,y,
        lift(S.drain(fuel,r),S.drain(fuel,s),m,again(i,j,rest,u,F.transport(lb,b,j,rest ++ SNil{},rest,A.append_nil(rest),v),stores)))

def agree(fuel: Nat,+la: U32,+a: T.Tree<U32>,+p: U32,+lb: U32,+b: T.Tree<U32>,+q: U32,+s: String,+lim: Nat,
  +stores: P.Layout<la,a,lb,b,lim>,u: K.Span<la,a,p,la,s>,v: K.Span<lb,b,q,lb,s>) ->
  {S.drain(fuel,Step.reader(la,a,p)) == S.drain(fuel,Step.reader(lb,b,q)) : S.Trace}:
  match fuel:
    case 0n: {==}
    case 1n+ +f:
      agree_step(f,la,a,p,lb,b,q,lim,C.next(Step.reader(la,a,p)),C.next(Step.reader(lb,b,q)),
        F.extend(la,a,p,lb,b,q,s,SNil{},lim,stores,u,F.transport(lb,b,q,s,s ++ SNil{},Equal.sym(String,s ++ SNil{},s,A.append_nil(s)),v)),stores,
        +i => +j => +rest => x => y => env => agree(f,la,a,i,lb,b,j,rest,lim,env,x,y))
