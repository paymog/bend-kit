import Base
import ./list-view-proof.bend as V
import ./f32array.bend as F
import ./codec-model.bend as C
import ./trace-layout.bend as Trace
import ./list-build-proof.bend as Build
import ../lemmas/perfect.bend as P

def left(~A: Data,~f: A -> F32 -> A,xs: List<&2,F32>,acc: A) -> A:
  match xs:
    case Nil{}: acc
    case Con{x,t}: left(~A,~f,t,f(acc,x))

def prefix(~A: Data,~f: A -> F32 -> A,+src: V.Source,n: Nat,acc: A) -> A:
  match n:
    case 0n: acc
    case 1n++p: f(prefix(~A,~f,src,p,acc),V.observe(src,p))

def gather(~A: Data,~f: A -> F32 -> A,+src: V.Source,n: Nat,+acc: A,+tail: List<&2,F32>) ->
  {left(~A,~f,V.gather(src,n,tail),acc) == left(~A,~f,tail,prefix(~A,~f,src,n,acc)) : A}:
  match n:
    case 0n: {==}
    case 1n++p: gather(~A,~f,src,p,acc,V.observe(src,p) <> tail)

def lane_at_parts(+xs: List<&2,F.Cell>,+i: U32,+j: U32,+word: U32,
  eqs: {i == (word >> 3n : U32) : U32} & {j == (word .&. 7 : U32) : U32}) ->
  {C.peek(xs,word) == F.lane(P.nth(F.Cell,F.zero(),xs,U32.to_nat(i)),j) : F32}:
  (ei,ej) = eqs
  %ei : {F.lane(P.nth(F.Cell,F.zero(),xs,U32.to_nat(_)),(word .&. 7 : U32)) == F.lane(P.nth(F.Cell,F.zero(),xs,U32.to_nat(i)),j) : F32}
  %ej : {F.lane(P.nth(F.Cell,F.zero(),xs,U32.to_nat(i)),_) == F.lane(P.nth(F.Cell,F.zero(),xs,U32.to_nat(i)),j) : F32}
  {==}

def lane_at(+xs: List<&2,F.Cell>,+i: U32,+j: U32,+word: U32,
  pos: {U32.to_nat(word) == Nat.add(Nat.mul(8n,U32.to_nat(i)),U32.to_nat(j)) : Nat},hj: P.lt(U32.to_nat(j),8n)) ->
  {C.peek(xs,word) == F.lane(P.nth(F.Cell,F.zero(),xs,U32.to_nat(i)),j) : F32}:
  lane_at_parts(xs,i,j,word,Trace.source_coordinate(i,j,word,pos,hj))

def observe_lane(+xs: List<&2,F.Cell>,+len: U32,+i: U32,+j: U32,+p: Nat,
  pos: {p == Nat.add(Nat.mul(8n,U32.to_nat(i)),U32.to_nat(j)) : Nat},
  hi: P.lt(p,U32.to_nat(len)),hj: P.lt(U32.to_nat(j),8n)) ->
  {V.observe(V.Packed{xs},p) == F.lane(P.nth(F.Cell,F.zero(),xs,U32.to_nat(i)),j) : F32}:
  +word = U32.from_nat(p)
  +at = Nat.add(Nat.mul(8n,U32.to_nat(i)),U32.to_nat(j))
  lane_at(xs,i,j,word,Equal.trans(Nat,U32.to_nat(word),p,at,Build.address(p,len,hi),pos),hj)

def scan(~A: Data,~f: A -> F32 -> A,+src: V.Source,n: Nat,+i: Nat,acc: A) -> A:
  match n:
    case 0n: acc
    case 1n++p: scan(~A,~f,src,p,1n+i,f(acc,V.observe(src,i)))

def sum_succ(+i: Nat,+n: Nat) -> {Nat.add(1n+i,n) == Nat.add(i,1n+n) : Nat}:
  P.add_succ(i,n)

def scan_last(~A: Data,~f: A -> F32 -> A,+src: V.Source,n: Nat,+i: Nat,+acc: A) ->
  {scan(~A,~f,src,1n+n,i,acc) == f(scan(~A,~f,src,n,i,acc),V.observe(src,Nat.add(i,n))) : A}:
  match n:
    case 0n:
      %P.add_zero(i) :
        {f(acc,V.observe(src,i)) == f(acc,V.observe(src,_)) : A}
      {==}
    case 1n++p:
      +next = f(acc,V.observe(src,i))
      %sum_succ(i,p) : {scan(~A,~f,src,1n+p,1n+i,next) == f(scan(~A,~f,src,p,1n+i,next),V.observe(src,_)) : A}
      scan_last(~A,~f,src,p,1n+i,next)

def scan_prefix(~A: Data,~f: A -> F32 -> A,+src: V.Source,n: Nat,+acc: A) ->
  {scan(~A,~f,src,n,0n,acc) == prefix(~A,~f,src,n,acc) : A}:
  match n:
    case 0n: {==}
    case 1n++p:
      Equal.trans(A,scan(~A,~f,src,1n+p,0n,acc),f(scan(~A,~f,src,p,0n,acc),V.observe(src,p)),prefix(~A,~f,src,1n+p,acc),
        scan_last(~A,~f,src,p,0n,acc),
        Equal.cong(A,A,x => f(x,V.observe(src,p)),scan(~A,~f,src,p,0n,acc),prefix(~A,~f,src,p,acc),scan_prefix(~A,~f,src,p,acc)))

def scan_join(~A: Data,~f: A -> F32 -> A,+src: V.Source,n: Nat,+m: Nat,+i: Nat,+acc: A) ->
  {scan(~A,~f,src,Nat.add(n,m),i,acc) == scan(~A,~f,src,m,Nat.add(i,n),scan(~A,~f,src,n,i,acc)) : A}:
  match n:
    case 0n:
      %P.add_zero(i) : {scan(~A,~f,src,m,i,acc) == scan(~A,~f,src,m,_,acc) : A}
      {==}
    case 1n++p:
      +next = f(acc,V.observe(src,i))
      %sum_succ(i,p) : {scan(~A,~f,src,Nat.add(p,m),1n+i,next) == scan(~A,~f,src,m,_,scan(~A,~f,src,p,1n+i,next)) : A}
      scan_join(~A,~f,src,p,m,1n+i,next)