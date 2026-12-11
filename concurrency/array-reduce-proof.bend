import Base
import ./concurrency.bend as C
import ./list-reduce-proof.bend as R

def Rest(~A: Data,~f: A -> A -> A,-a: Array<A>,-x: A) -> Type:
  @acc: A -> @-tail: List<A> -> {C.fold(~A,~f,Array.to_list.go(~A,a,tail),acc) == C.fold(~A,~f,tail,f(acc,x)) : A}

def Reduced(~A: Data,~f: A -> A -> A,-a: Array<A>,-d: Nat) -> Type:
  &x: A -> {C.par_reduce.array.go(~A,~f,a,d) == x : A} & Rest(~A,~f,a,x)

def value.node(~A: Data,~f: A -> A -> A,~assoc: R.Assoc(~A,~f),-l: Array<A>,-r: Array<A>,+x: A,+y: A,
  left: Rest(~A,~f,l,x),right: Rest(~A,~f,r,y),+acc: A,-tail: List<A>) ->
  {C.fold(~A,~f,Array.to_list.go(~A,ANode{l,r},tail),acc) == C.fold(~A,~f,tail,f(acc,f(x,y))) : A}:
  +step = f(acc,x)
  %Equal.sym(A,C.fold(~A,~f,Array.to_list.go(~A,l,Array.to_list.go(~A,r,tail)),acc),C.fold(~A,~f,Array.to_list.go(~A,r,tail),step),left(acc,Array.to_list.go(~A,r,tail))) :
    {_ == C.fold(~A,~f,tail,f(acc,f(x,y))) : A}
  %assoc(acc,x,y) : {C.fold(~A,~f,Array.to_list.go(~A,r,tail),step) == C.fold(~A,~f,tail,_) : A}
  right(step,tail)

def combine(~A: Data,~f: A -> A -> A,~assoc: R.Assoc(~A,~f),-l: Array<A>,-r: Array<A>,+d: Nat,w: Reduced(~A,~f,l,d) & Reduced(~A,~f,r,d)) ->
  &x: A -> {f(C.par_reduce.array.go(~A,~f,l,d),C.par_reduce.array.go(~A,~f,r,d)) == x : A} & Rest(~A,~f,ANode{l,r},x):
  match w:
    case Tuple{Tuple{+x,Tuple{xe,lp}},Tuple{+y,Tuple{ye,rp}}}:
      (f(x,y),
       (%Equal.sym(A,C.par_reduce.array.go(~A,~f,l,d),x,xe) : {f(_,C.par_reduce.array.go(~A,~f,r,d)) == f(x,y) : A};
        %Equal.sym(A,C.par_reduce.array.go(~A,~f,r,d),y,ye) : {f(x,_) == f(x,y) : A}; {==}),
       (acc => tail => value.node(~A,~f,~assoc,l,r,x,y,lp,rp,acc,tail)))

def go(~A: Data,~f: A -> A -> A,~assoc: R.Assoc(~A,~f),a: Array<A>,+d: Nat) -> Reduced(~A,~f,a,d):
  match a d:
    case ALeaf{+x} _: (x,{==},(acc => tail => {==}))
    case ANode{l,r} 0n: combine(~A,~f,~assoc,l,r,0n,(go(~A,~f,~assoc,l,0n),go(~A,~f,~assoc,r,0n)))
    case ANode{l,r} 1n+ +p: combine(~A,~f,~assoc,l,r,p,(go(~A,~f,~assoc,l,p),go(~A,~f,~assoc,r,p)))

def finish(~A: Data,~f: A -> A -> A,~z: A,~unit: @a:A -> {f(z,a) == a : A},+workers: U32,-a: Array<A>,w: Reduced(~A,~f,a,U32.log2(workers))) ->
  {C.par_reduce.array(~A,~f,workers,a) == C.fold(~A,~f,Array.to_list(~A,a),z) : A}:
  match w:
    case Tuple{+x,Tuple{eq,p}}:
      %Equal.sym(A,C.par_reduce.array(~A,~f,workers,a),x,eq) : {_ == C.fold(~A,~f,Array.to_list(~A,a),z) : A}
      Equal.sym(A,C.fold(~A,~f,Array.to_list(~A,a),z),x,
        Equal.trans(A,C.fold(~A,~f,Array.to_list(~A,a),z),f(z,x),x,p(z,Nil{}),unit(x)))

def run(~A: Data,~f: A -> A -> A,~z: A,~assoc: R.Assoc(~A,~f),~unit: @a:A -> {f(z,a) == a : A},+workers: U32,a: Array<A>) ->
  {C.par_reduce.array(~A,~f,workers,a) == C.fold(~A,~f,Array.to_list(~A,a),z) : A}:
  finish(~A,~f,~z,~unit,workers,a,go(~A,~f,~assoc,a,U32.log2(workers)))
