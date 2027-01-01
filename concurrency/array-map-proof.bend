import Base
import ./concurrency.bend as C

def leaves(~A: Type,~B: Type,~f: A -> B,d: Nat,a: Array<A>,rest: List<A>) -> List<B>:
  Array.to_list.go(~B,C.par_map.array.go(~A,~B,~f,a,d),List.map(~A,~B,~f,rest))

def node(~A: Type,~B: Type,~f: A -> B,-d: Nat,-l: Array<A>,-r: Array<A>,-rest: List<A>,
  right: {leaves(~A,~B,~f,d,r,rest) == List.map(~A,~B,~f,Array.to_list.go(~A,r,rest)) : List<B>},
  left: {leaves(~A,~B,~f,d,l,Array.to_list.go(~A,r,rest)) == List.map(~A,~B,~f,Array.to_list.go(~A,l,Array.to_list.go(~A,r,rest))) : List<B>}) ->
  {Array.to_list.go(~B,C.par_map.array.go(~A,~B,~f,l,d),leaves(~A,~B,~f,d,r,rest)) == List.map(~A,~B,~f,Array.to_list.go(~A,l,Array.to_list.go(~A,r,rest))) : List<B>}:
  %Equal.sym(List<B>,leaves(~A,~B,~f,d,r,rest),List.map(~A,~B,~f,Array.to_list.go(~A,r,rest)),right) :
    {Array.to_list.go(~B,C.par_map.array.go(~A,~B,~f,l,d),_) == List.map(~A,~B,~f,Array.to_list.go(~A,l,Array.to_list.go(~A,r,rest))) : List<B>}
  left

def go(~A: Type,~B: Type,~f: A -> B,a: Array<A>,+d: Nat,-rest: List<A>) ->
  {leaves(~A,~B,~f,d,a,rest) == List.map(~A,~B,~f,Array.to_list.go(~A,a,rest)) : List<B>}:
  match a d:
    case ALeaf{x} _: {==}
    case ANode{l,r} 0n:
      node(~A,~B,~f,0n,l,r,rest,go(~A,~B,~f,r,0n,rest),go(~A,~B,~f,l,0n,Array.to_list.go(~A,r,rest)))
    case ANode{l,r} 1n+ +p:
      node(~A,~B,~f,p,l,r,rest,go(~A,~B,~f,r,p,rest),go(~A,~B,~f,l,p,Array.to_list.go(~A,r,rest)))

def run(~A: Type,~B: Type,~f: A -> B,+workers: U32,a: Array<A>) ->
  {Array.to_list(~B,C.par_map.array(~A,~B,~f,workers,a)) == List.map(~A,~B,~f,Array.to_list(~A,a)) : List<B>}:
  go(~A,~B,~f,a,U32.log2(workers),Nil{})
