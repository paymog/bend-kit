import Base
import ./concurrency.bend as Conc

def add(a: U32, b: U32) -> U32:
  (a + b : U32)

def cat(xs: List<&2, U32>, ys: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, xs, ys)

def runs() -> Array<List<&2, U32>>:
  ANode{ANode{ALeaf{[1]}, ALeaf{[2, 3]}}, ANode{ALeaf{Nil{}}, ALeaf{[4]}}}

law map_preserves_values_and_order:
  for ~A: Type
  for ~B: Type
  for ~f: A -> B
  for +workers: U32
  for xs: List<A>
  {Conc.par_map(~A,~B,~f,workers,xs) == List.map(~A,~B,~f,xs) : List<B>}

law array_map_agrees_with_sequential_list_map:
  for ~A: Type
  for ~B: Type
  for ~f: A -> B
  for +workers: U32
  for a: Array<A>
  {Array.to_list(~B,Conc.par_map.array(~A,~B,~f,workers,a)) == List.map(~A,~B,~f,Array.to_list(~A,a)) : List<B>}

law reduce_sum:
  {Conc.par_reduce(~U32, ~add, 4, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) == 55 : U32}

law reduce_empty:
  {Conc.par_reduce(~U32, ~add, 8, 0, Nil{}) == 0 : U32}

# cat is associative but not commutative, so the parts combine in order.
law reduce_order:
  {Conc.par_reduce(~List<&2, U32>, ~cat, 4, Nil{}, [[1], [2, 3], Nil{}, [4], [5]])
    == [1, 2, 3, 4, 5] : List<&2, U32>}

law reduce_array_sum:
  {Conc.par_reduce.array(~U32, ~add, 8, ANode{ANode{ALeaf{1},ALeaf{2}},ANode{ALeaf{3},ALeaf{4}}}) == 10 : U32}

law reduce_array_order:
  {Conc.par_reduce.array(~List<&2, U32>, ~cat, 2, runs()) == [1, 2, 3, 4] : List<&2, U32>}
