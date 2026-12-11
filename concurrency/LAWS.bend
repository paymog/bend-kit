import Base
import ./concurrency.bend as Conc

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

# Associativity and a right identity suffice even when some parts are empty.
law reduce_agrees_with_left_fold:
  for ~A: Data
  for ~op: A -> A -> A
  for ~z: A
  for ~assoc: @a:A -> @b:A -> @c:A -> {op(op(a,b),c) == op(a,op(b,c)) : A}
  for ~identity: @a:A -> {op(a,z) == a : A}
  for +workers: U32
  for xs: List<A>
  {Conc.par_reduce(~A,~op,workers,z,xs) == Conc.fold(~A,~op,xs,z) : A}

# Arrays are nonempty. A left identity makes their result the same as starting
# a list fold at z, visiting slots in index order.
law array_reduce_agrees_with_left_fold:
  for ~A: Data
  for ~op: A -> A -> A
  for ~z: A
  for ~assoc: @a:A -> @b:A -> @c:A -> {op(op(a,b),c) == op(a,op(b,c)) : A}
  for ~identity: @a:A -> {op(z,a) == a : A}
  for +workers: U32
  for a: Array<A>
  {Conc.par_reduce.array(~A,~op,workers,a) == Conc.fold(~A,~op,Array.to_list(~A,a),z) : A}
