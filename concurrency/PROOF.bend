import Base
import ./LAWS.bend as Laws
import ./list-map-proof.bend as ListMap
import ./array-map-proof.bend as ArrayMap
import ./concurrency.bend as Conc
import ./list-reduce-proof.bend as ListReduce
import ./array-reduce-proof.bend as ArrayReduce

def Laws.map_preserves_values_and_order(A,B,f,workers,xs):
  ListMap.run(~A,~B,~f,workers,xs)

def Laws.array_map_agrees_with_sequential_list_map(A,B,f,workers,a):
  ArrayMap.run(~A,~B,~f,workers,a)

def Laws.reduce_agrees_with_left_fold(A,op,z,assoc,identity,workers,xs):
  ListReduce.run(~A,~op,~z,~assoc,~identity,workers,xs)

def Laws.array_reduce_agrees_with_left_fold(A,op,z,assoc,identity,workers,a):
  ArrayReduce.run(~A,~op,~z,~assoc,~identity,workers,a)

def or.assoc(a: Bool,b: Bool,c: Bool) -> {Bool.or(Bool.or(a,b),c) == Bool.or(a,Bool.or(b,c)) : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def or.right(a: Bool) -> {Bool.or(a,False{}) == a : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def or.left(a: Bool) -> {Bool.or(False{},a) == a : Bool}:
  {==}

# BendTT requires a checked model for proof-valued template parameters. This
# Boolean monoid supplies one; neither generic proof depends on it.
def list.kernel_model(+workers: U32,xs: List<Bool>) ->
  {Conc.par_reduce(~Bool,~Bool.or,workers,False{},xs) == Conc.fold(~Bool,~Bool.or,xs,False{}) : Bool}:
  Laws.reduce_agrees_with_left_fold(~Bool,~Bool.or,~False{},~or.assoc,~or.right,workers,xs)

def array.kernel_model(+workers: U32,a: Array<Bool>) ->
  {Conc.par_reduce.array(~Bool,~Bool.or,workers,a) == Conc.fold(~Bool,~Bool.or,Array.to_list(~Bool,a),False{}) : Bool}:
  Laws.array_reduce_agrees_with_left_fold(~Bool,~Bool.or,~False{},~or.assoc,~or.left,workers,a)
