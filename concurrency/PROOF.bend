import Base
import ./LAWS.bend as Laws

import ./list-map-proof.bend as ListMap
import ./array-map-proof.bend as ArrayMap

def Laws.map_preserves_values_and_order(A,B,f,workers,xs):
  ListMap.run(~A,~B,~f,workers,xs)

def Laws.array_map_agrees_with_sequential_list_map(A,B,f,workers,a):
  ArrayMap.run(~A,~B,~f,workers,a)

def Laws.reduce_sum():
  {==}

def Laws.reduce_empty():
  {==}

def Laws.reduce_order():
  {==}

def Laws.reduce_array_sum():
  {==}

def Laws.reduce_array_order():
  {==}
