import Base
import ./codec.bend as C
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import ../bytes/decimal-proof.bend as Decimal
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../bytes/slice-proof.bend as Slice

def NulFree(p: String) -> Type:
  match p:
    case SNil{}: Unit
    case SCon{Chr{c},tail}: {U32.is_eq(c,0) == False{} : Bool} & NulFree(tail)

def skip(f: Nat, +t: Tree.Tree<U32>, +i: U32, +c: U32, +tail: String,
    lane: {Packed.peek(t,i) == c : U32}, nonzero: {U32.is_eq(c,0) == False{} : Bool},
    h: {Hub.find_index(f,Hub.find_match(C.nul(),t,U32.add(i,1)),t,C.nul(),U32.add(i,1),True{}) ==
      Some{Packed.advance(String.length(tail),U32.add(i,1))} : Maybe<&2,U32>}) ->
    {Hub.find_index(1n+f,Hub.find_match(C.nul(),t,i),t,C.nul(),i,True{}) ==
      Some{Packed.advance(String.length(tail),U32.add(i,1))} : Maybe<&2,U32>}:
  %Equal.sym(U32,Packed.peek(t,i),c,lane) :
    {Hub.find_index(1n+f,Bool.and(U32.is_eq(_,0),True{}),t,C.nul(),i,True{}) ==
      Some{Packed.advance(String.length(tail),U32.add(i,1))} : Maybe<&2,U32>}
  %Equal.sym(Bool,U32.is_eq(c,0),False{},nonzero) :
    {Hub.find_index(1n+f,Bool.and(_,True{}),t,C.nul(),i,True{}) ==
      Some{Packed.advance(String.length(tail),U32.add(i,1))} : Maybe<&2,U32>}
  h

def stop_known(f: Nat, +t: Tree.Tree<U32>, +i: U32) ->
    {Hub.find_index(f,True{},t,C.nul(),i,True{}) == Some{i} : Maybe<&2,U32>}:
  match f:
    case 0n: {==}
    case 1n+k: {==}

def stop(f: Nat, +t: Tree.Tree<U32>, +i: U32, h: Packed.Reads(C.nul(),t,i)) ->
    {Hub.find_index(f,Hub.find_match(C.nul(),t,i),t,C.nul(),i,True{}) == Some{i} : Maybe<&2,U32>}:
  (lane,rest) = h
  %Equal.sym(U32,Packed.peek(t,i),0,lane) :
    {Hub.find_index(f,Bool.and(U32.is_eq(_,0),True{}),t,C.nul(),i,True{}) == Some{i} : Maybe<&2,U32>}
  stop_known(f,t,i)

def first_at(p: String, f: Nat, +t: Tree.Tree<U32>, +i: U32, h: NulFree(p), room: N.le(String.length(p),f),
    reads: Packed.Reads(p ++ C.nul(),t,i)) ->
    {Hub.find_index(f,Hub.find_match(C.nul(),t,i),t,C.nul(),i,True{}) ==
      Some{Packed.advance(String.length(p),i)} : Maybe<&2,U32>}:
  match p f:
    case SNil{} f: stop(f,t,i,reads)
    case SCon{Chr{c},tail} 0n:
      Empty.absurd({Hub.find_index(0n,Hub.find_match(C.nul(),t,i),t,C.nul(),i,True{}) ==
        Some{Packed.advance(1n+String.length(tail),i)} : Maybe<&2,U32>},Decimal.false_true(room))
    case SCon{Chr{+c},+tail} 1n+ +k:
      (not_zero,clean) = h
      (lane,rest) = reads
      skip(k,t,i,c,tail,lane,not_zero,first_at(tail,k,t,U32.add(i,1),clean,N.le_of_succ_le_succ(String.length(tail),k,room),rest))

def first_in(+p: String, +len: U32, +t: Tree.Tree<U32>, +i: U32, h: NulFree(p),
    in_buf: {Bool.or(U32.is_lt(len,1),U32.is_lt(U32.sub(len,1),i)) == False{} : Bool},
    room: N.le(String.length(p),U32.to_nat(U32.sub(U32.sub(len,1),i))), reads: Packed.Reads(p ++ C.nul(),t,i)) ->
    {Hub.find_from_tree(len,t,C.nul(),i) == Some{Packed.advance(String.length(p),i)} : Maybe<&2,U32>}:
  %Equal.sym(Bool,Bool.or(U32.is_lt(len,1),U32.is_lt(U32.sub(len,1),i)),False{},in_buf) :
    {Hub.find_tree_at(_,len,t,C.nul(),i,U32.sub(U32.sub(len,1),i),True{}) ==
      Some{Packed.advance(String.length(p),i)} : Maybe<&2,U32>}
  first_at(p,U32.to_nat(U32.sub(U32.sub(len,1),i)),t,i,h,room,reads)

def cstr_found(+t: Tree.Tree<U32>, +len: U32, +i: U32, +j: U32, +end: U32, +ok: Bool,
    found: {Hub.find_from_tree(len,t,C.nul(),i) == Some{j} : Maybe<&2,U32>},
    inside: {U32.is_lt(j,end) == True{} : Bool}) ->
    {C.cstr(C.Cur{Bytes.Bytes{len,Tree.reify(U32,t)},i,end,ok}) ==
      (C.Cur{Bytes.Bytes{len,Tree.reify(U32,t)},U32.add(j,1),end,ok},Bytes.Bytes{
        Slice.slice_count(i,U32.sub(j,i),len),Tree.reify(U32,Slice.slice_tree(i,U32.sub(j,i),len,t))}) : C.Cur & Bytes.Bytes}:
  -a = Tree.reify(U32,t)
  +n = U32.sub(j,i)
  +m = Slice.slice_count(i,n,len)
  -out = Tree.reify(U32,Slice.slice_tree(i,n,len,t))
  %Equal.sym(Bytes.Bytes & Maybe<&2,U32>,Bytes.find.from(Bytes.Bytes{len,a},C.nul(),i),
      (Bytes.Bytes{len,a},Hub.find_from_tree(len,t,C.nul(),i)),Hub.find_from_bridge(len,t,C.nul(),i)) :
    {C.cstr.at(i,end,ok,_) == (C.Cur{Bytes.Bytes{len,a},U32.add(j,1),end,ok},Bytes.Bytes{m,out}) : C.Cur & Bytes.Bytes}
  %Equal.sym(Maybe<&2,U32>,Hub.find_from_tree(len,t,C.nul(),i),Some{j},found) :
    {C.cstr.at(i,end,ok,(Bytes.Bytes{len,a},_)) ==
      (C.Cur{Bytes.Bytes{len,a},U32.add(j,1),end,ok},Bytes.Bytes{m,out}) : C.Cur & Bytes.Bytes}
  %Equal.sym(Bool,U32.is_lt(j,end),True{},inside) :
    {C.cstr.in(_,Bytes.Bytes{len,a},i,j,end,ok) ==
      (C.Cur{Bytes.Bytes{len,a},U32.add(j,1),end,ok},Bytes.Bytes{m,out}) : C.Cur & Bytes.Bytes}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(Bytes.Bytes{len,a},i,n),
      (Bytes.Bytes{len,a},Bytes.Bytes{m,out}),Hub.slice_bridge(len,t,i,n)) :
    {C.take.got(U32.add(j,1),end,ok,_) == (C.Cur{Bytes.Bytes{len,a},U32.add(j,1),end,ok},Bytes.Bytes{m,out}) : C.Cur & Bytes.Bytes}
  {==}
