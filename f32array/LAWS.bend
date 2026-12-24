import Base
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
import ./f32array.bend as A
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L
import ./map-view-proof.bend as MapView
import ./slice-model-proof.bend as Slice
import ./list-view-proof.bend as Views

def list(a: A.F32Array) -> List<&2, F32>:
  A.to_list(a)

def count(r: A.F32Array & U32) -> U32:
  (a, n) = r
  n

def len(a: A.F32Array) -> U32:
  count(A.length(a))

def sliced(r: A.F32Array & A.F32Array) -> A.F32Array & List<&2,F32>:
  (a, b) = r
  (a, A.to_list(b))

def lists(m: Maybe<&1, A.F32Array>) -> Maybe<&2, List<&2, F32>>:
  match m:
    case None{}:
      None{}
    case Some{a}:
      Some{list(a)}

def value(r: A.F32Array & Maybe<&2, F32>) -> Maybe<&2, F32>:
  (a, x) = r
  x

def at(a: A.F32Array, +i: U32) -> Maybe<&2, F32>:
  value(A.get(a, i))

# Allocation rounds up by seven before shifting; keep the word limit symbolic for the checker.
law list_roundtrip:
  for +xs: List<&2,F32>
  for +limit: Nat
  for word_limit: {limit == L.pow2(32n) : Nat}
  for h: P.lt(Nat.add(P.len(F32,0.0,xs),7n),limit)
  {A.to_list(A.from_list(xs)) == xs : List<&2,F32>}

law get_after_set:
  for a: A.F32Array
  for +i: U32
  for +v: F32
  for h: {U32.is_lt(i, len(a)) == True{} : Bool}
  {at(A.set(a, i, v), i) == Some{v} : Maybe<&2, F32>}

# The raw constructor can otherwise create an undersized buffer whose element indexes alias.
def PackedBuffer(+len: U32,buf: Array<A.Cell>) -> Type:
  &d: Nat -> &xs: List<&2,A.Cell> ->
    {P.build(A.Cell,A.zero(),d,xs) == buf : Array<A.Cell>} &
    P.lt(d,32n) &
    P.le(Nat.pow(2n,d),P.len(A.Cell,A.zero(),xs)) &
    P.le(Nat.div(Nat.add(U32.to_nat(len),7n),8n),Nat.pow(2n,d))

def Packed(a: A.F32Array) -> Type:
  A.F32Array{n,buf} = a
  PackedBuffer(n,buf)

def lookup_if(ok: Bool,+xs: List<&2,F32>,+i: Nat) -> Maybe<&2,F32>:
  match ok:
    case False{}: None{}
    case True{}: Some{P.nth(F32,0.0,xs,i)}

def lookup(+xs: List<&2,F32>,+i: Nat) -> Maybe<&2,F32>:
  lookup_if(Nat.is_lt(i,P.len(F32,0.0,xs)),xs,i)

law get_list:
  for a: A.F32Array
  for valid: Packed(a)
  for +i: U32
  {at(a,i) == lookup(A.to_list(a),U32.to_nat(i)) : Maybe<&2,F32>}

law set_keeps_others:
  for a: A.F32Array
  for valid: Packed(a)
  for +i: U32
  for +j: U32
  for +v: F32
  for different: {U32.is_eq(i,j) == False{} : Bool}
  {at(A.set(a,i,v),j) == at(a,j) : Maybe<&2,F32>}

law set_past_len:
  for a: A.F32Array
  for +i: U32
  for +v: F32
  for h: {U32.is_lt(i,len(a)) == False{} : Bool}
  {A.set(a,i,v) == a : A.F32Array}

law slice_matches_list:
  for a: A.F32Array
  for +start: U32
  for +count: U32
  for valid: Packed(a)
  for fits: P.lt(Nat.add(Slice.width(U32.to_nat(start),U32.to_nat(count),U32.to_nat(len(a))),7n),L.pow2(32n))
  {sliced(A.slice(a,start,count)) == (a,Slice.view(A.to_list(a),U32.to_nat(start),U32.to_nat(count))) : A.F32Array & List<&2,F32>}

type PieceShape is Data:
  PieceShape{len: U32, depth: Nat, cells: List<&2,A.Cell>}

def pack_pieces(xs: List<&2,PieceShape>) -> List<&1,A.F32Array>:
  match xs:
    case Nil{}: Nil{}
    case Con{PieceShape{len,d,cells},t}:
      Con{A.F32Array{len,P.build(A.Cell,A.zero(),d,cells)},pack_pieces(t)}

def PiecesWellPacked(xs: List<&2,PieceShape>) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{PieceShape{len,d,cells},t}:
      P.lt(d,32n) &
      P.le(Nat.pow(2n,d),P.len(A.Cell,A.zero(),cells)) &
      P.le(Nat.div(Nat.add(U32.to_nat(len),7n),8n),Nat.pow(2n,d)) &
      PiecesWellPacked(t)

def PackedPieces(xs: List<&1,A.F32Array>) -> Type:
  &shape: List<&2,PieceShape> -> {pack_pieces(shape) == xs : List<&1,A.F32Array>} & PiecesWellPacked(shape)

def concat_size(xs: List<&1,A.F32Array>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{x,t}: Nat.add(U32.to_nat(len(x)),concat_size(t))

def concat_list(xs: List<&1,A.F32Array>) -> List<&2,F32>:
  match xs:
    case Nil{}: Nil{}
    case Con{x,t}: Views.append(A.to_list(x),concat_list(t))

law concat_matches_list:
  for xs: List<&1,A.F32Array>
  for valid: PackedPieces(xs)
  for fits: P.lt(Nat.add(concat_size(xs),7n),L.pow2(32n))
  {A.to_list(A.concat(xs)) == concat_list(xs) : List<&2,F32>}

law map_matches_list:
  for ~f: F32 -> F32
  for a: A.F32Array
  for valid: Packed(a)
  for +limit: Nat
  for word_limit: {limit == L.pow2(32n) : Nat}
  for fit: P.lt(Nat.add(U32.to_nat(len(a)),7n),limit)
  {A.to_list(A.map(~f,a)) == MapView.map_list(~f,A.to_list(a)) : List<&2,F32>}

def fold_list(~T: Data,~f: T -> F32 -> T,xs: List<&2,F32>,acc: T) -> T:
  match xs:
    case Nil{}: acc
    case Con{x,t}: fold_list(~T,~f,t,f(acc,x))

law fold_matches_list:
  for ~T: Data
  for ~f: T -> F32 -> T
  for a: A.F32Array
  for acc: T
  for valid: Packed(a)
  {A.fold(~T,~f,a,acc) == (a,fold_list(~T,~f,A.to_list(a),acc)) : A.F32Array & T}

def present(r: Maybe<&1, A.F32Array>) -> Bool:
  match r:
    case None{}: False{}
    case Some{_}: True{}

def aligned(b: Bytes.Bytes) -> Bool:
  Nat.is_eq(Nat.mod(U32.to_nat(Pair.snd(Bytes.Bytes,U32,Bytes.length(b))),4n),0n)

law from_bytes_alignment_le:
  for b: Bytes.Bytes
  {present(A.from_bytes.le(b)) == aligned(b) : Bool}

law from_bytes_alignment_be:
  for b: Bytes.Bytes
  {present(A.from_bytes.be(b)) == aligned(b) : Bool}

law bytes_roundtrip_le:
  for a: A.F32Array
  for h: {U32.is_lt(len(a), U32.shln(1, 30n)) == True{} : Bool}
  {lists(A.from_bytes.le(A.to_bytes.le(a))) == Some{list(a)} : Maybe<&2, List<&2, F32>>}

law bytes_roundtrip_be:
  for a: A.F32Array
  for h: {U32.is_lt(len(a), U32.shln(1, 30n)) == True{} : Bool}
  {lists(A.from_bytes.be(A.to_bytes.be(a))) == Some{list(a)} : Maybe<&2, List<&2, F32>>}
