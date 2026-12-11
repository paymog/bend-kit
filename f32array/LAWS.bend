import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./f32array.bend as A
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L
import ./map-view-proof.bend as MapView

def octets(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{h, t}:
      SCon{Chr{h}, octets(t)}

def of(+xs: List<&2, F32>) -> A.F32Array:
  A.from_list(xs)

def list(a: A.F32Array) -> List<&2, F32>:
  A.to_list(a)

def count(r: A.F32Array & U32) -> U32:
  (a, n) = r
  n

def len(a: A.F32Array) -> U32:
  count(A.length(a))

def piece(r: A.F32Array & A.F32Array) -> List<&2, F32>:
  (a, b) = r
  list(b)

def lists(m: Maybe<&1, A.F32Array>) -> Maybe<&2, List<&2, F32>>:
  match m:
    case None{}:
      None{}
    case Some{a}:
      Some{list(a)}

def zipped(r: A.F32Array & A.F32Array & Bool) -> Maybe<&2, List<&2, F32>>:
  (a, b, ok) = r
  match ok:
    case True{}:
      Some{list(a)}
    case False{}:
      None{}

def zipped.both(r: A.F32Array & A.F32Array & Bool) -> List<&2, F32> & List<&2, F32>:
  (a, b, ok) = r
  (list(a), list(b))

def folded(r: A.F32Array & List<&2, F32>) -> List<&2, F32>:
  (a, xs) = r
  xs

def value(r: A.F32Array & Maybe<&2, F32>) -> Maybe<&2, F32>:
  (a, x) = r
  x

def at(a: A.F32Array, +i: U32) -> Maybe<&2, F32>:
  value(A.get(a, i))

def piece_of(r: A.F32Array & A.F32Array) -> A.F32Array:
  (a, b) = r
  b

def from.m(m: Maybe<&1, A.F32Array>) -> A.F32Array:
  match m:
    case None{}:
      A.new(0)
    case Some{a}:
      a

def from(b: Bytes.Bytes) -> A.F32Array:
  from.m(A.from_bytes.le(b))

def cell.of(r: Array<A.Cell> & A.Cell) -> A.Cell:
  (b, c) = r
  c

# Cell j of the buffer, past len included.
def cell(a: A.F32Array, +j: U32) -> A.Cell:
  A.F32Array{len, buf} = a
  cell.of(Array.get(A.Cell, buf, j))

def one(x: F32, y: F32) -> F32:
  1.0

def zipped.cell(r: A.F32Array & A.F32Array & Bool) -> A.Cell:
  (a, b, ok) = r
  cell(a, 0)

def wire(b: Bytes.Bytes) -> String:
  Bytes.to_string(b)

def neg2() -> F32:
  A.of_bits(3221225472)

def neg1() -> F32:
  A.of_bits(3212836864)

def neghalf() -> F32:
  A.of_bits(3204448256)

# The sign bit flipped, by bits alone: the checker does not run F32 arithmetic.
def flip(x: F32) -> F32:
  A.of_bits((A.to_bits(x) .^. 2147483648 : U32))

def keep(x: F32, y: F32) -> F32:
  y

def push(xs: List<&2, F32>, x: F32) -> List<&2, F32>:
  Con{x, xs}

# Eleven elements span two cells: eight, then three.
def eleven() -> List<&2, F32>:
  [1.0, 2.5, neg2(), 0.5, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0]

def flipped() -> List<&2, F32>:
  [neg1(), A.of_bits(3223322624), 2.0, neghalf(), A.of_bits(3225419776), A.of_bits(3229614080), A.of_bits(3231711232), A.of_bits(3233808384), A.of_bits(3235905536), A.of_bits(3238002688), A.of_bits(3239051264)]

law new_zeros:
  {list(A.new(3)) == [0.0, 0.0, 0.0] : List<&2, F32>}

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

law slice_middle:
  {piece(A.slice(of([1.0, 2.5, neg2(), 0.5, 3.0]), 1, 3)) == [2.5, neg2(), 0.5] : List<&2, F32>}

law slice_clamps_count:
  {piece(A.slice(of([1.0, 2.5, neg2()]), 1, 9)) == [2.5, neg2()] : List<&2, F32>}

law slice_clamps_start:
  {piece(A.slice(of([1.0, 2.5, neg2()]), 7, 2)) == [] : List<&2, F32>}

law concat_pieces:
  {list(A.concat([of([1.0, 2.5]), of([]), of([neg2(), 0.5, 3.0])])) == [1.0, 2.5, neg2(), 0.5, 3.0] : List<&2, F32>}

law map_matches_list:
  for ~f: F32 -> F32
  for a: A.F32Array
  for valid: Packed(a)
  for +limit: Nat
  for word_limit: {limit == L.pow2(32n) : Nat}
  for fit: P.lt(Nat.add(U32.to_nat(len(a)),7n),limit)
  {A.to_list(A.map(~f,a)) == MapView.map_list(~f,A.to_list(a)) : List<&2,F32>}

# The lanes past len stay +0.0, so sum and dot can add whole cells.
law map_keeps_tail:
  {cell(A.map(~flip, A.new(3)), 0) == A.Cell{A.of_bits(2147483648), A.of_bits(2147483648), A.of_bits(2147483648), 0.0, 0.0, 0.0, 0.0, 0.0} : A.Cell}

law fold_order:
  {folded(A.fold(~List<&2, F32>, ~push, of([1.0, 2.5, neg2()]), [])) == [neg2(), 2.5, 1.0] : List<&2, F32>}

law fold_empty:
  {folded(A.fold(~List<&2, F32>, ~push, of([]), [0.5])) == [0.5] : List<&2, F32>}

law zip_pairs:
  {zipped(A.zip_with(~keep, of([1.0, 2.5]), of([neg2(), 0.5]))) == Some{[neg2(), 0.5]} : Maybe<&2, List<&2, F32>>}

law zip_gives_b_back:
  {zipped.both(A.zip_with(~keep, of([1.0, 2.5]), of([neg2(), 0.5]))) == ([neg2(), 0.5], [neg2(), 0.5]) : List<&2, F32> & List<&2, F32>}

# 1.0 is 0x3F800000 and neg2() is 0xC0000000.
law to_bytes_le:
  {wire(A.to_bytes.le(of([1.0, neg2()]))) == octets([0, 0, 128, 63, 0, 0, 0, 192]) : String}

law to_bytes_be:
  {wire(A.to_bytes.be(of([1.0, neg2()]))) == octets([63, 128, 0, 0, 192, 0, 0, 0]) : String}

law from_bytes_le:
  {lists(A.from_bytes.le(Bytes.from_string(octets([0, 0, 128, 63, 0, 0, 0, 192])))) == Some{[1.0, neg2()]} : Maybe<&2, List<&2, F32>>}

law from_bytes_be:
  {lists(A.from_bytes.be(Bytes.from_string(octets([63, 128, 0, 0, 192, 0, 0, 0])))) == Some{[1.0, neg2()]} : Maybe<&2, List<&2, F32>>}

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

law set_second_cell:
  {list(A.set(of(eleven()), 8, 0.5)) == [1.0, 2.5, neg2(), 0.5, 3.0, 4.0, 5.0, 6.0, 0.5, 8.0, 9.0] : List<&2, F32>}

law slice_aligned:
  {piece(A.slice(of(eleven()), 8, 2)) == [7.0, 8.0] : List<&2, F32>}

law slice_across_cells:
  {piece(A.slice(of(eleven()), 5, 5)) == [4.0, 5.0, 6.0, 7.0, 8.0] : List<&2, F32>}

# An aligned slice moves whole cells, so its last cell must lose the lanes past its len.
law slice_aligned_tail:
  {cell(piece_of(A.slice(of(eleven()), 0, 2)), 0) == A.Cell{1.0, 2.5, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0} : A.Cell}

law concat_cells:
  {list(A.concat([of([1.0, 2.5, neg2(), 0.5, 3.0, 4.0, 5.0, 6.0]), of([7.0, 8.0]), of([9.0])])) == eleven() : List<&2, F32>}

law fold_cells:
  {folded(A.fold(~List<&2, F32>, ~push, of(eleven()), [])) == [9.0, 8.0, 7.0, 6.0, 5.0, 4.0, 3.0, 0.5, neg2(), 2.5, 1.0] : List<&2, F32>}

law zip_cells:
  {zipped(A.zip_with(~keep, of(eleven()), A.map(~flip, of(eleven())))) == Some{flipped()} : Maybe<&2, List<&2, F32>>}

law zip_keeps_tail:
  {zipped.cell(A.zip_with(~one, of([2.0, 3.0]), of([4.0, 5.0]))) == A.Cell{1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0} : A.Cell}

# 3 elements use 3 of a 4-word Bytes buffer; the cell's reads past the words wrap around and must not leak in.
law from_bytes_tail:
  {cell(from(Bytes.from_string(octets([0, 0, 128, 63, 0, 0, 0, 192, 0, 0, 32, 64]))), 0) == A.Cell{1.0, neg2(), 2.5, 0.0, 0.0, 0.0, 0.0, 0.0} : A.Cell}
