# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./f32array.bend as A

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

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

# Eleven elements span two cells: eight, then three.
def eleven() -> List<&2, F32>:
  [1.0, 2.5, neg2(), 0.5, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0]

def flipped() -> List<&2, F32>:
  [neg1(), A.of_bits(3223322624), 2.0, neghalf(), A.of_bits(3225419776), A.of_bits(3229614080), A.of_bits(3231711232), A.of_bits(3233808384), A.of_bits(3235905536), A.of_bits(3238002688), A.of_bits(3239051264)]

def show.t1.go(xs: List<&2, F32>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      F32.show(h) ++ " " ++ show.t1.go(t)

def show.t1(xs: List<&2, F32>) -> String:
  "[" ++ show.t1.go(xs)

def show.t2(v: A.Cell) -> String:
  match v:
    case A.Cell{x0, x1, x2, x3, x4, x5, x6, x7}:
      "Cell{" ++ F32.show(x0) ++ ", " ++ F32.show(x1) ++ ", " ++ F32.show(x2) ++ ", " ++ F32.show(x3) ++ ", " ++ F32.show(x4) ++ ", " ++ F32.show(x5) ++ ", " ++ F32.show(x6) ++ ", " ++ F32.show(x7) ++ "}"

def show.t3(m: Maybe<&2, List<&2, F32>>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t1(x) ++ "}"

def show.t4(p: List<&2, F32> & List<&2, F32>) -> String:
  (a, b) = p
  "(" ++ show.t1(a) ++ ", " ++ show.t1(b) ++ ")"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    fx("new_zeros", show.t1(list(A.new(3))), show.t1([0.0, 0.0, 0.0]))
    # The lanes past len stay +0.0, so sum and dot can add whole cells.
    fx("map_keeps_tail", show.t2(cell(A.map(~flip, A.new(3)), 0)), show.t2(A.Cell{A.of_bits(2147483648), A.of_bits(2147483648), A.of_bits(2147483648), 0.0, 0.0, 0.0, 0.0, 0.0}))
    fx("zip_pairs", show.t3(zipped(A.zip_with(~keep, of([1.0, 2.5]), of([neg2(), 0.5])))), show.t3(Some{[neg2(), 0.5]}))
    fx("zip_gives_b_back", show.t4(zipped.both(A.zip_with(~keep, of([1.0, 2.5]), of([neg2(), 0.5])))), show.t4(([neg2(), 0.5], [neg2(), 0.5])))
    # 1.0 is 0x3F800000 and neg2() is 0xC0000000.
    fx("to_bytes_le", wire(A.to_bytes.le(of([1.0, neg2()]))), octets([0, 0, 128, 63, 0, 0, 0, 192]))
    fx("to_bytes_be", wire(A.to_bytes.be(of([1.0, neg2()]))), octets([63, 128, 0, 0, 192, 0, 0, 0]))
    fx("from_bytes_le", show.t3(lists(A.from_bytes.le(Bytes.from_string(octets([0, 0, 128, 63, 0, 0, 0, 192]))))), show.t3(Some{[1.0, neg2()]}))
    fx("from_bytes_be", show.t3(lists(A.from_bytes.be(Bytes.from_string(octets([63, 128, 0, 0, 192, 0, 0, 0]))))), show.t3(Some{[1.0, neg2()]}))
    fx("set_second_cell", show.t1(list(A.set(of(eleven()), 8, 0.5))), show.t1([1.0, 2.5, neg2(), 0.5, 3.0, 4.0, 5.0, 6.0, 0.5, 8.0, 9.0]))
    # An aligned slice moves whole cells, so its last cell must lose the lanes past its len.
    fx("slice_aligned_tail", show.t2(cell(piece_of(A.slice(of(eleven()), 0, 2)), 0)), show.t2(A.Cell{1.0, 2.5, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0}))
    fx("zip_cells", show.t3(zipped(A.zip_with(~keep, of(eleven()), A.map(~flip, of(eleven()))))), show.t3(Some{flipped()}))
    fx("zip_keeps_tail", show.t2(zipped.cell(A.zip_with(~one, of([2.0, 3.0]), of([4.0, 5.0])))), show.t2(A.Cell{1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0}))
    # 3 elements use 3 of a 4-word Bytes buffer; the cell's reads past the words wrap around and must not leak in.
    fx("from_bytes_tail", show.t2(cell(from(Bytes.from_string(octets([0, 0, 128, 63, 0, 0, 0, 192, 0, 0, 32, 64]))), 0)), show.t2(A.Cell{1.0, neg2(), 2.5, 0.0, 0.0, 0.0, 0.0, 0.0}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 13 fixtures")
