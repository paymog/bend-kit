import Base
import ./concat-strings-proof.bend as Count
import ./cut-chunks-proof.bend as Chunks
import ./cut-layout-proof.bend as Lay
import ./cut-positions-proof.bend as Pos
import ./quote-chunks-proof.bend as Q
import ./quote-split-proof.bend as Split
import ./roundtrip-model.bend as M
import ./split-pieces-proof.bend as Pieces
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as T
import ../bytes/hub-proof.bend as Hub
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/list.bend as NList
import bend-mathlib@0.8.0.0/nat.bend as N

def marker.fits(+wide: Bool, +x: String, +y: String, +rest: List<&2, String>) -> N.le(U32.to_nat(Pos.width(wide)), String.length(Chunks.Join(wide, x <> y <> rest))):
  +sep = Pos.marker(wide)
  +s = Chunks.Join(wide, y <> rest)
  +a = String.length(x)
  +b = String.length(sep)
  +c = String.length(s)
  %Chunks.width(wide) : N.le(_, String.length(x ++ (sep ++ s)))
  %Equal.sym(Nat, String.length(x ++ (sep ++ s)), Nat.add(a, String.length(sep ++ s)), Packed.length_append(x, sep ++ s)) : N.le(b, _)
  %Equal.sym(Nat, String.length(sep ++ s), Nat.add(b, c), Packed.length_append(sep, s)) : N.le(b, Nat.add(a, _))
  N.le_trans(b, Nat.add(b, c), Nat.add(a, Nat.add(b, c)), N.le_add_right(b, c), N.le_add_left(Nat.add(b, c), a))

def finish(+s: String, +m: U32, +n: U32, +cuts: List<&2, U32>, +pos: List<&2, U32>, +xs: List<&2, String>,
    len: {U32.to_nat(n) == String.length(s) : Nat}, eq: {cuts == pos : List<&2, U32>},
    layout: Lay.Layout(s, m, n, pos, List.reverse(&2, String, xs))) ->
    {Pieces.pieces(s, cuts, n, m) == M.bytes.row(xs) : List<&1, Bytes.Bytes>}:
  %Equal.sym(List<&2, U32>, cuts, pos, eq) : {Pieces.pieces(s, _, n, m) == M.bytes.row(xs) : List<&1, Bytes.Bytes>}
  %NList.reverse_reverse(&2, String, xs) : {Pieces.pieces(s, pos, n, m) == M.bytes.row(_) : List<&1, Bytes.Bytes>}
  Lay.complete(s, m, n, pos, List.reverse(&2, String, xs), len, layout)

def pieces(+wide: Bool, +x: String, +y: String, +rest: List<&2, String>, +n: U32, +lim: Nat,
    +len: {U32.to_nat(n) == String.length(Chunks.Join(wide, x <> y <> rest)) : Nat}, +room: N.lt(U32.to_nat(n), lim), +hu: N.le(lim, L.pow2(32n)),
    plain: Q.AllPlain(x <> y <> rest)) ->
    {Pieces.pieces(Chunks.Join(wide, x <> y <> rest), Pos.run(wide, Chunks.Join(wide, x <> y <> rest), 0, Nil{}), n, Pos.width(wide)) == M.bytes.row(x <> y <> rest) : List<&1, Bytes.Bytes>}:
  finish(Chunks.Join(wide, x <> y <> rest), Pos.width(wide), n,
    Pos.run(wide, Chunks.Join(wide, x <> y <> rest), 0, Nil{}), Pos.positions(Pos.width(wide), x <> y <> rest, 0, Nil{}), x <> y <> rest,
    len, Pos.proof(wide, x <> y <> rest, 0, Nil{}, plain), Chunks.first(wide, x, y, rest, n, lim, len, room, hu))

def too_short(+wide: Bool, +s: String, ok: {U32.is_lt(Local.count(s, 0), Pos.width(wide)) == True{} : Bool}) ->
    {Bytes.split(Bytes.from_string(s), Pos.marker(wide)) == [Bytes.from_string(s)] : List<&1, Bytes.Bytes>}:
  +len = Local.count(s, 0)
  +m = Pos.width(wide)
  -a = T.reify(U32, Packed.from_string(s))
  -b : Bytes.Bytes = Bytes.Bytes{len, a}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(s), b, Hub.from_string.tree(s)) : {Bytes.split(_, Pos.marker(wide)) == [_] : List<&1, Bytes.Bytes>}
  %Equal.sym(U32, Bytes.count(Pos.marker(wide), 0), m, Split.sep.count(wide)) :
    {Bytes.split.if(Bool.or(U32.is_eq(_, 0), U32.is_lt(len, _)), len, a, Pos.marker(wide), _) == [b] : List<&1, Bytes.Bytes>}
  %Equal.sym(Bool, U32.is_eq(m, 0), False{}, Split.sep.nonempty(wide)) :
    {Bytes.split.if(Bool.or(_, U32.is_lt(len, m)), len, a, Pos.marker(wide), m) == [b] : List<&1, Bytes.Bytes>}
  %Equal.sym(Bool, U32.is_lt(len, m), True{}, ok) :
    {Bytes.split.if(_, len, a, Pos.marker(wide), m) == [b] : List<&1, Bytes.Bytes>}
  {==}

def single(small: Bool, +wide: Bool, +x: String, +lim: Nat,
    +ok: {U32.is_lt(Local.count(x ++ SNil{}, 0), Pos.width(wide)) == small : Bool},
    +bound: N.lt(Nat.add(String.length(x ++ SNil{}), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +octets: {Packed.mask(x ++ SNil{}) == x ++ SNil{} : String}, plain: Q.AllPlain([x])) ->
    {Bytes.split(Bytes.from_string(x ++ SNil{}), Pos.marker(wide)) == [Bytes.from_string(x)] : List<&1, Bytes.Bytes>}:
  match small:
    case True{}:
      +s = x ++ SNil{}
      %Packed.append_nil(x) : {Bytes.split(Bytes.from_string(s), Pos.marker(wide)) == [Bytes.from_string(_)] : List<&1, Bytes.Bytes>}
      too_short(wide, s, ok)
    case False{}:
      +s = x ++ SNil{}
      +n = Local.count(s, 0)
      +m = Pos.width(wide)
      +ne = Count.count(s, lim, hu, bound)
      +cmp : {Nat.is_lt(U32.to_nat(n), U32.to_nat(m)) == False{} : Bool} = (%L.u32_is_lt_nat(n, m) : {_ == False{} : Bool}; ok)
      +fit : N.le(U32.to_nat(m), String.length(s)) = (%ne : N.le(U32.to_nat(m), _); N.le_of_not_lt(U32.to_nat(n), U32.to_nat(m), cmp))
      +cuts = Pos.run(wide, s, 0, Nil{})
      %Equal.sym(List<&1, Bytes.Bytes>, Bytes.split(Bytes.from_string(s), Pos.marker(wide)), Pieces.pieces(s, cuts, n, m), Split.source(wide, s, lim, bound, hu, octets, fit)) :
        {_ == [Bytes.from_string(x)] : List<&1, Bytes.Bytes>}
      %Equal.sym(List<&2, U32>, cuts, Nil{}, Pos.proof(wide, [x], 0, Nil{}, plain)) : {Pieces.pieces(s, _, n, m) == [Bytes.from_string(x)] : List<&1, Bytes.Bytes>}
      Equal.cong(String, List<&1, Bytes.Bytes>, a => [Bytes.from_string(a)], s, x, Packed.append_nil(x))

def joined(+wide: Bool, +x: String, +rest: List<&2, String>, +lim: Nat,
    +bound: N.lt(Nat.add(String.length(Chunks.Join(wide, x <> rest)), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +octets: {Packed.mask(Chunks.Join(wide, x <> rest)) == Chunks.Join(wide, x <> rest) : String}, plain: Q.AllPlain(x <> rest)) ->
    {Bytes.split(Bytes.from_string(Chunks.Join(wide, x <> rest)), Pos.marker(wide)) == M.bytes.row(x <> rest) : List<&1, Bytes.Bytes>}:
  match rest:
    case Nil{}: single(U32.is_lt(Local.count(x ++ SNil{}, 0), Pos.width(wide)), wide, x, lim, {==}, bound, hu, octets, plain)
    case Con{+y, +ys}:
      +s = Chunks.Join(wide, x <> y <> ys)
      +n = Local.count(s, 0)
      +ne = Count.count(s, lim, hu, bound)
      +less : N.lt(U32.to_nat(n), lim) = (%Equal.sym(Nat, U32.to_nat(n), String.length(s), ne) : N.lt(_, lim);
        N.lt_of_le_of_lt(String.length(s), Nat.add(String.length(s), 3n), lim, N.le_add_right(String.length(s), 3n), bound))
      %Equal.sym(List<&1, Bytes.Bytes>, Bytes.split(Bytes.from_string(s), Pos.marker(wide)),
        Pieces.pieces(s, Pos.run(wide, s, 0, Nil{}), n, Pos.width(wide)),
        Split.source(wide, s, lim, bound, hu, octets, marker.fits(wide, x, y, ys))) :
        {_ == M.bytes.row(x <> y <> ys) : List<&1, Bytes.Bytes>}
      pieces(wide, x, y, ys, n, lim, ne, less, hu, plain)
