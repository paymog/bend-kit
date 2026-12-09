import Base
import ./hpack.bend as Hp
import ./hpack-field-encode.bend as Emit
import ./hpack-field-reader.bend as Read
import ./hpack-integer-piece.bend as Piece
import ./hpack-representation-wire.bend as Tag
import ./hpack-tag-window.bend as Window
import ./hpack-state-sync.bend as Sync
import ./hpack-table-proof.bend as Table
import ./hpack-wire-size.bend as Size
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def Same(+enc: Hp.State, +dec: Hp.State) -> Data:
  {Table.table(enc) == Table.table(dec) : List<&2, Hp.Field> & (U32 & U32)}

def FieldPair(+f: Hp.Field, +huff: Bool, +enc: Hp.State, +dec: Hp.State) -> Type:
  &en: Hp.State -> &dn: Hp.State -> &s: String -> &b: Bytes.Bytes ->
    {Hp.encode.field(f, huff, enc) == Some{(en, b)} : Maybe<&1, Hp.State & Bytes.Bytes>} &
    (Piece.Piece(b, s) & (Same(en, dn) & ({Hp.decode.ready(dn) == True{} : Bool} & (@seen: Bool -> Read.Reader(s, dec, dn, Some{f}, seen)))))

def key(+i: U32, +enc: Hp.State, +dec: Hp.State, +f: Hp.Field,
    same: Same(enc, dec), found: {Hp.indexed(i, enc) == Some{f} : Maybe<&2, Hp.Field>}) ->
    {Hp.indexed(i, dec) == Some{f} : Maybe<&2, Hp.Field>}:
  %Sync.indexed(i, enc, dec, same) : {_ == Some{f} : Maybe<&2, Hp.Field>}
  found

def indexed.result(+i: U32, +n: String, +v: String, +huff: Bool, +enc: Hp.State, +dec: Hp.State,
    +same: Same(enc, dec), +ready: {Hp.decode.ready(dec) == True{} : Bool},
    encoded: {Hp.encode.field(Hp.Field{n, v, 0}, huff, enc) == Some{(enc, Hp.integer.encode(128, 127, i))} : Maybe<&1, Hp.State & Bytes.Bytes>},
    found: {Hp.indexed(i, enc) == Some{Hp.Field{n, v, 0}} : Maybe<&2, Hp.Field>},
    piece: Piece.Piece(Hp.integer.encode(128, 127, i), Tag.text(Tag.Indexed{}, i))) -> FieldPair(Hp.Field{n, v, 0}, huff, enc, dec):
  +f : Hp.Field = Hp.Field{n, v, 0}
  (enc, (dec, (Tag.text(Tag.Indexed{}, i), (Hp.integer.encode(128, 127, i), (encoded, (piece, (same, (ready,
    seen => Read.indexed(i, dec, f, seen, ready, key(i, enc, dec, f, same, found))))))))))

def indexed(+n: String, +v: String, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +limit: Nat,
    +same: Same(enc, dec), ready: {Hp.decode.ready(dec) == True{} : Bool}, small: MNat.lt(9n, limit), width: MNat.le(limit, Lemmas.pow2(32n)),
    found: {U32.is_ne(Hp.find.index(True{}, enc, n, v), 0) == True{} : Bool},
    lookup: {Hp.indexed(Hp.find.index(True{}, enc, n, v), enc) == Some{Hp.Field{n, v, 0}} : Maybe<&2, Hp.Field>}) -> FieldPair(Hp.Field{n, v, 0}, huff, enc, dec):
  +i = Hp.find.index(True{}, enc, n, v)
  indexed.result(i, n, v, huff, enc, dec, same, ready, Emit.exact.hit(n, v, huff, enc, found), lookup,
    Window.integer(Tag.Indexed{}, i, limit, Size.prefix.room(Tag.Indexed{}, i, limit, small), width))
