import Base
import ./huffman.bend as Huff
import ./huffman-stream-proof.bend as Stream
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/from-pad-proof.bend as Pad
import ../bytes/lane-proof.bend as Lane
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def unpack(s: String) -> List<&2, U32>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{Chr{c}, t}:
      Stream.emit(8n, c, unpack(t))

def decode_more(+fuel: Nat, +n: U32, +t: Tree.Tree<U32>, +at: U32, +d: Huff.Decoder, +c: U32,
    got: {Bytes.get(Head.buf(n, t), at) == (Head.buf(n, t), Some{c}) : Bytes.Bytes & Maybe<&2, U32>}) ->
    {Huff.decode.go(1n+fuel, Head.buf(n, t), at, d) ==
      Maybe.bind(&2, Huff.Decoder, Huff.Decoder, Huff.decode.step(8n, c, d), next => Huff.decode.go(fuel, Head.buf(n, t), U32.add(at, 1), next)) : Maybe<&2, Huff.Decoder>}:
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.get(Head.buf(n, t), at), (Head.buf(n, t), Some{c}), got) :
    {Huff.with_number(Maybe<&2, Huff.Decoder>, _, b => byte => Maybe.bind(&2, Huff.Decoder, Huff.Decoder, Huff.decode.step(8n, byte, d),
        next => Huff.decode.go(fuel, b, U32.add(at, 1), next))) ==
      Maybe.bind(&2, Huff.Decoder, Huff.Decoder, Huff.decode.step(8n, c, d), next => Huff.decode.go(fuel, Head.buf(n, t), U32.add(at, 1), next)) : Maybe<&2, Huff.Decoder>}
  {==}

def read(+n: U32, +t: Tree.Tree<U32>, +at: U32, +c: U32, +lim: Nat, can: Wire.Canon(n, t), bound: Wire.Bounded(n, lim),
    fits: MNat.le(lim, Lemmas.pow2(32n)), +inside: MNat.lt(U32.to_nat(at), U32.to_nat(n)),
    eq: {Model.byte_at(Wire.text(n, t), U32.to_nat(at)) == c : U32}) ->
    {Bytes.get(Head.buf(n, t), at) == (Head.buf(n, t), Some{c}) : Bytes.Bytes & Maybe<&2, U32>}:
  %eq : {Bytes.get(Head.buf(n, t), at) == (Head.buf(n, t), Some{_}) : Bytes.Bytes & Maybe<&2, U32>}
  %Wire.octet(n, t, at, lim, can, bound, fits, inside) : {Bytes.get(Head.buf(n, t), at) == (Head.buf(n, t), Some{_}) : Bytes.Bytes & Maybe<&2, U32>}
  Head.get(n, t, at, Head.byte_fits(n, at, inside))

def observe(+n: U32, +t: Tree.Tree<U32>, +at: U32, +c: U32, +s: String,
    rest: {Lane.drop_s(U32.to_nat(at), Wire.text(n, t)) == SCon{Chr{c}, s} : String}) ->
    {Model.byte_at(Wire.text(n, t), U32.to_nat(at)) == c : U32}:
  %Equal.sym(U32, Model.byte_at(Wire.text(n, t), U32.to_nat(at)), Model.byte_at(Lane.drop_s(U32.to_nat(at), Wire.text(n, t)), 0n),
      Model.byte_at_drop(U32.to_nat(at), Wire.text(n, t))) : {_ == c : U32}
  %Equal.sym(String, Lane.drop_s(U32.to_nat(at), Wire.text(n, t)), SCon{Chr{c}, s}, rest) : {Model.byte_at(_, 0n) == c : U32}
  {==}

def tail_at(+k: Nat, +c: U32, +s: String, +bytes: String, rest: {Lane.drop_s(k, bytes) == SCon{Chr{c}, s} : String}) ->
    {Lane.drop_s(1n+k, bytes) == s : String}:
  %Equal.sym(Nat, 1n+k, Nat.add(k, 1n), MNat.add_comm(1n, k)) : {Lane.drop_s(_, bytes) == s : String}
  %Equal.sym(String, Lane.drop_s(Nat.add(k, 1n), bytes), Lane.drop_s(1n, Lane.drop_s(k, bytes)), Pad.drop_add(k, 1n, bytes)) : {_ == s : String}
  %Equal.sym(String, Lane.drop_s(k, bytes), SCon{Chr{c}, s}, rest) : {Lane.drop_s(1n, _) == s : String}
  {==}

def with_state(d: Maybe<&2, Huff.Decoder>, +s: String, +n: U32, +t: Tree.Tree<U32>, +at: U32,
    proof: @d: Huff.Decoder -> {Huff.decode.go(String.length(s), Head.buf(n, t), at, d) == Stream.consume(unpack(s), Some{d}) : Maybe<&2, Huff.Decoder>},
    none: {Stream.consume(unpack(s), None{}) == None{} : Maybe<&2, Huff.Decoder>}) ->
    {Maybe.bind(&2, Huff.Decoder, Huff.Decoder, d, d => Huff.decode.go(String.length(s), Head.buf(n, t), at, d)) ==
      Stream.consume(unpack(s), d) : Maybe<&2, Huff.Decoder>}:
  match d:
    case None{}:
      Equal.sym(Maybe<&2, Huff.Decoder>, Stream.consume(unpack(s), None{}), None{}, none)
    case Some{d}:
      proof(d)

def consume_none(xs: List<&2, U32>) -> {Stream.consume(xs, None{}) == None{} : Maybe<&2, Huff.Decoder>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, tail}:
      consume_none(tail)

def go(s: String, +n: U32, +t: Tree.Tree<U32>, +at: U32, +d: Huff.Decoder, +lim: Nat,
    +can: Wire.Canon(n, t), +bound: Wire.Bounded(n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)),
    +suf: {Lane.drop_s(U32.to_nat(at), Wire.text(n, t)) == s : String},
    +size: {Nat.add(U32.to_nat(at), String.length(s)) == U32.to_nat(n) : Nat}) ->
    {Huff.decode.go(String.length(s), Head.buf(n, t), at, d) == Stream.consume(unpack(s), Some{d}) : Maybe<&2, Huff.Decoder>}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +s}:
      +i = U32.to_nat(at)
      +k = String.length(s)
      +next = U32.add(at, 1)
      +i_bound : MNat.le(1n+i, U32.to_nat(n)) = (
        %size : MNat.le(1n+i, _)
        %Equal.sym(Nat, Nat.add(i, 1n+k), 1n+Nat.add(i, k), MNat.add_succ(i, k)) : MNat.le(1n+i, _)
        MNat.succ_le_succ(i, Nat.add(i, k), MNat.le_add_right(i, k)))
      +inc = Packed.add_one_nat(at, MNat.lt_of_le_of_lt(1n+i, U32.to_nat(n), Lemmas.pow2(32n), i_bound, Lemmas.u32_to_nat_lt(n)))
      suf2 : {Lane.drop_s(U32.to_nat(next), Wire.text(n, t)) == s : String} = (
        %Equal.sym(Nat, U32.to_nat(next), 1n+i, inc) : {Lane.drop_s(_, Wire.text(n, t)) == s : String}
        tail_at(i, c, s, Wire.text(n, t), suf))
      size2 : {Nat.add(U32.to_nat(next), k) == U32.to_nat(n) : Nat} = (
        %Equal.sym(Nat, U32.to_nat(next), 1n+i, inc) : {Nat.add(_, k) == U32.to_nat(n) : Nat}
        %MNat.add_succ(i, k) : {_ == U32.to_nat(n) : Nat}
        size)
      got = read(n, t, at, c, lim, can, bound, fits, MNat.lt_of_succ_le(i, U32.to_nat(n), i_bound), observe(n, t, at, c, s, suf))
      +ds = Huff.decode.step(8n, c, d)
      +rhs = Maybe.bind(&2, Huff.Decoder, Huff.Decoder, ds, new => Huff.decode.go(k, Head.buf(n, t), next, new))
      %Equal.sym(Maybe<&2, Huff.Decoder>, Huff.decode.go(1n+k, Head.buf(n, t), at, d), rhs, decode_more(k, n, t, at, d, c, got)) :
        {_ == Stream.consume(Stream.emit(8n, c, unpack(s)), Some{d}) : Maybe<&2, Huff.Decoder>}
      %Equal.sym(Maybe<&2, Huff.Decoder>, Stream.consume(Stream.emit(8n, c, unpack(s)), Some{d}),
          Stream.consume(unpack(s), ds), Stream.chunk(8n, c, unpack(s), Some{d})) : {rhs == _ : Maybe<&2, Huff.Decoder>}
      with_state(ds, s, n, t, next, new => go(s, n, t, next, new, lim, can, bound, fits, suf2, size2), consume_none(unpack(s)))

def decoded(+n: U32, +t: Tree.Tree<U32>, +lim: Nat, +canon: Wire.Canon(n, t), +bound: Wire.Bounded(n, lim),
    +fits: MNat.le(lim, Lemmas.pow2(32n))) ->
    {Huff.decode(Head.buf(n, t)) == Huff.decode.finish(Stream.consume(unpack(Wire.text(n, t)), Some{Huff.Decoder{0, 0, SNil{}}})) : Maybe<&2, String>}:
  +s = Wire.text(n, t)
  +d : Huff.Decoder = Huff.Decoder{0, 0, SNil{}}
  +len = Wire.length(n, t, lim, canon, bound, fits)
  %len : {Huff.decode.finish(Huff.decode.go(_, Head.buf(n, t), 0, d)) == Huff.decode.finish(Stream.consume(unpack(s), Some{d})) : Maybe<&2, String>}
  Equal.cong(Maybe<&2, Huff.Decoder>, Maybe<&2, String>, Huff.decode.finish,
    Huff.decode.go(String.length(s), Head.buf(n, t), 0, d), Stream.consume(unpack(s), Some{d}),
    go(s, n, t, 0, d, lim, canon, bound, fits, {==}, len))
