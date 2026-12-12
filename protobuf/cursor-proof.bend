import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ./protobuf.bend as P

type PbWindow is Data:
  PbWindow{length: U32, words: Tree.Tree<U32>, position: U32, start: U32, end: U32}

def cursor(w: PbWindow) -> B.Cursor:
  PbWindow{n, t, p, s, e} = w
  B.Cursor{B.Bytes{n, Tree.reify(U32, t)}, p, s, e}

def at(+w: PbWindow, p: U32) -> PbWindow:
  PbWindow{n, t, old, s, e} = w
  PbWindow{n, t, p, s, e}

def lift(~A: Data, r: PbWindow & Maybe<&2, A>) -> B.Cursor & Maybe<&2, A>:
  (w, v) = r
  (cursor(w), v)

def read_byte(ok: Bool, +w: PbWindow, +p: U32, v: U32) -> PbWindow & Maybe<&2, U32>:
  match ok:
    case True{}:
      (at(w, U32.add(p, 1)), Some{v})
    case False{}:
      (w, None{})

def readable(+n: U32, +p: U32, +s: U32, +e: U32) -> Bool:
  Bool.and(B.Cursor.fits(n, p, s, e, 1), U32.is_lt(p, n))

def u8(w: PbWindow) -> PbWindow & Maybe<&2, U32>:
  PbWindow{+n, +t, +p, +s, +e} = w
  read_byte(readable(n, p, s, e), PbWindow{n, t, p, s, e}, p, Packed.peek(t, p))

def if_read(fits: Bool, inside: Bool, +n: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32,
    eq: {U32.is_lt(p, n) == inside : Bool}) ->
    {B.Cursor.read.if(~U32, ~B.get, fits, cursor(PbWindow{n, t, p, s, e}), 1) ==
      lift(~U32, read_byte(Bool.and(fits, inside), PbWindow{n, t, p, s, e}, p, Packed.peek(t, p))) : B.Cursor & Maybe<&2, U32>}:
  match fits inside:
    case False{} _:
      {==}
    case True{} False{}:
      %Equal.sym(Bool, U32.is_lt(p, n), False{}, eq) :
        {B.Cursor.read.done(~U32, p, s, e, 1, B.get.if(_, n, Tree.reify(U32, t), p)) == (cursor(PbWindow{n, t, p, s, e}), None{}) : B.Cursor & Maybe<&2, U32>}
      {==}
    case True{} True{}:
      +v = Packed.peek(t, p)
      %Equal.sym(Bool, U32.is_lt(p, n), True{}, eq) :
        {B.Cursor.read.done(~U32, p, s, e, 1, B.get.if(_, n, Tree.reify(U32, t), p)) ==
          (cursor(PbWindow{n, t, U32.add(p, 1), s, e}), Some{v}) : B.Cursor & Maybe<&2, U32>}
      %Equal.sym(Array<U32> & U32, B.peek(Tree.reify(U32, t), p), (Tree.reify(U32, t), v), Hub.peek(t, p)) :
        {B.Cursor.read.done(~U32, p, s, e, 1, B.get.some(n, _)) ==
          (cursor(PbWindow{n, t, U32.add(p, 1), s, e}), Some{v}) : B.Cursor & Maybe<&2, U32>}
      {==}

def byte(w: PbWindow) -> {B.Cursor.u8(cursor(w)) == lift(~U32, u8(w)) : B.Cursor & Maybe<&2, U32>}:
  PbWindow{+n, t, +p, +s, +e} = w
  if_read(B.Cursor.fits(n, p, s, e, 1), U32.is_lt(p, n), n, t, p, s, e, {==})

def classify(+i: U32, +last: U32, +max: U32, r: PbWindow & Maybe<&2, U32>) -> PbWindow & Maybe<&2, P.VarintByte>:
  (w, m) = r
  match m:
    case None{}:
      (w, None{})
    case Some{+b}:
      (w, Some{P.VarintByte{Bool.and(U32.is_eq(i, last), U32.is_gt(b, max)), U32.is_lt(b, 128), b}})

def classify_exact(+i: U32, +last: U32, +max: U32, r: PbWindow & Maybe<&2, U32>) ->
    {P.varint.read.result(i, last, max, lift(~U32, r)) == lift(~P.VarintByte, classify(i, last, max, r)) : B.Cursor & Maybe<&2, P.VarintByte>}:
  (w, m) = r
  match m:
    case None{}:
      {==}
    case Some{b}:
      {==}

def varint(+i: U32, +last: U32, +max: U32, +w: PbWindow) ->
    {P.varint.read(i, last, max, cursor(w)) == lift(~P.VarintByte, classify(i, last, max, u8(w))) : B.Cursor & Maybe<&2, P.VarintByte>}:
  %Equal.sym(B.Cursor & Maybe<&2, U32>, B.Cursor.u8(cursor(w)), lift(~U32, u8(w)), byte(w)) :
    {P.varint.read.result(i, last, max, _) == lift(~P.VarintByte, classify(i, last, max, u8(w))) : B.Cursor & Maybe<&2, P.VarintByte>}
  classify_exact(i, last, max, u8(w))
