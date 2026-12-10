import Base
import ./header-source-proof.bend as Header
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def cursor(+len: U32, +t: Tree.Tree<U32>, pos: U32, start: U32, end: U32) -> Bytes.Cursor:
  Bytes.Cursor{Bytes.Bytes{len, Tree.reify(U32, t)}, pos, start, end}

def Keep(-T: Type, +len: U32, +t: Tree.Tree<U32>, -r: Bytes.Cursor & T) -> Type:
  &p: U32 -> &s: U32 -> &e: U32 -> &v: T -> {r == (cursor(len, t, p, s, e), v) : Bytes.Cursor & T}

def read.done(~T: Data, +len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, +n: U32, m: Maybe<&2, T>) ->
  Keep(Maybe<&2, T>, len, t, Bytes.Cursor.read.done(~T, p, s, e, n, (Bytes.Bytes{len, Tree.reify(U32, t)}, m))):
  match m:
    case None{}:
      (p, s, e, None{}, {==})
    case Some{v}:
      (U32.add(p, n), s, e, Some{v}, {==})

def read.pass(~T: Data, +len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, +n: U32,
  -r: Bytes.Bytes & Maybe<&2, T>, h: Header.Read(T, len, t, r)) -> Keep(Maybe<&2, T>, len, t, Bytes.Cursor.read.done(~T, p, s, e, n, r)):
  (m, eq) = h
  %Equal.sym(Bytes.Bytes & Maybe<&2, T>, r, (Bytes.Bytes{len, Tree.reify(U32, t)}, m), eq) :
    Keep(Maybe<&2, T>, len, t, Bytes.Cursor.read.done(~T, p, s, e, n, _))
  read.done(~T, len, t, p, s, e, n, m)

def read.if(~T: Data, ~reader: Bytes.Bytes -> @+i: U32 -> Bytes.Bytes & Maybe<&2, T>, checked: Bool,
  +len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, +n: U32,
  ok: {checked == Bytes.Cursor.fits(len, p, s, e, n) : Bool}, cert: Header.Read(T, len, t, reader(Bytes.Bytes{len, Tree.reify(U32, t)}, p))) ->
  Keep(Maybe<&2, T>, len, t, Bytes.Cursor.read(~T, ~reader, cursor(len, t, p, s, e), n)):
  match checked:
    case False{}:
      %ok : Keep(Maybe<&2, T>, len, t, Bytes.Cursor.read.if(~T, ~reader, _, cursor(len, t, p, s, e), n))
      (p, s, e, None{}, {==})
    case True{}:
      %ok : Keep(Maybe<&2, T>, len, t, Bytes.Cursor.read.if(~T, ~reader, _, cursor(len, t, p, s, e), n))
      read.pass(~T, len, t, p, s, e, n, reader(Bytes.Bytes{len, Tree.reify(U32, t)}, p), cert)

def read(~T: Data, ~reader: Bytes.Bytes -> @+i: U32 -> Bytes.Bytes & Maybe<&2, T>, +len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, +n: U32,
  cert: Header.Read(T, len, t, reader(Bytes.Bytes{len, Tree.reify(U32, t)}, p))) ->
  Keep(Maybe<&2, T>, len, t, Bytes.Cursor.read(~T, ~reader, cursor(len, t, p, s, e), n)):
  read.if(~T, ~reader, Bytes.Cursor.fits(len, p, s, e, n), len, t, p, s, e, n, {==}, cert)

def seek(checked: Bool, +len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, +q: U32) ->
  Keep(Bool, len, t, Bytes.Cursor.seek.if(checked, cursor(len, t, p, s, e), q)):
  match checked:
    case False{}:
      (p, s, e, False{}, {==})
    case True{}:
      (q, s, e, True{}, {==})

def region(checked: Bool, +len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, +n: U32) ->
  Keep(Maybe<&1, Bytes.CursorLimit>, len, t, Bytes.Cursor.region.if(checked, cursor(len, t, p, s, e), n)):
  match checked:
    case False{}:
      (p, s, e, None{}, {==})
    case True{}:
      +q = U32.add(p, n)
      (p, p, q, Some{Bytes.CursorLimit{q, s, e}}, {==})

def chain(-A: Type, -B: Type, +len: U32, +t: Tree.Tree<U32>, -r: Bytes.Cursor & A,
  -f: Bytes.Cursor & A -> Bytes.Cursor & B, h: Keep(A, len, t, r),
  go: @+p: U32 -> @+s: U32 -> @+e: U32 -> @x: A -> Keep(B, len, t, f((cursor(len, t, p, s, e), x)))) ->
  Keep(B, len, t, f(r)):
  (p, s, e, x, eq) = h
  %Equal.sym(Bytes.Cursor & A, r, (cursor(len, t, p, s, e), x), eq) : Keep(B, len, t, f(_))
  go(p, s, e, x)
