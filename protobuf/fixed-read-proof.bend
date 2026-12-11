import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import ../bytes/b64rt-proof.bend as RT
import ../bytes/hub-proof.bend as Hub
import ./protobuf.bend as P
import ./cursor-proof.bend as C

def little_endian(+t: Tree.Tree<U32>, +p: U32) -> U32:
  +j = U32.sub(U32.add(p, 4), 1)
  RT.ugo(4n, t, j, False{}, 0, Packed.peek(t, j))

def read_if(ok: Bool, +w: C.PbWindow) -> C.PbWindow & Maybe<&2, U32>:
  match ok:
    case False{}:
      (w, None{})
    case True{}:
      C.PbWindow{n, +t, +pos, start, end} = w
      (C.PbWindow{n, t, U32.add(pos, 4), start, end}, Some{little_endian(t, pos)})

def read(w: C.PbWindow) -> C.PbWindow & Maybe<&2, U32>:
  C.PbWindow{+n, t, +p, +s, +e} = w
  read_if(Bool.and(B.Cursor.fits(n, p, s, e, 4), B.fits(n, p, 4)), C.PbWindow{n, t, p, s, e})

def read_exact_if(cursor_ok: Bool, fits: Bool, +n: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32,
    ef: {B.fits(n, p, 4) == fits : Bool}) ->
    {B.Cursor.read.if(~U32, ~B.get.u32le, cursor_ok, C.cursor(C.PbWindow{n, t, p, s, e}), 4) ==
      C.lift(~U32, read_if(Bool.and(cursor_ok, fits), C.PbWindow{n, t, p, s, e})) : B.Cursor & Maybe<&2, U32>}:
  match cursor_ok fits:
    case False{} _:
      {==}
    case True{} False{}:
      %Equal.sym(Bool, B.fits(n, p, 4), False{}, ef) :
        {B.Cursor.read.done(~U32, p, s, e, 4, B.uint.if(_, n, Tree.reify(U32, t), p, 4, False{})) == (C.cursor(C.PbWindow{n, t, p, s, e}), None{}) : B.Cursor & Maybe<&2, U32>}
      {==}
    case True{} True{}:
      +j = U32.sub(U32.add(p, 4), 1)
      -rhs : B.Cursor & Maybe<&2, U32> = (C.cursor(C.PbWindow{n, t, U32.add(p, 4), s, e}), Some{little_endian(t, p)})
      %Equal.sym(Bool, B.fits(n, p, 4), True{}, ef) :
        {B.Cursor.read.done(~U32, p, s, e, 4, B.uint.if(_, n, Tree.reify(U32, t), p, 4, False{})) == rhs : B.Cursor & Maybe<&2, U32>}
      %Equal.sym(Array<U32> & U32, B.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), Packed.peek(t, j)), Hub.peek(t, j)) :
        {B.Cursor.read.done(~U32, p, s, e, 4, B.get.some(n, B.uint.go(4n, _, j, False{}, 0))) == rhs : B.Cursor & Maybe<&2, U32>}
      %Equal.sym(Array<U32> & U32, B.uint.go(4n, (Tree.reify(U32, t), Packed.peek(t, j)), j, False{}, 0),
        (Tree.reify(U32, t), little_endian(t, p)), Hub.ugo(4n, t, j, False{}, 0, Packed.peek(t, j))) :
        {B.Cursor.read.done(~U32, p, s, e, 4, B.get.some(n, _)) == rhs : B.Cursor & Maybe<&2, U32>}
      {==}

def exact(w: C.PbWindow) -> {B.Cursor.u32le(C.cursor(w)) == C.lift(~U32, read(w)) : B.Cursor & Maybe<&2, U32>}:
  C.PbWindow{+n, t, +p, +s, +e} = w
  read_exact_if(B.Cursor.fits(n, p, s, e, 4), B.fits(n, p, 4), n, t, p, s, e, {==})

type Fixed<-A: Data> is Data:
  FixedRead{window: C.PbWindow, value: A}
  FixedFail{}

def view(~A: Data, r: Fixed<A>) -> Result<&2, &1, P.Error, B.Cursor & A>:
  match r:
    case FixedRead{w, v}: Done{(C.cursor(w), v)}
    case FixedFail{}: Fail{P.Incomplete{}}

def result(r: C.PbWindow & Maybe<&2, U32>) -> Fixed<U32>:
  (w, v) = r
  match v:
    case None{}: FixedFail{}
    case Some{x}: FixedRead{w, x}

def exact_result(r: C.PbWindow & Maybe<&2, U32>) ->
    {P.read32.result(C.lift(~U32, r)) == view(~U32, result(r)) : Result<&2, &1, P.Error, B.Cursor & U32>}:
  (w, v) = r
  match v:
    case None{}: {==}
    case Some{x}: {==}

def fixed32(+w: C.PbWindow) -> {P.read32(C.cursor(w)) == view(~U32, result(read(w))) : Result<&2, &1, P.Error, B.Cursor & U32>}:
  %Equal.sym(B.Cursor & Maybe<&2, U32>, B.Cursor.u32le(C.cursor(w)), C.lift(~U32, read(w)), exact(w)) :
    {P.read32.result(_) == view(~U32, result(read(w))) : Result<&2, &1, P.Error, B.Cursor & U32>}
  exact_result(read(w))

def high(l: U32, r: Fixed<U32>) -> Fixed<P.Word64>:
  match r:
    case FixedFail{}: FixedFail{}
    case FixedRead{w, h}: FixedRead{w, P.Word64{h, l}}

def full(r: Fixed<U32>) -> Fixed<P.Word64>:
  match r:
    case FixedFail{}: FixedFail{}
    case FixedRead{w, l}: high(l, result(read(w)))

def exact_high(+l: U32, r: Fixed<U32>) ->
    {Result.bind(&2, &1, P.Error, B.Cursor & U32, B.Cursor & P.Word64, view(~U32, r), v => P.read64.hi(l, v)) ==
      view(~P.Word64, high(l, r)) : Result<&2, &1, P.Error, B.Cursor & P.Word64>}:
  match r:
    case FixedFail{}: {==}
    case FixedRead{w, h}: {==}

def exact_full(r: Fixed<U32>) ->
    {Result.bind(&2, &1, P.Error, B.Cursor & U32, B.Cursor & P.Word64, view(~U32, r), v => P.read64.lo(v)) ==
      view(~P.Word64, full(r)) : Result<&2, &1, P.Error, B.Cursor & P.Word64>}:
  match r:
    case FixedFail{}: {==}
    case FixedRead{+w, +l}:
      %Equal.sym(Result<&2, &1, P.Error, B.Cursor & U32>, P.read32(C.cursor(w)), view(~U32, result(read(w))), fixed32(w)) :
        {Result.bind(&2, &1, P.Error, B.Cursor & U32, B.Cursor & P.Word64, _, v => P.read64.hi(l, v)) ==
          view(~P.Word64, high(l, result(read(w)))) : Result<&2, &1, P.Error, B.Cursor & P.Word64>}
      exact_high(l, result(read(w)))

def fixed64(+w: C.PbWindow) -> {P.read64(C.cursor(w)) == view(~P.Word64, full(result(read(w)))) : Result<&2, &1, P.Error, B.Cursor & P.Word64>}:
  %Equal.sym(Result<&2, &1, P.Error, B.Cursor & U32>, P.read32(C.cursor(w)), view(~U32, result(read(w))), fixed32(w)) :
    {Result.bind(&2, &1, P.Error, B.Cursor & U32, B.Cursor & P.Word64, _, v => P.read64.lo(v)) ==
      view(~P.Word64, full(result(read(w)))) : Result<&2, &1, P.Error, B.Cursor & P.Word64>}
  exact_full(result(read(w)))
