import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ../lemmas/array.bend as Tree
import ../bytes/slice-proof.bend as S
import ../bytes/hub-proof.bend as Hub
import ./protobuf.bend as P
import ./cursor-proof.bend as C
import ./varint-decode-proof.bend as V

type BlobRead is Data:
  SliceRead{window: C.PbWindow, length: U32, words: Tree.Tree<U32>}
  SliceFail{error: P.Error}

def view(r: BlobRead) -> Result<&2, &1, P.Error, B.Cursor & B.Bytes>:
  match r:
    case SliceFail{e}: Fail{e}
    case SliceRead{w, n, t}: Done{(C.cursor(w), B.Bytes{n, Tree.reify(U32, t)})}

def fits(ok: Bool, +n: U32, +w: C.PbWindow) -> BlobRead:
  match ok:
    case False{}: SliceFail{P.Incomplete{}}
    case True{}:
      C.PbWindow{+len, t, +p, s, e} = w
      SliceRead{C.at(w, U32.add(p, n)), S.slice_count(p, n, len), S.slice_tree(p, n, len, t)}

def length(ok: Bool, +w: C.PbWindow, +n: U32) -> BlobRead:
  match ok:
    case False{}: SliceFail{P.Malformed{}}
    case True{}:
      C.PbWindow{len, t, +p, s, +e} = w
      fits(B.fits(e, p, n), n, w)

def exact_fits(ok: Bool, +len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, +n: U32) ->
    {P.read_blob.fits(ok, C.cursor(C.PbWindow{len, t, p, s, e}), n) == view(fits(ok, n, C.PbWindow{len, t, p, s, e})) : Result<&2, &1, P.Error, B.Cursor & B.Bytes>}:
  match ok:
    case False{}: {==}
    case True{}:
      +count = S.slice_count(p, n, len)
      +payload = S.slice_tree(p, n, len, t)
      -data : B.Bytes & B.Bytes = (B.Bytes{len, Tree.reify(U32, t)}, B.Bytes{count, Tree.reify(U32, payload)})
      %Equal.sym(B.Bytes & B.Bytes, B.slice(B.Bytes{len, Tree.reify(U32, t)}, p, n), data, Hub.slice_bridge(len, t, p, n)) :
        {P.read_blob.slice(U32.add(p, n), s, e, _) == view(fits(True{}, n, C.PbWindow{len, t, p, s, e})) : Result<&2, &1, P.Error, B.Cursor & B.Bytes>}
      {==}

def exact_length(ok: Bool, w: C.PbWindow, +n: U32) ->
    {P.read_blob.length(ok, C.cursor(w), n) == view(length(ok, w, n)) : Result<&2, &1, P.Error, B.Cursor & B.Bytes>}:
  match ok:
    case False{}: {==}
    case True{}:
      C.PbWindow{len, t, +p, s, +e} = w
      exact_fits(B.fits(e, p, n), len, t, p, s, e, n)

def word(r: V.Read) -> BlobRead:
  match r:
    case V.VFail{e}: SliceFail{e}
    case V.VRead{w, P.Word64{hi, +lo}}:
      length(Bool.and(U32.is_zero(hi), U32.is_le(lo, 2147483647)), w, lo)

def exact_word(r: V.Read) ->
    {Result.bind(&2, &1, P.Error, B.Cursor & P.Word64, B.Cursor & B.Bytes, V.view(r), v => P.read_blob.word(v)) == view(word(r)) : Result<&2, &1, P.Error, B.Cursor & B.Bytes>}:
  match r:
    case V.VFail{e}: {==}
    case V.VRead{w, P.Word64{hi, +lo}}:
      exact_length(Bool.and(U32.is_zero(hi), U32.is_le(lo, 2147483647)), w, lo)

def exact(+w: C.PbWindow) ->
    {P.read_blob(C.cursor(w)) == view(word(V.go(5n, C.classify(0, 4, 15, C.u8(w)), 0, 4, 15, P.Word64{0, 0}))) : Result<&2, &1, P.Error, B.Cursor & B.Bytes>}:
  +r = V.go(5n, C.classify(0, 4, 15, C.u8(w)), 0, 4, 15, P.Word64{0, 0})
  %Equal.sym(Result<&2, &1, P.Error, B.Cursor & P.Word64>, P.read_varint32(C.cursor(w)), V.view(r), V.read(5n, 4, 15, w)) :
    {Result.bind(&2, &1, P.Error, B.Cursor & P.Word64, B.Cursor & B.Bytes, _, v => P.read_blob.word(v)) == view(word(r)) : Result<&2, &1, P.Error, B.Cursor & B.Bytes>}
  exact_word(r)
