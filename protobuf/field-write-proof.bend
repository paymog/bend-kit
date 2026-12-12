import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../bytes/put-proof.bend as Put
import ./protobuf.bend as P
import ./varint-encode-proof.bend as V

def poke32_if(ok: Bool, t: Tree.Tree<U32>, p: U32, v: U32) -> Tree.Tree<U32>:
  match ok:
    case False{}: t
    case True{}: Put.put.go(4n, t, p, True{}, v)

def put32(+n: U32, t: Tree.Tree<U32>, +p: U32, v: U32) -> Tree.Tree<U32>:
  poke32_if(B.fits(n, p, 4), t, p, v)

def set_exact(ok: Bool, +n: U32, +t: Tree.Tree<U32>, +p: U32, +v: U32) ->
    {B.put.if(ok, n, Tree.reify(U32, t), p, 4, False{}, v) == V.bytes(n, poke32_if(ok, t, p, v)) : B.Bytes}:
  match ok:
    case False{}: {==}
    case True{}:
      Equal.cong(Array<U32>, B.Bytes, a => B.Bytes{n, a}, B.put.go(4n, Tree.reify(U32, t), p, True{}, v), Tree.reify(U32, Put.put.go(4n, t, p, True{}, v)),
        Equal.sym(Array<U32>, Tree.reify(U32, Put.put.go(4n, t, p, True{}, v)), B.put.go(4n, Tree.reify(U32, t), p, True{}, v), Hub.put(4n, t, p, True{}, v)))

def fixed32(ok: Bool, +n: U32, t: Tree.Tree<U32>, v: U32) -> V.Written:
  match ok:
    case False{}: V.WriteFail{P.Limit{}}
    case True{}:
      +end = U32.add(n, 4)
      V.Wrote{end, put32(end, Packed.grow(n, t, end), n, v)}

def fixed32_exact(ok: Bool, +n: U32, +t: Tree.Tree<U32>, +v: U32) ->
    {P.write_fixed32.limit(ok, n, Tree.reify(U32, t), v) == V.view(fixed32(ok, n, t, v)) : Result<&2, &1, P.Error, B.Bytes>}:
  match ok:
    case False{}: {==}
    case True{}:
      +end = U32.add(n, 4)
      +grown = Packed.grow(n, t, end)
      %Equal.sym(Array<U32>, B.grow(n, Tree.reify(U32, t), end), Tree.reify(U32, grown), Hub.grow_bridge(n, t, end)) :
        {Done{B.set.u32le(B.Bytes{end, _}, n, v)} == Done{V.bytes(end, put32(end, grown, n, v))} : Result<&2, &1, P.Error, B.Bytes>}
      Equal.cong(B.Bytes, Result<&2, &1, P.Error, B.Bytes>, a => Done{a}, B.set.u32le(V.bytes(end, grown), n, v), V.bytes(end, put32(end, grown, n, v)), set_exact(B.fits(end, n, 4), end, grown, n, v))

def fixed64(ok: Bool, +n: U32, t: Tree.Tree<U32>, w: P.Word64) -> V.Written:
  match ok:
    case False{}: V.WriteFail{P.Limit{}}
    case True{}:
      P.Word64{h, l} = w
      +end = U32.add(n, 8)
      V.Wrote{end, put32(end, put32(end, Packed.grow(n, t, end), n, l), U32.add(n, 4), h)}

def fixed64_exact(ok: Bool, +n: U32, +t: Tree.Tree<U32>, w: P.Word64) ->
    {P.write_fixed64.limit(ok, n, Tree.reify(U32, t), w) == V.view(fixed64(ok, n, t, w)) : Result<&2, &1, P.Error, B.Bytes>}:
  match ok:
    case False{}: {==}
    case True{}:
      P.Word64{+h, +l} = w
      +end = U32.add(n, 8)
      +next = U32.add(n, 4)
      +grown = Packed.grow(n, t, end)
      +low = put32(end, grown, n, l)
      -out : Result<&2, &1, P.Error, B.Bytes> = Done{V.bytes(end, put32(end, low, next, h))}
      %Equal.sym(Array<U32>, B.grow(n, Tree.reify(U32, t), end), Tree.reify(U32, grown), Hub.grow_bridge(n, t, end)) :
        {Done{B.set.u32le(B.set.u32le(B.Bytes{end, _}, n, l), next, h)} == out : Result<&2, &1, P.Error, B.Bytes>}
      %Equal.sym(B.Bytes, B.set.u32le(V.bytes(end, grown), n, l), V.bytes(end, low), set_exact(B.fits(end, n, 4), end, grown, n, l)) :
        {Done{B.set.u32le(_, next, h)} == out : Result<&2, &1, P.Error, B.Bytes>}
      Equal.cong(B.Bytes, Result<&2, &1, P.Error, B.Bytes>, a => Done{a}, B.set.u32le(V.bytes(end, low), next, h), V.bytes(end, put32(end, low, next, h)), set_exact(B.fits(end, next, 4), end, low, next, h))

def append(ok: Bool, +n: U32, t: Tree.Tree<U32>, +len: U32, b: Tree.Tree<U32>) -> V.Written:
  match ok:
    case False{}: V.WriteFail{P.Limit{}}
    case True{}: V.Wrote{U32.add(n, len), Packed.append(n, t, len, b)}

def append_exact(ok: Bool, +n: U32, +t: Tree.Tree<U32>, +len: U32, +b: Tree.Tree<U32>) ->
    {P.append.limit(ok, V.bytes(n, t), V.bytes(len, b)) == V.view(append(ok, n, t, len, b)) : Result<&2, &1, P.Error, B.Bytes>}:
  match ok:
    case False{}: {==}
    case True{}:
      Equal.cong(B.Bytes, Result<&2, &1, P.Error, B.Bytes>, a => Done{a}, B.append(V.bytes(n, t), V.bytes(len, b)), V.bytes(U32.add(n, len), Packed.append(n, t, len, b)), Hub.append_bridge(n, t, len, b))
