# The packed chunk reader, with array operations replaced by their tree models.
import Base
import ./pure.bend as Http
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree

def buf(+len: U32, +t: Tree.Tree<U32>) -> Bytes.Bytes:
  Bytes.Bytes{len, Tree.reify(U32, t)}

def slice(+len: U32, +t: Tree.Tree<U32>, +i: U32, +n: U32) -> Bytes.Bytes:
  buf(Slice.slice_count(i, n, len), Slice.slice_tree(i, n, len, t))

def get(ok: Bool, +t: Tree.Tree<U32>, +i: U32) -> Maybe<&2, U32>:
  match ok:
    case True{}:
      Some{Packed.peek(t, i)}
    case False{}:
      None{}

def get_tree(ok: Bool, +len: U32, +t: Tree.Tree<U32>, +i: U32) ->
    {Bytes.get.if(ok, len, Tree.reify(U32, t), i) == (buf(len, t), get(ok, t, i)) : Bytes.Bytes & Maybe<&2, U32>}:
  match ok:
    case True{}:
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), i), (Tree.reify(U32, t), Packed.peek(t, i)), Hub.peek(t, i)) :
        {Bytes.get.some(len, _) == (buf(len, t), get(True{}, t, i)) : Bytes.Bytes & Maybe<&2, U32>}
      {==}
    case False{}:
      {==}

type BulkState is Type:
  BulkState{go: Bool, i: U32, st: Http.Dc, parts: List<&1, Bytes.Bytes>}

def moved(+len: U32, +i: U32, +st: Http.Dc, parts: List<&1, Bytes.Bytes>) -> BulkState:
  BulkState{Bool.and(U32.is_lt(i, len), Http.dc.live(st)), i, st, parts}

def next(m: BulkState, +len: U32, +t: Tree.Tree<U32>) -> Bool & Http.Cs:
  BulkState{go, i, st, parts} = m
  (go, Http.Cs{buf(len, t), i, st, parts})

def byte(m: Maybe<&2, U32>, +len: U32, +i: U32, st: Http.Dc, parts: List<&1, Bytes.Bytes>) -> BulkState:
  match m:
    case None{}:
      moved(len, i, Http.DcBad{}, parts)
    case Some{c}:
      moved(len, U32.add(i, 1), Http.dc.step(st, c), parts)

def step(+len: U32, +t: Tree.Tree<U32>, +i: U32, +st: Http.Dc, parts: List<&1, Bytes.Bytes>) -> BulkState:
  match st:
    case Http.DcDone{}:
      BulkState{False{}, i, Http.DcDone{}, parts}
    case Http.DcBad{}:
      BulkState{False{}, i, Http.DcBad{}, parts}
    case Http.DcData{+k}:
      +n = U32.min(k, U32.sub(len, i))
      moved(len, U32.add(i, n), Http.dc.data(k, n), Con{slice(len, t, i, n), parts})
    case other:
      byte(get(U32.is_lt(i, len), t, i), len, i, other, parts)

def byte_tree(m: Maybe<&2, U32>, +len: U32, +t: Tree.Tree<U32>, +i: U32, +st: Http.Dc, -parts: List<&1, Bytes.Bytes>) ->
    {Http.ck.byte(len, i, st, parts, (buf(len, t), m)) == next(byte(m, len, i, st, parts), len, t) : Bool & Http.Cs}:
  match m:
    case None{}:
      {==}
    case Some{c}:
      {==}

def step_byte(+len: U32, +t: Tree.Tree<U32>, +i: U32, +st: Http.Dc, -parts: List<&1, Bytes.Bytes>) ->
    {Http.ck.byte(len, i, st, parts, Bytes.get(buf(len, t), i)) ==
      next(byte(get(U32.is_lt(i, len), t, i), len, i, st, parts), len, t) : Bool & Http.Cs}:
  +ok = U32.is_lt(i, len)
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.get(buf(len, t), i), (buf(len, t), get(ok, t, i)), get_tree(ok, len, t, i)) :
    {Http.ck.byte(len, i, st, parts, _) == next(byte(get(ok, t, i), len, i, st, parts), len, t) : Bool & Http.Cs}
  byte_tree(get(ok, t, i), len, t, i, st, parts)

def step_tree(+st: Http.Dc, +len: U32, +t: Tree.Tree<U32>, +i: U32, -parts: List<&1, Bytes.Bytes>) ->
    {Http.ck.step(len, Http.Cs{buf(len, t), i, st, parts}) == next(step(len, t, i, st, parts), len, t) : Bool & Http.Cs}:
  match st:
    case Http.DcDone{}:
      {==}
    case Http.DcBad{}:
      {==}
    case Http.DcData{+k}:
      +n = U32.min(k, U32.sub(len, i))
      %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(buf(len, t), i, n), (buf(len, t), slice(len, t, i, n)), Hub.slice_bridge(len, t, i, n)) :
        {Http.ck.data(len, i, k, n, parts, _) == next(step(len, t, i, Http.DcData{k}, parts), len, t) : Bool & Http.Cs}
      {==}
    case Http.DcSize{a, b}:
      step_byte(len, t, i, Http.DcSize{a, b}, parts)
    case Http.DcExt{n}:
      step_byte(len, t, i, Http.DcExt{n}, parts)
    case Http.DcSizeLf{n}:
      step_byte(len, t, i, Http.DcSizeLf{n}, parts)
    case Http.DcDataCr{}:
      step_byte(len, t, i, Http.DcDataCr{}, parts)
    case Http.DcDataLf{}:
      step_byte(len, t, i, Http.DcDataLf{}, parts)
    case Http.DcTr{j}:
      step_byte(len, t, i, Http.DcTr{j}, parts)

def finish(+len: U32, +t: Tree.Tree<U32>, +i: U32, st: Http.Dc, parts: List<&1, Bytes.Bytes>) -> Http.Ck:
  Http.Ck{st, parts, slice(len, t, i, U32.sub(len, i))}

def finish_tree(+len: U32, +t: Tree.Tree<U32>, +i: U32, +st: Http.Dc, -parts: List<&1, Bytes.Bytes>) ->
    {Http.ck.end(len, Http.Cs{buf(len, t), i, st, parts}) == finish(len, t, i, st, parts) : Http.Ck}:
  +n = U32.sub(len, i)
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(buf(len, t), i, n), (buf(len, t), slice(len, t, i, n)), Hub.slice_bridge(len, t, i, n)) :
    {Http.ck.rest(st, parts, _) == finish(len, t, i, st, parts) : Http.Ck}
  {==}

def feed(f: Nat, m: BulkState, +len: U32, +t: Tree.Tree<U32>) -> Http.Ck:
  match f m:
    case 1n+p BulkState{True{}, i, st, parts}:
      feed(p, step(len, t, i, st, parts), len, t)
    case _ BulkState{go, i, st, parts}:
      finish(len, t, i, st, parts)

def feed_tree(f: Nat, m: BulkState, +len: U32, +t: Tree.Tree<U32>) ->
    {Http.ck.feed(f, len, next(m, len, t)) == feed(f, m, len, t) : Http.Ck}:
  match f m:
    case 0n BulkState{go, i, st, parts}:
      finish_tree(len, t, i, st, parts)
    case 1n+p BulkState{False{}, i, st, parts}:
      finish_tree(len, t, i, st, parts)
    case 1n+ +p BulkState{True{}, +i, +st, parts}:
      %Equal.sym(Bool & Http.Cs, Http.ck.step(len, Http.Cs{buf(len, t), i, st, parts}),
          next(step(len, t, i, st, parts), len, t), step_tree(st, len, t, i, parts)) :
        {Http.ck.feed(p, len, _) == feed(p, step(len, t, i, st, parts), len, t) : Http.Ck}
      feed_tree(p, step(len, t, i, st, parts), len, t)

def ck_tree(+len: U32, +t: Tree.Tree<U32>, +st: Http.Dc, parts: List<&1, Bytes.Bytes>) ->
    {Http.ck(buf(len, t), st, parts) == feed(U32.to_nat(len), moved(len, 0, st, parts), len, t) : Http.Ck}:
  feed_tree(U32.to_nat(len), moved(len, 0, st, parts), len, t)
