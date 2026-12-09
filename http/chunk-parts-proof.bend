import Base
import ./pure.bend as Http
import ./body-concat-proof.bend as Body
import ./head-resume-proof.bend as Head
import ./packed-chunk-proof.bend as Bulk
import ../bytes/LAWS.bend as ByteLaws
import ../bytes/buffer-proof.bend as Buffer
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def Parts(-ps: List<&1, Bytes.Bytes>) -> Type:
  &xs: Body.Pieces() -> {Body.buffers(xs) == ps : List<&1, Bytes.Bytes>} & ByteLaws.all_canonical(Buffer.rl(xs))

def add(+n: U32, +t: Tree.Tree<U32>, -ps: List<&1, Bytes.Bytes>, c: Head.Canon(n, t), w: Parts(ps)) ->
    Parts(Con{Head.Buf(n, t), ps}):
  (+xs, facts) = w
  (eq, canon) = facts
  (Con{(n, t), xs}, (Equal.cong(List<&1, Bytes.Bytes>, List<&1, Bytes.Bytes>, bs => Con{Head.Buf(n, t), bs}, Body.buffers(xs), ps, eq), (c, canon)))

def State(st: Bulk.BulkState) -> Type:
  Bulk.BulkState{go, i, dc, ps} = st
  Parts(ps)

def Out(c: Http.Ck) -> Type:
  Http.Ck{dc, ps, rest} = c
  Parts(ps)

def byte(m: Maybe<&2, U32>, +n: U32, +i: U32, +dc: Http.Dc, -ps: List<&1, Bytes.Bytes>, w: Parts(ps)) ->
    State(Bulk.byte(m, n, i, dc, ps)):
  match m:
    case None{}:
      w
    case Some{v}:
      w

def step(+st: Http.Dc, +n: U32, +t: Tree.Tree<U32>, +i: U32, -ps: List<&1, Bytes.Bytes>, +limit: Nat,
    canon: Head.Canon(n, t), size: Head.Bounded(n, limit), fits: MNat.le(limit, Lemmas.pow2(32n)), w: Parts(ps)) ->
    State(Bulk.step(n, t, i, st, ps)):
  match st:
    case Http.DcDone{}:
      w
    case Http.DcBad{}:
      w
    case Http.DcData{+k}:
      +m = U32.min(k, U32.sub(n, i))
      add(Slice.slice_count(i, m, n), Slice.slice_tree(i, m, n, t), ps, Slice.slice_canonical.tree(n, t, i, m, canon, limit, size, fits), w)
    case Http.DcSize{a, b}:
      byte(Bulk.get(U32.is_lt(i, n), t, i), n, i, Http.DcSize{a, b}, ps, w)
    case Http.DcExt{a}:
      byte(Bulk.get(U32.is_lt(i, n), t, i), n, i, Http.DcExt{a}, ps, w)
    case Http.DcSizeLf{a}:
      byte(Bulk.get(U32.is_lt(i, n), t, i), n, i, Http.DcSizeLf{a}, ps, w)
    case Http.DcDataCr{}:
      byte(Bulk.get(U32.is_lt(i, n), t, i), n, i, Http.DcDataCr{}, ps, w)
    case Http.DcDataLf{}:
      byte(Bulk.get(U32.is_lt(i, n), t, i), n, i, Http.DcDataLf{}, ps, w)
    case Http.DcTr{j}:
      byte(Bulk.get(U32.is_lt(i, n), t, i), n, i, Http.DcTr{j}, ps, w)

def feed(f: Nat, m: Bulk.BulkState, +n: U32, +t: Tree.Tree<U32>, +limit: Nat,
    +canon: Head.Canon(n, t), +size: Head.Bounded(n, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)), w: State(m)) ->
    Out(Bulk.feed(f, m, n, t)):
  match f m:
    case 0n Bulk.BulkState{go, i, st, ps}:
      w
    case 1n+p Bulk.BulkState{False{}, i, st, ps}:
      w
    case 1n+ +p Bulk.BulkState{True{}, +i, +st, ps}:
      feed(p, Bulk.step(n, t, i, st, ps), n, t, limit, canon, size, fits, step(st, n, t, i, ps, limit, canon, size, fits, w))

def decode(+n: U32, +t: Tree.Tree<U32>, +st: Http.Dc, +xs: Body.Pieces(), +limit: Nat,
    canon: Head.Canon(n, t), size: Head.Bounded(n, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    old: ByteLaws.all_canonical(Buffer.rl(xs))) -> Out(Http.ck(Head.Buf(n, t), st, Body.buffers(xs))):
  %Equal.sym(Http.Ck, Http.ck(Head.Buf(n, t), st, Body.buffers(xs)),
      Bulk.feed(U32.to_nat(n), Bulk.moved(n, 0, st, Body.buffers(xs)), n, t), Bulk.ck_tree(n, t, st, Body.buffers(xs))) : Out(_)
  feed(U32.to_nat(n), Bulk.moved(n, 0, st, Body.buffers(xs)), n, t, limit, canon, size, fits, (xs, ({==}, old)))

def join(+xs: Body.Pieces(), +ys: Body.Pieces()) -> Body.Pieces():
  List.append(&2, +Sigma<U32, _ => Tree.Tree<U32>>, xs, ys)

def counted(+xs: Body.Pieces(), +old: Body.Pieces()) ->
    {Http.sv.chunk.parts(Body.buffers(xs), Body.buffers(old)) ==
      (Body.buffers(join(xs, old)), ByteLaws.total(Buffer.rl(xs))) : List<&1, Bytes.Bytes> & Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Tuple{+n, +t}, +rest}:
      %Equal.sym(List<&1, Bytes.Bytes> & Nat, Http.sv.chunk.parts(Body.buffers(rest), Body.buffers(old)),
          (Body.buffers(join(rest, old)), ByteLaws.total(Buffer.rl(rest))), counted(rest, old)) :
        {Http.sv.chunk.parts.cons(n, Tree.reify(U32, t), _) ==
          (Body.buffers(join(xs, old)), ByteLaws.total(Buffer.rl(xs))) : List<&1, Bytes.Bytes> & Nat}
      {==}
