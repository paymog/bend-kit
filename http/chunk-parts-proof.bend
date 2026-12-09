import Base
import ./pure.bend as Http
import ./body-concat-proof.bend as Body
import ./head-resume-proof.bend as Head
import ./packed-chunk-proof.bend as Bulk
import ./chunk-body-proof.bend as PartsBody
import ./head-append-proof.bend as Append
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def Facts(+xs: Body.Pieces()) -> Type:
  PartsBody.canonical(xs) & PartsBody.Exact(xs)

def Parts(-ps: List<&1, Bytes.Bytes>) -> Type:
  &xs: Body.Pieces() -> {Body.buffers(xs) == ps : List<&1, Bytes.Bytes>} & Facts(xs)

def add_of(+n: U32, +t: Tree.Tree<U32>, -ps: List<&1, Bytes.Bytes>, +xs: Body.Pieces(), c: Head.Canon(n, t),
    len: {String.length(Bytes.to_string(Head.Buf(n, t))) == U32.to_nat(n) : Nat},
    eq: {Body.buffers(xs) == ps : List<&1, Bytes.Bytes>}, fs: Facts(xs)) -> Parts(Con{Head.Buf(n, t), ps}):
  (canon, sizes) = fs
  (Con{(n, t), xs}, (Equal.cong(List<&1, Bytes.Bytes>, List<&1, Bytes.Bytes>, bs => Con{Head.Buf(n, t), bs}, Body.buffers(xs), ps, eq),
    ((c, canon), PartsBody.length_cons(n, t, xs, len, sizes))))

def add_facts(+n: U32, +t: Tree.Tree<U32>, -ps: List<&1, Bytes.Bytes>, +xs: Body.Pieces(), c: Head.Canon(n, t),
    len: {String.length(Bytes.to_string(Head.Buf(n, t))) == U32.to_nat(n) : Nat},
    w: {Body.buffers(xs) == ps : List<&1, Bytes.Bytes>} & Facts(xs)) -> Parts(Con{Head.Buf(n, t), ps}):
  (eq, fs) = w
  add_of(n, t, ps, xs, c, len, eq, fs)

def add(+n: U32, +t: Tree.Tree<U32>, -ps: List<&1, Bytes.Bytes>, +limit: Nat, +c: Head.Canon(n, t),
    size: Head.Bounded(n, limit), fits: MNat.le(limit, Lemmas.pow2(32n)), w: Parts(ps)) -> Parts(Con{Head.Buf(n, t), ps}):
  (+xs, facts) = w
  add_facts(n, t, ps, xs, c, Append.linked_length(n, t, c, limit, size, fits), facts)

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

def slice_bound(+n: U32, +i: U32, +m: U32, +limit: Nat, size: Head.Bounded(n, limit)) ->
    Head.Bounded(Slice.slice_count(i, m, n), limit):
  +s = Slice.slice_start(i, n)
  +lo = U32.to_nat(s)
  +len = U32.to_nat(n)
  +width = U32.to_nat(Slice.slice_count(i, m, n))
  +start = Slice.min_le(i, n)
  +sub : MNat.le(width, Nat.sub(len, lo)) =
    (%Lemmas.u32_sub_nat(n, s, start) : MNat.le(width, _); Slice.min_le(m, U32.sub(n, s)))
  +end : MNat.le(Nat.add(lo, width), len) =
    (%MNat.add_sub_of_le(lo, len, start) : MNat.le(Nat.add(lo, width), _); MNat.add_le_add_left(width, Nat.sub(len, lo), lo, sub))
  PartsBody.bounded_le(width, len, limit, MNat.le_trans(width, Nat.add(lo, width), len, MNat.le_add_left(width, lo), end), size)

def step(+st: Http.Dc, +n: U32, +t: Tree.Tree<U32>, +i: U32, -ps: List<&1, Bytes.Bytes>, +limit: Nat,
    canon: Head.Canon(n, t), +size: Head.Bounded(n, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)), w: Parts(ps)) ->
    State(Bulk.step(n, t, i, st, ps)):
  match st:
    case Http.DcDone{}:
      w
    case Http.DcBad{}:
      w
    case Http.DcData{+k}:
      +m = U32.min(k, U32.sub(n, i))
      add(Slice.slice_count(i, m, n), Slice.slice_tree(i, m, n, t), ps, limit,
        Slice.slice_canonical.tree(n, t, i, m, canon, limit, size, fits), slice_bound(n, i, m, limit, size), fits, w)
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
    old: Facts(xs)) -> Out(Http.ck(Head.Buf(n, t), st, Body.buffers(xs))):
  %Equal.sym(Http.Ck, Http.ck(Head.Buf(n, t), st, Body.buffers(xs)),
      Bulk.feed(U32.to_nat(n), Bulk.moved(n, 0, st, Body.buffers(xs)), n, t), Bulk.ck_tree(n, t, st, Body.buffers(xs))) : Out(_)
  feed(U32.to_nat(n), Bulk.moved(n, 0, st, Body.buffers(xs)), n, t, limit, canon, size, fits, (xs, ({==}, old)))

def counted(+xs: Body.Pieces(), +old: Body.Pieces()) ->
    {Http.sv.chunk.parts(Body.buffers(xs), Body.buffers(old)) ==
      (Body.buffers(PartsBody.join(xs, old)), PartsBody.total(xs)) : List<&1, Bytes.Bytes> & Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Tuple{+n, +t}, +rest}:
      %Equal.sym(List<&1, Bytes.Bytes> & Nat, Http.sv.chunk.parts(Body.buffers(rest), Body.buffers(old)),
          (Body.buffers(PartsBody.join(rest, old)), PartsBody.total(rest)), counted(rest, old)) :
        {Http.sv.chunk.parts.cons(n, Tree.reify(U32, t), _) ==
          (Body.buffers(PartsBody.join(xs, old)), PartsBody.total(xs)) : List<&1, Bytes.Bytes> & Nat}
      {==}
