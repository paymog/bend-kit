import Base
import ./pure.bend as Http
import ./chunk-proof.bend as Chunk
import ./chunk-view-proof.bend as View
import ./chunk-step-proof.bend as Step
import ./chunk-refinement-proof.bend as Refine
import ./head-resume-proof.bend as Head
import ./head-append-proof.bend as Append
import ./body-concat-proof.bend as Body
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../bytes/search-proof.bend as Search
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def state(o: Http.Dco) -> Http.Dc:
  Http.Dco{st, acc, rest} = o
  st

def view_state(+st: Http.Dc, -acc: String, -rest: String) -> {state(View.view_of(st, acc, rest)) == st : Http.Dc}:
  match st:
    case Http.DcBad{}:
      {==}
    case Http.DcDone{}:
      {==}
    case Http.DcSize{a, b}:
      {==}
    case Http.DcExt{a}:
      {==}
    case Http.DcSizeLf{a}:
      {==}
    case Http.DcData{a}:
      {==}
    case Http.DcDataCr{}:
      {==}
    case Http.DcDataLf{}:
      {==}
    case Http.DcTr{a}:
      {==}

def feed_valid(+s: String, +st: Http.Dc, -acc: String, h: Step.valid(st)) -> Step.valid(state(Http.dc.feed(s, st, acc))):
  match s:
    case SNil{}:
      h
    case SCon{+h0, t}:
      match st:
        case Http.DcBad{}:
          Unit{}
        case Http.DcDone{}:
          Unit{}
        case Http.DcData{+k}:
          feed_valid(t, Http.dc.data(k, 1), SCon{h0, acc}, Step.valid_data(U32.is_le(k, 1), k, 1, {==}))
        case Http.DcSize{+n, +seen}:
          feed_valid(t, Http.dc.step(Http.DcSize{n, seen}, Http.dc.byte(h0)), acc, Step.valid_step(Http.DcSize{n, seen}, Http.dc.byte(h0)))
        case Http.DcExt{+n}:
          feed_valid(t, Http.dc.step(Http.DcExt{n}, Http.dc.byte(h0)), acc, Step.valid_step(Http.DcExt{n}, Http.dc.byte(h0)))
        case Http.DcSizeLf{+n}:
          feed_valid(t, Http.dc.step(Http.DcSizeLf{n}, Http.dc.byte(h0)), acc, Step.valid_step(Http.DcSizeLf{n}, Http.dc.byte(h0)))
        case Http.DcDataCr{}:
          feed_valid(t, Http.dc.step(Http.DcDataCr{}, Http.dc.byte(h0)), acc, Step.valid_step(Http.DcDataCr{}, Http.dc.byte(h0)))
        case Http.DcDataLf{}:
          feed_valid(t, Http.dc.step(Http.DcDataLf{}, Http.dc.byte(h0)), acc, Step.valid_step(Http.DcDataLf{}, Http.dc.byte(h0)))
        case Http.DcTr{+j}:
          feed_valid(t, Http.dc.step(Http.DcTr{j}, Http.dc.byte(h0)), acc, Step.valid_step(Http.DcTr{j}, Http.dc.byte(h0)))

def refine_text(+n: U32, +t: Tree.Tree<U32>, +st: Http.Dc, parts: List<&1, Bytes.Bytes>,
    +canon: Head.Canon(n, t), +limit: Nat, +size: Head.Bounded(n, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)), valid: Step.valid(st)) ->
    {View.view(Http.ck(Head.Buf(n, t), st, parts)) == Http.dc.feed(Bytes.to_string(Head.Buf(n, t)), st, View.body_rev(parts)) : Http.Dco}:
  %Equal.sym(String, Bytes.to_string(Head.Buf(n, t)), Search.visible(n, t), View.visible_eq(n, t, canon, limit, size, fits)) :
    {View.view(Http.ck(Head.Buf(n, t), st, parts)) == Http.dc.feed(_, st, View.body_rev(parts)) : Http.Dco}
  Refine.ck_view(n, t, st, parts, canon, limit, size, fits, valid)

def follow_state(st: Http.Dc, parts: List<&1, Bytes.Bytes>, rest: Bytes.Bytes, +n: U32, +t: Tree.Tree<U32>) -> Http.Dco:
  match st:
    case Http.DcDone{}:
      Http.Dco{Http.DcDone{}, View.body_rev(parts), Bytes.to_string(rest) ++ Bytes.to_string(Head.Buf(n, t))}
    case Http.DcBad{}:
      Http.Dco{Http.DcBad{}, View.body_rev(parts), ""}
    case live:
      View.view(Http.ck(Head.Buf(n, t), live, parts))

def follow(ck: Http.Ck, +n: U32, +t: Tree.Tree<U32>) -> Http.Dco:
  Http.Ck{st, parts, rest} = ck
  follow_state(st, parts, rest, n, t)

def follow_state_text(+st: Http.Dc, parts: List<&1, Bytes.Bytes>, -rest: Bytes.Bytes, +n: U32, +t: Tree.Tree<U32>,
    canon: Head.Canon(n, t), +limit: Nat, size: Head.Bounded(n, limit), fits: MNat.le(limit, Lemmas.pow2(32n)), valid: Step.valid(st)) ->
    {follow_state(st, parts, rest, n, t) == Chunk.resume(View.view_of(st, View.body_rev(parts), Bytes.to_string(rest)), Bytes.to_string(Head.Buf(n, t))) : Http.Dco}:
  match st:
    case Http.DcBad{}:
      {==}
    case Http.DcDone{}:
      {==}
    case Http.DcSize{a, b}:
      refine_text(n, t, Http.DcSize{a, b}, parts, canon, limit, size, fits, valid)
    case Http.DcExt{a}:
      refine_text(n, t, Http.DcExt{a}, parts, canon, limit, size, fits, valid)
    case Http.DcSizeLf{a}:
      refine_text(n, t, Http.DcSizeLf{a}, parts, canon, limit, size, fits, valid)
    case Http.DcData{a}:
      refine_text(n, t, Http.DcData{a}, parts, canon, limit, size, fits, valid)
    case Http.DcDataCr{}:
      refine_text(n, t, Http.DcDataCr{}, parts, canon, limit, size, fits, valid)
    case Http.DcDataLf{}:
      refine_text(n, t, Http.DcDataLf{}, parts, canon, limit, size, fits, valid)
    case Http.DcTr{a}:
      refine_text(n, t, Http.DcTr{a}, parts, canon, limit, size, fits, valid)

def follow_text(ck: Http.Ck, +n: U32, +t: Tree.Tree<U32>, +before: String, +initial: Http.Dc, -acc: String,
    canon: Head.Canon(n, t), +limit: Nat, size: Head.Bounded(n, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    valid: Step.valid(initial), eq: {View.view(ck) == Http.dc.feed(before, initial, acc) : Http.Dco}) ->
    {follow(ck, n, t) == Chunk.resume(View.view(ck), Bytes.to_string(Head.Buf(n, t))) : Http.Dco}:
  match ck:
    case Http.Ck{+st, parts, rest}:
      -rev = View.body_rev(parts)
      -tail = Bytes.to_string(rest)
      okay : Step.valid(st) = (
        %view_state(st, rev, tail) : Step.valid(_)
        %Equal.sym(Http.Dco, View.view_of(st, rev, tail), Http.dc.feed(before, initial, acc), eq) : Step.valid(state(_))
        feed_valid(before, initial, acc, valid))
      follow_state_text(st, parts, rest, n, t, canon, limit, size, fits, okay)

def split_of(+a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, +st: Http.Dc, +xs: Body.Pieces(),
    +limit: Nat, +c1: Head.Canon(a, t), +c2: Head.Canon(b, u), +s1: Head.Bounded(a, limit), +s2: Head.Bounded(b, limit),
    sum: Head.Bounded(U32.add(a, b), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +valid: Step.valid(st), fs: Append.ResumeFacts(a, t, b, u)) ->
    {View.view(Http.ck(Bytes.append(Head.Buf(a, t), Head.Buf(b, u)), st, Body.buffers(xs))) ==
      follow(Http.ck(Head.Buf(a, t), st, Body.buffers(xs)), b, u) : Http.Dco}:
  (canon, text) = fs
  +n = U32.add(a, b)
  +out = Packed.append(a, t, b, u)
  +both = Bytes.to_string(Head.Buf(n, out))
  +first = Bytes.to_string(Head.Buf(a, t))
  +second = Bytes.to_string(Head.Buf(b, u))
  -parts = Body.buffers(xs)
  -old = View.body_rev(parts)
  -ck = Http.ck(Head.Buf(a, t), st, parts)
  %Equal.sym(Bytes.Bytes, Bytes.append(Head.Buf(a, t), Head.Buf(b, u)), Head.Buf(n, out), Hub.append_bridge(a, t, b, u)) :
    {View.view(Http.ck(_, st, parts)) == follow(ck, b, u) : Http.Dco}
  %Equal.sym(Http.Dco, View.view(Http.ck(Head.Buf(n, out), st, parts)), Http.dc.feed(both, st, old), refine_text(n, out, st, Body.buffers(xs), canon, limit, sum, fits, valid)) :
    {_ == follow(ck, b, u) : Http.Dco}
  %Equal.sym(String, both, first ++ second, text) : {Http.dc.feed(_, st, old) == follow(ck, b, u) : Http.Dco}
  %Equal.sym(Http.Dco, follow(ck, b, u), Chunk.resume(View.view(ck), second),
      follow_text(Http.ck(Head.Buf(a, t), st, Body.buffers(xs)), b, u, first, st, old, c2, limit, s2, fits, valid,
        refine_text(a, t, st, Body.buffers(xs), c1, limit, s1, fits, valid))) :
    {Http.dc.feed(first ++ second, st, old) == _ : Http.Dco}
  %Equal.sym(Http.Dco, View.view(ck), Http.dc.feed(first, st, old), refine_text(a, t, st, Body.buffers(xs), c1, limit, s1, fits, valid)) :
    {Http.dc.feed(first ++ second, st, old) == Chunk.resume(_, second) : Http.Dco}
  Chunk.split_feed(first, second, st, old)

def split(+a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, +st: Http.Dc, +xs: Body.Pieces(), +limit: Nat,
    +c1: Head.Canon(a, t), +c2: Head.Canon(b, u), +size: Append.SumBound(a, b, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    valid: Step.valid(st)) ->
    {View.view(Http.ck(Bytes.append(Head.Buf(a, t), Head.Buf(b, u)), st, Body.buffers(xs))) ==
      follow(Http.ck(Head.Buf(a, t), st, Body.buffers(xs)), b, u) : Http.Dco}:
  +na = U32.to_nat(a)
  +nb = U32.to_nat(b)
  +s2 : Head.Bounded(b, limit) =
    MNat.lt_of_le_of_lt(Nat.add(nb, 3n), Nat.add(Nat.add(na, nb), 3n), limit,
      MNat.add_le_add_right(nb, Nat.add(na, nb), 3n, MNat.le_add_left(nb, na)), size)
  split_of(a, t, b, u, st, xs, limit, c1, c2, Append.left_bound(a, b, limit, size), s2,
    Append.sum_bound(a, b, limit, size, fits), fits, valid, Append.facts(a, t, b, u, limit, c1, c2, size, fits))
