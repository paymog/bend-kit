import Base
import bend-kit-bytes@0.4.6.0/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/hub-proof.bend as Hub
import ../bytes/find-proof.bend as Block
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-suffix-extend-proof.bend as Suffix
import ./parser-step-proof.bend as Step
import ./delimiter-extend-proof.bend as Delim
import ./pause-frame-proof.bend as Pause
import ./suffix-ready-proof.bend as Ready
import ./drop-size-proof.bend as Size
import ./step-rank-proof.bend as Rank
import ./hit-span-proof.bend as Span
import ./keep-proof.bend as Keep

def canonical(+v: Bytes.View, +i: U32, h: Slice.DropFacts(v, i)) -> Bytes.Canonical(Slice.drop(v, i)):
  (text, clean) = h
  clean

def advance(+st: Mp.Stage, +next: Mp.Stage, +v: Bytes.View, +j: U32, +bound: Nat, items: List<&1, Mp.Item>, -s: Mp.Step,
    +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)),
    h: {s == Mp.More{next, Bytes.wire(Slice.drop(v, j)), items} : Mp.Step}, inside: N.le(U32.to_nat(j), Bytes.count(v)),
    pay: N.lt(Rank.credit(next), Nat.add(Rank.credit(st), U32.to_nat(j)))) -> Rank.Outcome<s, Rank.rank(st, v), bound>:
  Rank.Advanced{next, Slice.drop(v, j), items, h, canonical(v, j, Slice.drop_facts(v, j, bound, valid, room, wide)), Size.room(v, j, bound, room),
    Rank.cut(st, next, v, j, bound, valid, room, wide, inside, pay)}

def pre_cut(+real: Bool, +v: Bytes.View, +i: U32, +len: U32, -out: List<&1, Mp.Item>) ->
    {Mp.pre.kind((Bytes.wire(v), Delim.choose(real)), i, len, out) ==
      Mp.More{Bool.pick(Mp.Stage, real, Mp.After{}, Mp.Pre{}), Bytes.wire(Slice.drop(v, Bool.pick(U32, real, U32.add(i, len), U32.add(i, 1)))), out} : Mp.Step}:
  match real:
    case True{}:
      %Equal.sym(B.Bytes, Mp.drop(Bytes.wire(v), U32.add(i, len)), Bytes.wire(Slice.drop(v, U32.add(i, len))), Step.dropped(v, U32.add(i, len))) :
        {Mp.More{Mp.After{}, _, out} == Mp.More{Mp.After{}, Bytes.wire(Slice.drop(v, U32.add(i, len))), out} : Mp.Step}
      {==}
    case False{}:
      %Equal.sym(B.Bytes, Mp.drop(Bytes.wire(v), U32.add(i, 1)), Bytes.wire(Slice.drop(v, U32.add(i, 1))), Step.dropped(v, U32.add(i, 1))) :
        {Mp.More{Mp.Pre{}, _, out} == Mp.More{Mp.Pre{}, Bytes.wire(Slice.drop(v, U32.add(i, 1))), out} : Mp.Step}
      {==}

def content_open(+v: Bytes.View, +i: U32, +dlen: U32, -out: List<&1, Mp.Item>) ->
    {Mp.text.kind((Bytes.wire(v), 0), i, dlen, out) ==
      Mp.More{Mp.After{}, Bytes.wire(Slice.drop(v, U32.add(i, dlen))), Con{Mp.Tail{}, Mp.emit(U32.is_eq(i, 0), Bytes.wire(Slice.slice(v, 0, i)), out)}} : Mp.Step}:
  +piece = Slice.slice(v, 0, i)
  +j = U32.add(i, dlen)
  %Equal.sym(B.Bytes & B.Bytes, B.slice(Bytes.wire(v), 0, i), (Bytes.wire(v), Bytes.wire(piece)), Slice.bridge(v, 0, i)) :
    {Mp.text.cut(i, dlen, _, out) == Mp.More{Mp.After{}, Bytes.wire(Slice.drop(v, j)), Con{Mp.Tail{}, Mp.emit(U32.is_eq(i, 0), Bytes.wire(piece), out)}} : Mp.Step}
  %Equal.sym(B.Bytes, Mp.drop(Bytes.wire(v), j), Bytes.wire(Slice.drop(v, j)), Step.dropped(v, j)) :
    {Mp.More{Mp.After{}, _, Con{Mp.Tail{}, Mp.emit(U32.is_eq(i, 0), Bytes.wire(piece), out)}} ==
      Mp.More{Mp.After{}, Bytes.wire(Slice.drop(v, j)), Con{Mp.Tail{}, Mp.emit(U32.is_eq(i, 0), Bytes.wire(piece), out)}} : Mp.Step}
  {==}

def content_data(+v: Bytes.View, +i: U32, +dlen: U32, -out: List<&1, Mp.Item>) ->
    {Mp.text.kind((Bytes.wire(v), 1), i, dlen, out) ==
      Mp.More{Mp.Content{}, Bytes.wire(Slice.drop(v, U32.add(i, 1))), Con{Mp.Body{Bytes.wire(Slice.slice(v, 0, U32.add(i, 1)))}, out}} : Mp.Step}:
  +j = U32.add(i, 1)
  +piece = Slice.slice(v, 0, j)
  %Equal.sym(B.Bytes & B.Bytes, B.slice(Bytes.wire(v), 0, j), (Bytes.wire(v), Bytes.wire(piece)), Slice.bridge(v, 0, j)) :
    {Mp.text.data(j, _, out) == Mp.More{Mp.Content{}, Bytes.wire(Slice.drop(v, j)), Con{Mp.Body{Bytes.wire(piece)}, out}} : Mp.Step}
  %Equal.sym(B.Bytes, Mp.drop(Bytes.wire(v), j), Bytes.wire(Slice.drop(v, j)), Step.dropped(v, j)) :
    {Mp.More{Mp.Content{}, _, Con{Mp.Body{Bytes.wire(piece)}, out}} == Mp.More{Mp.Content{}, Bytes.wire(Slice.drop(v, j)), Con{Mp.Body{Bytes.wire(piece)}, out}} : Mp.Step}
  {==}

def open_case(before: Bool, +v: Bytes.View, +i: U32, +dlen: U32, out: List<&1, Mp.Item>, +bound: Nat,
    valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    fit: N.le(U32.to_nat(U32.add(i, dlen)), Bytes.count(v)), pay: N.lt(2n, U32.to_nat(U32.add(i, dlen)))) ->
    Rank.Outcome<Delim.kind_case(before, (Bytes.wire(v), 0), i, dlen, out), Rank.rank(Delim.prefix_case(before), v), bound>:
  match before:
    case True{}:
      +j = U32.add(i, dlen)
      advance(Mp.Pre{}, Mp.After{}, v, j, bound, out, Mp.pre.kind((Bytes.wire(v), 0), i, dlen, out),
        valid, room, wide, pre_cut(True{}, v, i, dlen, out), fit, pay)
    case False{}:
      +j = U32.add(i, dlen)
      advance(Mp.Content{}, Mp.After{}, v, j, bound, Con{Mp.Tail{}, Mp.emit(U32.is_eq(i, 0), Bytes.wire(Slice.slice(v, 0, i)), out)},
        Mp.text.kind((Bytes.wire(v), 0), i, dlen, out),
        valid, room, wide, content_open(v, i, dlen, out), fit, pay)

def data_case(before: Bool, +v: Bytes.View, +i: U32, +dlen: U32, out: List<&1, Mp.Item>, +bound: Nat,
    valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    fit: N.le(U32.to_nat(U32.add(i, 1)), Bytes.count(v)), pay: N.lt(0n, U32.to_nat(U32.add(i, 1)))) ->
    Rank.Outcome<Delim.kind_case(before, (Bytes.wire(v), 1), i, dlen, out), Rank.rank(Delim.prefix_case(before), v), bound>:
  match before:
    case True{}:
      +j = U32.add(i, 1)
      advance(Mp.Pre{}, Mp.Pre{}, v, j, bound, out, Mp.pre.kind((Bytes.wire(v), 1), i, dlen, out),
        valid, room, wide, pre_cut(False{}, v, i, dlen, out), fit, pay)
    case False{}:
      +j = U32.add(i, 1)
      advance(Mp.Content{}, Mp.Content{}, v, j, bound, Con{Mp.Body{Bytes.wire(Slice.slice(v, 0, j))}, out},
        Mp.text.kind((Bytes.wire(v), 1), i, dlen, out),
        valid, room, wide, content_data(v, i, dlen, out), fit, pay)

def paid(+v: Bytes.View, +i: U32, +w: U32, +bound: Nat, room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    span: N.le(Nat.add(U32.to_nat(i), U32.to_nat(w)), Bytes.count(v)), +credit: Nat, pay: N.lt(credit, U32.to_nat(w))) ->
    N.lt(credit, U32.to_nat(U32.add(i, w))):
  +n = U32.to_nat(w)
  +k = U32.to_nat(i)
  %Equal.sym(Nat, U32.to_nat(U32.add(i, w)), Nat.add(k, n), Span.add(i, w, Bytes.count(v), bound, wide, room, span)) : N.lt(credit, _)
  N.lt_of_lt_of_le(credit, n, Nat.add(k, n), pay, N.le_add_left(n, k))

def classify_kind(+before: Bool, +v: Bytes.View, +i: U32, +dlen: U32, out: List<&1, Mp.Item>, +bound: Nat,
    +valid: Bytes.Canonical(v), +fit: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)),
    +credit: N.lt(2n, U32.to_nat(dlen)), span: Span.Fits(v, i, dlen), k: Ready.SuffixKind<Suffix.kind(v, i, dlen)>) ->
    Rank.Outcome<Delim.kind_case(before, (Bytes.wire(v), Suffix.kind(v, i, dlen)), i, dlen, out), Rank.rank(Delim.prefix_case(before), v), bound>:
  match span k:
    case Tuple{full, Tuple{prefix, Tuple{one, many}}} Ready.DelimiterKind{e}:
      %Equal.sym(U32, Suffix.kind(v, i, dlen), 0, e) : Rank.Outcome<Delim.kind_case(before, (Bytes.wire(v), _), i, dlen, out), Rank.rank(Delim.prefix_case(before), v), bound>
      open_case(before, v, i, dlen, out, bound, valid, fit, wide, many, paid(v, i, dlen, bound, fit, wide, full, 2n, credit))
    case Tuple{full, Tuple{prefix, Tuple{one, many}}} Ready.DataKind{e}:
      +n = Bytes.count(v)
      +p = U32.to_nat(i)
      %Equal.sym(U32, Suffix.kind(v, i, dlen), 1, e) : Rank.Outcome<Delim.kind_case(before, (Bytes.wire(v), _), i, dlen, out), Rank.rank(Delim.prefix_case(before), v), bound>
      data_case(before, v, i, dlen, out, bound, valid, fit, wide, one,
        paid(v, i, 1, bound, fit, wide, N.le_trans(Nat.add(p, 1n), Nat.add(p, U32.to_nat(dlen)), n,
          N.add_le_add_left(1n, U32.to_nat(dlen), p, N.le_trans(1n, 2n, U32.to_nat(dlen), {==}, N.le_of_lt(2n, U32.to_nat(dlen), credit))), full), 0n, {==}))
    case Tuple{full, Tuple{prefix, Tuple{one, many}}} Ready.PendingKind{e}:
      %Equal.sym(U32, Suffix.kind(v, i, dlen), 2, e) : Rank.Outcome<Delim.kind_case(before, (Bytes.wire(v), _), i, dlen, out), Rank.rank(Delim.prefix_case(before), v), bound>
      Rank.Paused{Delim.prefix_case(before), Bytes.wire(Slice.drop(v, i)), Pause.parts(before, Slice.slice(v, 0, i), out), Pause.held(before, v, i, dlen, out, prefix)}

def matching(+before: Bool, +v: Bytes.View, +d: String, +i: U32, +dlen: U32, out: List<&1, Mp.Item>, +bound: Nat,
    +valid: Bytes.Canonical(v), +fit: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)), nf: N.lt(String.length(d), bound),
    width: {U32.to_nat(dlen) == String.length(d) : Nat}, +credit: N.lt(2n, U32.to_nat(dlen)),
    +hit: {B.find(Bytes.wire(v), d) == (Bytes.wire(v), Some{i}) : B.Bytes & Maybe<&2, U32>}) ->
    Rank.Outcome<Mp.step(Delim.prefix_case(before), d, dlen, Bytes.wire(v), out), Rank.rank(Delim.prefix_case(before), v), bound>:
  %Equal.sym(Mp.Step, Mp.step(Delim.prefix_case(before), d, dlen, Bytes.wire(v), out),
    Delim.kind_case(before, (Bytes.wire(v), Suffix.kind(v, i, dlen)), i, dlen, out),
    Delim.local_kind(before, v, d, dlen, i, Suffix.kind(v, i, dlen), out, hit, Step.suffix(v, i, dlen, bound, valid, fit, wide))) :
      Rank.Outcome<_, Rank.rank(Delim.prefix_case(before), v), bound>
  +positive = N.le_trans(1n, 2n, U32.to_nat(dlen), {==}, N.le_of_lt(2n, U32.to_nat(dlen), credit))
  classify_kind(before, v, i, dlen, out, bound, valid, fit, wide, credit,
    Span.facts(v, d, i, dlen, bound, valid, fit, wide, nf, width, positive, hit), Ready.window_kind(Step.text_of(v, U32.add(i, dlen), 64)))

def result(hit: Maybe<&2, U32>, +before: Bool, +v: Bytes.View, +d: String, +dlen: U32, out: List<&1, Mp.Item>, +bound: Nat,
    valid: Bytes.Canonical(v), fit: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)), nf: N.lt(String.length(d), bound),
    width: {U32.to_nat(dlen) == String.length(d) : Nat}, credit: N.lt(2n, U32.to_nat(dlen)),
    source: {B.find(Bytes.wire(v), d) == (Bytes.wire(v), hit) : B.Bytes & Maybe<&2, U32>}) ->
    Rank.Outcome<Mp.step(Delim.prefix_case(before), d, dlen, Bytes.wire(v), out), Rank.rank(Delim.prefix_case(before), v), bound>:
  match hit:
    case None{}:
      +j = Keep.cut(v, U32.sub(dlen, 1))
      Rank.Paused{Delim.prefix_case(before), Bytes.wire(Slice.drop(v, j)), Pause.parts(before, Slice.slice(v, 0, j), out),
        Pause.absent_step(before, v, d, dlen, out, source)}
    case Some{+i}: matching(before, v, d, i, dlen, out, bound, valid, fit, wide, nf, width, credit, source)

def progress(+before: Bool, v: Bytes.View, +d: String, +dlen: U32, out: List<&1, Mp.Item>, +bound: Nat,
    valid: Bytes.Canonical(v), fit: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)), nf: N.lt(String.length(d), bound),
    width: {U32.to_nat(dlen) == String.length(d) : Nat}, credit: N.lt(2n, U32.to_nat(dlen))) ->
    Rank.Outcome<Mp.step(Delim.prefix_case(before), d, dlen, Bytes.wire(v), out), Rank.rank(Delim.prefix_case(before), v), bound>:
  Bytes.View{+n, +t} = v
  result(Hub.find_from_tree(n, t, d, 0), before, Bytes.View{n, t}, d, dlen, out, bound, valid, fit, wide, nf, width, credit, Block.find_bridge(n, t, d))
