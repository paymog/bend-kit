import Base
import bend-kit-bytes@0.4.4.0/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./scan-proof.bend as Scan
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./parser-step-proof.bend as Step
import ./packed-drop-append-proof.bend as Drop
import ./packed-split-proof.bend as Split
import ./header-extend-proof.bend as Header

import ./packed-search-extend-proof.bend as Find
import ./packed-suffix-extend-proof.bend as Suffix
import ./suffix-proof.bend as Text
import ../bytes/search-proof.bend as Search
import ../bytes/search-hit-proof.bend as Hit
def pre_cut(+a: Bytes.View, +b: Bytes.View, +j: U32, +stage: Mp.Stage, -out: List<&1, Mp.Item>,
    tail: {Bytes.wire(Slice.drop(Bytes.append(a, b), j)) == B.append(Bytes.wire(Slice.drop(a, j)), Bytes.wire(b)) : B.Bytes}) ->
    {Mp.More{stage, Mp.drop(Bytes.wire(Bytes.append(a, b)), j), out} ==
      Header.extend(Mp.More{stage, Mp.drop(Bytes.wire(a), j), out}, Bytes.wire(b)) : Mp.Step}:
  +v = Bytes.append(a, b)
  %Equal.sym(B.Bytes, Mp.drop(Bytes.wire(v), j), Bytes.wire(Slice.drop(v, j)), Step.dropped(v, j)) :
    {Mp.More{stage, _, out} == Mp.More{stage, B.append(Mp.drop(Bytes.wire(a), j), Bytes.wire(b)), out} : Mp.Step}
  %Equal.sym(B.Bytes, Mp.drop(Bytes.wire(a), j), Bytes.wire(Slice.drop(a, j)), Step.dropped(a, j)) :
    {Mp.More{stage, Bytes.wire(Slice.drop(v, j)), out} == Mp.More{stage, B.append(_, Bytes.wire(b)), out} : Mp.Step}
  %tail : {Mp.More{stage, Bytes.wire(Slice.drop(v, j)), out} == Mp.More{stage, _, out} : Mp.Step}
  {==}

def pre_kind(hit: Bool, +a: Bytes.View, +b: Bytes.View, +i: U32, +dlen: U32, -out: List<&1, Mp.Item>,
    mark: {Bytes.wire(Slice.drop(Bytes.append(a, b), Bool.pick(U32, hit, U32.add(i, dlen), U32.add(i, 1)))) ==
      B.append(Bytes.wire(Slice.drop(a, Bool.pick(U32, hit, U32.add(i, dlen), U32.add(i, 1)))), Bytes.wire(b)) : B.Bytes}) ->
    {Mp.pre.if(hit, True{}, Bytes.wire(Bytes.append(a, b)), i, dlen, out) ==
      Header.extend(Mp.pre.if(hit, True{}, Bytes.wire(a), i, dlen, out), Bytes.wire(b)) : Mp.Step}:
  match hit:
    case True{}: pre_cut(a, b, U32.add(i, dlen), Mp.After{}, out, mark)
    case False{}: pre_cut(a, b, U32.add(i, 1), Mp.Pre{}, out, mark)

def text_cut(+a: Bytes.View, +b: Bytes.View, +i: U32, +dlen: U32, -out: List<&1, Mp.Item>, +bound: Nat,
    +ha: Bytes.Canonical(a), +hb: Bytes.Canonical(b), +wide: N.le(bound, L.pow2(32n)), +room: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound),
    head: N.le(U32.to_nat(i), Bytes.count(a)), tail: N.le(U32.to_nat(U32.add(i, dlen)), Bytes.count(a))) ->
    {Mp.text.if(True{}, False{}, Bytes.wire(Bytes.append(a, b)), i, dlen, out) ==
      Header.extend(Mp.text.if(True{}, False{}, Bytes.wire(a), i, dlen, out), Bytes.wire(b)) : Mp.Step}:
  +v = Bytes.append(a, b)
  +j = U32.add(i, dlen)
  -old = Bytes.wire(Slice.slice(a, 0, i))
  -new = Bytes.wire(Slice.slice(v, 0, i))
  %Equal.sym(B.Bytes & B.Bytes, B.slice(Bytes.wire(v), 0, i), (Bytes.wire(v), new), Slice.bridge(v, 0, i)) :
    {Mp.text.cut(i, dlen, _, out) == Header.extend(Mp.text.cut(i, dlen, B.slice(Bytes.wire(a), 0, i), out), Bytes.wire(b)) : Mp.Step}
  %Equal.sym(B.Bytes & B.Bytes, B.slice(Bytes.wire(a), 0, i), (Bytes.wire(a), old), Slice.bridge(a, 0, i)) :
    {Mp.text.cut(i, dlen, (Bytes.wire(v), new), out) == Header.extend(Mp.text.cut(i, dlen, _, out), Bytes.wire(b)) : Mp.Step}
  %Equal.sym(B.Bytes, new, old, Split.prefix_stable(a, b, i, bound, ha, hb, wide, room, head)) :
    {Mp.text.cut(i, dlen, (Bytes.wire(v), _), out) == Header.extend(Mp.text.cut(i, dlen, (Bytes.wire(a), old), out), Bytes.wire(b)) : Mp.Step}
  pre_cut(a, b, j, Mp.After{}, Con{Mp.Tail{}, Mp.emit(U32.is_eq(i, 0), old, out)}, Drop.append(a, b, j, bound, wide, ha, hb, room, tail))

def text_data(+a: Bytes.View, +b: Bytes.View, +i: U32, +dlen: U32, -out: List<&1, Mp.Item>, +bound: Nat,
    +ha: Bytes.Canonical(a), +hb: Bytes.Canonical(b), +wide: N.le(bound, L.pow2(32n)), +room: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound),
    +head: N.le(U32.to_nat(U32.add(i, 1)), Bytes.count(a))) ->
    {Mp.text.if(False{}, True{}, Bytes.wire(Bytes.append(a, b)), i, dlen, out) ==
      Header.extend(Mp.text.if(False{}, True{}, Bytes.wire(a), i, dlen, out), Bytes.wire(b)) : Mp.Step}:
  +v = Bytes.append(a, b)
  +j = U32.add(i, 1)
  -old = Bytes.wire(Slice.slice(a, 0, j))
  -new = Bytes.wire(Slice.slice(v, 0, j))
  %Equal.sym(B.Bytes & B.Bytes, B.slice(Bytes.wire(v), 0, j), (Bytes.wire(v), new), Slice.bridge(v, 0, j)) :
    {Mp.text.data(j, _, out) == Header.extend(Mp.text.data(j, B.slice(Bytes.wire(a), 0, j), out), Bytes.wire(b)) : Mp.Step}
  %Equal.sym(B.Bytes & B.Bytes, B.slice(Bytes.wire(a), 0, j), (Bytes.wire(a), old), Slice.bridge(a, 0, j)) :
    {Mp.text.data(j, (Bytes.wire(v), new), out) == Header.extend(Mp.text.data(j, _, out), Bytes.wire(b)) : Mp.Step}
  %Equal.sym(B.Bytes, new, old, Split.prefix_stable(a, b, j, bound, ha, hb, wide, room, head)) :
    {Mp.text.data(j, (Bytes.wire(v), _), out) == Header.extend(Mp.text.data(j, (Bytes.wire(a), old), out), Bytes.wire(b)) : Mp.Step}
  pre_cut(a, b, j, Mp.Content{}, Con{Mp.Body{old}, out}, Drop.append(a, b, j, bound, wide, ha, hb, room, head))

def choose(kind: Bool) -> U32:
  Bool.pick(U32, kind, 0, 1)

def pre_choice(close: Bool, +a: Bytes.View, +b: Bytes.View, +i: U32, +dlen: U32, -out: List<&1, Mp.Item>,
    drop: {Bytes.wire(Slice.drop(Bytes.append(a, b), Bool.pick(U32, close, U32.add(i, dlen), U32.add(i, 1)))) ==
      B.append(Bytes.wire(Slice.drop(a, Bool.pick(U32, close, U32.add(i, dlen), U32.add(i, 1)))), Bytes.wire(b)) : B.Bytes}) ->
    {Mp.pre.kind((Bytes.wire(Bytes.append(a, b)), choose(close)), i, dlen, out) ==
      Header.extend(Mp.pre.kind((Bytes.wire(a), choose(close)), i, dlen, out), Bytes.wire(b)) : Mp.Step}:
  match close:
    case True{}: pre_kind(True{}, a, b, i, dlen, out, drop)
    case False{}: pre_kind(False{}, a, b, i, dlen, out, drop)

def content_choice(close: Bool, +a: Bytes.View, +b: Bytes.View, +i: U32, +dlen: U32, -out: List<&1, Mp.Item>, +bound: Nat,
    +ha: Bytes.Canonical(a), +hb: Bytes.Canonical(b), +wide: N.le(bound, L.pow2(32n)), +room: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound),
    i_fit: N.le(U32.to_nat(i), Bytes.count(a)), one_fit: N.le(U32.to_nat(U32.add(i, 1)), Bytes.count(a)), dfit: N.le(U32.to_nat(U32.add(i, dlen)), Bytes.count(a))) ->
    {Mp.text.kind((Bytes.wire(Bytes.append(a, b)), choose(close)), i, dlen, out) ==
      Header.extend(Mp.text.kind((Bytes.wire(a), choose(close)), i, dlen, out), Bytes.wire(b)) : Mp.Step}:
  match close:
    case True{}: text_cut(a, b, i, dlen, out, bound, ha, hb, wide, room, i_fit, dfit)
    case False{}: text_data(a, b, i, dlen, out, bound, ha, hb, wide, room, one_fit)

def pre_fit(close: Bool, +i: U32, +dlen: U32, +n: Nat, one: N.le(U32.to_nat(U32.add(i, 1)), n), many: N.le(U32.to_nat(U32.add(i, dlen)), n)) ->
    N.le(U32.to_nat(Bool.pick(U32, close, U32.add(i, dlen), U32.add(i, 1))), n):
  match close:
    case True{}: many
    case False{}: one

def decided(close: Bool, +k: U32, rel: {k == choose(close) : U32}) -> Text.Decided(k):
  match close:
    case True{}:
      %Equal.sym(U32, k, 0, rel) : Text.Decided(_)
      {==}
    case False{}:
      %Equal.sym(U32, k, 1, rel) : Text.Decided(_)
      {==}

def prefix_case(before: Bool) -> Mp.Stage:
  Bool.pick(Mp.Stage, before, Mp.Pre{}, Mp.Content{})

def classify(before: Bool, hit: B.Bytes & Maybe<&2, U32>, +dlen: U32, out: List<&1, Mp.Item>) -> Mp.Step:
  match before:
    case True{}: Mp.pre.hit(dlen, hit, out)
    case False{}: Mp.text.hit(dlen, hit, out)

def kind_case(before: Bool, raw: B.Bytes & U32, +i: U32, +dlen: U32, out: List<&1, Mp.Item>) -> Mp.Step:
  match before:
    case True{}: Mp.pre.kind(raw, i, dlen, out)
    case False{}: Mp.text.kind(raw, i, dlen, out)

def step_link(before: Bool, +a: Bytes.View, +d: String, +dlen: U32, -out: List<&1, Mp.Item>) ->
    {Mp.step(prefix_case(before), d, dlen, Bytes.wire(a), out) == classify(before, B.find(Bytes.wire(a), d), dlen, out) : Mp.Step}:
  match before:
    case True{}:
      %Scan.find(d, Bytes.wire(a)) : {Mp.step(Mp.Pre{}, d, dlen, Bytes.wire(a), out) == Mp.pre.hit(dlen, _, out) : Mp.Step}
      {==}
    case False{}:
      %Scan.find(d, Bytes.wire(a)) : {Mp.step(Mp.Content{}, d, dlen, Bytes.wire(a), out) == Mp.text.hit(dlen, _, out) : Mp.Step}
      {==}

def kind_link(before: Bool, +a: Bytes.View, +i: U32, +dlen: U32, -out: List<&1, Mp.Item>) ->
    {classify(before, (Bytes.wire(a), Some{i}), dlen, out) == kind_case(before, Mp.suffix.at(Bytes.wire(a), i, dlen), i, dlen, out) : Mp.Step}:
  match before:
    case True{}: {==}
    case False{}: {==}

def local_kind(+before: Bool, +a: Bytes.View, +d: String, +dlen: U32, +i: U32, +k: U32, -out: List<&1, Mp.Item>,
    hit: {B.find(Bytes.wire(a), d) == (Bytes.wire(a), Some{i}) : B.Bytes & Maybe<&2, U32>},
    raw: {Mp.suffix.at(Bytes.wire(a), i, dlen) == (Bytes.wire(a), k) : B.Bytes & U32}) ->
    {Mp.step(prefix_case(before), d, dlen, Bytes.wire(a), out) == kind_case(before, (Bytes.wire(a), k), i, dlen, out) : Mp.Step}:
  %Equal.sym(Mp.Step, Mp.step(prefix_case(before), d, dlen, Bytes.wire(a), out), classify(before, B.find(Bytes.wire(a), d), dlen, out), step_link(before, a, d, dlen, out)) :
    {_ == kind_case(before, (Bytes.wire(a), k), i, dlen, out) : Mp.Step}
  %Equal.sym(B.Bytes & Maybe<&2, U32>, B.find(Bytes.wire(a), d), (Bytes.wire(a), Some{i}), hit) :
    {classify(before, _, dlen, out) == kind_case(before, (Bytes.wire(a), k), i, dlen, out) : Mp.Step}
  %Equal.sym(Mp.Step, classify(before, (Bytes.wire(a), Some{i}), dlen, out),
      kind_case(before, Mp.suffix.at(Bytes.wire(a), i, dlen), i, dlen, out), kind_link(before, a, i, dlen, out)) :
    {_ == kind_case(before, (Bytes.wire(a), k), i, dlen, out) : Mp.Step}
  %Equal.sym(B.Bytes & U32, Mp.suffix.at(Bytes.wire(a), i, dlen), (Bytes.wire(a), k), raw) :
    {kind_case(before, _, i, dlen, out) == kind_case(before, (Bytes.wire(a), k), i, dlen, out) : Mp.Step}
  {==}

def decided_choice(before: Bool, +close: Bool, +a: Bytes.View, +b: Bytes.View, +i: U32, +dlen: U32, -out: List<&1, Mp.Item>, +bound: Nat,
    +ha: Bytes.Canonical(a), +hb: Bytes.Canonical(b), +wide: N.le(bound, L.pow2(32n)), +room: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound),
    i_fit: N.le(U32.to_nat(i), Bytes.count(a)), one_fit: N.le(U32.to_nat(U32.add(i, 1)), Bytes.count(a)), dfit: N.le(U32.to_nat(U32.add(i, dlen)), Bytes.count(a))) ->
    {kind_case(before, (Bytes.wire(Bytes.append(a, b)), choose(close)), i, dlen, out) ==
      Header.extend(kind_case(before, (Bytes.wire(a), choose(close)), i, dlen, out), Bytes.wire(b)) : Mp.Step}:
  match before:
    case True{}:
      +j = Bool.pick(U32, close, U32.add(i, dlen), U32.add(i, 1))
      pre_choice(close, a, b, i, dlen, out, Drop.append(a, b, j, bound, wide, ha, hb, room, pre_fit(close, i, dlen, Bytes.count(a), one_fit, dfit)))
    case False{}:
      content_choice(close, a, b, i, dlen, out, bound, ha, hb, wide, room, i_fit, one_fit, dfit)

def found(+before: Bool, +close: Bool, +a: Bytes.View, +b: Bytes.View, +d: String, +i: U32, +dlen: U32, -out: List<&1, Mp.Item>, +bound: Nat,
    +ha: Bytes.Canonical(a), +hb: Bytes.Canonical(b), +wide: N.le(bound, L.pow2(32n)), +room: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound),
    +nf: N.lt(String.length(d), bound), +hit: {B.find(Bytes.wire(a), d) == (Bytes.wire(a), Some{i}) : B.Bytes & Maybe<&2, U32>},
    i_fit: N.le(U32.to_nat(i), Bytes.count(a)), one_fit: N.le(U32.to_nat(U32.add(i, 1)), Bytes.count(a)), +dfit: N.le(U32.to_nat(U32.add(i, dlen)), Bytes.count(a)),
    +test: {Suffix.kind(a, i, dlen) == choose(close) : U32}) ->
    {Mp.step(prefix_case(before), d, dlen, Bytes.wire(Bytes.append(a, b)), out) ==
      Header.extend(Mp.step(prefix_case(before), d, dlen, Bytes.wire(a), out), Bytes.wire(b)) : Mp.Step}:
  +v = Bytes.append(a, b)
  +ok = Bytes.room_le(Bytes.count(a), Nat.add(Bytes.count(a), Bytes.count(b)), bound, N.le_add_right(Bytes.count(a), Bytes.count(b)), room)
  +fit = Hit.hit_fits(d, Bytes.observe(a), U32.to_nat(i), Find.seek_hit(a, d, i, hit, Find.seek(a, d, bound, ha, ok, wide, nf)))
  left = local_kind(before, v, d, dlen, i, Suffix.kind(a, i, dlen), out, Find.stable(a, b, i, d, bound, wide, room, ha, hb, fit, nf, hit),
    Suffix.stable(a, b, i, dlen, bound, ha, hb, wide, room, dfit, decided(close, Suffix.kind(a, i, dlen), test)))
  right = local_kind(before, a, d, dlen, i, Suffix.kind(a, i, dlen), out, hit, Step.suffix(a, i, dlen, bound, ha, ok, wide))
  %Equal.sym(Mp.Step, Mp.step(prefix_case(before), d, dlen, Bytes.wire(v), out), kind_case(before, (Bytes.wire(v), Suffix.kind(a, i, dlen)), i, dlen, out), left) :
    {_ == Header.extend(Mp.step(prefix_case(before), d, dlen, Bytes.wire(a), out), Bytes.wire(b)) : Mp.Step}
  %Equal.sym(Mp.Step, Mp.step(prefix_case(before), d, dlen, Bytes.wire(a), out), kind_case(before, (Bytes.wire(a), Suffix.kind(a, i, dlen)), i, dlen, out), right) :
    {kind_case(before, (Bytes.wire(v), Suffix.kind(a, i, dlen)), i, dlen, out) == Header.extend(_, Bytes.wire(b)) : Mp.Step}
  %Equal.sym(U32, Suffix.kind(a, i, dlen), choose(close), test) :
    {kind_case(before, (Bytes.wire(v), _), i, dlen, out) == Header.extend(kind_case(before, (Bytes.wire(a), _), i, dlen, out), Bytes.wire(b)) : Mp.Step}
  decided_choice(before, close, a, b, i, dlen, out, bound, ha, hb, wide, room, i_fit, one_fit, dfit)
