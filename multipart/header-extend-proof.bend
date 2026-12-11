import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-drop-append-proof.bend as Drop
import ./parser-step-proof.bend as Step
import ./suffix-proof.bend as Text
import ../bytes/search-proof.bend as Search
import ../bytes/search-hit-proof.bend as Hit
import ../bytes/append-proof.bend as Packed
import ./packed-search-extend-proof.bend as Find

def extend(s: Mp.Step, b: B.Bytes) -> Mp.Step:
  match s:
    case Mp.Bad{e}: Mp.Bad{e}
    case Mp.More{stage, pending, out}: Mp.More{stage, B.append(pending, b), out}
    case Mp.Pause{stage, pending, out}: Mp.Pause{stage, B.append(pending, b), out}

def item(h: Result<&1, &1, String, Mp.Item>, -left: B.Bytes, -right: B.Bytes, -b: B.Bytes, -out: List<&1, Mp.Item>,
    same: {left == B.append(right, b) : B.Bytes}) ->
    {Mp.heads.item(h, left, out) == extend(Mp.heads.item(h, right, out), b) : Mp.Step}:
  match h:
    case Fail{e}: {==}
    case Done{x}:
      %same : {Mp.More{Mp.Content{}, left, Con{x, out}} == Mp.More{Mp.Content{}, _, Con{x, out}} : Mp.Step}
      {==}

def models(big: Bool, +a: Bytes.View, +b: Bytes.View, +j: U32, -out: List<&1, Mp.Item>,
    text: {Step.text_of(Bytes.append(a, b), 2, U32.sub(U32.max(j, 2), 2)) == Step.text_of(a, 2, U32.sub(U32.max(j, 2), 2)) : String},
    rem: {Bytes.wire(Slice.drop(Bytes.append(a, b), U32.add(j, 4))) == B.append(Bytes.wire(Slice.drop(a, U32.add(j, 4))), Bytes.wire(b)) : B.Bytes}) ->
    {Step.heads_model(big, Bytes.append(a, b), j, out) == extend(Step.heads_model(big, a, j, out), Bytes.wire(b)) : Mp.Step}:
  match big:
    case True{}: {==}
    case False{}:
      +width = U32.sub(U32.max(j, 2), 2)
      +left = Step.text_of(Bytes.append(a, b), 2, width)
      +right = Step.text_of(a, 2, width)
      +k = U32.add(j, 4)
      -lp = Bytes.wire(Slice.drop(Bytes.append(a, b), k))
      -rp = Bytes.wire(Slice.drop(a, k))
      %Equal.sym(String, left, right, text) : {Mp.heads.item(Mp.head.parse(_), lp, out) == extend(Mp.heads.item(Mp.head.parse(right), rp, out), Bytes.wire(b)) : Mp.Step}
      item(Mp.head.parse(right), lp, rp, Bytes.wire(b), out, rem)

def assembled(+big: Bool, +a: Bytes.View, +b: Bytes.View, +j: U32, -out: List<&1, Mp.Item>, +bound: Nat,
    valid: Bytes.Canonical(a), fits: Bytes.room(Bytes.count(a), bound), +wide: N.le(bound, L.pow2(32n)),
    +room: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound),
    span: N.le(Nat.add(2n, U32.to_nat(U32.sub(U32.max(j, 2), 2))), String.length(Bytes.observe(a))),
    rem: {Bytes.wire(Slice.drop(Bytes.append(a, b), U32.add(j, 4))) == B.append(Bytes.wire(Slice.drop(a, U32.add(j, 4))), Bytes.wire(b)) : B.Bytes},
    appended: Bytes.Facts(a, b)) ->
    {Mp.heads.checked(big, Bytes.wire(Bytes.append(a, b)), j, out) == extend(Mp.heads.checked(big, Bytes.wire(a), j, out), Bytes.wire(b)) : Mp.Step}:
  (total, (seen, clean)) = appended
  +pre = Bytes.observe(a)
  +more = Bytes.observe(b)
  +both = Bytes.append(a, b)
  +w = U32.sub(U32.max(j, 2), 2)
  raw : {Step.text_of(both, 2, w) == Step.text_of(a, 2, w) : String} = (
    %Equal.sym(String, Bytes.observe(both), pre ++ more, seen) : {String.take(String.drop(_, 2n), U32.to_nat(w)) == Step.text_of(a, 2, w) : String}
    Text.stable_span(pre, more, 2n, U32.to_nat(w), span))
  done : {Mp.heads.checked(big, Bytes.wire(both), j, out) == Step.heads_model(big, both, j, out) : Mp.Step} =
    Step.heads(big, both, j, out, bound, clean, (%Equal.sym(Nat, Bytes.count(both), Nat.add(Bytes.count(a), Bytes.count(b)), total) : Bytes.room(_, bound); room), wide)
  %Equal.sym(Mp.Step, Mp.heads.checked(big, Bytes.wire(both), j, out), Step.heads_model(big, both, j, out), done) :
    {_ == extend(Mp.heads.checked(big, Bytes.wire(a), j, out), Bytes.wire(b)) : Mp.Step}
  %Equal.sym(Mp.Step, Mp.heads.checked(big, Bytes.wire(a), j, out), Step.heads_model(big, a, j, out), Step.heads(big, a, j, out, bound, valid, fits, wide)) :
    {Step.heads_model(big, both, j, out) == extend(_, Bytes.wire(b)) : Mp.Step}
  models(big, a, b, j, out, raw, rem)

def checked(big: Bool, +a: Bytes.View, +b: Bytes.View, +j: U32, -out: List<&1, Mp.Item>, +bound: Nat,
    +ha: Bytes.Canonical(a), +hb: Bytes.Canonical(b), +wide: N.le(bound, L.pow2(32n)),
    +room: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound),
    span: N.le(Nat.add(2n, U32.to_nat(U32.sub(U32.max(j, 2), 2))), String.length(Bytes.observe(a))),
    rem: N.le(U32.to_nat(U32.add(j, 4)), Bytes.count(a))) ->
    {Mp.heads.checked(big, Bytes.wire(Bytes.append(a, b)), j, out) == extend(Mp.heads.checked(big, Bytes.wire(a), j, out), Bytes.wire(b)) : Mp.Step}:
  +old = Bytes.room_le(Bytes.count(a), Nat.add(Bytes.count(a), Bytes.count(b)), bound, N.le_add_right(Bytes.count(a), Bytes.count(b)), room)
  assembled(big, a, b, j, out, bound, ha, old, wide, room, span,
    Drop.append(a, b, U32.add(j, 4), bound, wide, ha, hb, room, rem), Bytes.facts(a, b, bound, ha, hb, room, wide))

def max_fits(+j: Nat, +m: Nat, +fit: N.le(Nat.add(j, 4n), m)) -> N.le(Nat.max(j, 2n), m):
  +j_ok = N.le_trans(j, Nat.add(j, 4n), m, N.le_add_right(j, 4n), fit)
  +two_ok = N.le_trans(2n, Nat.add(j, 4n), m, N.le_trans(2n, 4n, Nat.add(j, 4n), {==}, Packed.le_add_left(4n, j)), fit)
  %Equal.sym(Bool, Nat.is_le(Nat.max(j, 2n), m), Bool.and(Nat.is_le(j, m), Nat.is_le(2n, m)), N.max_le(j, 2n, m)) : {_ == True{} : Bool}
  %Equal.sym(Bool, Nat.is_le(j, m), True{}, j_ok) : {Bool.and(_, Nat.is_le(2n, m)) == True{} : Bool}
  two_ok

def width_span(+j: U32, +n: Nat, fit: N.le(Nat.add(U32.to_nat(j), 4n), n)) ->
    N.le(Nat.add(2n, U32.to_nat(U32.sub(U32.max(j, 2), 2))), n):
  +k = U32.to_nat(j)
  +max = U32.max(j, 2)
  +w = U32.to_nat(max)
  +lo = Slice.fit_width(2, max, L.u32_le_max_r(j, 2))
  %Equal.sym(Nat, U32.to_nat(U32.sub(max, 2)), Nat.sub(w, 2n), L.u32_sub_nat(max, 2, lo)) : N.le(Nat.add(2n, _), n)
  %Equal.sym(Nat, Nat.add(2n, Nat.sub(w, 2n)), w, N.add_sub_of_le(2n, w, lo)) : N.le(_, n)
  %Equal.sym(Nat, w, Nat.max(k, 2n), L.u32_max_nat(j, 2)) : N.le(_, n)
  max_fits(k, n, fit)

def cutoff(+j: U32, +four: U32, +n: Nat, +bound: Nat, word: {4 == four : U32}, +size: {U32.to_nat(four) == 4n : Nat},
    +fit: N.le(Nat.add(U32.to_nat(j), 4n), n), room: Bytes.room(n, bound), wide: N.le(bound, L.pow2(32n))) ->
    N.le(U32.to_nat(U32.add(j, 4)), n):
  +k = U32.to_nat(j)
  +m = U32.to_nat(four)
  +span = Nat.add(k, m)
  +ok : N.le(span, n) = (%Equal.sym(Nat, m, 4n, size) : N.le(Nat.add(k, _), n); fit)
  smaller = N.lt_of_le_of_lt(span, Nat.add(n, 3n), bound, N.le_trans(span, n, Nat.add(n, 3n), ok, N.le_add_right(n, 3n)), room)
  %Equal.sym(U32, 4, four, word) : N.le(U32.to_nat(U32.add(j, _)), n)
  %Equal.sym(Nat, U32.to_nat(U32.add(j, four)), span, L.u32_add_nat(j, four, N.lt_of_lt_of_le(span, bound, L.pow2(32n), smaller, wide)) ) : N.le(_, n)
  ok

def found(+a: Bytes.View, +b: Bytes.View, +j: U32, +delim: String, +dlen: U32, -out: List<&1, Mp.Item>, +bound: Nat,
    +ha: Bytes.Canonical(a), +hb: Bytes.Canonical(b), +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(4n, bound),
    +room: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound),
    +hit: {B.find(Bytes.wire(a), "\r\n\r\n") == (Bytes.wire(a), Some{j}) : B.Bytes & Maybe<&2, U32>}) ->
    {Mp.step(Mp.Heads{}, delim, dlen, Bytes.wire(Bytes.append(a, b)), out) == extend(Mp.step(Mp.Heads{}, delim, dlen, Bytes.wire(a), out), Bytes.wire(b)) : Mp.Step}:
  +k : String = "\r\n\r\n"
  +s = Bytes.observe(a)
  +v = Bytes.append(a, b)
  +old = Bytes.room_le(Bytes.count(a), Nat.add(Bytes.count(a), Bytes.count(b)), bound, N.le_add_right(Bytes.count(a), Bytes.count(b)), room)
  +seen = Find.seek_hit(a, k, j, hit, Find.seek(a, k, bound, ha, old, wide, nf))
  +fit = Hit.hit_fits(k, s, U32.to_nat(j), seen)
  +span = Hit.seek_bound(k, s, U32.to_nat(j), seen)
  +span_len : N.le(Nat.add(U32.to_nat(j), 4n), Bytes.count(a)) =
    (%Bytes.visible_length(a, bound, ha, old, wide) : N.le(Nat.add(U32.to_nat(j), 4n), _); span)
  %Equal.sym(B.Bytes & Maybe<&2, U32>, B.find(Bytes.wire(v), k), (Bytes.wire(v), Some{j}), Find.stable(a, b, j, k, bound, wide, room, ha, hb, fit, nf, hit)) :
    {Mp.heads.found(_, out) == extend(Mp.heads.found(B.find(Bytes.wire(a), k), out), Bytes.wire(b)) : Mp.Step}
  %Equal.sym(B.Bytes & Maybe<&2, U32>, B.find(Bytes.wire(a), k), (Bytes.wire(a), Some{j}), hit) :
    {Mp.heads.found((Bytes.wire(v), Some{j}), out) == extend(Mp.heads.found(_, out), Bytes.wire(b)) : Mp.Step}
  checked(U32.is_lt(Mp.MAX_HEAD(), j), a, b, j, out, bound, ha, hb, wide, room, width_span(j, String.length(s), span), cutoff(j, 4, Bytes.count(a), bound, {==}, {==}, span_len, old, wide))
