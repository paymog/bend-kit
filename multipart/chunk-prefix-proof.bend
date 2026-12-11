import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/copy-model.bend as Copy
import ./multipart.bend as Mp
import ./encode-frame-proof.bend as Enc
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-slice-shift-proof.bend as Shift
import ./chunk-parts-proof.bend as Parts
import ./drop-size-proof.bend as Size
import ./delimiter-rank-proof.bend as Cut
import ./delimiter-action-proof.bend as Act
import ./chunk-budget-proof.bend as Limits

def added(before: Bool, ps: List<&2, Enc.Part>, p: Bytes.View) -> List<&2, Enc.Part>:
  match before:
    case True{}: ps
    case False{}: Parts.add(ps, p)

def fusion(before: Bool, +ps: List<&2, Enc.Part>, +a: Bytes.View, +b: Bytes.View, +all: Bytes.View, +bound: Nat,
    cp: Parts.Clean(ps), ca: Bytes.Canonical(a), cb: Bytes.Canonical(b), wide: N.le(bound, L.pow2(32n)),
    fit: Bytes.room(Nat.add(Parts.size(ps), Nat.add(Bytes.count(a), Bytes.count(b))), bound),
    eq: {B.append(Bytes.wire(a), Bytes.wire(b)) == Bytes.wire(all) : B.Bytes}) ->
    {Enc.parts(added(before, added(before, ps, a), b)) == Enc.parts(added(before, ps, all)) : List<&1, Mp.Part>}:
  match before:
    case True{}: {==}
    case False{}: Parts.fuse(ps, a, b, all, bound, cp, ca, cb, wide, fit, eq)

def cut(+before: Bool, +ps: List<&2, Enc.Part>, +v: Bytes.View, +p: U32, +i: U32, +j: U32, +bound: Nat,
    +cv: Bytes.Canonical(v), clean: Parts.Clean(ps), +fit: Parts.WithPending(ps, v, bound), +wide: N.le(bound, L.pow2(32n)),
    inside: N.le(U32.to_nat(j), Bytes.count(v)), +pos: {U32.to_nat(j) == Nat.add(U32.to_nat(p), U32.to_nat(i)) : Nat}) ->
    {Enc.parts(added(before, added(before, ps, Slice.slice(v, 0, p)), Slice.slice(Slice.drop(v, p), 0, i))) ==
      Enc.parts(added(before, ps, Slice.slice(v, 0, j))) : List<&1, Mp.Part>}:
  +n = Bytes.count(v)
  +k = U32.to_nat(p)
  +m = U32.to_nat(i)
  +tail = Slice.drop(v, p)
  +a = Slice.slice(v, 0, p)
  +b = Slice.slice(tail, 0, i)
  +whole = Slice.slice(v, 0, j)
  +vr = Parts.head_room(Parts.size(ps), n, bound, fit)
  +tr = Size.room(v, p, bound, vr)
  +first : N.le(Nat.add(k, m), n) = (%pos : N.le(_, n); inside)
  +left = N.le_trans(k, Nat.add(k, m), n, N.le_add_right(k, m), first)
  +right : N.le(m, Bytes.count(tail)) = (
    %Equal.sym(Nat, Bytes.count(tail), Nat.sub(n, k), Size.remaining(v, p, bound, cv, vr, wide)) : N.le(m, _)
    Copy.le_sub_of_add_le(k, m, n, first))
  +sum : N.le(Nat.add(Bytes.count(a), Bytes.count(b)), n) = (
    %Equal.sym(Nat, Bytes.count(a), k, Parts.slice_size(v, p, left)) : N.le(Nat.add(_, Bytes.count(b)), n)
    %Equal.sym(Nat, Bytes.count(b), m, Parts.slice_size(tail, i, right)) : N.le(Nat.add(k, _), n)
    first)
  fusion(before, ps, a, b, whole, bound, clean,
    Parts.slice_clean(v, p, Shift.front(v, p, bound, cv, vr, wide)),
    Parts.slice_clean(tail, i, Shift.front(tail, i, bound, Cut.canonical(v, p, Slice.drop_facts(v, p, bound, cv, vr, wide)), tr, wide)), wide,
    Bytes.room_le(Nat.add(Parts.size(ps), Nat.add(Bytes.count(a), Bytes.count(b))), Nat.add(Parts.size(ps), n), bound,
      N.add_le_add_left(Nat.add(Bytes.count(a), Bytes.count(b)), n, Parts.size(ps), sum), fit),
    Shift.prefix(v, p, i, j, bound, cv, vr, wide, pos))

def tail_noop(empty: Bool, -p: B.Bytes, -ps: List<&1, Mp.Part>) ->
    {Mp.collect(List.reverse(&1, Mp.Item, Con{Mp.Tail{}, Mp.emit(empty, p, Nil{})}), ps) == Mp.collect(Mp.emit(empty, p, Nil{}), ps) : List<&1, Mp.Part>}:
  match empty:
    case True{}: {==}
    case False{}: {==}

def output(action: Act.Action, +p: Bytes.View) -> List<&1, Mp.Item>:
  match action:
    case Act.ConsumeDelimiter{}: Con{Mp.Tail{}, Mp.emit(U32.is_eq(Slice.width_of(p), 0), Bytes.wire(p), Nil{})}
    case Act.ConsumeByte{}: Con{Mp.Body{Bytes.wire(p)}, Nil{}}
    case Act.RetainCandidate{}: Mp.emit(U32.is_eq(Slice.width_of(p), 0), Bytes.wire(p), Nil{})

def emit_reverse(empty: Bool, -p: B.Bytes) ->
    {List.reverse(&1, Mp.Item, Mp.emit(empty, p, Nil{})) == Mp.emit(empty, p, Nil{}) : List<&1, Mp.Item>}:
  match empty:
    case True{}: {==}
    case False{}: {==}

def emitted(action: Act.Action, +ps: List<&2, Enc.Part>, +p: Bytes.View, +bound: Nat,
    cp: Bytes.Canonical(p), ch: Parts.Clean(ps), fp: Bytes.room(Bytes.count(p), bound), fh: Bytes.room(Parts.size(ps), bound), wide: N.le(bound, L.pow2(32n))) ->
    {Mp.collect(List.reverse(&1, Mp.Item, output(action, p)), Enc.parts(ps)) == Enc.parts(Parts.add(ps, p)) : List<&1, Mp.Part>}:
  match action:
    case Act.ConsumeByte{}: Parts.add_wire(ps, p)
    case Act.RetainCandidate{}:
      +empty = U32.is_eq(Slice.width_of(p), 0)
      %Equal.sym(List<&1, Mp.Item>, List.reverse(&1, Mp.Item, Mp.emit(empty, Bytes.wire(p), Nil{})), Mp.emit(empty, Bytes.wire(p), Nil{}),
          emit_reverse(empty, Bytes.wire(p))) : {Mp.collect(_, Enc.parts(ps)) == Enc.parts(Parts.add(ps, p)) : List<&1, Mp.Part>}
      Parts.retain_emit(empty, ps, p, bound, cp, ch, fp, fh, wide, {==}, Nil{})
    case Act.ConsumeDelimiter{}:
      +empty = U32.is_eq(Slice.width_of(p), 0)
      %Equal.sym(List<&1, Mp.Part>, Mp.collect(List.reverse(&1, Mp.Item, Con{Mp.Tail{}, Mp.emit(empty, Bytes.wire(p), Nil{})}), Enc.parts(ps)),
          Mp.collect(Mp.emit(empty, Bytes.wire(p), Nil{}), Enc.parts(ps)), tail_noop(empty, Bytes.wire(p), Enc.parts(ps))) :
        {_ == Enc.parts(Parts.add(ps, p)) : List<&1, Mp.Part>}
      Parts.retain_emit(empty, ps, p, bound, cp, ch, fp, fh, wide, {==}, Nil{})

def items(before: Bool, action: Act.Action, p: Bytes.View) -> List<&1, Mp.Item>:
  match before:
    case True{}: Nil{}
    case False{}: output(action, p)

def normalized(before: Bool, action: Act.Action, +ps: List<&2, Enc.Part>, +p: Bytes.View, +bound: Nat,
    cp: Bytes.Canonical(p), ch: Parts.Clean(ps), fp: Bytes.room(Bytes.count(p), bound), fh: Bytes.room(Parts.size(ps), bound), wide: N.le(bound, L.pow2(32n))) ->
    {Mp.collect(List.reverse(&1, Mp.Item, items(before, action, p)), Enc.parts(ps)) == Enc.parts(added(before, ps, p)) : List<&1, Mp.Part>}:
  match before:
    case True{}: {==}
    case False{}: emitted(action, ps, p, bound, cp, ch, fp, fh, wide)

def moved(before: Bool, +ps: List<&2, Enc.Part>, +v: Bytes.View, +take: U32, +cut: U32, +bound: Nat, cv: Bytes.Canonical(v), ch: Parts.Clean(ps),
    wide: N.le(bound, L.pow2(32n)), fit: Parts.WithPending(ps, v, bound), inside: N.le(U32.to_nat(cut), Bytes.count(v)),
    used: N.le(U32.to_nat(take), U32.to_nat(cut))) ->
    Parts.Clean(added(before, ps, Slice.slice(v, 0, take))) &
    Parts.WithPending(added(before, ps, Slice.slice(v, 0, take)), Slice.drop(v, cut), bound):
  match before:
    case True{}:
      (ch, Limits.slim_pending(ps, Slice.drop(v, cut), v, bound, Slice.size_le(v, cut, 4294967295), fit))
    case False{}: Parts.emitted(ps, v, take, cut, bound, cv, ch, wide, fit, inside, used)

def same_body(+a: Bytes.View, +b: Bytes.View, +old: Bytes.View, e: {Bytes.wire(a) == Bytes.wire(b) : B.Bytes}) ->
    {Bytes.wire(Bytes.append(old, a)) == Bytes.wire(Bytes.append(old, b)) : B.Bytes}:
  %Bytes.bridge(old, a) : {_ == Bytes.wire(Bytes.append(old, b)) : B.Bytes}
  %Bytes.bridge(old, b) : {B.append(Bytes.wire(old), Bytes.wire(a)) == _ : B.Bytes}
  Equal.cong(B.Bytes, B.Bytes, body => B.append(Bytes.wire(old), body), Bytes.wire(a), Bytes.wire(b), e)

def same_added(before: Bool, ps: List<&2, Enc.Part>, +a: Bytes.View, +b: Bytes.View, e: {Bytes.wire(a) == Bytes.wire(b) : B.Bytes}) ->
    {Enc.parts(added(before, ps, a)) == Enc.parts(added(before, ps, b)) : List<&1, Mp.Part>}:
  match before ps:
    case True{} _: {==}
    case False{} Nil{}: {==}
    case False{} Con{Enc.Part{+n, +f, +c, +old}, +rest}:
      Equal.cong(B.Bytes, List<&1, Mp.Part>, buf => Con{Mp.Part{n, f, c, buf}, Enc.parts(rest)},
        Bytes.wire(Bytes.append(old, a)), Bytes.wire(Bytes.append(old, b)), same_body(a, b, old, e))
