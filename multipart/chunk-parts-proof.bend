import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./encode-frame-proof.bend as Enc
import ./collect-frame-proof.bend as Empty
import ./collect-empty-proof.bend as Noop
import ./drop-size-proof.bend as Size
import ./body-frame-proof.bend as Body
import ./packed-slice-shift-proof.bend as Shift
import ./pause-frame-proof.bend as Pause

def current(ps: List<&2, Enc.Part>) -> Bytes.View:
  match ps:
    case Nil{}: Slice.packed("")
    case Con{Enc.Part{n, f, c, b}, t}: b

def size(+ps: List<&2, Enc.Part>) -> Nat:
  Bytes.count(current(ps))

def Clean(+ps: List<&2, Enc.Part>) -> Data:
  Bytes.Canonical(current(ps))

def add(ps: List<&2, Enc.Part>, p: Bytes.View) -> List<&2, Enc.Part>:
  match ps:
    case Nil{}: Nil{}
    case Con{Enc.Part{n, f, c, b}, t}: Con{Enc.Part{n, f, c, Bytes.append(b, p)}, t}

def head(+n: String, +f: Maybe<&2, String>, +c: Maybe<&2, String>, ps: List<&2, Enc.Part>) -> List<&2, Enc.Part>:
  Con{Enc.Part{n, f, c, Slice.packed("")}, ps}

def add_wire(ps: List<&2, Enc.Part>, +p: Bytes.View) ->
    {Mp.collect.add(Enc.parts(ps), Bytes.wire(p)) == Enc.parts(add(ps, p)) : List<&1, Mp.Part>}:
  match ps:
    case Nil{}: {==}
    case Con{Enc.Part{+n, +f, +c, +b}, +t}:
      %Equal.sym(B.Bytes, B.append(Bytes.wire(b), Bytes.wire(p)), Bytes.wire(Bytes.append(b, p)), Bytes.bridge(b, p)) :
        {Con{Mp.Part{n, f, c, _}, Enc.parts(t)} == Enc.parts(add(Con{Enc.Part{n, f, c, b}, t}, p)) : List<&1, Mp.Part>}
      {==}

def head_wire(+ps: List<&2, Enc.Part>, +n: String, +f: Maybe<&2, String>, +c: Maybe<&2, String>) ->
    {Con{Mp.Part{n, f, c, B.new(0)}, Enc.parts(ps)} == Enc.parts(head(n, f, c, ps)) : List<&1, Mp.Part>}:
  %Equal.sym(B.Bytes, B.new(0), Bytes.wire(Slice.packed("")), Empty.empty_bytes()) :
    {Con{Mp.Part{n, f, c, _}, Enc.parts(ps)} == Enc.parts(head(n, f, c, ps)) : List<&1, Mp.Part>}
  {==}

def retain_empty(+ps: List<&2, Enc.Part>, +p: Bytes.View, +bound: Nat, cp: Bytes.Canonical(p), ch: Clean(ps),
    +fp: Bytes.room(Bytes.count(p), bound), +fh: Bytes.room(size(ps), bound), +wide: N.le(bound, L.pow2(32n)),
    h: {U32.is_eq(Slice.width_of(p), 0) == True{} : Bool}, -more: List<&1, Mp.Item>) ->
    {Mp.collect(more, Enc.parts(ps)) == Mp.collect(more, Enc.parts(add(ps, p))) : List<&1, Mp.Part>}:
  match ps:
    case Nil{}: {==}
    case Con{Enc.Part{+n, +f, +c, +body}, +tail}:
      -b = Bytes.wire(body)
      -q = Bytes.wire(p)
      -bp = Bytes.wire(Bytes.append(body, p))
      e : {b == bp : B.Bytes} = (
        %Bytes.bridge(body, p) : {b == _ : B.Bytes}
        %Empty.same_empty(p, bound, cp, fp, wide, h) : {b == B.append(b, _) : B.Bytes}
        Equal.sym(B.Bytes, B.append(b, B.new(0)), b, Noop.right_unit(body, bound, ch, fh, wide)))
      Equal.cong(B.Bytes, List<&1, Mp.Part>, buf => Mp.collect(more, Con{Mp.Part{n, f, c, buf}, Enc.parts(tail)}), b, bp, e)

def retain_emit(flag: Bool, +ps: List<&2, Enc.Part>, +p: Bytes.View, +bound: Nat, cp: Bytes.Canonical(p), ch: Clean(ps),
    fp: Bytes.room(Bytes.count(p), bound), fh: Bytes.room(size(ps), bound), wide: N.le(bound, L.pow2(32n)),
    h: {U32.is_eq(Slice.width_of(p), 0) == flag : Bool}, -more: List<&1, Mp.Item>) ->
    {Mp.collect(Mp.emit(flag, Bytes.wire(p), more), Enc.parts(ps)) == Mp.collect(more, Enc.parts(add(ps, p))) : List<&1, Mp.Part>}:
  match flag:
    case False{}:
      %add_wire(ps, p) : {Mp.collect(more, Mp.collect.add(Enc.parts(ps), Bytes.wire(p))) == Mp.collect(more, _) : List<&1, Mp.Part>}
      {==}
    case True{}: retain_empty(ps, p, bound, cp, ch, fp, fh, wide, h, more)

def added(+ps: List<&2, Enc.Part>, +p: Bytes.View, h: Bytes.Facts(current(ps), p)) ->
    Clean(add(ps, p)) & N.le(size(add(ps, p)), Nat.add(size(ps), Bytes.count(p))):
  match ps h:
    case Nil{} Tuple{len, rest}: (Empty.empty_clean(), N.zero_le(Bytes.count(p)))
    case Con{Enc.Part{n, f, c, +body}, tail} Tuple{len, Tuple{text, clean}}:
      (clean, (%len : N.le(Bytes.count(Bytes.append(body, p)), _); N.le_refl(Bytes.count(Bytes.append(body, p)))))

def nested_room(+n: Nat, +m: Nat, +bound: Nat, fit: Bytes.room(Nat.add(n, m), bound)) -> Bytes.room(n, bound):
  Bytes.room_le(n, Nat.add(n, m), bound, N.le_add_right(n, m), fit)

def head_room(+n: Nat, +m: Nat, +bound: Nat, fit: Bytes.room(Nat.add(n, m), bound)) -> Bytes.room(m, bound):
  Bytes.room_le(m, Nat.add(n, m), bound, N.le_add_left(m, n), fit)

def partition(+n: Nat, +cut: Nat, +take: Nat, +rest: Nat, +live: Nat, +bound: Nat,
    consumed: N.le(take, cut), inside: N.le(cut, n), remains: {rest == Nat.sub(n, cut) : Nat}, fit: Bytes.room(Nat.add(live, n), bound)) ->
    Bytes.room(Nat.add(Nat.add(live, take), rest), bound):
  +unseen = Nat.sub(n, cut)
  +t = Nat.add(live, n)
  +u = Nat.add(Nat.add(live, take), unseen)
  %Equal.sym(Nat, rest, unseen, remains) : Bytes.room(Nat.add(Nat.add(live, take), _), bound)
  Bytes.room_le(u, t, bound,
    (%Equal.sym(Nat, u, Nat.add(live, Nat.add(take, unseen)), N.add_assoc(live, take, unseen)) : N.le(_, t)
      N.add_le_add_left(Nat.add(take, unseen), n, live,
        (%N.add_sub_of_le(cut, n, inside) : N.le(Nat.add(take, unseen), _)
          N.add_le_add_right(take, cut, unseen, consumed)))), fit)

def slice_size(+v: Bytes.View, +j: U32, fits: N.le(U32.to_nat(j), Bytes.count(v))) ->
    {Bytes.count(Slice.slice(v, 0, j)) == U32.to_nat(j) : Nat}:
  +p = Slice.slice(v, 0, j)
  %Pause.prefix_count(v, j, fits) : {Bytes.count(p) == U32.to_nat(_) : Nat}
  Body.width_count(p)

def slice_clean(+v: Bytes.View, +j: U32, h: Shift.PrefixFacts(v, j)) -> Bytes.Canonical(Slice.slice(v, 0, j)):
  (s, clean) = h
  clean

def WithPending(+ps: List<&2, Enc.Part>, +v: Bytes.View, +bound: Nat) -> Data:
  Bytes.room(Nat.add(size(ps), Bytes.count(v)), bound)

def moved(+ps: List<&2, Enc.Part>, +p: Bytes.View, +v: Bytes.View, +bound: Nat,
    fit: Bytes.room(Nat.add(Nat.add(size(ps), Bytes.count(p)), Bytes.count(v)), bound),
    h: Clean(add(ps, p)) & N.le(size(add(ps, p)), Nat.add(size(ps), Bytes.count(p)))) ->
    Clean(add(ps, p)) & WithPending(add(ps, p), v, bound):
  (clean, le) = h
  (clean, Bytes.room_le(Nat.add(size(add(ps, p)), Bytes.count(v)), Nat.add(Nat.add(size(ps), Bytes.count(p)), Bytes.count(v)), bound,
      N.add_le_add_right(size(add(ps, p)), Nat.add(size(ps), Bytes.count(p)), Bytes.count(v), le), fit))

def emitted(+ps: List<&2, Enc.Part>, +v: Bytes.View, +take: U32, +cut: U32, +bound: Nat, +cv: Bytes.Canonical(v), ch: Clean(ps),
    +wide: N.le(bound, L.pow2(32n)), +fit: WithPending(ps, v, bound), +inside: N.le(U32.to_nat(cut), Bytes.count(v)),
    +when: N.le(U32.to_nat(take), U32.to_nat(cut))) ->
    Clean(add(ps, Slice.slice(v, 0, take))) & WithPending(add(ps, Slice.slice(v, 0, take)), Slice.drop(v, cut), bound):
  +p = Slice.slice(v, 0, take)
  +q = Slice.drop(v, cut)
  +n = Bytes.count(v)
  +k = U32.to_nat(cut)
  +a = Bytes.count(p)
  +c = Bytes.count(q)
  +vfit = head_room(size(ps), n, bound, fit)
  +cp = slice_clean(v, take, Shift.front(v, take, bound, cv, vfit, wide))
  +take_fit = N.le_trans(U32.to_nat(take), k, n, when, inside)
  bounds : N.le(a, k) = (%Equal.sym(Nat, a, U32.to_nat(take), slice_size(v, take, take_fit)) : N.le(_, k); when)
  +next = partition(n, k, a, c, size(ps), bound, bounds, inside, Size.remaining(v, cut, bound, cv, vfit, wide), fit)
  moved(ps, p, q, bound, next,
    added(ps, p, Bytes.facts(current(ps), p, bound, ch, cp, nested_room(Nat.add(size(ps), a), c, bound, next), wide)))

def fuse_body(+old: Bytes.View, +p: Bytes.View, +q: Bytes.View, +all: Bytes.View, +bound: Nat,
    ch: Bytes.Canonical(old), cp: Bytes.Canonical(p), cq: Bytes.Canonical(q), wide: N.le(bound, L.pow2(32n)),
    fit: Bytes.room(Nat.add(Bytes.count(old), Nat.add(Bytes.count(p), Bytes.count(q))), bound),
    same: {B.append(Bytes.wire(p), Bytes.wire(q)) == Bytes.wire(all) : B.Bytes}) ->
    {Bytes.wire(Bytes.append(Bytes.append(old, p), q)) == Bytes.wire(Bytes.append(old, all)) : B.Bytes}:
  +old_p = Bytes.append(old, p)
  %Bytes.bridge(old, all) : {Bytes.wire(Bytes.append(old_p, q)) == _ : B.Bytes}
  %Bytes.bridge(old_p, q) : {_ == B.append(Bytes.wire(old), Bytes.wire(all)) : B.Bytes}
  %Bytes.bridge(old, p) : {B.append(_, Bytes.wire(q)) == B.append(Bytes.wire(old), Bytes.wire(all)) : B.Bytes}
  %same : {B.append(B.append(Bytes.wire(old), Bytes.wire(p)), Bytes.wire(q)) == B.append(Bytes.wire(old), _) : B.Bytes}
  Bytes.assoc(old, p, q, bound, wide, ch, cp, cq, fit)

def fuse(+ps: List<&2, Enc.Part>, +p: Bytes.View, +q: Bytes.View, +all: Bytes.View, +bound: Nat,
    ch: Clean(ps), cp: Bytes.Canonical(p), cq: Bytes.Canonical(q), wide: N.le(bound, L.pow2(32n)),
    fit: Bytes.room(Nat.add(size(ps), Nat.add(Bytes.count(p), Bytes.count(q))), bound),
    same: {B.append(Bytes.wire(p), Bytes.wire(q)) == Bytes.wire(all) : B.Bytes}) ->
    {Enc.parts(add(add(ps, p), q)) == Enc.parts(add(ps, all)) : List<&1, Mp.Part>}:
  match ps:
    case Nil{}: {==}
    case Con{Enc.Part{+n, +f, +c, +old}, +rest}:
      Equal.cong(B.Bytes, List<&1, Mp.Part>, buf => Con{Mp.Part{n, f, c, buf}, Enc.parts(rest)},
        Bytes.wire(Bytes.append(Bytes.append(old, p), q)), Bytes.wire(Bytes.append(old, all)),
        fuse_body(old, p, q, all, bound, ch, cp, cq, wide, fit, same))
