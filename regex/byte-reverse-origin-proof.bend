import Base
import ./regex.bend as R
import ./byte-reverse-frame-proof.bend as Frame
import ./byte-required-find-proof.bend as Find
import ./byte-reverse-witness-proof.bend as Reverse
import ./byte-anchor-boundary-proof.bend as Boundary
import ./byte-boundary-tag-proof.bend as Tag
import ./utf8-cursor-proof.bend as Read
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as T
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# Every recorded hit was produced by reading an in-range ASCII byte.
def Origin(m: Maybe<&2, U32>, +t: T.Tree<U32>, +len: U32) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+i}:
      +Sigma<N.lt(U32.to_nat(i), U32.to_nat(len)), _ => {U32.is_lt(Packed.peek(t, i), 128) == True{} : Bool}>

def origin(st: Frame.State, +t: T.Tree<U32>, +len: U32) -> Data:
  Frame.State{_, _, best, _} = st
  Origin(best, t, len)

def accept(hit: Bool, +i: U32, +old: Maybe<&2, U32>, +t: T.Tree<U32>, +len: U32,
    inside: N.lt(U32.to_nat(i), U32.to_nat(len)), ascii: {U32.is_lt(Packed.peek(t, i), 128) == True{} : Bool},
    known: Origin(old, t, len)) -> Origin(R.rev.best(hit, i, old), t, len):
  match hit:
    case False{}:
      known
    case True{}:
      (inside, ascii)

def next(bs: R.Bs, +i: U32, +old: Maybe<&2, U32>, +t: T.Tree<U32>, +len: U32,
    inside: N.lt(U32.to_nat(i), U32.to_nat(len)), ascii: {U32.is_lt(Packed.peek(t, i), 128) == True{} : Bool},
    known: Origin(old, t, len)) -> origin(Frame.next(bs, i, old), t, len):
  R.Bs{_, hit, _} = bs
  accept(hit, i, old, t, len, inside, ascii, known)

def decide(ok: Bool, +t: T.Tree<U32>, +len: U32, +i: U32, +mask: U32, +old: Maybe<&2, U32>, +sets: List<&2, R.Bit>,
    test: {U32.is_lt(Packed.peek(t, i), 128) == ok : Bool}, inside: N.lt(U32.to_nat(i), U32.to_nat(len)),
    known: Origin(old, t, len)) -> origin(Frame.decide(ok, Packed.peek(t, i), i, mask, old, sets), t, len):
  match ok:
    case False{}:
      known
    case True{}:
      next(R.bits.step(sets, mask, Packed.peek(t, i), R.Bs{0, False{}, False{}}), i, old, t, len, inside, test, known)

def down(+f: Nat, +i: U32, +p: U32, sub: {(i - 1 : U32) == p : U32}, enough: N.le(1n+f, U32.to_nat(i))) ->
    {1n+U32.to_nat(p) == U32.to_nat(i) : Nat}:
  +pos = N.le_trans(1n, 1n+f, U32.to_nat(i), N.succ_le_succ(0n, f, N.zero_le(f)), enough)
  Word.prev.nat(i, p, sub, Word.u32.le(1, i, pos))

def before(+n: Nat, +m: Nat, le: N.le(1n+n, m)) -> N.lt(n, m):
  N.lt_of_lt_of_le(n, 1n+n, m, N.lt_succ_of_le(n, n, N.le_refl(n)), le)

def walk(+fuel: Nat, +t: T.Tree<U32>, +len: U32, st: Frame.State, +i: U32, +sets: List<&2, R.Bit>,
    +enough: N.le(fuel, U32.to_nat(i)), within: N.le(U32.to_nat(i), U32.to_nat(len)), known: origin(st, t, len)) ->
    origin(Frame.walk(fuel, t, st, i, sets), t, len):
  match fuel st:
    case 0n _:
      known
    case 1n+_ Frame.State{False{}, _, _, _}:
      known
    case 1n+f Frame.State{True{}, +mask, +best, _}:
      +p = (i - 1 : U32)
      +prev = down(f, i, p, {==}, enough)
      +left = N.le_of_lt_succ(f, U32.to_nat(p),
        before(f, 1n+U32.to_nat(p), (%Equal.sym(Nat, 1n+U32.to_nat(p), U32.to_nat(i), prev) : N.le(1n+f, _); enough)))
      +right = before(U32.to_nat(p), U32.to_nat(len),
        (%Equal.sym(Nat, 1n+U32.to_nat(p), U32.to_nat(i), prev) : N.le(_, U32.to_nat(len)); within))
      +ok = U32.is_lt(Packed.peek(t, p), 128)
      walk(f, t, len, Frame.step(t, p, mask, best, sets), p, sets, left, N.le_of_lt(U32.to_nat(p), U32.to_nat(len), right),
        decide(ok, t, len, p, mask, best, sets, {==}, right, known))

def fuel(less: Bool, +end: U32, eq: {U32.is_lt(end, 4096) == less : Bool}) ->
    N.le(U32.to_nat(Bool.pick(U32, less, end, 4096)), U32.to_nat(end)):
  match less:
    case True{}:
      N.le_refl(U32.to_nat(end))
    case False{}:
      Word.le.nat(4096, end, Word.not.lt.le(end, 4096, eq))

def found(r: Frame.Outcome, +t: T.Tree<U32>, +len: U32) -> Data:
  Frame.Outcome{best, _} = r
  Origin(best, t, len)

def status(+done: Bool, st: Frame.State, +t: T.Tree<U32>, +len: U32, known: origin(st, t, len)) ->
    found(Frame.status(done, st), t, len):
  Frame.State{_, _, _, _} = st
  known

def run(+t: T.Tree<U32>, +len: U32, +end: U32, bits: R.Bits,
    within: N.le(U32.to_nat(end), U32.to_nat(len))) -> found(Frame.run.model(t, end, bits), t, len):
  R.Bits{+sets, at0, _, _, _, _} = bits
  +less = U32.is_lt(end, 4096)
  +limit = U32.to_nat(Bool.pick(U32, less, end, 4096))
  +seed : Frame.State = Frame.State{True{}, at0, None{}, True{}}
  status(U32.is_le(end, 4096), Frame.walk(limit, t, seed, end, sets), t, len,
    walk(limit, t, len, seed, end, sets, fuel(less, end, {==}), within, Unit{}))

def choose(test: Bool, +t: T.Tree<U32>, +len: U32, +i: U32, +j: U32,
    x: Origin(Some{i}, t, len), y: Origin(Some{j}, t, len)) ->
    Origin(Some{Bool.pick(U32, test, i, j)}, t, len):
  match test:
    case True{}:
      x
    case False{}:
      y

def minimum(a: Maybe<&2, U32>, b: Maybe<&2, U32>, +t: T.Tree<U32>, +len: U32,
    x: Origin(a, t, len), y: Origin(b, t, len)) -> Origin(R.rev.min(a, b), t, len):
  match a b:
    case None{} _:
      y
    case Some{_} None{}:
      x
    case Some{+i} Some{+j}:
      choose(U32.is_lt(i, j), t, len, i, j, x, y)

def Ready(st: Frame.Phase, +t: T.Tree<U32>, +len: U32) -> Data:
  match st:
    case Frame.Seek{hit, best}:
      +Sigma<Find.InRange(hit, len), _ => Origin(best, t, len)>
    case Frame.Check{hit, _, _, best}:
      +Sigma<Origin(hit, t, len), _ => Origin(best, t, len)>

def candidate(+r: Frame.Outcome, +at: U32, +best: Maybe<&2, U32>, +t: T.Tree<U32>, +len: U32,
    hit: found(r, t, len), have: Origin(best, t, len)) -> Ready(Frame.checked(at, best, r), t, len):
  Frame.Outcome{_, _} = r
  (hit, have)

def chosen(r: Maybe<&2, U32> & Bool, +t: T.Tree<U32>, +len: U32) -> Data:
  (best, _) = r
  Origin(best, t, len)

def parked(st: Frame.Phase, +t: T.Tree<U32>, +len: U32, ready: Ready(st, t, len)) ->
    chosen(Frame.parked(st), t, len):
  match st:
    case Frame.Seek{_, _}:
      (_, best) = ready
      best
    case Frame.Check{_, _, _, _}:
      (_, best) = ready
      best

def candidates(fuel: Nat, +t: T.Tree<U32>, +len: U32, st: Frame.Phase, +c: U32, +bits: R.Bits, ready: Ready(st, t, len)) ->
    chosen(Frame.candidates(fuel, t, len, st, Find.needle(c), bits), t, len):
  match fuel st:
    case 0n _:
      parked(st, t, len, ready)
    case 1n+_ Frame.Seek{None{}, _}:
      (_, have) = ready
      have
    case 1n+f Frame.Seek{Some{+i}, +best}:
      (inside, have) = ready
      +end = (i + 1 : U32)
      +le = N.succ_le_of_lt(U32.to_nat(i), U32.to_nat(len), inside)
      +fit : N.le(U32.to_nat(end), U32.to_nat(len)) = (
        %Equal.sym(Nat, U32.to_nat(end), 1n+U32.to_nat(i), Find.advance(i, len, le)) : N.le(_, U32.to_nat(len))
        le)
      +out = Frame.run.model(t, end, bits)
      candidates(f, t, len, Frame.checked(i, best, out), c, bits, candidate(out, i, best, t, len, run(t, len, end, bits, fit), have))
    case 1n+_ Frame.Check{_, False{}, _, _}:
      (_, have) = ready
      have
    case 1n+f Frame.Check{+hit, True{}, +at, +best}:
      (got, have) = ready
      +end = (at + 1 : U32)
      +new = R.rev.min(hit, best)
      +later = Hub.find_from_tree(len, t, Find.needle(c), end)
      candidates(f, t, len, Frame.Seek{later, new}, c, bits, (Find.from.range(t, len, c, end), minimum(hit, best, t, len, got, have)))

def observed(r: R.RevFound, +t: T.Tree<U32>, +len: U32) -> Data:
  R.RevFound{_, hit, _} = r
  Origin(hit, t, len)

def framed(+t: T.Tree<U32>, +len: U32, r: Maybe<&2, U32> & Bool, got: chosen(r, t, len)) ->
    observed(Frame.found(t, len, r), t, len):
  (_, _) = r
  got

def packed(+fuel: Nat, +t: T.Tree<U32>, +len: U32, +c: U32, +i: U32, +bits: R.Bits) ->
    observed(R.rev.candidates(fuel, R.rev.seek(Bytes.find.from(Bytes.Bytes{len, T.reify(U32, t)}, Find.needle(c), i), None{}),
      Find.needle(c), bits), t, len):
  +s = Find.needle(c)
  +st : Frame.Phase = Frame.Seek{Hub.find_from_tree(len, t, s, i), None{}}
  out = Frame.candidates(fuel, t, len, st, s, bits)
  -actual = R.rev.candidates(fuel, R.rev.seek(Bytes.find.from(Bytes.Bytes{len, T.reify(U32, t)}, s, i), None{}), s, bits)
  %Equal.sym(R.RevFound, actual, Frame.found(t, len, out), Reverse.exact(fuel, t, len, c, i, bits)) : observed(_, t, len)
  framed(t, len, out, candidates(fuel, t, len, st, c, bits, (Find.from.range(t, len, c, i), Unit{})))

# Rounding leaves a selected ASCII address unchanged, so the encoded-input
# partition can identify its exact scalar boundary.
def boundary(+t: T.Tree<U32>, +len: U32, +k: U32, got: Origin(Some{k}, t, len)) ->
    {R.need.fromb.k(Some{k}, T.reify(U32, t), len) ==
      (Bytes.Bytes{len, T.reify(U32, t)}, Some{k}) : Bytes.Bytes & Maybe<&2, U32>}:
  (inside, ascii) = got
  tag : {R.cont(Read.read(t, len, k)) == False{} : Bool} = (
    %Equal.sym(U32, Read.read(t, len, k), Packed.peek(t, k),
      Read.read.in(t, len, k, Word.u32.lt(k, len, inside))) : {R.cont(_) == False{} : Bool}
    Tag.ascii(Packed.peek(t, k), ascii))
  Boundary.round.at(Boundary.AtLead{}, t, len, k, Boundary.here(t, len, k, tag))
