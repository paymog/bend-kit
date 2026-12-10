import Base
import ./regex.bend as R
import ./byte-literal-route-proof.bend as Route
import ./byte-anchor-select-proof.bend as Select
import ../encoding/utf8-arithmetic-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B
import ./byte-anchor-loop-proof.bend as Scan
import ./byte-anchor-witness-proof.bend as W
import ./byte-boundary-partition-proof.bend as Boundary
import ./utf8-aligned-proof.bend as Align
import ../encoding/encoding.bend as E
import ../encoding/utf8-spec.bend as S
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../bits/field-proof.bend as F

def add.double(+n: Nat) -> {Nat.add(n, n) == Nat.double(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), N.add_succ(p, p)) : {1n+_ == Nat.double(1n+p) : Nat}
      Equal.cong(Nat, Nat, x => 2n+x, Nat.add(p, p), Nat.double(p), add.double(p))

def sum.half(+a: U32, +b: U32, +half: U32, +n: Nat, +cap: Nat,
    +size: {U32.to_nat(half) == n : Nat}, doubled: {Nat.double(n) == cap : Nat},
    ha: {U32.is_lt(a, half) == True{} : Bool}, hb: {U32.is_lt(b, half) == True{} : Bool}) ->
    N.lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), cap):
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +ax : N.lt(x, n) = (%size : N.lt(x, _); A.lt.nat(a, half, ha))
  +by : N.le(y, n) = (%size : N.le(y, _); A.le.nat(b, half, A.lt.le(b, half, hb)))
  %doubled : N.lt(Nat.add(x, y), _)
  %add.double(n) : N.lt(Nat.add(x, y), _)
  N.lt_of_lt_of_le(Nat.add(x, y), Nat.add(n, y), Nat.add(n, n),
    N.add_lt_add_right(x, n, y, ax), N.add_le_add_left(y, n, n, by))

def sum.below(+a: U32, +b: U32, +half: U32, +n: Nat, +cap: Nat, +lim: Nat,
    top: {lim == L.pow2(32n) : Nat}, width: {U32.to_nat(half) == n : Nat},
    dbl: {Nat.double(n) == cap : Nat}, room: N.lt(cap, lim),
    ha: {U32.is_lt(a, half) == True{} : Bool}, hb: {U32.is_lt(b, half) == True{} : Bool}) ->
    {U32.to_nat((a + b : U32)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  A.add.bounded(a, b, lim, top,
    N.lt_trans(Nat.add(U32.to_nat(a), U32.to_nat(b)), cap, lim,
      sum.half(a, b, half, n, cap, width, dbl, ha, hb), room))

def sum.shift(+a: U32, +b: U32, +shift: Nat, +top: Nat, top.ok: {top == L.pow2(32n) : Nat},
    width: {U32.to_nat(U32.shln(1, shift)) == L.pow2(shift) : Nat}, room: N.lt(L.pow2(1n+shift), top),
    ha: {U32.is_lt(a, U32.shln(1, shift)) == True{} : Bool},
    hb: {U32.is_lt(b, U32.shln(1, shift)) == True{} : Bool}) ->
    {U32.to_nat((a + b : U32)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  sum.below(a, b, U32.shln(1, shift), L.pow2(shift), L.pow2(1n+shift), top, top.ok, width, {==}, room, ha, hb)

def sum.nat(+a: U32, +b: U32, ha: {U32.is_le(a, R.lt.cap()) == True{} : Bool}, hb: {U32.is_le(b, R.lt.cap()) == True{} : Bool}) ->
    {U32.to_nat((a + b : U32)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  sum.shift(a, b, 21n, L.pow2(32n), {==}, F.shln_one_nat(21n, {==}), F.pow2_lt(22n, 32n, {==}),
    A.le.under(a, R.lt.cap(), U32.shln(1, 21n), ha, {==}),
    A.le.under(b, R.lt.cap(), U32.shln(1, 21n), hb, {==}))

def minus(fits: Bool, +d: U32, +k: U32, +start: U32, eq: {U32.is_le(d, k) == fits : Bool},
    within: N.le(U32.to_nat(k), Nat.add(U32.to_nat(d), U32.to_nat(start)))) ->
    N.le(U32.to_nat(Bool.pick(U32, fits, (k - d : U32), 0)), U32.to_nat(start)):
  match fits:
    case False{}:
      N.zero_le(U32.to_nat(start))
    case True{}:
      +kn = U32.to_nat(k)
      +dn = U32.to_nat(d)
      +sn = U32.to_nat(start)
      %Equal.sym(Nat, U32.to_nat((k - d : U32)), Nat.sub(kn, dn), L.u32_sub_nat(k, d, A.le.nat(d, k, eq))) : N.le(_, sn)
      %N.add_sub_cancel_left(dn, sn) : N.le(Nat.sub(kn, dn), _)
      N.sub_le_sub_right(kn, Nat.add(dn, sn), within, dn)

def add.test(+big: U32, +far: U32) -> Bool:
  U32.is_le(big, R.lt.cap()) && U32.is_le(far, R.lt.cap()) && U32.is_le((big + far : U32), R.lt.cap())

def tested(ok: Bool, +big: U32, +far: U32, +k: U32, +start: U32, eq: {add.test(big, far) == ok : Bool},
    within: N.le(U32.to_nat(k), Nat.add(Nat.add(U32.to_nat(big), U32.to_nat(far)), U32.to_nat(start)))) ->
    N.le(U32.to_nat(Route.restart(Bool.pick(Maybe<&2, U32>, ok, Some{(big + far : U32)}, None{}), k)), U32.to_nat(start)):
  match ok:
    case False{}:
      N.zero_le(U32.to_nat(start))
    case True{}:
      +a = U32.is_le(big, R.lt.cap())
      +b = U32.is_le(far, R.lt.cap())
      +d = (big + far : U32)
      +ab = B.eq_true_of_and_left(a && b, U32.is_le(d, R.lt.cap()), eq)
      +ea = B.eq_true_of_and_left(a, b, ab)
      +eb = B.eq_true_of_and_right(a, b, ab)
      +bound : N.le(U32.to_nat(k), Nat.add(U32.to_nat(d), U32.to_nat(start))) = (%Equal.sym(Nat, U32.to_nat(d), Nat.add(U32.to_nat(big), U32.to_nat(far)), sum.nat(big, far, ea, eb)) : N.le(U32.to_nat(k), Nat.add(_, U32.to_nat(start))); within)
      minus(U32.is_le(d, k), d, k, start, {==}, bound)

def Within(far: Maybe<&2, U32>, +base: U32, +start: U32) -> Data:
  match far:
    case None{}:
      Unit
    case Some{d}:
      N.le(U32.to_nat(base), Nat.add(U32.to_nat(d), U32.to_nat(start)))

def witnessed(+far: Maybe<&2, U32>, +k: U32, +witness: U32, +base: U32, +start: U32, +off: U32, +big: U32,
    early: N.le(U32.to_nat(k), U32.to_nat(witness)), at: Select.position(base, off, witness),
    offset: N.le(U32.to_nat(off), U32.to_nat(big)), dist: Within(far, base, start)) ->
    N.le(U32.to_nat(Route.restart(R.mx.add(Some{big}, far), k)), U32.to_nat(start)):
  match far:
    case None{}:
      N.zero_le(U32.to_nat(start))
    case Some{+f}:
      +kn = U32.to_nat(k)
      +w = U32.to_nat(witness)
      +b = U32.to_nat(base)
      +j = U32.to_nat(off)
      +m = U32.to_nat(big)
      +d = U32.to_nat(f)
      +s = U32.to_nat(start)
      +fs = Nat.add(d, s)
      +bound : N.le(w, Nat.add(m, fs)) = (
        %Equal.sym(Nat, w, Nat.add(j, b), at) : N.le(_, Nat.add(m, fs))
        N.le_trans(Nat.add(j, b), Nat.add(j, fs), Nat.add(m, fs), N.add_le_add_left(b, fs, j, dist), N.add_le_add_right(j, m, fs, offset)))
      +lim : N.le(kn, Nat.add(Nat.add(m, d), s)) = (
        %Equal.sym(Nat, Nat.add(Nat.add(m, d), s), Nat.add(m, fs), N.add_assoc(m, d, s)) : N.le(kn, _)
        N.le_trans(kn, w, Nat.add(m, fs), early, bound))
      tested(add.test(big, f), big, f, k, start, {==}, lim)

def safe.hit(+whole: String, +ls: Route.Lits(), +far: Maybe<&2, U32>, +w: U32, +off: U32, +base: U32, +start: U32,
    +limit: Nat, +fit: N.le(limit, L.pow2(32n)), +bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    valid: S.scalars(whole), inside: N.lt(U32.to_nat(w), String.length(S.encode(whole))),
    pos: Select.position(base, off, w), wide: N.le(U32.to_nat(off), U32.to_nat(R.ancs.big(Route.anchors(ls), 0))),
    dist: Within(far, base, start), hit: Scan.Answer<Packed.from_string(S.encode(whole)), w,
      R.bfind.start(T.reify(U32, Packed.from_string(S.encode(whole))), Local.count(S.encode(whole), 0), Route.anchors(ls))>) ->
    Route.Routed<whole, R.Need{ls, far}, start>:
  Scan.FoundAt{+k, ran, +came} = hit
  +t = Packed.from_string(S.encode(whole))
  +len = Local.count(S.encode(whole), 0)
  +xs = Route.anchors(ls)
  +d = Route.retreat(ls, far)
  +cut = Route.restart(d, k)
  +before = N.le_trans(U32.to_nat(cut), U32.to_nat(k), U32.to_nat(w), Route.start.before(d, k), came)
  +within = N.lt_of_le_of_lt(U32.to_nat(cut), U32.to_nat(w), String.length(S.encode(whole)), before, inside)
  -a = T.reify(U32, t)
  +need : R.Need = R.Need{ls, far}
  -buf : Bytes.Bytes = E.utf8.encode(whole)
  bridge = Equal.trans(Route.PackedResult(), Route.Route(need, buf), Route.Route(need, Bytes.Bytes{len, a}), R.need.fromb.k(Some{cut}, a, len),
    Route.packed.route(need, buf, len, a, Align.packed.source(whole, limit, fit, bound)),
    Route.literal.frame(t, len, d, k, R.bfind.start(a, len, xs), ran))
  +early = witnessed(far, k, w, base, start, off, R.ancs.big(xs, 0), came, pos, wide, dist)
  Route.use.round(whole, need, start, cut, bridge, early, Boundary.rounded(whole, cut, limit, fit, bound, within, valid))

def inside.encoded(+i: U32, +n: U32, +enc: String, eq: {U32.to_nat(n) == String.length(enc) : Nat},
    h: N.lt(U32.to_nat(i), U32.to_nat(n))) -> N.lt(U32.to_nat(i), String.length(enc)):
  %eq : N.lt(U32.to_nat(i), _)
  h

# A listed literal at most far units after start forces the packed router to
# retain the original buffer and choose a scalar boundary at or before start.
def safe(+whole: String, +ls: Route.Lits(), +far: Maybe<&2, U32>, +base: U32, +start: U32, +limit: Nat,
    +fit: N.le(limit, L.pow2(32n)), +bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit), valid: S.scalars(whole),
    dist: Within(far, base, start), witness: W.Witness<Packed.from_string(S.encode(whole)), Local.count(S.encode(whole), 0), base, ls>) ->
    Route.Routed<whole, R.Need{ls, far}, start>:
  W.Witness{+w, +off, pos, inside, wide, +a, mem, found} = witness
  +enc = S.encode(whole)
  +len = Local.count(enc, 0)
  +count = Packed.canonical_length(enc, limit, bound, fit)
  +in = inside.encoded(w, len, enc, count, inside)
  safe.hit(whole, ls, far, w, off, base, start, limit, fit, bound, valid, in, pos, wide, dist,
    Route.bounded(whole, ls, w, a, limit, len, fit, bound, count, in, mem, found))
