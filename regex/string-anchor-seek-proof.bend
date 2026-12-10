import Base
import ./regex.bend as R
import ./string-anchor-window-proof.bend as W
import ./literal-skip-proof.bend as S
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

type Scan is Data:
  Scan{whole: String, m: R.Asc, sets: List<&2, U32>, anchors: List<&2, R.Anc>, big: U32}

def answer(+s: String, +whole: String, +j: U32, +big: U32) -> Type:
  S.Before(s, whole, U32.to_nat(W.cut(big, j)))

def finished(+s: String, +whole: String, +bp: U32, +j: U32, +big: U32,
    exact: W.At(whole, bp, s), before: N.le(U32.to_nat(bp), U32.to_nat(W.cut(big, j)))) -> answer(s, whole, j, big):
  (U32.to_nat(bp), (before, exact))

# The witness is only about the concrete text at one known anchor. Neither a
# candidate before it nor the final search result is part of the premise.
type Witness<-scan: Scan, -j: U32> is Data:
  Seen{inside: N.lt(U32.to_nat(j), String.length(text(scan))), head: {head.at(scan, j) == True{} : Bool},
    tail: {tail.at(scan, j) == True{} : Bool}, full: {full.at(scan, j) == True{} : Bool}}

def text(scan: Scan) -> String:
  Scan{s, _, _, _, _} = scan
  s

def mask(scan: Scan) -> R.Asc:
  Scan{_, m, _, _, _} = scan
  m

def points(scan: Scan) -> List<&2, U32>:
  Scan{_, _, sets, _, _} = scan
  sets

def anchors(scan: Scan) -> List<&2, R.Anc>:
  Scan{_, _, _, xs, _} = scan
  xs

def head.at(scan: Scan, +j: U32) -> Bool:
  Scan{s, m, sets, _, _} = scan
  R.fst.head(R.str.drop(U32.to_nat(j), s), m, sets)

def tail.at(scan: Scan, +j: U32) -> Bool:
  Scan{s, _, _, xs, _} = scan
  R.ancs.tail(xs, R.str.drop(U32.to_nat(j), s), j)

def full.at(scan: Scan, +j: U32) -> Bool:
  Scan{s, _, _, xs, big} = scan
  +at = W.cut(big, j)
  R.ancs.full(xs, R.str.drop(U32.to_nat(at), s), at, j)

def position(+i: U32, +j: U32, +q: Nat, le: N.le(U32.to_nat(i), U32.to_nat(j)),
    pace: N.le(q, Nat.sub(U32.to_nat(j), U32.to_nat(i)))) ->
    N.le(Nat.add(q, U32.to_nat(i)), U32.to_nat(j)):
  %N.sub_add_cancel(U32.to_nat(j), U32.to_nat(i), le) : N.le(Nat.add(q, U32.to_nat(i)), _)
  N.add_le_add_right(q, Nat.sub(U32.to_nat(j), U32.to_nat(i)), U32.to_nat(i), pace)

def relative(+s: String, +whole: String, +i: U32, +j: U32, in: N.le(U32.to_nat(i), U32.to_nat(j)), exact: W.At(whole, i, s)) ->
    {R.str.drop(Nat.sub(U32.to_nat(j), U32.to_nat(i)), s) == R.str.drop(U32.to_nat(j), whole) : String}:
  +base = U32.to_nat(i)
  +end = U32.to_nat(j)
  +d = Nat.sub(end, base)
  %Equal.sym(String, s, R.str.drop(base, whole), exact) : {R.str.drop(d, _) == R.str.drop(end, whole) : String}
  %S.drop.add(base, d, whole) : {_ == R.str.drop(end, whole) : String}
  Equal.cong(Nat, String, n => R.str.drop(n, whole), Nat.add(base, d), end,
    Equal.trans(Nat, Nat.add(base, d), Nat.add(d, base), end, N.add_comm(base, d), N.sub_add_cancel(end, base, in)))

def Advanced(-pair: String & U32, +whole: String, +i: U32, +j: U32) -> Type:
  &p: U32 -> &r: String -> {pair == (r, p) : String & U32} & W.At(whole, p, r) &
    N.le(U32.to_nat(i), U32.to_nat(p)) & N.le(U32.to_nat(p), U32.to_nat(j))

def advanced(-pair: String & U32, +s: String, +whole: String, +i: U32, +j: U32, +limit: Nat,
    +top: N.le(limit, L.pow2(32n)), +room: N.lt(U32.to_nat(j), limit),
    +at: W.At(whole, i, s), +ahead: N.le(U32.to_nat(i), U32.to_nat(j)),
    cert: S.Counted(pair, s, i, Nat.sub(U32.to_nat(j), U32.to_nat(i)))) ->
    Advanced(pair, whole, i, j):
  (+d, (early, e)) = cert
  +p = Packed.advance(d, i)
  +r = R.str.drop(d, s)
  +in = position(i, j, d, ahead, early)
  +fit = N.lt_of_le_of_lt(Nat.add(d, U32.to_nat(i)), U32.to_nat(j), limit, in, room)
  +n = Packed.advance_nat(d, i, limit, top, fit)
  +bp : N.le(U32.to_nat(p), U32.to_nat(j)) = (%Equal.sym(Nat, U32.to_nat(p), Nat.add(d, U32.to_nat(i)), n) : N.le(_, U32.to_nat(j)); in)
  +same : W.At(whole, p, r) = (
    %Equal.sym(String, s, R.str.drop(U32.to_nat(i), whole), at) : {R.str.drop(d, _) == R.str.drop(U32.to_nat(p), whole) : String}
    %S.drop.add(U32.to_nat(i), d, whole) : {_ == R.str.drop(U32.to_nat(p), whole) : String}
    %Equal.sym(Nat, U32.to_nat(p), Nat.add(d, U32.to_nat(i)), n) : {R.str.drop(Nat.add(U32.to_nat(i), d), whole) == R.str.drop(_, whole) : String}
    Equal.cong(Nat, String, u => R.str.drop(u, whole), Nat.add(U32.to_nat(i), d), Nat.add(d, U32.to_nat(i)), N.add_comm(U32.to_nat(i), d)))
  +ap : N.le(U32.to_nat(i), U32.to_nat(p)) = (
    %Equal.sym(Nat, U32.to_nat(p), Nat.add(d, U32.to_nat(i)), n) : N.le(U32.to_nat(i), _)
    N.le_add_left(U32.to_nat(i), d))
  (p, (r, (e, (same, (ap, bp)))))

def max.rewind(scan: Scan) -> U32:
  Scan{_, _, _, _, big} = scan
  big

def seek(+f: Nat, st: R.Sg, +scan: Scan) -> String:
  R.lits.seek(f, st, mask(scan), points(scan), anchors(scan), max.rewind(scan))

def Goal(+f: Nat, +scan: Scan, +j: U32, st: R.Sg) -> Type:
  answer(seek(1n+f, st, scan), text(scan), j, max.rewind(scan))

type Ready<-whole: String, -big: U32, -j: U32, -f: Nat, -st: R.Sg> is Data:
  AtDone{r: String, p: U32, state: {st == R.SkDone{r} : R.Sg},
    at: W.At(whole, p, r), early: N.le(U32.to_nat(p), U32.to_nat(W.cut(big, j)))}
  AtGo{t: String, p: U32, b: String, bp: U32, state: {st == R.SkGo{t, p, b, bp} : R.Sg},
    here: W.At(whole, p, t), win: W.At(whole, bp, b), early: N.le(U32.to_nat(bp), U32.to_nat(W.cut(big, p))),
    before: N.le(U32.to_nat(p), U32.to_nat(j)), fuel: N.lt(U32.to_nat(j), Nat.add(f, U32.to_nat(p)))}

def Next(+f: Nat, +scan: Scan, +j: U32, st: R.Sg) -> Data:
  Ready<text(scan), max.rewind(scan), j, f, st>

def pair.resume(-r: String & U32, +t: String, +p: U32, +b: String, +bp: U32,
    +whole: String, +big: U32, +j: U32, +f: Nat, same: {r == (t, p) : String & U32},
    here: W.At(whole, p, t), win: W.At(whole, bp, b), early: N.le(U32.to_nat(bp), U32.to_nat(W.cut(big, p))),
    before: N.le(U32.to_nat(p), U32.to_nat(j)), fuel: N.lt(U32.to_nat(j), Nat.add(f, U32.to_nat(p)))) ->
    Ready<whole, big, j, f, R.seek.go(r, b, bp)>:
  %Equal.sym(String & U32, r, (t, p), same) : Ready<whole, big, j, f, R.seek.go(_, b, bp)>
  AtGo{t, p, b, bp, {==}, here, win, early, before, fuel}

def pass.state(+f: Nat, +s: String, +i: U32, +b: String, +bp: U32, +scan: Scan) -> R.Sg:
  +m = mask(scan)
  +sets = points(scan)
  R.seek.go(R.lits.passn(f, R.fst.head(s, m, sets), s, i, m, sets), b, bp)

def pass.use(-r: String & U32, +f: Nat, +i: U32, +b: String, +bp: U32, +scan: Scan, +j: U32,
    win: W.At(text(scan), bp, b), early: N.le(U32.to_nat(bp), U32.to_nat(W.cut(max.rewind(scan), i))),
    fuel: N.lt(U32.to_nat(j), Nat.add(f, U32.to_nat(i))), got: Advanced(r, text(scan), i, j)) ->
    Next(f, scan, j, R.seek.go(r, b, bp)):
  Scan{+whole, _, _, _, +big} = scan
  (+p, (+t, (same, (here, (+le, before))))) = got
  +next = N.le_trans(U32.to_nat(bp), U32.to_nat(W.cut(big, i)), U32.to_nat(W.cut(big, p)), early, W.cut.monotone(big, i, p, le))
  +still = N.lt_of_lt_of_le(U32.to_nat(j), Nat.add(f, U32.to_nat(i)), Nat.add(f, U32.to_nat(p)),
    fuel, N.add_le_add_left(U32.to_nat(i), U32.to_nat(p), f, le))
  pair.resume(r, t, p, b, bp, whole, big, j, f, same, here, win, next, before, still)

def pass.resume(+scanFuel: Nat, +f: Nat, +s: String, +i: U32, +b: String, +bp: U32, +scan: Scan, +j: U32, +limit: Nat,
    top: N.le(limit, L.pow2(32n)), room: N.lt(U32.to_nat(j), limit),
    +at: W.At(text(scan), i, s), win: W.At(text(scan), bp, b),
    early: N.le(U32.to_nat(bp), U32.to_nat(W.cut(max.rewind(scan), i))),
    +ahead: N.le(U32.to_nat(i), U32.to_nat(j)), fuel: N.lt(U32.to_nat(j), Nat.add(f, U32.to_nat(i))),
    head: {head.at(scan, j) == True{} : Bool}) ->
    Next(f, scan, j, pass.state(scanFuel, s, i, b, bp, scan)):
  Scan{+whole, +m, +sets, +xs, +big} = scan
  +hit = R.fst.head(s, m, sets)
  +d = Nat.sub(U32.to_nat(j), U32.to_nat(i))
  +ishead : {R.fst.head(R.str.drop(d, s), m, sets) == True{} : Bool} = (
    %Equal.sym(String, R.str.drop(d, s), R.str.drop(U32.to_nat(j), whole), relative(s, whole, i, j, ahead, at)) :
      {R.fst.head(_, m, sets) == True{} : Bool}
    head)
  -r = R.lits.passn(scanFuel, hit, s, i, m, sets)
  pass.use(r, f, i, b, bp, Scan{whole, m, sets, xs, big}, j, win, early, fuel,
    advanced(r, s, whole, i, j, limit, top, room, at, ahead, S.passn(scanFuel, hit, s, i, m, sets, d, {==}, ishead)))

def strict.when(opposite: Bool, +p: U32, +j: U32,
    eq: {Nat.is_le(U32.to_nat(j), U32.to_nat(p)) == opposite : Bool},
    before: N.le(U32.to_nat(p), U32.to_nat(j)), distinct: {p == j : U32} -> Empty) ->
    N.lt(U32.to_nat(p), U32.to_nat(j)):
  match opposite:
    case False{}:
      N.lt_of_not_le(U32.to_nat(j), U32.to_nat(p), eq)
    case True{}:
      Empty.absurd(N.lt(U32.to_nat(p), U32.to_nat(j)),
        distinct(L.u32_to_nat_inj(p, j, N.le_antisymm(U32.to_nat(p), U32.to_nat(j), before, eq))))

def strict(+p: U32, +j: U32, before: N.le(U32.to_nat(p), U32.to_nat(j)), distinct: {p == j : U32} -> Empty) ->
    N.lt(U32.to_nat(p), U32.to_nat(j)):
  strict.when(Nat.is_le(U32.to_nat(j), U32.to_nat(p)), p, j, {==}, before, distinct)

def next.state(+f: Nat, +rest: String, +p: U32, +b: String, +bp: U32, +scan: Scan) -> R.Sg:
  R.seek.next(f, rest, p, b, bp, mask(scan), points(scan))

def at.next(+whole: String, +c: Char, +rest: String, +p: U32,
    pos: {U32.to_nat((p + 1 : U32)) == 1n+U32.to_nat(p) : Nat}, here: W.At(whole, p, SCon{c, rest})) ->
    W.At(whole, (p + 1 : U32), rest):
  %Equal.sym(Nat, U32.to_nat((p + 1 : U32)), 1n+U32.to_nat(p), pos) : {rest == R.str.drop(_, whole) : String}
  +n = U32.to_nat(p)
  %N.add_comm(n, 1n) : {rest == R.str.drop(_, whole) : String}
  %Equal.sym(String, R.str.drop(Nat.add(n, 1n), whole), R.str.drop(1n, R.str.drop(n, whole)), S.drop.add(n, 1n, whole)) : {rest == _ : String}
  %here : {rest == R.str.drop(1n, _) : String}
  {==}

def next.resume(+f: Nat, +c: Char, +rest: String, +p: U32, +b: String, +bp: U32, +scan: Scan, +j: U32, +limit: Nat,
    +top: N.le(limit, L.pow2(32n)), +room: N.lt(U32.to_nat(j), limit),
    here: W.At(text(scan), p, SCon{c, rest}), win: W.At(text(scan), bp, b),
    early: N.le(U32.to_nat(bp), U32.to_nat(W.cut(max.rewind(scan), p))), short: N.lt(U32.to_nat(p), U32.to_nat(j)),
    fuel: N.lt(U32.to_nat(j), Nat.add(1n+f, U32.to_nat(p))), head: {head.at(scan, j) == True{} : Bool}) ->
    Next(f, scan, j, next.state(1n+f, rest, p, b, bp, scan)):
  +i = (p + 1 : U32)
  +pn = U32.to_nat(p)
  +jn = U32.to_nat(j)
  +a = N.succ_le_of_lt(pn, jn, short)
  +sum = N.lt_of_le_of_lt(1n+pn, jn, limit, a, room)
  +pos = Packed.add_one_nat(p, N.lt_of_lt_of_le(1n+pn, limit, L.pow2(32n), sum, top))
  +lim = W.cut(max.rewind(scan), i)
  +prev = W.cut(max.rewind(scan), p)
  +after : N.le(pn, U32.to_nat(i)) = (%Equal.sym(Nat, U32.to_nat(i), 1n+pn, pos) : N.le(pn, _); N.le_of_lt(pn, 1n+pn, N.lt_succ_self(pn)))
  +bound : N.le(U32.to_nat(i), jn) = (%Equal.sym(Nat, U32.to_nat(i), 1n+pn, pos) : N.le(_, jn); a)
  +left : N.lt(jn, Nat.add(f, U32.to_nat(i))) = (
    %Equal.sym(Nat, U32.to_nat(i), 1n+pn, pos) : N.lt(jn, Nat.add(f, _))
    %Equal.sym(Nat, Nat.add(f, 1n+pn), 1n+Nat.add(f, pn), N.add_succ(f, pn)) : N.lt(jn, _)
    fuel)
  pass.resume(1n+f, f, rest, i, b, bp, scan, j, limit, top, room, at.next(text(scan), c, rest, p, pos, here), win,
    N.le_trans(U32.to_nat(bp), U32.to_nat(prev), U32.to_nat(lim), early, W.cut.monotone(max.rewind(scan), p, i, after)),
    bound, left, head)

def tail.test(scan: Scan, +t: String, +p: U32) -> Bool:
  R.ancs.tail(anchors(scan), t, p)

def full.test(scan: Scan, +b: String, +bp: U32, +p: U32) -> Bool:
  R.ancs.full(anchors(scan), b, bp, p)

def tail.equal(scan: Scan, +t: String, +p: U32, here: W.At(text(scan), p, t)) ->
    {tail.test(scan, t, p) == tail.at(scan, p) : Bool}:
  Scan{+whole, _, _, +xs, _} = scan
  Equal.cong(String, Bool, s => R.ancs.tail(xs, s, p), t, R.str.drop(U32.to_nat(p), whole), here)

def full.equal(scan: Scan, +b: String, +p: U32, here: W.At(text(scan), W.cut(max.rewind(scan), p), b)) ->
    {full.test(scan, b, W.cut(max.rewind(scan), p), p) == full.at(scan, p) : Bool}:
  Scan{+whole, _, _, +xs, +big} = scan
  +start = W.cut(big, p)
  Equal.cong(String, Bool, s => R.ancs.full(xs, s, start, p), b, R.str.drop(U32.to_nat(start), whole), here)

def failed(+x: Bool, +y: Bool, bad: {x == False{} : Bool}, good: {y == True{} : Bool}, same: {x == y : Bool}) -> Empty:
  B.false_ne_true()(Equal.trans(Bool, False{}, x, True{}, Equal.sym(Bool, x, False{}, bad),
    (%Equal.sym(Bool, x, y, same) : {_ == True{} : Bool}; good)))

def full.state(+ok: Bool, +f: Nat, +rest: String, +p: U32, +b: String, +bp: U32, +scan: Scan) -> R.Sg:
  R.seek.full(ok, f, rest, p, b, bp, mask(scan), points(scan))

def full.resume(ok: Bool, +f: Nat, +c: Char, +rest: String, +p: U32, +b: String, +scan: Scan, +j: U32, +limit: Nat,
    top: N.le(limit, L.pow2(32n)), room: N.lt(U32.to_nat(j), limit),
    cursor: W.At(text(scan), p, SCon{c, rest}), +win: W.At(text(scan), W.cut(max.rewind(scan), p), b),
    +before: N.le(U32.to_nat(p), U32.to_nat(j)), fuel: N.lt(U32.to_nat(j), Nat.add(1n+f, U32.to_nat(p))),
    head: {head.at(scan, j) == True{} : Bool}, good: {full.at(scan, j) == True{} : Bool},
    eq: {full.test(scan, b, W.cut(max.rewind(scan), p), p) == ok : Bool}) ->
    Next(f, scan, j, full.state(ok, 1n+f, rest, p, b, W.cut(max.rewind(scan), p), scan)):
  match ok:
    case True{}:
      Scan{+whole, _, _, _, +big} = scan
      AtDone{b, W.cut(big, p), {==}, win, W.cut.monotone(big, p, j, before)}
    case False{}:
      +bp = W.cut(max.rewind(scan), p)
      +x = full.at(scan, p)
      +y = full.at(scan, j)
      +bad = Equal.trans(Bool, x, full.test(scan, b, bp, p), False{},
        Equal.sym(Bool, full.test(scan, b, bp, p), x, full.equal(scan, b, p, win)), eq)
      next.resume(f, c, rest, p, b, bp, scan, j, limit, top, room, cursor, win, N.le_refl(U32.to_nat(bp)),
        strict(p, j, before, same => failed(x, y, bad, good, Equal.cong(U32, Bool, k => full.at(scan, k), p, j, same))), fuel, head)

def candidate.state(+ok: Bool, +f: Nat, +rest: String, +p: U32, +b: String, +bp: U32, +scan: Scan) -> R.Sg:
  R.seek.cand(ok, f, rest, p, b, bp, mask(scan), points(scan), anchors(scan), max.rewind(scan))

def candidate.resume(ok: Bool, +f: Nat, +c: Char, +rest: String, +p: U32, +b: String, +bp: U32, +scan: Scan, +j: U32, +limit: Nat,
    top: N.le(limit, L.pow2(32n)), room: N.lt(U32.to_nat(j), limit),
    +cursor: W.At(text(scan), p, SCon{c, rest}), win: W.At(text(scan), bp, b),
    early: N.le(U32.to_nat(bp), U32.to_nat(W.cut(max.rewind(scan), p))), before: N.le(U32.to_nat(p), U32.to_nat(j)),
    fuel: N.lt(U32.to_nat(j), Nat.add(1n+f, U32.to_nat(p))), check: Witness<scan, j>,
    eq: {tail.test(scan, SCon{c, rest}, p) == ok : Bool}) ->
    Next(f, scan, j, candidate.state(ok, 1n+f, rest, p, b, bp, scan)):
  match ok:
    case True{}:
      Seen{_, head, _, good} = check
      +tp = W.cut(max.rewind(scan), p)
      +moved = String.drop(b, U32.to_nat((tp - bp : U32)))
      +passed = full.test(scan, moved, tp, p)
      full.resume(passed, f, c, rest, p, moved, scan, j, limit, top, room,
        cursor, W.move(text(scan), b, bp, tp, win, early), before, fuel, head, good, {==})
    case False{}:
      Seen{_, head, good, _} = check
      +x = tail.at(scan, p)
      +y = tail.at(scan, j)
      +bad = Equal.trans(Bool, x, tail.test(scan, SCon{c, rest}, p), False{},
        Equal.sym(Bool, tail.test(scan, SCon{c, rest}, p), x, tail.equal(scan, SCon{c, rest}, p, cursor)), eq)
      next.resume(f, c, rest, p, b, bp, scan, j, limit, top, room, cursor, win, early,
        strict(p, j, before, same => failed(x, y, bad, good, Equal.cong(U32, Bool, k => tail.at(scan, k), p, j, same))), fuel, head)

def step.state(+f: Nat, +t: String, +p: U32, +b: String, +bp: U32, +scan: Scan) -> R.Sg:
  R.seek.step(f, t, p, b, bp, mask(scan), points(scan), anchors(scan), max.rewind(scan))

def no.empty(+scan: Scan, +p: U32, +j: U32, before: N.le(U32.to_nat(p), U32.to_nat(j)),
    empty: W.At(text(scan), p, SNil{}), found: {head.at(scan, j) == True{} : Bool}) -> Empty:
  Scan{+whole, +m, +sets, _, _} = scan
  +d = Nat.sub(U32.to_nat(j), U32.to_nat(p))
  +target = R.str.drop(U32.to_nat(j), whole)
  +eq = Equal.trans(String, SNil{}, R.str.drop(d, SNil{}), target,
    Equal.sym(String, R.str.drop(d, SNil{}), SNil{}, S.drop.nil(d)), relative(SNil{}, whole, p, j, before, empty))
  B.false_ne_true()(Equal.trans(Bool, False{}, R.fst.head(target, m, sets), True{},
    Equal.cong(String, Bool, s => R.fst.head(s, m, sets), SNil{}, target, eq), found))

def step.resume(t: String, +f: Nat, +p: U32, +b: String, +bp: U32, +scan: Scan, +j: U32, +limit: Nat,
    top: N.le(limit, L.pow2(32n)), room: N.lt(U32.to_nat(j), limit),
    cursor: W.At(text(scan), p, t), win: W.At(text(scan), bp, b),
    early: N.le(U32.to_nat(bp), U32.to_nat(W.cut(max.rewind(scan), p))), before: N.le(U32.to_nat(p), U32.to_nat(j)),
    fuel: N.lt(U32.to_nat(j), Nat.add(1n+f, U32.to_nat(p))), check: Witness<scan, j>) ->
    Next(f, scan, j, step.state(1n+f, t, p, b, bp, scan)):
  match t:
    case SNil{}:
      Seen{_, head, _, _} = check
      Empty.absurd(Next(f, scan, j, step.state(1n+f, SNil{}, p, b, bp, scan)), no.empty(scan, p, j, before, cursor, head))
    case SCon{+c, +rest}:
      candidate.resume(tail.test(scan, SCon{c, rest}, p), f, c, rest, p, b, bp, scan, j, limit, top, room,
        cursor, win, early, before, fuel, check, {==})

def done(+f: Nat, +scan: Scan, +j: U32, -st: R.Sg, +r: String, +p: U32, eq: {st == R.SkDone{r} : R.Sg},
    at: W.At(text(scan), p, r), early: N.le(U32.to_nat(p), U32.to_nat(W.cut(max.rewind(scan), j)))) -> Goal(f, scan, j, st):
  Scan{+whole, m, sets, xs, +big} = scan
  %Equal.sym(R.Sg, st, R.SkDone{r}, eq) : Goal(f, Scan{whole, m, sets, xs, big}, j, _)
  finished(r, whole, p, j, big, at, early)

def run(f: Nat, +scan: Scan, +j: U32, +limit: Nat, +top: N.le(limit, L.pow2(32n)), +room: N.lt(U32.to_nat(j), limit),
    +check: Witness<scan, j>, -st: R.Sg, ready: Next(f, scan, j, st)) -> Goal(f, scan, j, st):
  match f:
    case 0n:
      match ready:
        case AtDone{r, p, eq, at, early}:
          done(0n, scan, j, st, r, p, eq, at, early)
        case AtGo{_, +p, _, _, _, _, _, _, before, fuel}:
          +le = Nat.is_le(U32.to_nat(p), U32.to_nat(j))
          +no = N.not_le_of_lt(U32.to_nat(j), U32.to_nat(p), fuel)
          Empty.absurd(Goal(0n, scan, j, st),
            B.false_ne_true()(Equal.trans(Bool, False{}, le, True{}, Equal.sym(Bool, le, False{}, no), before)))
    case 1n+ +k:
      match ready:
        case AtDone{r, p, eq, at, early}:
          done(1n+k, scan, j, st, r, p, eq, at, early)
        case AtGo{+t, +p, +b, +bp, eq, at, win, early, before, fuel}:
          %Equal.sym(R.Sg, st, R.SkGo{t, p, b, bp}, eq) : Goal(1n+k, scan, j, _)
          -step = step.state(1n+k, t, p, b, bp, scan)
          run(k, scan, j, limit, top, room, check, step,
            step.resume(t, k, p, b, bp, scan, j, limit, top, room, at, win, early, before, fuel, check))

def start.fuel(+s: String) -> Nat:
  Nat.add(String.length(s), 1n)

# An interior anchor with a real successful tail/full test is never passed.
# Each kept window is no later than the saturated rewind at that anchor.
def initial.ready(+f: Nat, +scan: Scan, +j: U32, +limit: Nat, top: N.le(limit, L.pow2(32n)),
    room: N.lt(U32.to_nat(j), limit), head: {head.at(scan, j) == True{} : Bool},
    more: N.lt(U32.to_nat(j), Nat.add(f, U32.to_nat(0)))) ->
    Next(f, scan, j, pass.state(f, text(scan), 0, text(scan), 0, scan)):
  +s = text(scan)
  +here : W.At(s, 0, s) = {==}
  pass.resume(f, f, s, 0, s, 0, scan, j, limit, top, room, here, here,
    N.zero_le(U32.to_nat(W.cut(max.rewind(scan), 0))), N.zero_le(U32.to_nat(j)), more, head)

def initial(+f: Nat, +scan: Scan, +j: U32, +limit: Nat, +top: N.le(limit, L.pow2(32n)),
    +room: N.lt(U32.to_nat(j), limit), witness: Witness<scan, j>,
    more: N.lt(U32.to_nat(j), Nat.add(f, 0n))) ->
    Goal(f, scan, j, pass.state(f, text(scan), 0, text(scan), 0, scan)):
  Seen{inside, +head, tail, full} = witness
  +s = text(scan)
  -st = pass.state(f, s, 0, s, 0, scan)
  run(f, scan, j, limit, top, room, Seen{inside, head, tail, full}, st,
    initial.ready(f, scan, j, limit, top, room, head, more))

def initial.order(+f: Nat, +scan: Scan, +j: U32, -st: R.Sg, proof: Goal(f, scan, j, st)) ->
    answer(seek(Nat.add(f, 1n), st, scan), text(scan), j, max.rewind(scan)):
  %Equal.sym(Nat, Nat.add(f, 1n), 1n+f, N.add_comm(f, 1n)) :
    answer(seek(_, st, scan), text(scan), j, max.rewind(scan))
  proof

def branch(+whole: String, +m: R.Asc, +sets: List<&2, U32>, +xs: List<&2, R.Anc>, +big: U32,
    +ls: List<&2, List<&2, List<&2, U32>>>, +j: U32, +f: Nat,
    got: answer(seek(Nat.add(f, 1n), pass.state(f, whole, 0, whole, 0, Scan{whole, m, sets, xs, big}),
      Scan{whole, m, sets, xs, big}), whole, j, big)) ->
    answer(R.lits.find.by(False{}, big, f, whole, m, sets, xs, ls), whole, j, big):
  got

def initial.rank(+j: Nat, +len: Nat, inside: N.lt(j, len)) -> N.lt(j, Nat.add(Nat.add(len, 1n), 0n)):
  +f = Nat.add(len, 1n)
  N.lt_of_lt_of_le(j, len, Nat.add(f, 0n), inside,
    N.le_trans(len, f, Nat.add(f, 0n), N.le_add_right(len, 1n), N.le_add_right(f, 0n)))

def inside.of(-scan: Scan, -j: U32, witness: Witness<scan, j>) -> N.lt(U32.to_nat(j), String.length(text(scan))):
  Seen{inside, _, _, _} = witness
  inside

def enter(+f: Nat, +scan: Scan, +j: U32, +limit: Nat, top: N.le(limit, L.pow2(32n)),
    within: N.lt(U32.to_nat(j), limit), witness: Witness<scan, j>, rank: N.lt(U32.to_nat(j), Nat.add(f, 0n))) ->
    answer(seek(Nat.add(f, 1n), pass.state(f, text(scan), 0, text(scan), 0, scan), scan),
      text(scan), j, max.rewind(scan)):
  initial.order(f, scan, j, pass.state(f, text(scan), 0, text(scan), 0, scan),
    initial(f, scan, j, limit, top, within, witness, rank))

def interior(+whole: String, +m: R.Asc, +sets: List<&2, U32>, +xs: List<&2, R.Anc>, +big: U32,
    +ls: List<&2, List<&2, List<&2, U32>>>, +j: U32, +limit: Nat,
    +top: N.le(limit, L.pow2(32n)), within: N.lt(U32.to_nat(j), limit),
    +witness: Witness<Scan{whole, m, sets, xs, big}, j>) ->
    answer(R.lits.find.by(False{}, big, start.fuel(whole), whole, m, sets, xs, ls), whole, j, big):
  +scan : Scan = Scan{whole, m, sets, xs, big}
  +f = start.fuel(whole)
  +inside = inside.of(scan, j, witness)
  +len = String.length(whole)
  branch(whole, m, sets, xs, big, ls, j, f,
    enter(f, scan, j, limit, top, within, witness, initial.rank(U32.to_nat(j), len, inside)))

def scan.of(+whole: String, ls: List<&2, List<&2, List<&2, U32>>>) -> Scan:
  +xs = R.lits.ancs(ls, False{})
  +sets = R.ancs.sets(xs, Nil{})
  Scan{whole, R.lits.asc(sets, R.Asc{0, 0, 0, 0}), sets, xs, R.ancs.big(xs, 0)}

def start.interior(+whole: String, +ls: List<&2, List<&2, List<&2, U32>>>, +j: U32, +limit: Nat,
    top: N.le(limit, L.pow2(32n)), within: N.lt(U32.to_nat(j), limit),
    cut: {U32.is_eq(max.rewind(scan.of(whole, ls)), 0) == False{} : Bool},
    witness: Witness<scan.of(whole, ls), j>) ->
    answer(R.lits.find.start(whole, ls), whole, j, max.rewind(scan.of(whole, ls))):
  +xs = R.lits.ancs(ls, False{})
  +sets = R.ancs.sets(xs, Nil{})
  +m = R.lits.asc(sets, R.Asc{0, 0, 0, 0})
  +big = R.ancs.big(xs, 0)
  %Equal.sym(Bool, U32.is_eq(big, 0), False{}, cut) :
    answer(R.lits.find.by(_, big, start.fuel(whole), whole, m, sets, xs, ls), whole, j, big)
  interior(whole, m, sets, xs, big, ls, j, limit, top, within, witness)
