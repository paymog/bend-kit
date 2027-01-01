import Base
import ./regex.bend as R
import ./string-anchor-seek-proof.bend as Seek
import ./string-anchor-window-proof.bend as W
import ./string-anchor-table-proof.bend as Table
import ./string-anchor-witness-proof.bend as Select
import ./byte-anchor-membership-proof.bend as M
import ./literal-skip-proof.bend as Skip
import ./dfa-skip-cursor-proof.bend as Cursor
import ./byte-anchor-witness-proof.bend as Listed
import ./byte-mask-proof.bend as Mask
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Lits() -> Data:
  List<&2, Select.Literal()>

def listed(+ls: Lits(), n: Nat, +l: Select.Literal(), h: Listed.Listed(ls, n, l)) ->
    M.At(R.lits.ancs(ls, False{}), n, R.lit.anc(l, False{})):
  match ls n:
    case Nil{} _:
      h
    case Con{+x, _} 0n:
      Equal.cong(Select.Literal(), R.Anc, a => R.lit.anc(a, False{}), x, l, h)
    case Con{_, tail} 1n+p:
      listed(tail, p, l, h)

def eq.refl(+c: U32) -> {U32.is_eq(c, c) == True{} : Bool}:
  Equal.trans(Bool, U32.is_eq(c, c), Nat.is_eq(U32.to_nat(c), U32.to_nat(c)), True{}, L.u32_is_eq_nat(c, c), N.is_eq_refl(U32.to_nat(c)))

def point.at(+xs: List<&2, U32>, n: Nat, +c: U32, at: Mask.At(xs, n, c)) -> {R.pts.has(xs, c) == True{} : Bool}:
  match xs n:
    case Nil{} _:
      Empty.absurd({False{} == True{} : Bool}, at)
    case Con{+x, +rest} 0n:
      %Equal.sym(U32, x, c, at) : {R.pts.has(_ <> rest, c) == True{} : Bool}
      %Equal.sym(Bool, U32.is_eq(c, c), True{}, eq.refl(c)) : {Bool.or(_, R.pts.has(rest, c)) == True{} : Bool}
      {==}
    case Con{+x, +rest} 1n+k:
      %Equal.sym(Bool, R.pts.has(rest, c), True{}, point.at(rest, k, c, at)) : {Bool.or(U32.is_eq(x, c), _) == True{} : Bool}
      Table.or.true(U32.is_eq(x, c))

def head.present(+sets: List<&2, U32>, +c: U32, +s: String, member: M.Member(sets, c)) ->
    {R.fst.head(SCon{Chr{c}, s}, R.lits.asc(sets, R.Asc{0, 0, 0, 0}), sets) == True{} : Bool}:
  (k, there) = member
  Table.listed(c, s, sets, point.at(sets, k, c, there))

def head(+xs: List<&2, R.Anc>, +a: R.Anc, +n: Nat, +c: U32, +s: String, at: M.At(xs, n, a),
    point: {R.pts.has(M.anchor.set(a), c) == True{} : Bool}) ->
    {R.fst.head(SCon{Chr{c}, s}, R.lits.asc(R.ancs.sets(xs, Nil{}), R.Asc{0, 0, 0, 0}), R.ancs.sets(xs, Nil{})) == True{} : Bool}:
  +sets = R.ancs.sets(xs, Nil{})
  head.present(sets, c, s, M.lift.member(xs, n, a, Nil{}, c, at, M.member(M.anchor.set(a), c, point)))

def tail(+xs: List<&2, R.Anc>, n: Nat, +a: R.Anc, +s: String, +p: U32,
    at: M.At(xs, n, a), yes: {R.anc.tail(a, s, p) == True{} : Bool}) -> {R.ancs.tail(xs, s, p) == True{} : Bool}:
  match xs n:
    case Nil{} _:
      Empty.absurd({False{} == True{} : Bool}, at)
    case Con{+x, +rest} 0n:
      %Equal.sym(R.Anc, x, a, at) : {Bool.or(R.anc.tail(_, s, p), R.ancs.tail(rest, s, p)) == True{} : Bool}
      %Equal.sym(Bool, R.anc.tail(a, s, p), True{}, yes) : {Bool.or(_, R.ancs.tail(rest, s, p)) == True{} : Bool}
      {==}
    case Con{+x, +rest} 1n+k:
      %Equal.sym(Bool, R.ancs.tail(rest, s, p), True{}, tail(rest, k, a, s, p, at, yes)) : {Bool.or(R.anc.tail(x, s, p), _) == True{} : Bool}
      Table.or.true(R.anc.tail(x, s, p))

def full(+xs: List<&2, R.Anc>, n: Nat, +a: R.Anc, +s: String, +q: U32, +p: U32,
    at: M.At(xs, n, a), yes: {R.anc.full(a, s, q, p) == True{} : Bool}) -> {R.ancs.full(xs, s, q, p) == True{} : Bool}:
  match xs n:
    case Nil{} _:
      Empty.absurd({False{} == True{} : Bool}, at)
    case Con{+x, +rest} 0n:
      %Equal.sym(R.Anc, x, a, at) : {Bool.or(R.anc.full(_, s, q, p), R.ancs.full(rest, s, q, p)) == True{} : Bool}
      %Equal.sym(Bool, R.anc.full(a, s, q, p), True{}, yes) : {Bool.or(_, R.ancs.full(rest, s, q, p)) == True{} : Bool}
      {==}
    case Con{+x, +rest} 1n+k:
      %Equal.sym(Bool, R.ancs.full(rest, s, q, p), True{}, full(rest, k, a, s, q, p, at, yes)) : {Bool.or(R.anc.full(x, s, q, p), _) == True{} : Bool}
      Table.or.true(R.anc.full(x, s, q, p))

def start.nat(+p: U32, +off: U32, +base: U32,
    pos: {U32.to_nat(p) == Nat.add(U32.to_nat(base), U32.to_nat(off)) : Nat},
    fits: N.le(U32.to_nat(off), U32.to_nat(p))) -> {U32.to_nat((p - off : U32)) == U32.to_nat(base) : Nat}:
  +b = U32.to_nat(base)
  +d = U32.to_nat(off)
  %Equal.sym(Nat, U32.to_nat((p - off : U32)), Nat.sub(U32.to_nat(p), d), L.u32_sub_nat(p, off, fits)) : {_ == b : Nat}
  %Equal.sym(Nat, U32.to_nat(p), Nat.add(b, d), pos) : {Nat.sub(_, d) == b : Nat}
  %Equal.sym(Nat, Nat.add(b, d), Nat.add(d, b), N.add_comm(b, d)) : {Nat.sub(_, d) == b : Nat}
  N.add_sub_cancel_left(d, b)

def cut.before(+big: U32, +p: U32, +off: U32, +base: U32, wide: N.le(U32.to_nat(off), U32.to_nat(big)),
    pos: {U32.to_nat(p) == Nat.add(U32.to_nat(base), U32.to_nat(off)) : Nat},
    +fits: N.le(U32.to_nat(off), U32.to_nat(p))) -> N.le(U32.to_nat(W.cut(big, p)), U32.to_nat(base)):
  +i = U32.to_nat(p)
  +m = U32.to_nat(big)
  +d = U32.to_nat(off)
  %Equal.sym(Nat, U32.to_nat(W.cut(big, p)), Nat.sub(i, m), W.cut.nat(U32.is_le(big, p), big, p, {==})) : N.le(_, U32.to_nat(base))
  %start.nat(p, off, base, pos, fits) : N.le(Nat.sub(i, m), _)
  %Equal.sym(Nat, U32.to_nat((p - off : U32)), Nat.sub(i, d), L.u32_sub_nat(p, off, fits)) : N.le(Nat.sub(i, m), _)
  N.sub_le_sub_left(d, m, wide, i)

def full.at(+whole: String, +s: String, +l: Select.Literal(), +set: List<&2, U32>, +p: U32, +off: U32, +base: U32, +q: U32,
    pos: {U32.to_nat(p) == Nat.add(U32.to_nat(base), U32.to_nat(off)) : Nat},
    +fits: N.le(U32.to_nat(off), U32.to_nat(p)), +before: N.le(U32.to_nat(q), U32.to_nat(base)),
    source: W.At(whole, base, s), spells: {R.lit.at(l, s) == True{} : Bool}) ->
    {R.anc.full(R.Anc{off, set, l, Select.rest(l, U32.to_nat(off))}, R.str.drop(U32.to_nat(q), whole), q, p) == True{} : Bool}:
  +b = R.str.drop(U32.to_nat(q), whole)
  +r = (p - off : U32)
  +n = U32.to_nat((r - q : U32))
  +qr = U32.to_nat(q)
  +k = U32.to_nat(base)
  +start = start.nat(p, off, base, pos, fits)
  +bound : N.le(qr, U32.to_nat(r)) = (%Equal.sym(Nat, U32.to_nat(r), k, start) : N.le(qr, _); before)
  +dist : {n == Nat.sub(k, qr) : Nat} = (
    %start : {n == Nat.sub(_, qr) : Nat}
    L.u32_sub_nat(r, q, bound))
  %Equal.sym(Bool, U32.is_le(off, p), True{}, Word.u32.le(off, p, fits)) :
    {R.anc.full.if(_, l, b, (r - q : U32)) == True{} : Bool}
  %Equal.sym(String, String.drop(b, n), R.str.drop(n, b), W.drop(n, b)) : {R.lit.at(l, _) == True{} : Bool}
  %Equal.sym(Nat, n, Nat.sub(k, qr), dist) : {R.lit.at(l, R.str.drop(_, b)) == True{} : Bool}
  %Equal.sym(String, R.str.drop(Nat.sub(k, qr), b), R.str.drop(k, whole), Seek.relative(b, whole, q, base, before, {==})) : {R.lit.at(l, _) == True{} : Bool}
  %source : {R.lit.at(l, _) == True{} : Bool}
  spells

type At<-whole: String, -ls: Lits(), -base: U32> is Data:
  AnchorAt{p: U32, seen: Seek.Witness<Seek.scan.of(whole, ls), p>,
    after: N.le(U32.to_nat(base), U32.to_nat(p)),
    before: N.le(U32.to_nat(W.cut(Seek.max.rewind(Seek.scan.of(whole, ls)), p)), U32.to_nat(base))}

def seen.at(+whole: String, +s: String, +l: Select.Literal(), +ls: Lits(), +n: Nat, +base: U32, +off: U32, +set: List<&2, U32>,
    +p: U32, +c: U32, +t: String, +at: M.At(R.lits.ancs(ls, False{}), n, R.Anc{off, set, l, Select.rest(l, U32.to_nat(off))}),
    +source: W.At(whole, base, s), +pos: {U32.to_nat(p) == Nat.add(U32.to_nat(base), U32.to_nat(off)) : Nat},
    +fits: N.le(U32.to_nat(off), U32.to_nat(p)), in: N.lt(U32.to_nat(p), String.length(whole)),
    +suffix: W.At(whole, p, SCon{Chr{c}, t}), point: {R.pts.has(set, c) == True{} : Bool},
    spells: {R.lit.at(l, s) == True{} : Bool}, ending: {R.lit.at(Select.rest(l, U32.to_nat(off)), SCon{Chr{c}, t}) == True{} : Bool}) ->
    At<whole, ls, base>:
  +xs = R.lits.ancs(ls, False{})
  +r = Select.rest(l, U32.to_nat(off))
  +a : R.Anc = R.Anc{off, set, l, r}
  +big = R.ancs.big(xs, 0)
  +q = W.cut(big, p)
  +here = R.str.drop(U32.to_nat(p), whole)
  +b = R.str.drop(U32.to_nat(q), whole)
  +sets = R.ancs.sets(xs, Nil{})
  +m = R.lits.asc(sets, R.Asc{0, 0, 0, 0})
  +before = cut.before(big, p, off, base, Listed.big.member(xs, n, a, 0, at), pos, fits)
  h : {R.fst.head(here, m, sets) == True{} : Bool} = (
    %suffix : {R.fst.head(_, m, sets) == True{} : Bool}
    head(xs, a, n, c, t, at, point))
  t1 : {R.anc.tail(a, here, p) == True{} : Bool} = (
    %Equal.sym(Bool, U32.is_le(off, p), True{}, Word.u32.le(off, p, fits)) : {R.anc.tail.if(_, r, here) == True{} : Bool}
    %suffix : {R.lit.at(r, _) == True{} : Bool}
    ending)
  f = full.at(whole, s, l, set, p, off, base, q, pos, fits, before, source, spells)
  +after : N.le(U32.to_nat(base), U32.to_nat(p)) = (
    %Equal.sym(Nat, U32.to_nat(p), Nat.add(U32.to_nat(base), U32.to_nat(off)), pos) : N.le(U32.to_nat(base), _)
    N.le_add_right(U32.to_nat(base), U32.to_nat(off)))
  AnchorAt{p, Seek.Seen{in, h, tail(xs, n, a, here, p, at, t1), full(xs, n, a, b, q, p, at, f)}, after, before}

def chosen(+whole: String, +s: String, +l: Select.Literal(), +ls: Lits(), +n: Nat, +base: U32, +limit: Nat,
    top: N.le(limit, L.pow2(32n)), input.fit: N.lt(String.length(whole), limit), base.in: N.le(U32.to_nat(base), String.length(whole)),
    +source: W.At(whole, base, s), spells: {R.lit.at(l, s) == True{} : Bool}, member: Listed.Listed(ls, n, l),
    pick: Select.Chosen<l, s, R.lit.anchor(l, False{}, 0, 0, 10, Nil{})>) -> At<whole, ls, base>:
  Select.Picked{+off, +set, +c, +t, exact, +input, point, ending} = pick
  +xs = R.lits.ancs(ls, False{})
  +a : R.Anc = R.Anc{off, set, l, Select.rest(l, U32.to_nat(off))}
  at : M.At(xs, n, a) = (
    %exact : M.At(xs, n, R.anc.of(_, l))
    listed(ls, n, l, member))
  +p = (base + off : U32)
  +k = U32.to_nat(base)
  +d = U32.to_nat(off)
  +sum = Nat.add(k, d)
  +len = String.length(whole)
  +bound = Select.absolute.limit(whole, s, base, off, c, t, source, input, base.in)
  +room = N.lt_trans(sum, len, limit, bound, input.fit)
  +pos = L.u32_add_nat(base, off, N.lt_of_lt_of_le(sum, limit, L.pow2(32n), room, top))
  +in : N.lt(U32.to_nat(p), len) = (%Equal.sym(Nat, U32.to_nat(p), sum, pos) : N.lt(_, len); bound)
  +fits : N.le(d, U32.to_nat(p)) = (%Equal.sym(Nat, U32.to_nat(p), sum, pos) : N.le(d, _); N.le_add_left(d, k))
  seen.at(whole, s, l, ls, n, base, off, set, p, c, t, at, source, pos, fits, in,
    Select.absolute.at(whole, s, base, off, p, c, t, pos, source, input), point, spells, ending)

def at.c(l: Select.Literal(), +c: U32, t: String) ->
    {R.lit.at.c(l, c, t) == R.lit.at(l, SCon{Chr{c}, t}) : Bool}:
  match l:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def lit.head(+ls: Lits(), n: Nat, +l: Select.Literal(), +c: U32, +t: String,
    at: Listed.Listed(ls, n, l), yes: {R.lit.at(l, SCon{Chr{c}, t}) == True{} : Bool}) ->
    {R.lits.any(ls, c, t) == True{} : Bool}:
  match ls n:
    case Nil{} _:
      Empty.absurd({False{} == True{} : Bool}, at)
    case Con{+x, +rest} 0n:
      %Equal.sym(Select.Literal(), x, l, at) : {Bool.or(R.lit.at.c(_, c, t), R.lits.any(rest, c, t)) == True{} : Bool}
      %Equal.sym(Bool, R.lit.at.c(l, c, t), R.lit.at(l, SCon{Chr{c}, t}), at.c(l, c, t)) :
        {Bool.or(_, R.lits.any(rest, c, t)) == True{} : Bool}
      %Equal.sym(Bool, R.lit.at(l, SCon{Chr{c}, t}), True{}, yes) : {Bool.or(_, R.lits.any(rest, c, t)) == True{} : Bool}
      {==}
    case Con{+x, +rest} 1n+k:
      %Equal.sym(Bool, R.lits.any(rest, c, t), True{}, lit.head(rest, k, l, c, t, at, yes)) : {Bool.or(R.lit.at.c(x, c, t), _) == True{} : Bool}
      Table.or.true(R.lit.at.c(x, c, t))

def here(s: String, +ls: Lits(), +n: Nat, +set: List<&2, U32>, +rest: Select.Literal(),
    at: Listed.Listed(ls, n, set <> rest), spells: {R.lit.at(set <> rest, s) == True{} : Bool}) ->
    {R.lits.here(s, ls) == True{} : Bool}:
  match s:
    case SNil{}:
      spells
    case SCon{Chr{c}, t}:
      lit.head(ls, n, set <> rest, c, t, at, spells)

def finish(+r: String, +whole: String, +j: Nat, +base: Nat, hit: Skip.Before(r, whole, j), le: N.le(j, base)) ->
    Skip.Before(r, whole, base):
  (+n, (near, eq)) = hit
  (n, (N.le_trans(n, j, base, near, le), eq))

def zero.rewind(+big: U32, +p: U32, +b: Nat,
    eq: {U32.is_eq(big, 0) == True{} : Bool}, before: N.le(U32.to_nat(W.cut(big, p)), b)) -> N.le(U32.to_nat(p), b):
  +j = U32.to_nat(p)
  +big0 : {U32.to_nat(big) == 0n : Nat} = Equal.cong(U32, Nat, n => U32.to_nat(n), big, 0, Word.eq.word(big, 0, eq))
  %N.sub_zero(j) : N.le(_, b)
  %big0 : N.le(Nat.sub(j, _), b)
  %W.cut.nat(U32.is_le(big, p), big, p, {==}) : N.le(_, b)
  before

def scan.fuel(+j: Nat, +len: Nat, le: N.le(j, len)) -> N.lt(j, Nat.add(len, 1n)):
  %Equal.sym(Nat, Nat.add(len, 1n), 1n+Nat.add(len, 0n), N.add_succ(len, 0n)) : N.lt(j, _)
  %Equal.sym(Nat, Nat.add(len, 0n), len, N.add_zero(len)) : N.lt(j, 1n+_)
  N.lt_succ_of_le(j, len, le)

def search.head(+whole: String, +ls: Lits(), +base: U32, +p: U32, base.in: N.le(U32.to_nat(base), String.length(whole)),
    +eq: {U32.is_eq(Seek.max.rewind(Seek.scan.of(whole, ls)), 0) == True{} : Bool},
    here: {R.lits.here(R.str.drop(U32.to_nat(base), whole), ls) == True{} : Bool},
    head: {Seek.head.at(Seek.scan.of(whole, ls), p) == True{} : Bool},
    after: N.le(U32.to_nat(base), U32.to_nat(p)),
    before: N.le(U32.to_nat(W.cut(Seek.max.rewind(Seek.scan.of(whole, ls)), p)), U32.to_nat(base))) ->
    Skip.Before(R.lits.find.start(whole, ls), whole, U32.to_nat(base)):
  +scan = Seek.scan.of(whole, ls)
  +big = Seek.max.rewind(scan)
  +j = U32.to_nat(p)
  +b = U32.to_nat(base)
  +len = String.length(whole)
  +same = N.le_antisymm(j, b, zero.rewind(big, p, b, eq, before), after)
  h : {Seek.head.at(scan, base) == True{} : Bool} = (
    %same : {R.fst.head(R.str.drop(_, whole), Seek.mask(scan), Seek.points(scan)) == True{} : Bool}
    head)
  Skip.find.start.head(whole, ls, b, eq, here, h, scan.fuel(b, len, base.in))

def search(zero: Bool, +whole: String, +ls: Lits(), +base: U32, +limit: Nat,
    +fit: N.lt(String.length(whole), limit), top: N.le(limit, L.pow2(32n)), base.in: N.le(U32.to_nat(base), String.length(whole)),
    +eq: {U32.is_eq(Seek.max.rewind(Seek.scan.of(whole, ls)), 0) == zero : Bool},
    here: {R.lits.here(R.str.drop(U32.to_nat(base), whole), ls) == True{} : Bool}, anchor: At<whole, ls, base>) ->
    Skip.Before(R.lits.find.start(whole, ls), whole, U32.to_nat(base)):
  match zero:
    case False{}:
      AnchorAt{+p, +seen, _, before} = anchor
      +scan = Seek.scan.of(whole, ls)
      +j = U32.to_nat(p)
      +cut = U32.to_nat(W.cut(Seek.max.rewind(scan), p))
      finish(R.lits.find.start(whole, ls), whole, cut, U32.to_nat(base),
        Seek.start.interior(whole, ls, p, limit, top, N.lt_trans(j, String.length(whole), limit, Seek.inside.of(scan, p, seen), fit), eq, seen), before)
    case True{}:
      AnchorAt{+p, Seek.Seen{_, head, _, _}, after, before} = anchor
      search.head(whole, ls, base, p, base.in, eq, here, head, after, before)

def suffix.fit(+whole: String, +s: String, +base: U32, +limit: Nat, source: W.At(whole, base, s),
    base.in: N.le(U32.to_nat(base), String.length(whole)), fit: N.lt(String.length(whole), limit)) ->
    N.lt(String.length(s), limit):
  +b = U32.to_nat(base)
  +n = String.length(s)
  +len = String.length(whole)
  +sum : {Nat.add(n, b) == len : Nat} = (
    %Equal.sym(String, s, R.str.drop(b, whole), source) : {Nat.add(String.length(_), b) == len : Nat}
    Cursor.drop.length(b, whole, base.in))
  +le : N.le(n, len) = (%sum : N.le(n, _); N.le_add_right(n, b))
  N.lt_of_le_of_lt(n, len, limit, le, fit)

# Both shipped String scans stop no later than the start of a listed literal.
def witnessed(+whole: String, +s: String, +set: List<&2, U32>, +rest: Select.Literal(), +ls: Lits(), +n: Nat, +base: U32, +limit: Nat,
    +top: N.le(limit, L.pow2(32n)), +fit: N.lt(String.length(whole), limit), +base.in: N.le(U32.to_nat(base), String.length(whole)),
    +source: W.At(whole, base, s), +spells: {R.lit.at(set <> rest, s) == True{} : Bool}, +member: Listed.Listed(ls, n, set <> rest)) ->
    Skip.Before(R.lits.find.start(whole, ls), whole, U32.to_nat(base)):
  +l : Select.Literal() = set <> rest
  +big = Seek.max.rewind(Seek.scan.of(whole, ls))
  h : {R.lits.here(R.str.drop(U32.to_nat(base), whole), ls) == True{} : Bool} = (
    %source : {R.lits.here(_, ls) == True{} : Bool}
    here(s, ls, n, set, rest, member, spells))
  room : N.lt(String.length(s), limit) = suffix.fit(whole, s, base, limit, source, base.in, fit)
  pick : Select.Chosen<l, s, R.lit.anchor(l, False{}, 0, 0, 10, Nil{})> = Select.selected(s, set, rest, limit, top, room, spells)
  anchor : At<whole, ls, base> = chosen(whole, s, l, ls, n, base, limit, top, fit, base.in, source, spells, member, pick)
  search(U32.is_eq(big, 0), whole, ls, base, limit, fit, top, base.in, {==}, h, anchor)
