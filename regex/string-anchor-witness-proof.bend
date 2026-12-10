import Base
import ./regex.bend as R
import ./string-anchor-seek-proof.bend as Seek
import ./literal-skip-proof.bend as Skip
import ./dfa-skip-cursor-proof.bend as Cursor
import ./string-anchor-window-proof.bend as Window
import ../encoding/utf8-arithmetic-proof.bend as Word
import ./literal-rank-proof.bend as Rank
import ./byte-anchor-select-proof.bend as A
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def rank.asc(+c: U32) -> U32:
  (U32.shrn(R.rank.word((c >> 3n : U32)), U32.to_nat(((c .&. 7) * 4 : U32))) .&. 15 : U32)

def rank.word(small: Bool, +c: U32, +eq: {U32.is_lt(c, 128) == small : Bool}) ->
    {U32.is_lt(R.rank(False{}, c), 10) == True{} : Bool}:
  match small:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(c, 128), True{}, eq) :
        {U32.is_lt(Bool.pick(U32, _, rank.asc(c), R.rank.hi(False{}, c)), 10) == True{} : Bool}
      %eq : {U32.is_lt(Bool.pick(U32, _, rank.asc(c), R.rank.hi(True{}, c)), 10) == True{} : Bool}
      Rank.rank.ascii(c, eq)
    case False{}:
      %Equal.sym(Bool, U32.is_lt(c, 128), False{}, eq) :
        {U32.is_lt(Bool.pick(U32, _, rank.asc(c), R.rank.hi(False{}, c)), 10) == True{} : Bool}
      {==}

def rank.set(xs: List<&2, U32>, +acc: U32, bound: {U32.is_lt(acc, 10) == True{} : Bool}) ->
    {U32.is_lt(R.set.rank(xs, False{}, acc), 10) == True{} : Bool}:
  match xs:
    case Nil{}:
      bound
    case Con{+c, +t}:
      rank.set(t, U32.max(acc, R.rank(False{}, c)), Rank.max(acc, R.rank(False{}, c), bound, rank.word(U32.is_lt(c, 128), c, {==})))

def Literal() -> Data:
  List<&2, List<&2, U32>>

def rest(+l: Literal(), +n: Nat) -> Literal():
  List.drop(&2, List<&2, U32>, l, n)

# The selected set reads the selected character, and the selected suffix of
# the literal spells the selected suffix of the String.
type Chosen<-l: Literal(), -s: String, -selection: A.Selection()> is Data:
  Picked{off: U32, set: List<&2, U32>, c: U32, tail: String,
    exact: {selection == (off, set) : A.Selection()},
    input: {SCon{Chr{c}, tail} == R.str.drop(U32.to_nat(off), s) : String},
    point: {R.pts.has(set, c) == True{} : Bool},
    spells: {R.lit.at(rest(l, U32.to_nat(off)), SCon{Chr{c}, tail}) == True{} : Bool}}

def current(+l: Literal(), +s: String, +j: U32, +set: List<&2, U32>, +t: Literal(), +c: U32, +r: String,
    input: {SCon{Chr{c}, r} == R.str.drop(U32.to_nat(j), s) : String},
    exact: {set <> t == rest(l, U32.to_nat(j)) : Literal()},
    point: {R.pts.has(set, c) == True{} : Bool},
    spells: {R.lit.at(set <> t, SCon{Chr{c}, r}) == True{} : Bool}) ->
    Chosen<l, s, A.eq.selected(j, set)>:
  Picked{j, set, c, r, {==}, input, point, (%exact : {R.lit.at(_, SCon{Chr{c}, r}) == True{} : Bool}; spells)}

def choose(take: Bool, +l: Literal(), +s: String, +j: U32, +set: List<&2, U32>, +old: U32, +best: List<&2, U32>,
    now: Chosen<l, s, A.eq.selected(j, set)>, earlier: Chosen<l, s, A.eq.selected(old, best)>) ->
    Chosen<l, s, A.Keep(take, j, set, old, best)>:
  match take:
    case True{}:
      now
    case False{}:
      earlier

def rest.next(n: Nat, l: Literal()) -> {rest(l, 1n+n) == rest(rest(l, n), 1n) : Literal()}:
  match n l:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+k Con{_, t}:
      rest.next(k, t)

def rest.zero(l: Literal()) -> {l == rest(l, 0n) : Literal()}:
  match l:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def rest.step(+l: Literal(), +set: List<&2, U32>, +t: Literal(), +j: U32,
    eq: {set <> t == rest(l, U32.to_nat(j)) : Literal()},
    pos: {U32.to_nat((j + 1 : U32)) == 1n+U32.to_nat(j) : Nat}) ->
    {t == rest(l, U32.to_nat((j + 1 : U32))) : Literal()}:
  +n = U32.to_nat(j)
  %Equal.sym(Nat, U32.to_nat((j + 1 : U32)), 1n+n, pos) : {t == rest(l, _) : Literal()}
  %Equal.sym(Literal(), rest(l, 1n+n), rest(rest(l, n), 1n), rest.next(n, l)) : {t == _ : Literal()}
  %eq : {t == rest(_, 1n) : Literal()}
  rest.zero(t)

def next.fits(+j: Nat, +tail: Nat, +limit: Nat, fit: N.lt(Nat.add(j, 1n+tail), limit)) ->
    N.lt(Nat.add(1n+j, tail), limit):
  %N.add_succ(j, tail) : N.lt(_, limit)
  fit

def next.within(+j: U32, +limit: Nat, top: N.le(limit, L.pow2(32n)), fit: N.lt(1n+U32.to_nat(j), limit)) ->
    {U32.to_nat((j + 1 : U32)) == 1n+U32.to_nat(j) : Nat}:
  Packed.add_one_nat(j, N.lt_of_lt_of_le(1n+U32.to_nat(j), limit, L.pow2(32n), fit, top))

def next.index(+j: U32, +tail: Nat, +limit: Nat, top: N.le(limit, L.pow2(32n)), fit: N.lt(Nat.add(U32.to_nat(j), 1n+tail), limit)) ->
    {U32.to_nat((j + 1 : U32)) == 1n+U32.to_nat(j) : Nat}:
  +i : Nat = 1n+U32.to_nat(j)
  +sum = Nat.add(i, tail)
  next.within(j, limit, top,
    N.lt_of_le_of_lt(i, sum, limit, N.le_add_right(i, tail), next.fits(U32.to_nat(j), tail, limit, fit)))

def collected(+l: Literal(), +original: Literal(), +s: String, +t: String, +j: U32,
    +at: U32, +rank: U32, +best: List<&2, U32>, +limit: Nat, +top: N.le(limit, L.pow2(32n)),
    +fit: N.lt(Nat.add(U32.to_nat(j), String.length(t)), limit),
    +input: {t == R.str.drop(U32.to_nat(j), s) : String},
    +literal: {l == rest(original, U32.to_nat(j)) : Literal()},
    before: Chosen<original, s, A.eq.selected(at, best)>, +spells: {R.lit.at(l, t) == True{} : Bool}) ->
    Chosen<original, s, R.lit.anchor(l, False{}, j, at, rank, best)>:
  match l t:
    case Nil{} _:
      before
    case Con{set, tail} SNil{}:
      Empty.absurd(Chosen<original, s, R.lit.anchor(set <> tail, False{}, j, at, rank, best)>, B.false_ne_true()(spells))
    case Con{+set, +tail} SCon{Chr{+c}, +suffix}:
      +r = R.set.rank(set, False{}, 0)
      +take = U32.is_lt(r, rank)
      +n = (j + 1 : U32)
      +len = String.length(suffix)
      +pos = next.index(j, len, limit, top, fit)
      +room : N.lt(Nat.add(U32.to_nat(n), len), limit) = (
        %Equal.sym(Nat, U32.to_nat(n), 1n+U32.to_nat(j), pos) : N.lt(Nat.add(_, len), limit)
        next.fits(U32.to_nat(j), len, limit, fit))
      +h = R.pts.has(set, c)
      +t2 = R.lit.at(tail, suffix)
      +now = current(original, s, j, set, tail, c, suffix, input, literal, B.eq_true_of_and_left(h, t2, spells), spells)
      collected(tail, original, s, suffix, n,
        Bool.pick(U32, take, j, at), Bool.pick(U32, take, r, rank), Bool.pick(List<&2, U32>, take, set, best), limit, top, room,
        Seek.at.next(s, Chr{c}, suffix, j, pos, input), rest.step(original, set, tail, j, literal, pos),
        choose(take, original, s, j, set, at, best, now, before), B.eq_true_of_and_right(h, t2, spells))

def selected.first(+set: List<&2, U32>, +tail: Literal(), +c: U32, +suffix: String, +limit: Nat,
    top: N.le(limit, L.pow2(32n)), fit: N.lt(String.length(SCon{Chr{c}, suffix}), limit),
    +spells: {R.lit.at(set <> tail, SCon{Chr{c}, suffix}) == True{} : Bool}) ->
    Chosen<set <> tail, SCon{Chr{c}, suffix}, R.lit.anchor(tail, False{}, 1, 0, R.set.rank(set, False{}, 0), set)>:
  +s : String = SCon{Chr{c}, suffix}
  +l : Literal() = set <> tail
  +h = R.pts.has(set, c)
  +t2 = R.lit.at(tail, suffix)
  +now = current(l, s, 0, set, tail, c, suffix, {==}, {==}, B.eq_true_of_and_left(h, t2, spells), spells)
  collected(tail, l, s, suffix, 1, 0, R.set.rank(set, False{}, 0), set, limit, top, fit,
    {==}, rest.zero(tail), now, B.eq_true_of_and_right(h, t2, spells))

def first.pick(+set: List<&2, U32>, +tail: Literal(), +take: Bool) -> A.Selection():
  R.lit.anchor(tail, False{}, 1, Bool.pick(U32, take, 0, 0),
    Bool.pick(U32, take, R.set.rank(set, False{}, 0), 10), Bool.pick(List<&2, U32>, take, set, Nil{}))

def selected(s: String, +set: List<&2, U32>, +tail: Literal(), +limit: Nat,
    top: N.le(limit, L.pow2(32n)), fit: N.lt(String.length(s), limit), spells: {R.lit.at(set <> tail, s) == True{} : Bool}) ->
    Chosen<set <> tail, s, R.lit.anchor(set <> tail, False{}, 0, 0, 10, Nil{})>:
  match s:
    case SNil{}:
      Empty.absurd(Chosen<set <> tail, SNil{}, R.lit.anchor(set <> tail, False{}, 0, 0, 10, Nil{})>, B.false_ne_true()(spells))
    case SCon{Chr{+c}, +suffix}:
      %Equal.sym(Bool, U32.is_lt(R.set.rank(set, False{}, 0), 10), True{}, rank.set(set, 0, {==})) :
        Chosen<set <> tail, SCon{Chr{c}, suffix}, first.pick(set, tail, _)>
      selected.first(set, tail, c, suffix, limit, top, fit, spells)

def present(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{_, _}:
      True{}

def empty.no(+c: Char, +s: String, eq: {SCon{c, s} == SNil{} : String}) -> Empty:
  B.true_ne_false()(Equal.cong(String, Bool, present, SCon{c, s}, SNil{}, eq))

def nonempty(at: Nat, s: String, +c: Char, +t: String, eq: {SCon{c, t} == R.str.drop(at, s) : String}) -> N.lt(at, String.length(s)):
  match at s:
    case 0n SNil{}:
      Empty.absurd(N.lt(0n, 0n), empty.no(c, t, eq))
    case 0n SCon{_, +tail}:
      N.lt_succ_of_le(0n, String.length(tail), N.zero_le(String.length(tail)))
    case 1n+ +k SNil{}:
      +same = Equal.trans(String, SCon{c, t}, R.str.drop(1n+k, SNil{}), SNil{}, eq, Skip.drop.nil(1n+k))
      Empty.absurd(N.lt(1n+k, 0n), empty.no(c, t, same))
    case 1n+ +k SCon{_, tail}:
      nonempty(k, tail, c, t, eq)

def absolute.limit(+whole: String, +s: String, +base: U32, +off: U32, +c: U32, +t: String,
    source: Window.At(whole, base, s),
    input: {SCon{Chr{c}, t} == R.str.drop(U32.to_nat(off), s) : String},
    base.in: N.le(U32.to_nat(base), String.length(whole))) ->
    N.lt(Nat.add(U32.to_nat(base), U32.to_nat(off)), String.length(whole)):
  +k = U32.to_nat(base)
  +d = U32.to_nat(off)
  +len = String.length(s)
  +n = String.length(whole)
  +sum = Cursor.drop.length(k, whole, base.in)
  +relative = nonempty(d, s, Chr{c}, t, input)
  +length : {Nat.add(len, k) == n : Nat} = (
    %Equal.sym(String, s, R.str.drop(k, whole), source) : {Nat.add(String.length(_), k) == n : Nat}
    sum)
  %length : N.lt(Nat.add(k, d), _)
  %N.add_comm(d, k) : N.lt(_, Nat.add(len, k))
  N.add_lt_add_right(d, len, k, relative)

def absolute.at(+whole: String, +s: String, +base: U32, +off: U32, +p: U32, +c: U32, +t: String,
    position: {U32.to_nat(p) == Nat.add(U32.to_nat(base), U32.to_nat(off)) : Nat},
    source: Window.At(whole, base, s), input: {SCon{Chr{c}, t} == R.str.drop(U32.to_nat(off), s) : String}) ->
    Window.At(whole, p, SCon{Chr{c}, t}):
  +k = U32.to_nat(base)
  +d = U32.to_nat(off)
  %Equal.sym(Nat, U32.to_nat(p), Nat.add(k, d), position) : {SCon{Chr{c}, t} == R.str.drop(_, whole) : String}
  %Equal.sym(String, R.str.drop(Nat.add(k, d), whole), R.str.drop(d, R.str.drop(k, whole)), Skip.drop.add(k, d, whole)) :
    {SCon{Chr{c}, t} == _ : String}
  %source : {SCon{Chr{c}, t} == R.str.drop(d, _) : String}
  input
