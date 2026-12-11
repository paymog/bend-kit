import Base
import ../bytes/hub-proof.bend as Hub
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as T
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

# The actual one-needle search stops at a real hit no later than the witness.
type Before<-got: Maybe<&2, U32>, -start: U32, -witness: U32> is Data:
  Hit{at: U32, exact: {got == Some{at} : Maybe<&2, U32>}, lo: N.le(U32.to_nat(start), U32.to_nat(at)), hi: N.le(U32.to_nat(at), U32.to_nat(witness))}

def lower(+r: Maybe<&2, U32>, +i: U32, +j: U32, +w: U32, le: N.le(U32.to_nat(i), U32.to_nat(j)), got: Before<r, j, w>) -> Before<r, i, w>:
  Hit{+k, eq, lo, hi} = got
  Hit{k, eq, N.le_trans(U32.to_nat(i), U32.to_nat(j), U32.to_nat(k), le, lo), hi}

def no.at(+t: T.Tree<U32>, +s: String, +i: U32, +w: U32,
    eq: {U32.to_nat(w) == Nat.add(U32.to_nat(i), 0n) : Nat}, no: {Hub.find_match(s, t, i) == False{} : Bool},
    yes: {Hub.find_match(s, t, w) == True{} : Bool}) -> Empty:
  +word = L.u32_to_nat_inj(w, i, Equal.trans(Nat, U32.to_nat(w), Nat.add(U32.to_nat(i), 0n), U32.to_nat(i), eq, N.add_zero(U32.to_nat(i))))
  B.false_ne_true()(Equal.trans(Bool, False{}, Hub.find_match(s, t, i), True{},
    Equal.sym(Bool, Hub.find_match(s, t, i), False{}, no), (%word : {Hub.find_match(s, t, _) == True{} : Bool}; yes)))

def forward(+i: U32, +w: U32, +d: Nat,
    eq: {U32.to_nat(w) == Nat.add(U32.to_nat(i), 1n+d) : Nat}) -> N.le(1n+U32.to_nat(i), U32.to_nat(w)):
  +n = U32.to_nat(i)
  %Equal.sym(Nat, U32.to_nat(w), Nat.add(n, 1n+d), eq) : N.le(1n+n, _)
  %Equal.sym(Nat, Nat.add(n, 1n+d), 1n+Nat.add(n, d), N.add_succ(n, d)) : N.le(1n+n, _)
  N.le_add_right(n, d)

def advance(+i: U32, +w: U32, le: N.le(1n+U32.to_nat(i), U32.to_nat(w))) ->
    {U32.to_nat((i + 1 : U32)) == 1n+U32.to_nat(i) : Nat}:
  Packed.add_one_nat(i, N.lt_of_le_of_lt(1n+U32.to_nat(i), U32.to_nat(w), L.pow2(32n), le, L.u32_to_nat_lt(w)))

def advance.exact(+i: U32, +w: U32, +d: Nat, pos: {U32.to_nat((i + 1 : U32)) == 1n+U32.to_nat(i) : Nat},
    eq: {U32.to_nat(w) == Nat.add(U32.to_nat(i), 1n+d) : Nat}) ->
    {U32.to_nat(w) == Nat.add(U32.to_nat((i + 1 : U32)), d) : Nat}:
  +n = U32.to_nat(i)
  %Equal.sym(Nat, U32.to_nat((i + 1 : U32)), 1n+n, pos) : {U32.to_nat(w) == Nat.add(_, d) : Nat}
  %N.add_succ(n, d) : {U32.to_nat(w) == _ : Nat}
  eq

def scan(f: Nat, ok: Bool, d: Nat, +t: T.Tree<U32>, +s: String, +i: U32, +w: U32,
    check: {Hub.find_match(s, t, i) == ok : Bool}, +end: {U32.to_nat(w) == Nat.add(U32.to_nat(i), d) : Nat},
    fits: N.le(d, f), yes: {Hub.find_match(s, t, w) == True{} : Bool}) ->
    Before<Hub.find_index(f, ok, t, s, i, True{}), i, w>:
  match f ok d:
    case _ True{} +d:
      Hit{i, {==}, N.le_refl(U32.to_nat(i)), (%Equal.sym(Nat, U32.to_nat(w), Nat.add(U32.to_nat(i), d), end) : N.le(U32.to_nat(i), _); N.le_add_right(U32.to_nat(i), d))}
    case 0n False{} 0n:
      Empty.absurd(Before<None{}, i, w>, no.at(t, s, i, w, end, check, yes))
    case 0n False{} 1n+_:
      Empty.absurd(Before<None{}, i, w>, N.internal_false_ne_true(fits))
    case 1n++f False{} 0n:
      Empty.absurd(Before<Hub.find_index(1n+f, False{}, t, s, i, True{}), i, w>, no.at(t, s, i, w, end, check, yes))
    case 1n++f False{} 1n++d:
      +j = (i + 1 : U32)
      +ok = Hub.find_match(s, t, j)
      +pos = advance(i, w, forward(i, w, d, end))
      +before : N.le(U32.to_nat(i), U32.to_nat(j)) = (
        %Equal.sym(Nat, U32.to_nat(j), 1n+U32.to_nat(i), pos) : N.le(U32.to_nat(i), _)
        N.le_succ(U32.to_nat(i)))
      lower(Hub.find_index(f, ok, t, s, j, True{}), i, j, w, before,
        scan(f, ok, d, t, s, j, w, {==}, advance.exact(i, w, d, pos, end), fits, yes))

def needle(c: U32) -> String:
  SCon{Chr{c}, SNil{}}

def count(+i: U32, +w: U32, le: N.le(U32.to_nat(i), U32.to_nat(w))) ->
    {U32.to_nat(w) == Nat.add(U32.to_nat(i), Nat.sub(U32.to_nat(w), U32.to_nat(i))) : Nat}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(w)
  +d = Nat.sub(b, a)
  %N.add_comm(d, a) : {b == _ : Nat}
  Equal.sym(Nat, Nat.add(d, a), b, N.sub_add_cancel(b, a, le))

def last.bound(+len: U32, +w: U32, +inside: N.lt(U32.to_nat(w), U32.to_nat(len)),
    nonempty: N.le(1n, U32.to_nat(len))) -> N.le(U32.to_nat(w), U32.to_nat((len - 1 : U32))):
  +n = U32.to_nat(len)
  +q = U32.to_nat(w)
  %Equal.sym(Nat, U32.to_nat((len - 1 : U32)), Nat.sub(n, 1n), L.u32_sub_nat(len, 1, nonempty)) : N.le(q, _)
  %N.sub_zero(q) : N.le(_, Nat.sub(n, 1n))
  N.sub_le_sub_right(1n+q, n, N.succ_le_of_lt(q, n, inside), 1n)

def fits.delta(+last: U32, +i: U32, +w: U32, le: N.le(U32.to_nat(w), U32.to_nat(last)),
    room: N.le(U32.to_nat(i), U32.to_nat(last))) ->
    N.le(Nat.sub(U32.to_nat(w), U32.to_nat(i)), U32.to_nat((last - i : U32))):
  +a = U32.to_nat(i)
  +b = U32.to_nat(last)
  +q = U32.to_nat(w)
  %Equal.sym(Nat, U32.to_nat((last - i : U32)), Nat.sub(b, a), L.u32_sub_nat(last, i, room)) : N.le(Nat.sub(q, a), _)
  N.sub_le_sub_right(q, b, le, a)

def from.model(+t: T.Tree<U32>, +len: U32, +c: U32, +i: U32, +w: U32,
    +after: N.le(U32.to_nat(i), U32.to_nat(w)), +inside: N.lt(U32.to_nat(w), U32.to_nat(len)),
    yes: {Hub.find_match(needle(c), t, w) == True{} : Bool}) ->
    Before<Hub.find_from_tree(len, t, needle(c), i), i, w>:
  +a = U32.to_nat(i)
  +q = U32.to_nat(w)
  +n = U32.to_nat(len)
  +last = (len - 1 : U32)
  +l = U32.to_nat(last)
  +nonempty = N.succ_le_of_lt(0n, n, N.lt_of_le_of_lt(0n, q, n, N.zero_le(q), inside))
  +before = last.bound(len, w, inside, nonempty)
  +room = N.le_trans(a, q, l, after, before)
  +s = needle(c)
  +f = (last - i : U32)
  %Equal.sym(Bool, U32.is_lt(len, 1), False{}, Word.not.lt(len, 1, Word.u32.le(1, len, nonempty))) :
    Before<Hub.find_tree_at(Bool.or(_, U32.is_lt(last, i)), len, t, s, i, f, True{}), i, w>
  %Equal.sym(Bool, U32.is_lt(last, i), False{}, Word.not.lt(last, i, Word.u32.le(i, last, room))) :
    Before<Hub.find_tree_at(_, len, t, s, i, f, True{}), i, w>
  scan(U32.to_nat(f), Hub.find_match(s, t, i), Nat.sub(q, a), t, s, i, w, {==}, count(i, w, after), fits.delta(last, i, w, before, room), yes)

type Found<-t: T.Tree<U32>, -len: U32, -c: U32, -start: U32, -witness: U32> is Data:
  Found{at: U32, original: {Bytes.find.from(Bytes.Bytes{len, T.reify(U32, t)}, needle(c), start) ==
      (Bytes.Bytes{len, T.reify(U32, t)}, Some{at}) : Bytes.Bytes & Maybe<&2, U32>},
    lo: N.le(U32.to_nat(start), U32.to_nat(at)), hi: N.le(U32.to_nat(at), U32.to_nat(witness))}

def found(+t: T.Tree<U32>, +len: U32, +c: U32, +start: U32, +witness: U32,
    hit: Before<Hub.find_from_tree(len, t, needle(c), start), start, witness>) -> Found<t, len, c, start, witness>:
  Hit{+at, same, lo, hi} = hit
  +s = needle(c)
  -b : Bytes.Bytes = Bytes.Bytes{len, T.reify(U32, t)}
  +m = Hub.find_from_tree(len, t, s, start)
  Found{at, Equal.trans(Bytes.Bytes & Maybe<&2, U32>, Bytes.find.from(b, s, start), (b, m), (b, Some{at}),
    Hub.find_from_bridge(len, t, s, start), Equal.cong(Maybe<&2, U32>, Bytes.Bytes & Maybe<&2, U32>,
      hit => (Bytes.Bytes{len, T.reify(U32, t)}, hit), m, Some{at}, same)), lo, hi}

def matches(+t: T.Tree<U32>, +c: U32, +w: U32, eq: {Packed.peek(t, w) == c : U32}) ->
    {Hub.find_match(needle(c), t, w) == True{} : Bool}:
  %Equal.sym(U32, Packed.peek(t, w), c, eq) : {Bool.and(U32.is_eq(_, c), True{}) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(c, c), Nat.is_eq(U32.to_nat(c), U32.to_nat(c)), L.u32_is_eq_nat(c, c)) :
    {Bool.and(_, True{}) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_eq(U32.to_nat(c), U32.to_nat(c)), True{}, N.is_eq_refl(U32.to_nat(c))) :
    {Bool.and(_, True{}) == True{} : Bool}
  {==}

def from(+t: T.Tree<U32>, +len: U32, +c: U32, +i: U32, +w: U32,
    after: N.le(U32.to_nat(i), U32.to_nat(w)), inside: N.lt(U32.to_nat(w), U32.to_nat(len)),
    eq: {Packed.peek(t, w) == c : U32}) -> Found<t, len, c, i, w>:
  found(t, len, c, i, w, from.model(t, len, c, i, w, after, inside, matches(t, c, w, eq)))

def InRange(m: Maybe<&2, U32>, +len: U32) -> Data:
  match m:
    case None{}:
      Unit
    case Some{at}:
      N.lt(U32.to_nat(at), U32.to_nat(len))

def scan.range(+f: Nat, ok: Bool, +t: T.Tree<U32>, +s: String, +i: U32, +len: U32,
    +fit: N.lt(Nat.add(f, U32.to_nat(i)), U32.to_nat(len))) -> InRange(Hub.find_index(f, ok, t, s, i, True{}), len):
  match f ok:
    case _ True{}:
      N.lt_of_le_of_lt(U32.to_nat(i), Nat.add(f, U32.to_nat(i)), U32.to_nat(len), N.le_add_left(U32.to_nat(i), f), fit)
    case 0n False{}:
      Unit{}
    case 1n+p False{}:
      +next = (i + 1 : U32)
      +n = U32.to_nat(i)
      +l = U32.to_nat(len)
      +near = N.le_of_lt(1n+n, l, N.lt_of_le_of_lt(1n+n, 1n+Nat.add(p, n), l,
        N.succ_le_succ(n, Nat.add(p, n), N.le_add_left(n, p)), fit))
      +later : N.lt(Nat.add(p, U32.to_nat(next)), l) = (
        %Equal.sym(Nat, U32.to_nat(next), 1n+n, advance(i, len, near)) : N.lt(Nat.add(p, _), l)
        %Equal.sym(Nat, Nat.add(p, 1n+n), 1n+Nat.add(p, n), N.add_succ(p, n)) : N.lt(_, l)
        fit)
      scan.range(p, Hub.find_match(s, t, next), t, s, next, len, later)

def from.range.checked(outside: Bool, before: Bool, +t: T.Tree<U32>, +len: U32, +c: U32, +i: U32,
    pos: {U32.is_lt(len, 1) == outside : Bool}, reach: {U32.is_lt((len - 1 : U32), i) == before : Bool}) ->
    InRange(Hub.find_tree_at(Bool.or(outside, before), len, t, needle(c), i, ((len - 1 : U32) - i : U32), True{}), len):
  match outside before:
    case True{} _:
      Unit{}
    case False{} True{}:
      Unit{}
    case False{} False{}:
      +last = (len - 1 : U32)
      +l = U32.to_nat(last)
      +n = U32.to_nat(i)
      +d = (last - i : U32)
      +le = Word.le.nat(i, last, Word.not.lt.le(last, i, reach))
      +fit : N.lt(Nat.add(U32.to_nat(d), n), U32.to_nat(len)) = (
        %Equal.sym(Nat, U32.to_nat(d), Nat.sub(l, n), L.u32_sub_nat(last, i, le)) : N.lt(Nat.add(_, n), U32.to_nat(len))
        %Equal.sym(Nat, Nat.add(Nat.sub(l, n), n), l, N.sub_add_cancel(l, n, le)) : N.lt(_, U32.to_nat(len))
        %Word.prev.nat(len, last, {==}, Word.not.lt.le(len, 1, pos)) : N.lt(l, _)
        N.lt_succ_of_le(l, l, N.le_refl(l)))
      scan.range(U32.to_nat(d), Hub.find_match(needle(c), t, i), t, needle(c), i, len, fit)

def from.range(+t: T.Tree<U32>, +len: U32, +c: U32, +i: U32) ->
    InRange(Hub.find_from_tree(len, t, needle(c), i), len):
  from.range.checked(U32.is_lt(len, 1), U32.is_lt((len - 1 : U32), i), t, len, c, i, {==}, {==})
