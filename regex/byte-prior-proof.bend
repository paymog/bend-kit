import Base
import ./regex.bend as R
import ./dfa-step-proof.bend as Dfa
import ./dfa-search-proof.bend as Search
import ./utf8-input-proof.bend as Utf8
import ../encoding/utf8-spec.bend as S
import ../bits/field-proof.bend as F
import ../bytes/append-proof.bend as Bytes
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as T
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-kit-bytes@0.3.3.3/bytes.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def upper(ok: Bool, +c: U32, +bound: U32, hi: {U32.is_le(128, c) == True{} : Bool},
    small: {U32.is_le(128, bound) == False{} : Bool}, e: {U32.is_le(c, bound) == ok : Bool}) -> {ok == False{} : Bool}:
  match ok:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, B.true_ne_false()(
        Equal.trans(Bool, True{}, U32.is_le(128, bound), False{},
          Equal.sym(Bool, U32.is_le(128, bound), True{}, Word.le.trans(128, c, bound, hi, e)), small)))
    case False{}:
      {==}

def upper.false(+c: U32, +bound: U32, hi: {U32.is_le(128, c) == True{} : Bool}, small: {U32.is_le(128, bound) == False{} : Bool}) ->
    {U32.is_le(c, bound) == False{} : Bool}:
  upper(U32.is_le(c, bound), c, bound, hi, small, {==})

def and.false(lhs: Bool) -> {(lhs && False{}) == False{} : Bool}:
  match lhs:
    case True{}:
      {==}
    case False{}:
      {==}

def wide.word(+c: U32, +hi: {U32.is_le(128, c) == True{} : Bool}) -> {R.is_word(c) == False{} : Bool}:
  +dig = U32.is_le(48, c)
  +up = U32.is_le(65, c)
  +lo = U32.is_le(97, c)
  %Equal.sym(Bool, U32.is_le(c, 57), False{}, upper.false(c, 57, hi, {==})) :
    {((dig && _) || (up && U32.is_le(c, 90)) || (lo && U32.is_le(c, 122)) || U32.is_eq(c, 95)) == False{} : Bool}
  %Equal.sym(Bool, U32.is_le(c, 90), False{}, upper.false(c, 90, hi, {==})) :
    {((dig && False{}) || (up && _) || (lo && U32.is_le(c, 122)) || U32.is_eq(c, 95)) == False{} : Bool}
  %Equal.sym(Bool, U32.is_le(c, 122), False{}, upper.false(c, 122, hi, {==})) :
    {((dig && False{}) || (up && False{}) || (lo && _) || U32.is_eq(c, 95)) == False{} : Bool}
  +over = Word.u32.lt(95, c, N.lt_of_lt_of_le(95n, 128n, U32.to_nat(c), {==}, Word.le.nat(128, c, hi)))
  %Equal.sym(Bool, U32.is_eq(c, 95), False{}, Word.ne.gt(c, 95, over)) :
    {((dig && False{}) || (up && False{}) || (lo && False{}) || _) == False{} : Bool}
  %Equal.sym(Bool, dig && False{}, False{}, and.false(dig)) :
    {(_ || (up && False{}) || (lo && False{}) || False{}) == False{} : Bool}
  %Equal.sym(Bool, up && False{}, False{}, and.false(up)) :
    {(False{} || _ || (lo && False{}) || False{}) == False{} : Bool}
  %Equal.sym(Bool, lo && False{}, False{}, and.false(lo)) :
    {(False{} || False{} || _ || False{}) == False{} : Bool}
  {==}

def prev.raw(+t: T.Tree<U32>, +k: U32) -> U32:
  Bytes.peek(t, (k - 1 : U32))

def prev.char(zero: Bool, +b: U32) -> Maybe<&2, Char>:
  match zero:
    case True{}:
      None{}
    case False{}:
      Some{Chr{Bool.pick(U32, U32.is_lt(b, 128), b, 65533)}}

def prev.at(zero: Bool, +t: T.Tree<U32>, +k: U32) ->
    {R.prev.if(zero, T.reify(U32, t), k) == (T.reify(U32, t), prev.char(zero, prev.raw(t, k))) : Array<U32> & Maybe<&2, Char>}:
  match zero:
    case True{}:
      {==}
    case False{}:
      +i = (k - 1 : U32)
      %Equal.sym(Array<U32> & U32, Packed.peek(T.reify(U32, t), i), (T.reify(U32, t), Bytes.peek(t, i)), Hub.peek(t, i)) :
        {R.prev.byte(_) == (T.reify(U32, t), prev.char(False{}, prev.raw(t, k))) : Array<U32> & Maybe<&2, Char>}
      {==}

def previous(+t: T.Tree<U32>, +k: U32) ->
    {R.prev.at(T.reify(U32, t), k) == (T.reify(U32, t), prev.char(U32.is_eq(k, 0), prev.raw(t, k))) : Array<U32> & Maybe<&2, Char>}:
  prev.at(U32.is_eq(k, 0), t, k)

def context.ascii(+c: U32, small: {U32.is_lt(c, 128) == True{} : Bool}) ->
    Dfa.context(prev.char(False{}, c), Some{Chr{c}}):
  %Equal.sym(Bool, U32.is_lt(c, 128), True{}, small) :
    Dfa.context(Some{Chr{Bool.pick(U32, _, c, 65533)}}, Some{Chr{c}})
  ({==}, {==})

def context.wide(+b: U32, +c: U32, bw: {U32.is_le(128, b) == True{} : Bool}, cw: {U32.is_le(128, c) == True{} : Bool}) ->
    Dfa.context(prev.char(False{}, b), Some{Chr{c}}):
  %Equal.sym(Bool, U32.is_lt(b, 128), False{}, Word.not.lt(b, 128, bw)) :
    Dfa.context(Some{Chr{Bool.pick(U32, _, b, 65533)}}, Some{Chr{c}})
  ({==}, Equal.sym(Bool, R.is_word(c), False{}, wide.word(c, cw)))

def seed.context(skip: Bool, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +i: U32,
    +p: Maybe<&2, Char>, +q: Maybe<&2, Char>, +next: Maybe<&2, Char>, eq: Dfa.context(p, q)) ->
    {R.run.seed(skip, Nil{}, None{}, prog, fuel, init, i, p, next) ==
      R.run.seed(skip, Nil{}, None{}, prog, fuel, init, i, q, next) : R.Vm}:
  match skip:
    case True{}:
      {==}
    case False{}:
      +cl = {R.Cl{[R.Th{0, init}], R.TTip{}, Nil{}} : R.Cl}
      Equal.cong(List<&2, R.Th>, R.Vm, xs => R.Vm{xs, None{}}, R.close(fuel, prog, i, p, next, cl),
        R.close(fuel, prog, i, q, next, cl), Search.close.context(fuel, prog, i, p, q, next, cl, eq))

# A byte restart uses the same fresh closure as a scalar restart whenever the
# previous characters agree on beginning-of-text and ASCII word membership.
def seed(+t: T.Tree<U32>, +i: U32, +d: R.Dc, +prev: Maybe<&2, Char>, +prog: R.Trie<R.Inst>,
    +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    eq: Dfa.context(prev.char(U32.is_eq(i, 0), prev.raw(t, i)), prev)) ->
    {R.rb.seed((T.reify(U32, t), d), i, prog, fuel, init, start) == R.Rb{T.reify(U32, t), i, d,
      R.run.close(R.Sc{Nil{}, None{}, False{}}, prog, fuel, init, start, i, prev, R.Dc.char(d))} : R.Rb}:
  -a = T.reify(U32, t)
  +p = prev.char(U32.is_eq(i, 0), prev.raw(t, i))
  +n = R.Dc.char(d)
  +sc = {R.Sc{Nil{}, None{}, False{}} : R.Sc}
  %Equal.sym(Array<U32> & Maybe<&2, Char>, R.prev.at(a, i), (a, p), previous(t, i)) :
    {R.rb.seed.at(_, i, d, prog, fuel, init, start) == R.Rb{a, i, d, R.run.close(sc, prog, fuel, init, start, i, prev, n)} : R.Rb}
  Equal.cong(R.Vm, R.Rb, st => R.Rb{a, i, d, st}, R.run.close(sc, prog, fuel, init, start, i, p, n),
    R.run.close(sc, prog, fuel, init, start, i, prev, n), seed.context(R.seed.skip(Nil{}, None{}, start, n), prog, fuel, init, i, p, prev, n, eq))

def octet(+t: T.Tree<U32>, +pos: U32, +b: U32, +tail: String, small: {U32.is_lt(b, 256) == True{} : Bool},
    reads: Bytes.Reads(Bytes.mask(SCon{Chr{b}, tail}), t, pos)) -> {Bytes.peek(t, pos) == b : U32}:
  (head, _) = reads
  Equal.trans(U32, Bytes.peek(t, pos), Packed.b8(b), b, head, F.and_mask_small(b, 8, {==}, Word.lt.nat(b, 256, small)))

def previous.index(+k: U32, +before: Nat, +full: {U32.to_nat(k) == 1n+before : Nat}) ->
    {U32.is_eq(k, 0) == False{} : Bool} & {U32.to_nat((k - 1 : U32)) == before : Nat}:
  +rev = Equal.sym(Nat, U32.to_nat(k), 1n+before, full)
  +pos : N.le(1n, U32.to_nat(k)) = (%rev : N.le(1n, _); N.zero_le(before))
  +lt : N.lt(0n, U32.to_nat(k)) = (%rev : N.lt(0n, _); {==})
  +j = (k - 1 : U32)
  +eq = Word.prev.nat(k, j, {==}, Word.u32.le(1, k, pos))
  (Word.ne.gt(k, 0, Word.u32.lt(0, k, lt)),
    N.succ_inj(U32.to_nat(j), before, Equal.trans(Nat, 1n+U32.to_nat(j), U32.to_nat(k), 1n+before, eq, full)))

def packed.last.at(+pre: String, +b: U32, +tail: String, +k: U32, +limit: Nat, +fit: N.le(limit, L.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(pre ++ SCon{Chr{b}, tail}), 3n), limit),
    small: {U32.is_lt(b, 256) == True{} : Bool},
    index: {U32.is_eq(k, 0) == False{} : Bool} & {U32.to_nat((k - 1 : U32)) == String.length(pre) : Nat}) ->
    {U32.is_eq(k, 0) == False{} : Bool} &
    {prev.raw(Bytes.from_string(pre ++ SCon{Chr{b}, tail}), k) == b : U32}:
  (zero, last) = index
  +s = {SCon{Chr{b}, tail} : String}
  +p = String.length(pre)
  +i = Bytes.advance(p, 0)
  +j = (k - 1 : U32)
  +len = String.length(pre ++ s)
  +short = N.lt_of_le_of_lt(len, Nat.add(len, 3n), limit, N.le_add_right(len, 3n), bound)
  +pos = Utf8.cursor.nat(p, limit, fit, Utf8.bound.prefix(pre, s, limit, short))
  +eq = L.u32_to_nat_inj(j, i, Equal.trans(Nat, U32.to_nat(j), p, U32.to_nat(i), last, Equal.sym(Nat, U32.to_nat(i), p, pos)))
  +t = Bytes.from_string(pre ++ s)
  head = octet(t, i, b, tail, small, Bytes.canonical_reads(s, pre, limit, bound, fit))
  (zero, (%Equal.sym(U32, j, i, eq) : {Bytes.peek(t, _) == b : U32}; head))

def packed.last(+pre: String, +b: U32, +tail: String, +k: U32, +limit: Nat, fit: N.le(limit, L.pow2(32n)),
    bound: N.lt(Nat.add(String.length(pre ++ SCon{Chr{b}, tail}), 3n), limit),
    full: {U32.to_nat(k) == 1n+String.length(pre) : Nat}, small: {U32.is_lt(b, 256) == True{} : Bool}) ->
    {U32.is_eq(k, 0) == False{} : Bool} &
    {prev.raw(Bytes.from_string(pre ++ SCon{Chr{b}, tail}), k) == b : U32}:
  packed.last.at(pre, b, tail, k, limit, fit, bound, small, previous.index(k, String.length(pre), full))

def Split(+c: U32, +encoded: String) -> Type:
  &pre: String -> &b: U32 -> {encoded == pre ++ SCon{Chr{b}, SNil{}} : String} &
    {U32.is_lt(b, 256) == True{} : Bool} & Dfa.context(prev.char(False{}, b), Some{Chr{c}})

def split.wide(+c: U32, +pre: String, +encoded: String, wide: {U32.is_le(128, c) == True{} : Bool},
    written: {encoded == pre ++ SCon{Chr{S.digit(c, 0n)}, SNil{}} : String}) -> Split(c, encoded):
  +b = S.digit(c, 0n)
  +bounds = Word.digit.ok(c)
  (pre, (b, (written, (Word.le.under(b, 191, 256, B.eq_true_of_and_right(U32.is_le(128, b), U32.is_le(b, 191), bounds), {==}),
    context.wide(b, c, B.eq_true_of_and_left(U32.is_le(128, b), U32.is_le(b, 191), bounds), wide)))))

def split.three(small: Bool, +c: U32, wide: {U32.is_le(128, c) == True{} : Bool}) -> Split(c, S.point.three(small, c, SNil{})):
  match small:
    case True{}:
      split.wide(c, SCon{Chr{(224 + U32.shrn(c, 12n) : U32)}, SCon{Chr{S.digit(c, 6n)}, SNil{}}}, S.three(c, SNil{}), wide, {==})
    case False{}:
      split.wide(c, SCon{Chr{(240 + U32.shrn(c, 18n) : U32)}, SCon{Chr{S.digit(c, 12n)}, SCon{Chr{S.digit(c, 6n)}, SNil{}}}}, S.four(c, SNil{}), wide, {==})

def split.two(small: Bool, +c: U32, wide: {U32.is_le(128, c) == True{} : Bool}) -> Split(c, S.point.two(small, c, SNil{})):
  match small:
    case True{}:
      split.wide(c, SCon{Chr{(192 + U32.shrn(c, 6n) : U32)}, SNil{}}, S.two(c, SNil{}), wide, {==})
    case False{}:
      split.three(U32.is_lt(c, 65536), c, wide)

def split(ascii: Bool, +c: U32, +eq: {U32.is_lt(c, 128) == ascii : Bool}) -> Split(c, S.point(ascii, c, SNil{})):
  match ascii:
    case True{}:
      (SNil{}, (c, ({==}, (Word.u32.lt(c, 256, N.lt_trans(U32.to_nat(c), 128n, 256n, Word.lt.nat(c, 128, eq), {==})), context.ascii(c, eq)))))
    case False{}:
      split.two(U32.is_lt(c, 2048), c, Word.not.lt.le(c, 128, eq))

def context.read(+t: T.Tree<U32>, +k: U32, +b: U32, +c: U32,
    read: {U32.is_eq(k, 0) == False{} : Bool} & {prev.raw(t, k) == b : U32},
    ctx: Dfa.context(prev.char(False{}, b), Some{Chr{c}})) ->
    Dfa.context(prev.char(U32.is_eq(k, 0), prev.raw(t, k)), Some{Chr{c}}):
  (zero, raw) = read
  %Equal.sym(Bool, U32.is_eq(k, 0), False{}, zero) : Dfa.context(prev.char(_, prev.raw(t, k)), Some{Chr{c}})
  %Equal.sym(U32, prev.raw(t, k), b, raw) : Dfa.context(prev.char(False{}, _), Some{Chr{c}})
  ctx

def prefix.octets(+pre: String, +head: String, +c: U32, +b: U32,
    parts: {S.encode(SCon{Chr{c}, SNil{}}) == head ++ SCon{Chr{b}, SNil{}} : String}) ->
    {S.encode(pre ++ SCon{Chr{c}, SNil{}}) == (S.encode(pre) ++ head) ++ SCon{Chr{b}, SNil{}} : String}:
  +ascii = {SCon{Chr{b}, SNil{}} : String}
  +enc = S.encode(pre)
  %Equal.sym(String, S.encode(pre ++ SCon{Chr{c}, SNil{}}), enc ++ S.encode(SCon{Chr{c}, SNil{}}), Utf8.encode.append(pre, SCon{Chr{c}, SNil{}})) :
    {_ == (enc ++ head) ++ ascii : String}
  %Equal.sym(String, S.encode(SCon{Chr{c}, SNil{}}), head ++ ascii, parts) :
    {enc ++ _ == (enc ++ head) ++ ascii : String}
  Equal.sym(String, (enc ++ head) ++ ascii, enc ++ (head ++ ascii), Bytes.append_assoc(enc, head, ascii))

def prefix.length(+pre: String, +b: U32) -> {String.length(pre ++ SCon{Chr{b}, SNil{}}) == 1n+String.length(pre) : Nat}:
  +len = String.length(pre)
  %Equal.sym(Nat, String.length(pre ++ SCon{Chr{b}, SNil{}}), Nat.add(len, 1n), Bytes.length_append(pre, SCon{Chr{b}, SNil{}})) :
    {_ == 1n+len : Nat}
  %Equal.sym(Nat, Nat.add(len, 1n), 1n+Nat.add(len, 0n), N.add_succ(len, 0n)) : {_ == 1n+len : Nat}
  Equal.cong(Nat, Nat, x => 1n+x, Nat.add(len, 0n), len, N.add_zero(len))

def context.join(+prefix: String, +tail: String, +octets: String, +k: U32, +c: U32, +b: U32, +limit: Nat,
    fit: N.le(limit, L.pow2(32n)), +bound: N.lt(Nat.add(String.length(octets), 3n), limit),
    +whole: {octets == prefix ++ SCon{Chr{b}, tail} : String},
    at: {U32.to_nat(k) == 1n+String.length(prefix) : Nat}, small: {U32.is_lt(b, 256) == True{} : Bool},
    ctx: Dfa.context(prev.char(False{}, b), Some{Chr{c}})) ->
    Dfa.context(prev.char(U32.is_eq(k, 0), prev.raw(Bytes.from_string(octets), k)), Some{Chr{c}}):
  +written = prefix ++ SCon{Chr{b}, tail}
  %Equal.sym(String, octets, written, whole) :
    Dfa.context(prev.char(U32.is_eq(k, 0), prev.raw(Bytes.from_string(_), k)), Some{Chr{c}})
  context.read(Bytes.from_string(written), k, b, c, packed.last(prefix, b, tail, k, limit, fit, Utf8.bound.transport(octets, written, limit, whole, bound), at, small), ctx)

def context.split(+pre: String, +c: U32, +tail: String, +whole: String, +limit: Nat, +fit: N.le(limit, L.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    +text: {whole == (pre ++ SCon{Chr{c}, SNil{}}) ++ tail : String}, shape: Split(c, S.encode(SCon{Chr{c}, SNil{}}))) ->
    Dfa.context(prev.char(U32.is_eq(U32.from_nat(String.length(S.encode(pre ++ SCon{Chr{c}, SNil{}}))), 0),
      prev.raw(Bytes.from_string(S.encode(whole)), U32.from_nat(String.length(S.encode(pre ++ SCon{Chr{c}, SNil{}}))))), Some{Chr{c}}):
  (+h, (+b, (parts, (small, ctx)))) = shape
  +prefix = pre ++ SCon{Chr{c}, SNil{}}
  +bytes = S.encode(prefix)
  +last = S.encode(pre) ++ h
  +rest = S.encode(tail)
  +octets = S.encode(whole)
  +k = U32.from_nat(String.length(bytes))
  +one = {SCon{Chr{b}, SNil{}} : String}
  +eq_prefix = prefix.octets(pre, h, c, b, parts)
  +enc = Equal.trans(String, octets, S.encode(prefix ++ tail), bytes ++ rest,
    Equal.cong(String, String, S.encode, whole, prefix ++ tail, text), Utf8.encode.append(prefix, tail))
  +lim = N.lt_of_le_of_lt(String.length(octets), Nat.add(String.length(octets), 3n), limit, N.le_add_right(String.length(octets), 3n), bound)
  +splitlim : N.lt(String.length(bytes ++ rest), limit) = (%enc : N.lt(String.length(_), limit); lim)
  +bl = Utf8.bound.prefix(bytes, rest, limit, splitlim)
  +size = L.u32_to_from_nat(String.length(bytes), N.lt_of_lt_of_le(String.length(bytes), limit, L.pow2(32n), bl, fit))
  +at = Equal.trans(Nat, U32.to_nat(k), String.length(bytes), 1n+String.length(last), size,
    (%Equal.sym(String, bytes, last ++ one, eq_prefix) : {String.length(_) == 1n+String.length(last) : Nat}; prefix.length(last, b)))
  +split : {octets == last ++ SCon{Chr{b}, rest} : String} = (
    %Equal.sym(String, octets, bytes ++ rest, enc) : {_ == last ++ SCon{Chr{b}, rest} : String}
    %Equal.sym(String, bytes, last ++ one, eq_prefix) : {_ ++ rest == last ++ SCon{Chr{b}, rest} : String}
    Bytes.append_assoc(last, one, rest))
  context.join(last, rest, octets, k, c, b, limit, fit, bound, split, at, small, ctx)

# The previous byte at any represented UTF-8 scalar boundary is enough to
# recover exactly the two observations used by the shipped assertions.
def context.encoded(+pre: String, +c: U32, +tail: String, +whole: String, +limit: Nat, fit: N.le(limit, L.pow2(32n)),
    bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    text: {whole == (pre ++ SCon{Chr{c}, SNil{}}) ++ tail : String}) ->
    Dfa.context(prev.char(U32.is_eq(U32.from_nat(String.length(S.encode(pre ++ SCon{Chr{c}, SNil{}}))), 0),
      prev.raw(Bytes.from_string(S.encode(whole)), U32.from_nat(String.length(S.encode(pre ++ SCon{Chr{c}, SNil{}}))))), Some{Chr{c}}):
  context.split(pre, c, tail, whole, limit, fit, bound, text, split(U32.is_lt(c, 128), c, {==}))

def seed.encoded(+pre: String, +c: U32, +tail: String, +whole: String, +limit: Nat, fit: N.le(limit, L.pow2(32n)),
    bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    text: {whole == (pre ++ SCon{Chr{c}, SNil{}}) ++ tail : String}, +d: R.Dc, +prog: R.Trie<R.Inst>,
    +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    {R.rb.seed((T.reify(U32, Bytes.from_string(S.encode(whole))), d), U32.from_nat(String.length(S.encode(pre ++ SCon{Chr{c}, SNil{}}))), prog, fuel, init, start) ==
      R.Rb{T.reify(U32, Bytes.from_string(S.encode(whole))), U32.from_nat(String.length(S.encode(pre ++ SCon{Chr{c}, SNil{}}))), d,
        R.run.close(R.Sc{Nil{}, None{}, False{}}, prog, fuel, init, start, U32.from_nat(String.length(S.encode(pre ++ SCon{Chr{c}, SNil{}}))),
          Some{Chr{c}}, R.Dc.char(d))} : R.Rb}:
  seed(Bytes.from_string(S.encode(whole)), U32.from_nat(String.length(S.encode(pre ++ SCon{Chr{c}, SNil{}}))),
    d, Some{Chr{c}}, prog, fuel, init, start, context.encoded(pre, c, tail, whole, limit, fit, bound, text))
