import Base
import ./byte-literal-spelling-proof.bend as Offset
import ./capture-required-offset-proof.bend as Anchor
import ./utf8-aligned-proof.bend as Align
import ../bytes/append-proof.bend as Pack
import ../bytes/bytes.bend as Local
import ../bytes/canonical-model.bend as B
import ../bits/field-proof.bend as Field
import ../encoding/utf8-spec.bend as Utf8
import ../encoding/utf8-arithmetic-proof.bend as A
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Capacity<-limit: Nat> is Data:
  Capacity{word: N.le(limit, L.pow2(32n))}

def word(+limit: Nat, cap: Capacity<limit>) -> N.le(limit, L.pow2(32n)):
  Capacity{top} = cap
  top

# Read only as far as the first non-ASCII scalar. The scanner cannot cross
# that scalar's last UTF-8 byte, even if its instruction would accept it.
type Reads<-text: String, -tree: T.Tree<U32>, -i: U32, -base: U32> is Data:
  End{empty: {text == SNil{} : String}, position: {i == base : U32}}
  Ascii{c: U32, rest: String, text: {text == SCon{Chr{c}, rest} : String}, positive: N.le(1n, U32.to_nat(i)),
    byte: {Pack.peek(tree, (i - 1 : U32)) == c : U32}, tail: Reads<rest, tree, (i - 1 : U32), base>}
  Wide{c: U32, rest: String, text: {text == SCon{Chr{c}, rest} : String}, positive: N.le(1n, U32.to_nat(i)),
    byte: {U32.is_lt(Pack.peek(tree, (i - 1 : U32)), 128) == False{} : Bool}}

def snoc(+s: String, +c: U32) -> String:
  s ++ SCon{Chr{c}, SNil{}}

def Step(+whole: String, +p: String, +c: U32) -> Data:
  +i = Offset.offset(snoc(p, c))
  +Sigma<N.le(1n, U32.to_nat(i)), _ => +Sigma<{(i - 1 : U32) == Offset.offset(p) : U32}, _ =>
    {Pack.peek(Pack.from_string(whole), (i - 1 : U32)) == c : U32}>>

def step.pos(+i: U32, +j: U32, eq: {U32.to_nat(i) == 1n+U32.to_nat(j) : Nat}) -> N.le(1n, U32.to_nat(i)):
  %Equal.sym(Nat, U32.to_nat(i), 1n+U32.to_nat(j), eq) : N.le(1n, _)
  N.succ_le_succ(0n, U32.to_nat(j), N.zero_le(U32.to_nat(j)))

def step.prev(+i: U32, +j: U32, eq: {U32.to_nat(i) == 1n+U32.to_nat(j) : Nat}, +pos: N.le(1n, U32.to_nat(i))) -> {(i - 1 : U32) == j : U32}:
  +k = (i - 1 : U32)
  +m = U32.to_nat(k)
  +n = U32.to_nat(j)
  +s = A.prev.nat(i, k, {==}, A.u32.le(1, i, pos))
  L.u32_to_nat_inj(k, j, (
    %N.sub_zero(m) : {_ == n : Nat}
    %N.sub_zero(n) : {Nat.sub(m, 0n) == _ : Nat}
    Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), 1n+m, 1n+n, Equal.trans(Nat, 1n+m, U32.to_nat(i), 1n+n, s, eq))))

def step.raw(+p: String, +r: String, +c: U32, +limit: Nat, +top: Capacity<limit>,
    +cap: N.lt(Nat.add(String.length(p ++ SCon{Chr{c}, r}), 3n), limit), octet: {U32.is_lt(c, 256) == True{} : Bool}) ->
    Step(p ++ SCon{Chr{c}, r}, p, c):
  +rest : String = SCon{Chr{c}, r}
  +s = p ++ rest
  +q = snoc(p, c)
  +t = Pack.from_string(s)
  +a = Offset.offset(p)
  +i = Offset.offset(q)
  +len = Local.count(s, 0)
  +fit = Offset.payload(s, limit, cap)
  +a_nat = Offset.offset.nat(p, rest, limit, word(limit, top), fit)
  +size = Pack.canonical_length(s, limit, cap, word(limit, top))
  +live : N.lt(U32.to_nat(a), U32.to_nat(len)) = (
    %Equal.sym(Nat, U32.to_nat(a), String.length(p), a_nat) : N.lt(_, U32.to_nat(len))
    %Equal.sym(Nat, U32.to_nat(len), String.length(s), size) : N.lt(String.length(p), _)
    Anchor.in.payload(p, r, c))
  +inc = Pack.advance_snoc(p, c)
  +i_nat : {U32.to_nat(i) == 1n+U32.to_nat(a) : Nat} = (
    %Equal.sym(U32, i, (a + 1 : U32), inc) : {U32.to_nat(_) == 1n+U32.to_nat(a) : Nat}
    Offset.next(a, len, live))
  +pos = step.pos(i, a, i_nat)
  +prev = step.prev(i, a, i_nat, pos)
  +at : {Pack.peek(t, a) == c : U32} = (%Field.and_mask_small(c, 8, {==}, A.lt.nat(c, 256, octet)) : {Pack.peek(t, a) == _ : U32};
    Pack.canonical_at(p, r, c, limit, cap, word(limit, top)))
  (pos, (prev, (%Equal.sym(U32, (i - 1 : U32), a, prev) : {Pack.peek(t, _) == c : U32}; at)))

def step(+whole: String, +pre: String, +r: String, +c: U32, +limit: Nat, top: Capacity<limit>,
    cap: N.lt(Nat.add(String.length(whole), 3n), limit), octet: {U32.is_lt(c, 256) == True{} : Bool}, +split: {whole == pre ++ SCon{Chr{c}, r} : String}) ->
    Step(whole, pre, c):
  %Equal.sym(String, whole, pre ++ SCon{Chr{c}, r}, split) : Step(_, pre, c)
  step.raw(pre, r, c, limit, top, (%split : N.lt(Nat.add(String.length(_), 3n), limit); cap), octet)

def read.ascii.step(+whole: String, +pre: String, +c: U32, +acc: String, +base: U32, read: Step(whole, pre, c),
    reads: Reads<acc, Pack.from_string(whole), Offset.offset(pre), base>) -> Reads<SCon{Chr{c}, acc}, Pack.from_string(whole), Offset.offset(snoc(pre,c)), base>:
  (pos, (prev, byte)) = read
  +t = Pack.from_string(whole)
  +i = Offset.offset(snoc(pre, c))
  Ascii{c, acc, {==}, pos, byte,
    (%Equal.sym(U32, (i - 1 : U32), Offset.offset(pre), prev) : Reads<acc, t, _, base>; reads)}

def read.ascii(+whole: String, +pre: String, +r: String, +c: U32, +acc: String, +base: U32, +limit: Nat, top: Capacity<limit>,
    cap: N.lt(Nat.add(String.length(whole), 3n), limit), h: {U32.is_lt(c, 128) == True{} : Bool}, split: {whole == pre ++ SCon{Chr{c}, r} : String},
    reads: Reads<acc, Pack.from_string(whole), Offset.offset(pre), base>) -> Reads<SCon{Chr{c}, acc}, Pack.from_string(whole), Offset.offset(snoc(pre,c)), base>:
  +octet = A.le.under(c, 128, 256, A.lt.le(c, 128, h), {==})
  read.ascii.step(whole, pre, c, acc, base, step(whole, pre, r, c, limit, top, cap, octet, split), reads)

def wide.three(short: Bool, +c: U32, +tail: String) ->
    +Sigma<String, head => {Utf8.point.three(short, c, tail) == head ++ SCon{Chr{Utf8.digit(c, 0n)}, tail} : String}>:
  match short:
    case True{}:
      (SCon{Chr{(224 + U32.shrn(c, 12n) : U32)}, SCon{Chr{Utf8.digit(c, 6n)}, SNil{}}}, {==})
    case False{}:
      (SCon{Chr{(240 + U32.shrn(c, 18n) : U32)}, SCon{Chr{Utf8.digit(c, 12n)}, SCon{Chr{Utf8.digit(c, 6n)}, SNil{}}}}, {==})

def wide.two(short: Bool, +c: U32, +tail: String) ->
    +Sigma<String, head => {Utf8.point.two(short, c, tail) == head ++ SCon{Chr{Utf8.digit(c, 0n)}, tail} : String}>:
  match short:
    case True{}:
      (SCon{Chr{(192 + U32.shrn(c, 6n) : U32)}, SNil{}}, {==})
    case False{}:
      wide.three(U32.is_lt(c, 65536), c, tail)

def split.byte(+whole: String, +pre: String, +c: U32, +r: String, eq: {whole == snoc(pre, c) ++ r : String}) ->
    {whole == pre ++ SCon{Chr{c}, r} : String}:
  Equal.trans(String, whole, snoc(pre, c) ++ r, pre ++ SCon{Chr{c}, r}, eq, Pack.append_assoc(pre, SCon{Chr{c}, SNil{}}, r))

def read.wide.step(+whole: String, +pre: String, +c: U32, +acc: String, +base: U32, read: Step(whole, pre, Utf8.digit(c, 0n))) ->
    Reads<SCon{Chr{c}, acc}, Pack.from_string(whole), Offset.offset(snoc(pre, Utf8.digit(c, 0n))), base>:
  (pos, (_, byte)) = read
  +d = Utf8.digit(c, 0n)
  +i = Offset.offset(snoc(pre, d))
  +bound = B.and_left(U32.is_le(128, d), U32.is_le(d, 191), A.digit.ok(c))
  Wide{c, acc, {==}, pos, (%Equal.sym(U32, Pack.peek(Pack.from_string(whole), (i - 1 : U32)), d, byte) : {U32.is_lt(_, 128) == False{} : Bool};
    A.not.lt(d, 128, bound))}

def read.wide(+whole: String, +pre: String, +r: String, +c: U32, +acc: String, +base: U32, +limit: Nat,
    top: Capacity<limit>, cap: N.lt(Nat.add(String.length(whole), 3n), limit),
    split: {whole == (pre ++ Utf8.point(False{}, c, SNil{})) ++ r : String},
    parts: +Sigma<String, h => {Utf8.point(False{}, c, SNil{}) == snoc(h, Utf8.digit(c, 0n)) : String}>) ->
    Reads<SCon{Chr{c}, acc}, Pack.from_string(whole), Offset.offset(pre ++ Utf8.point(False{}, c, SNil{})), base>:
  (+head, eq) = parts
  +d = Utf8.digit(c, 0n)
  +p = pre ++ head
  +chunk = Utf8.point(False{}, c, SNil{})
  +new = pre ++ chunk
  +all = Equal.trans(String, snoc(p, d), pre ++ snoc(head, d), new,
    Pack.append_assoc(pre, head, SCon{Chr{d}, SNil{}}), Equal.cong(String, String, s => pre ++ s, snoc(head, d), chunk,
      Equal.sym(String, chunk, snoc(head, d), eq)))
  +le = B.and_right(U32.is_le(128, d), U32.is_le(d, 191), A.digit.ok(c))
  +octet = A.le.under(d, 191, 256, le, {==})
  %all : Reads<SCon{Chr{c}, acc}, Pack.from_string(whole), Offset.offset(_), base>
  read.wide.step(whole, p, c, acc, base, step(whole, p, r, d, limit, top, cap, octet, split.byte(whole, p, d, r,
    (%Equal.sym(String, snoc(p, d), new, all) : {whole == _ ++ r : String}; split))))

def extend(ascii: Bool, +whole: String, +pre: String, +r: String, +c: U32, +acc: String, +base: U32, +limit: Nat,
    top: Capacity<limit>, cap: N.lt(Nat.add(String.length(whole), 3n), limit),
    known: {U32.is_lt(c, 128) == ascii : Bool}, split: {whole == (pre ++ Utf8.point(ascii, c, SNil{})) ++ r : String},
    reads: Reads<acc, Pack.from_string(whole), Offset.offset(pre), base>) ->
    Reads<SCon{Chr{c}, acc}, Pack.from_string(whole), Offset.offset(pre ++ Utf8.point(ascii, c, SNil{})), base>:
  match ascii:
    case True{}:
      read.ascii(whole, pre, r, c, acc, base, limit, top, cap, known, split.byte(whole, pre, c, r, split), reads)
    case False{}:
      read.wide(whole, pre, r, c, acc, base, limit, top, cap, split, wide.two(U32.is_lt(c, 2048), c, SNil{}))

def split.chunk(+p: String, +c: U32, +s: String) ->
    {(p ++ Utf8.encode(SCon{Chr{c}, SNil{}})) ++ Utf8.encode(s) == p ++ Utf8.encode(SCon{Chr{c}, s}) : String}:
  +one : String = SCon{Chr{c}, SNil{}}
  +whole : String = SCon{Chr{c}, s}
  +enc = Utf8.encode(one)
  +t = Utf8.encode(s)
  +eq = Align.encode.split(whole, one, s, {==})
  %Equal.sym(String, Utf8.encode(whole), enc ++ t, eq) : {(p ++ enc) ++ t == p ++ _ : String}
  Pack.append_assoc(p, enc, t)

def collect(s: String, +whole: String, +pre: String, +r: String, +acc: String, +base: U32, +limit: Nat,
    +top: Capacity<limit>, +cap: N.lt(Nat.add(String.length(whole), 3n), limit),
    +eq: {whole == (pre ++ Utf8.encode(s)) ++ r : String}, ready: Reads<acc, Pack.from_string(whole), Offset.offset(pre), base>) ->
    Reads<String.reverse.go(s, acc), Pack.from_string(whole), Offset.offset(pre ++ Utf8.encode(s)), base>:
  match s:
    case SNil{}:
      %Equal.sym(String, pre ++ SNil{}, pre, Pack.append_nil(pre)) : Reads<acc, Pack.from_string(whole), Offset.offset(_), base>
      ready
    case SCon{Chr{+c}, +rest}:
      +chunk = Utf8.encode(SCon{Chr{c}, SNil{}})
      +tail = Utf8.encode(rest)
      +new = pre ++ chunk
      +chunk_eq = split.chunk(pre, c, rest)
      +split : {whole == (new ++ tail) ++ r : String} =
        (%Equal.sym(String, new ++ tail, pre ++ Utf8.encode(SCon{Chr{c}, rest}), chunk_eq) : {whole == _ ++ r : String}; eq)
      +next : {whole == new ++ (tail ++ r) : String} = Equal.trans(String, whole, (new ++ tail) ++ r, new ++ (tail ++ r), split,
        Pack.append_assoc(new, tail, r))
      %chunk_eq : Reads<String.reverse.go(rest, SCon{Chr{c}, acc}), Pack.from_string(whole), Offset.offset(_), base>
      collect(rest, whole, new, r, SCon{Chr{c}, acc}, base, limit, top, cap, split,
        extend(U32.is_lt(c, 128), whole, pre, tail ++ r, c, acc, base, limit, top, cap, {==}, next, ready))

def packed(+s: String, +whole: String, +pre: String, +r: String, +limit: Nat, top: Capacity<limit>,
    cap: N.lt(Nat.add(String.length(whole), 3n), limit), eq: {whole == (pre ++ Utf8.encode(s)) ++ r : String}) ->
    Reads<String.reverse(s), Pack.from_string(whole), Offset.offset(pre ++ Utf8.encode(s)), Offset.offset(pre)>:
  collect(s, whole, pre, r, SNil{}, Offset.offset(pre), limit, top, cap, eq, End{{==}, {==}})
