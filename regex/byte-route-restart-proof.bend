import Base
import ./regex.bend as R
import ./byte-boundary-partition-proof.bend as Partition
import ./capture-byte-required-proof.bend as Required
import ./utf8-input-proof.bend as Utf8
import ./utf8-aligned-proof.bend as Align
import ./byte-pike-run-proof.bend as Input
import ./byte-pike-idle-proof.bend as Idle
import ./dfa-byte-loop-proof.bend as Loop
import ./dfa-byte-skip-proof.bend as Skip
import ./dfa-byte-resume-proof.bend as Resume
import ./capture-dfa-saved-proof.bend as Saved
import ./capture-dfa-replay-proof.bend as Dfa
import ./pike-replay-proof.bend as Replay
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../encoding/encoding.bend as E
import ../encoding/utf8-spec.bend as S
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Split the consumed prefix at its last scalar to recover the preceding-char context.
type Last<-pre: String> is Data:
  Last{head: String, c: U32, eq: {pre == Idle.prefix(head, c) : String}}

def prepend(+c: U32, +t: String, last: Last<t>) -> Last<SCon{Chr{c}, t}>:
  Last{+h, +d, eq} = last
  Last{SCon{Chr{c}, h}, d, Equal.cong(String, String, s => SCon{Chr{c}, s}, t, Idle.prefix(h, d), eq)}

def last(+t: String, +c: U32) -> Last<SCon{Chr{c}, t}>:
  match t:
    case SNil{}:
      Last{SNil{}, c, {==}}
    case SCon{Chr{+d}, +s}:
      prepend(c, SCon{Chr{d}, s}, last(s, d))

type Start<-src: Input.Source, -e: Skip.Engine, -i: U32> is Data:
  Start{origin: Loop.Restart, pos: Skip.Place, at: Loop.StartAt(origin, src, e, pos), index: {i == Skip.index(pos) : U32}}

def after(+src: Input.Source, +e: Skip.Engine, +i: U32, +pre: String, +s: String, +q: U32,
    split: {Input.source.whole(src) == pre ++ s : String},
    word: {U32.to_nat(q) == String.length(pre) : Nat}, at: {i == Align.byte.pos(pre) : U32}, end: Last<pre>) -> Start<src, e, i>:
  Last{+h, +c, +eq} = end
  +p = Idle.prefix(h, c)
  +k = R.dk.of(Skip.word.boundaries(e), c)
  sp : {Input.source.whole(src) == p ++ s : String} = (
    %eq : {Input.source.whole(src) == _ ++ s : String}
    split)
  nq : {U32.to_nat(q) == String.length(p) : Nat} = (
    %eq : {U32.to_nat(q) == String.length(_) : Nat}
    word)
  ni : {i == Align.byte.pos(p) : U32} = (
    %eq : {i == Align.byte.pos(_) : U32}
    at)
  Start{Loop.After{c}, Skip.Place{s, q, i, k}, ((h, (sp, (nq, ni))), {==}), {==}}

def from.split(+src: Input.Source, +e: Skip.Engine, +i: U32, pre: String, +s: String, +limit: Nat,
    fit: N.le(limit, L.pow2(32n)), code: N.lt(String.length(Input.source.whole(src)), limit),
    +split: {Input.source.whole(src) == pre ++ s : String}, at: {i == Align.byte.pos(pre) : U32}) -> Start<src, e, i>:
  match pre:
    case SNil{}:
      Start{Loop.Begin{}, Skip.Place{s, 0, 0, 0},
        Equal.cong(String, Skip.Place, x => Skip.Place{x, 0, 0, 0}, s, Input.source.whole(src), Equal.sym(String, Input.source.whole(src), s, split)), at}
    case SCon{Chr{+c}, +t}:
      +p = {SCon{Chr{c}, t} : String}
      +n = String.length(p)
      within = Utf8.bound.prefix(p, s, limit, (%split : N.lt(String.length(_), limit); code))
      word = L.u32_to_from_nat(n, N.lt_of_lt_of_le(n, limit, L.pow2(32n), within, fit))
      after(src, e, i, p, s, U32.from_nat(n), split, word, at, last(t, c))

def use.aligned(+src: Input.Source, +e: Skip.Engine, +i: U32, +limit: Nat, fit: N.le(limit, L.pow2(32n)),
    code: N.lt(String.length(Input.source.whole(src)), limit), got: Partition.Aligned<Input.source.whole(src), i>) -> Start<src, e, i>:
  Partition.Aligned{pre, suffix, split, at} = got
  from.split(src, e, i, pre, suffix, limit, fit, code, split, at)

def buffer(+s: String) -> Bytes.Bytes:
  +enc = S.encode(s)
  Bytes.Bytes{Local.count(enc, 0), T.reify(U32, Packed.from_string(enc))}

def same.round(+whole: String, +i: U32, +limit: Nat, fit: N.le(limit, L.pow2(32n)),
    bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    fixed: {Required.round(buffer(whole), i) == (buffer(whole), Some{i}) : Bytes.Bytes & Maybe<&2, U32>}) ->
    Partition.Round(whole, i, i):
  -packed = buffer(whole)
  -out = Required.round(packed, i)
  +canon = Align.packed.source(whole, limit, fit, bound)
  Equal.trans(Bytes.Bytes & Maybe<&2, U32>, out, (packed, Some{i}), (E.utf8.encode(whole), Some{i}),
    fixed,
    Equal.cong(Bytes.Bytes, Bytes.Bytes & Maybe<&2, U32>, x => (x, Some{i}), packed, E.utf8.encode(whole),
      Equal.sym(Bytes.Bytes, E.utf8.encode(whole), packed, canon)))

def aligned(+src: Input.Source, +e: Skip.Engine, +i: U32, +limit: Nat, +fit: N.le(limit, L.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(S.encode(Input.source.whole(src))), 3n), limit),
    code: N.lt(String.length(Input.source.whole(src)), limit), valid: S.scalars(Input.source.whole(src)),
    in_range: N.lt(U32.to_nat(i), U32.to_nat(Local.count(S.encode(Input.source.whole(src)), 0))),
    fixed: {Required.round(buffer(Input.source.whole(src)), i) ==
      (buffer(Input.source.whole(src)), Some{i}) : Bytes.Bytes & Maybe<&2, U32>}) -> Start<src, e, i>:
  +s = Input.source.whole(src)
  +enc = S.encode(s)
  within : N.lt(U32.to_nat(i), String.length(enc)) = (%Packed.canonical_length(enc, limit, bound, fit) : N.lt(U32.to_nat(i), _); in_range)
  got = Partition.fixed(s, i, same.round(s, i, limit, fit, bound, fixed), Partition.rounded(s, i, limit, fit, bound, within, valid))
  use.aligned(src, e, i, limit, fit, code, got)

type Selection<-src: Input.Source, -e: Skip.Engine, -re: R.Regex, -out: Required.Answer(), -bound: U32> is Data:
  Whole{eq: {out == Required.run(re, buffer(Input.source.whole(src))) : Required.Answer()}}
  Suffix{index: U32, early: N.le(U32.to_nat(index), U32.to_nat(bound)), start: Start<src, e, index>,
    eq: {out == Required.at(re, buffer(Input.source.whole(src)), index) : Required.Answer()}}

def selected(+src: Input.Source, +e: Skip.Engine, +re: R.Regex, -out: Required.Answer(), +bound: U32,
    +limit: Nat, fit: N.le(limit, L.pow2(32n)), size: N.lt(Nat.add(String.length(S.encode(Input.source.whole(src))), 3n), limit),
    code: N.lt(String.length(Input.source.whole(src)), limit), valid: S.scalars(Input.source.whole(src)),
    got: Required.Checked<re, buffer(Input.source.whole(src)), out, bound>) -> Selection<src, e, re, out, bound>:
  match got:
    case Required.Whole{eq}:
      Whole{eq}
    case Required.At{+i, early, in_range, fixed, eq}:
      Suffix{i, early, aligned(src, e, i, limit, fit, size, code, valid, in_range, fixed), eq}

def bytes(+s: String) -> Nat:
  String.length(S.encode(s))

def first(s: String) -> U32:
  match s:
    case SNil{}:
      0
    case SCon{Chr{c}, _}:
      c

def cancel(base: Nat, +a: Nat, +b: Nat, le: N.le(Nat.add(base, a), Nat.add(base, b))) -> N.le(a, b):
  match base:
    case 0n:
      le
    case 1n+k:
      cancel(k, a, b, le)

def byte.tail(+a: String, +b: String, +c: U32, +d: U32, eq: {c == d : U32},
    le: N.le(bytes(SCon{Chr{c}, a}), bytes(SCon{Chr{d}, b}))) -> N.le(bytes(a), bytes(b)):
  +w = Partition.width(c)
  cancel(w, bytes(a), bytes(b),
    (%Partition.length.cons(c, a) : N.le(_, Nat.add(w, bytes(b)))
     %Equal.sym(U32, c, d, eq) : N.le(bytes(SCon{Chr{c}, a}), Nat.add(Partition.width(_), bytes(b)))
     %Partition.length.cons(d, b) : N.le(bytes(SCon{Chr{c}, a}), _)
     le))

# Both prefixes belong to the same text, so comparing their encoded lengths
# also orders their scalar coordinates.
def scalar.order(a: String, b: String, +s: String, +t: String, +same: {a ++ s == b ++ t : String},
    le: N.le(bytes(a), bytes(b))) -> N.le(String.length(a), String.length(b)):
  match a b:
    case SNil{} +q:
      N.zero_le(String.length(q))
    case SCon{Chr{+c}, +p} SNil{}:
      N.le_trans(1n+String.length(p), bytes(SCon{Chr{c}, p}), 0n, Align.length.lower(SCon{Chr{c}, p}), le)
    case SCon{Chr{+c}, +p} SCon{Chr{+d}, +q}:
      +x : String = SCon{Chr{c}, p ++ s}
      +y : String = SCon{Chr{d}, q ++ t}
      scalar.order(p, q, s, t, Equal.cong(String, String, k => R.str.drop(1n, k), x, y, same),
        byte.tail(p, q, c, d, Equal.cong(String, U32, first, x, y, same), le))

def byte.coord(+whole: String, +pre: String, +tail: String, +limit: Nat,
    fit: N.le(limit, L.pow2(32n)), bound: N.lt(Nat.add(bytes(whole), 3n), limit), split: {whole == pre ++ tail : String}) ->
    {U32.to_nat(Align.byte.pos(pre)) == bytes(pre) : Nat}:
  L.u32_to_from_nat(bytes(pre), N.lt_of_lt_of_le(bytes(pre), limit, L.pow2(32n), Align.bound.prefix(whole, pre, tail, limit, split, bound), fit))

def early(+whole: String, +a: String, +s: String, +b: String, +t: String, +limit: Nat,
    +fit: N.le(limit, L.pow2(32n)), +bound: N.lt(Nat.add(bytes(whole), 3n), limit),
    +here: {whole == a ++ s : String}, +there: {whole == b ++ t : String},
    le: N.le(U32.to_nat(Align.byte.pos(a)), U32.to_nat(Align.byte.pos(b)))) -> N.le(String.length(a), String.length(b)):
  scalar.order(a, b, s, t, Equal.trans(String, a ++ s, whole, b ++ t, Equal.sym(String, whole, a ++ s, here), there),
    (%byte.coord(whole, a, s, limit, fit, bound, here) : N.le(_, bytes(b))
     %byte.coord(whole, b, t, limit, fit, bound, there) : N.le(U32.to_nat(Align.byte.pos(a)), _)
     le))

def prev.snoc(h: String, +c: U32, +prev: Maybe<&2, Char>) ->
    {Replay.last(Idle.prefix(h, c), prev) == Some{Chr{c}} : Maybe<&2, Char>}:
  match h:
    case SNil{}:
      {==}
    case SCon{+d, +t}:
      prev.snoc(t, c, Some{d})

type Cursor<-src: Input.Source, -pos: Skip.Place, -origin: Loop.Restart> is Data:
  Cursor{pre: String, split: {Input.source.whole(src) == pre ++ Resume.text(pos) : String},
    scalar: {U32.to_nat(Resume.scalar(pos)) == String.length(pre) : Nat},
    byte: {Skip.index(pos) == Align.byte.pos(pre) : U32},
    prev: {Replay.last(pre, None{}) == Saved.previous(origin) : Maybe<&2, Char>}}

def cursor(origin: Loop.Restart, +src: Input.Source, +e: Skip.Engine, pos: Skip.Place,
    at: Loop.StartAt(origin, src, e, pos)) -> Cursor<src, pos, origin>:
  match origin:
    case Loop.Begin{}:
      %Equal.sym(Skip.Place, pos, Skip.Place{Input.source.whole(src), 0, 0, 0}, at) : Cursor<src, _, Loop.Begin{}>
      Cursor{SNil{}, {==}, {==}, {==}, {==}}
    case Loop.After{+c}:
      Skip.Place{+s, +q, +i, +k} = pos
      ((+h, (split, (scalar, byte))), _) = at
      Cursor{Idle.prefix(h, c), split, scalar, byte, prev.snoc(h, c, None{})}

def position(+src: Input.Source, +pos: Skip.Place, +origin: Loop.Restart, at: Cursor<src, pos, origin>) ->
    Input.At(Input.source.whole(src), Resume.text(pos), Resume.scalar(pos), Skip.index(pos)):
  Cursor{pre, split, scalar, byte, _} = at
  (pre, (split, (scalar, byte)))

def valid(+src: Input.Source, +pos: Skip.Place, +origin: Loop.Restart, at: Cursor<src, pos, origin>,
    all: S.scalars(Input.source.whole(src))) -> S.scalars(Resume.text(pos)):
  Cursor{+pre, +split, _, _, _} = at
  +s = Resume.text(pos)
  Dfa.suffix.valid(pre, s, (%split : S.scalars(_); all))

def inside(+src: Input.Source, +pos: Skip.Place, +origin: Loop.Restart, at: Cursor<src, pos, origin>) ->
    N.le(U32.to_nat(Resume.scalar(pos)), String.length(Input.source.whole(src))):
  Cursor{+pre, +split, scalar, _, _} = at
  +s = Input.source.whole(src)
  +tail = Resume.text(pos)
  +p = U32.to_nat(Resume.scalar(pos))
  +n = String.length(pre)
  +m = String.length(tail)
  %Equal.sym(Nat, p, n, scalar) : N.le(_, String.length(s))
  %Equal.sym(String, s, pre ++ tail, split) : N.le(n, String.length(_))
  %Equal.sym(Nat, String.length(pre ++ tail), Nat.add(n, m), Packed.length_append(pre, tail)) : N.le(n, _)
  N.le_add_right(n, m)

def before.root(+src: Input.Source, +pos: Skip.Place, +origin: Loop.Restart, +pre: String, +tail: String,
    +limit: Nat, fit: N.le(limit, L.pow2(32n)), bound: N.lt(Nat.add(bytes(Input.source.whole(src)), 3n), limit),
    root: {Input.source.whole(src) == pre ++ tail : String}, at: Cursor<src, pos, origin>,
    le: N.le(U32.to_nat(Skip.index(pos)), U32.to_nat(Align.byte.pos(pre)))) ->
    N.le(U32.to_nat(Resume.scalar(pos)), String.length(pre)):
  Cursor{+h, +split, scalar, byte, _} = at
  +q = U32.to_nat(Resume.scalar(pos))
  +i = Skip.index(pos)
  +j = U32.to_nat(Align.byte.pos(pre))
  %Equal.sym(Nat, q, String.length(h), scalar) : N.le(_, String.length(pre))
  early(Input.source.whole(src), h, Resume.text(pos), pre, tail, limit, fit, bound, split, root,
    (%byte : N.le(U32.to_nat(_), j); le))
