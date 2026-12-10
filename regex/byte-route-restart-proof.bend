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
