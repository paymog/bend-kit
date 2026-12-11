import Base
import ./regex.bend as R
import ./capture-byte-scalar-proof.bend as Byte
import ./capture-byte-entry-proof.bend as Entry
import ./capture-byte-required-proof.bend as Required
import ./capture-str-route-agreement-proof.bend as Text
import ./capture-str-restart-proof.bend as Slots
import ./capture-proof.bend as Cap
import ./capture-dfa-advance-proof.bend as A
import ./capture-str-witness-proof.bend as Limit
import ./capture-str-literal-proof.bend as Size
import ./capture-dfa-replay-proof.bend as Dfa
import ./capture-dfa-saved-proof.bend as Saved
import ./dfa-byte-loop-proof.bend as Loop
import ./dfa-byte-skip-proof.bend as Place
import ./dfa-byte-resume-proof.bend as Resume
import ./dfa-byte-idle-round-proof.bend as Shift
import ./byte-pike-run-proof.bend as Input
import ./byte-route-restart-proof.bend as Route
import ./pike-first-root-proof.bend as First
import ./pike-root-restart-proof.bend as Root
import ./dfa-plain-trace-proof.bend as Plain
import ./closure-coverage-proof.bend as C
import ./utf8-aligned-proof.bend as Align
import ./byte-literal-range-proof.bend as LiteralRange
import ./literal-need-shape-proof.bend as NeedShape
import ./byte-reverse-compile-proof.bend as Reverse
import ./capture-byte-reverse-witness-proof.bend as RequiredWitness
import ./capture-byte-witness-proof.bend as LiteralWitness
import ./byte-reverse-reads-proof.bend as Read
import ./byte-literal-route-proof.bend as LiteralRoute
import ./byte-literal-spelling-proof.bend as Offset
import ./literal-candidate-proof.bend as Need
import ./pike-required-witness-proof.bend as RequiredAst
import ./pike-literal-witness-proof.bend as LiteralAst
import ./pike-ast-compiled-proof.bend as Compile
import ./pike-ast-invert-proof.bend as Invert
import ./pike-path-proof.bend as P
import ./pike-path-forward-proof.bend as F
import ./pike-replay-proof.bend as Replay
import ./emit-width-proof.bend as W
import ./ast-required-end-proof.bend as End
import ../bytes/append-proof.bend as Pack
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as T
import ../encoding/encoding.bend as E
import ../encoding/utf8-spec.bend as S
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Ready<-s: String, -re: R.Regex, -pat: String, -limit: Nat> is Data:
  Prepared{lim31: Nat, word: Limit.Limit<limit>, bytes: N.lt(Nat.add(Route.bytes(s), 3n), limit), valid: S.scalars(s),
    checked: Dfa.Ready(Input.source(s, limit), re, pat, lim31)}

def fit(+limit: Nat, room: Limit.Limit<limit>) -> N.le(limit, L.pow2(32n)):
  Size.limit.le(limit, L.pow2(32n), Limit.word(limit, room))

def env(re: R.Regex) -> Place.Engine:
  R.Regex{+prog, +fuel, _, _, lead, _, asc, plain, _, _, _, _, _} = re
  Place.Engine{prog, fuel, Bool.not(plain), R.asc.or(asc), R.lead.sets(lead)}

def start(+src: Input.Source, re: R.Regex, +pos: Place.Place, +origin: Loop.Restart,
    got: Loop.StartAt(origin, src, env(re), pos)) -> Loop.StartAt(origin, src, Shift.scan.env(Dfa.from.env(src, re, pos)), pos):
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  got

def from.raw(+s: String, re: R.Regex, +pos: Place.Place, +limit: Nat) ->
    {Required.from(re, E.utf8.encode(s), Place.index(pos)) == Entry.encoded.actual(Input.source(s, limit), re, pos, Slots.init(re)) : Required.Answer()}:
  R.Regex{+prog, +fuel, +slots, +seed, +lead, _, +asc, +plain, _, _, _, _, _} = re
  +i = Place.index(pos)
  +init = Entry.empty.slots(slots)
  Equal.cong(List<&2, Maybe<&2, U32>>, Required.Answer(),
    x => R.exec.bytes.from(E.utf8.encode(s), i, plain, prog, fuel, x, seed, asc, lead, False{}, slots),
    init, Cap.offsets(s, init), Equal.sym(List<&2, Maybe<&2, U32>>, Cap.offsets(s, init), init, Entry.empty.offsets(slots, s)))

def from(+s: String, +n: R.Node, +g: U32, +pat: String, +pos: Place.Place, +origin: Loop.Restart, +limit: Nat,
    setup: Ready<s, R.build(n, g), pat, limit>, +at: Loop.StartAt(origin, Input.source(s, limit), env(R.build(n, g)), pos)) ->
    {Required.from(R.build(n, g), E.utf8.encode(s), Place.index(pos)) ==
      Byte.mapped(Input.source(s, limit), Byte.rooted(n, g, Resume.text(pos), Resume.scalar(pos), Saved.previous(origin))) : Required.Answer()}:
  Prepared{+lim31, +word, +bytes, valid, checked} = setup
  +src = Input.source(s, limit)
  +r = R.build(n, g)
  +cursor = Route.cursor(origin, src, env(r), pos, at)
  Equal.trans(Required.Answer(), Required.from(r, E.utf8.encode(s), Place.index(pos)), Entry.encoded.actual(src, r, pos, Slots.init(r)),
    Byte.mapped(src, Byte.rooted(n, g, Resume.text(pos), Resume.scalar(pos), Saved.previous(origin))), from.raw(s, r, pos, limit),
    Byte.from(src, n, g, pat, pos, origin, lim31, limit, word, checked, Input.source.bound(s, limit, fit(limit, word), bytes),
      Route.position(src, pos, origin, cursor), Route.valid(src, pos, origin, cursor, valid), start(src, r, pos, origin, at)))

def direct(+s: String, +n: R.Node, +g: U32, +pat: String, +pos: Place.Place, +origin: Loop.Restart, +limit: Nat,
    setup: Ready<s, R.build(n, g), pat, limit>, at: Loop.StartAt(origin, Input.source(s, limit), env(R.build(n, g)), pos)) ->
    {Required.at(R.build(n, g), E.utf8.encode(s), Place.index(pos)) ==
      Byte.mapped(Input.source(s, limit), Byte.rooted(n, g, Resume.text(pos), Resume.scalar(pos), Saved.previous(origin))) : Required.Answer()}:
  Prepared{+lim31, word, bytes, _, checked} = setup
  +src = Input.source(s, limit)
  Byte.direct(src, n, g, pos, origin, pat, lim31, Input.source.bound(s, limit, fit(limit, word), bytes), checked, start(src, R.build(n, g), pos, origin, at))

def whole.raw(+s: String, re: R.Regex, +limit: Nat) ->
    {Required.run(re, E.utf8.encode(s)) == Entry.run.actual(Input.source(s, limit), re) : Required.Answer()}:
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  {==}

def whole(+s: String, +n: R.Node, +g: U32, +pat: String, +limit: Nat, setup: Ready<s, R.build(n, g), pat, limit>) ->
    {Required.run(R.build(n, g), E.utf8.encode(s)) == Byte.mapped(Input.source(s, limit), Text.answer(n, g, s)) : Required.Answer()}:
  Prepared{+lim31, +word, bytes, valid, checked} = setup
  +src = Input.source(s, limit)
  +r = R.build(n, g)
  +i = Slots.init(r)
  +pos : Place.Place = Place.Place{s, 0, 0, 0}
  -want = Byte.mapped(src, Text.answer(n, g, s))
  Equal.trans(Required.Answer(), Required.run(r, E.utf8.encode(s)), Entry.run.actual(src, r), want, whole.raw(s, r, limit),
    Equal.trans(Required.Answer(), Entry.run.actual(src, r), Entry.encoded.actual(src, r, pos, i), want,
      Entry.run.agrees(src, r), Byte.from.replay(src, n, g, pos, Loop.Begin{}, Input.source.bound(s, limit, fit(limit, word), bytes),
        Entry.begin(src, r, pat, i, lim31, limit, Limit.word(limit, word), valid, checked))))

type Cutoff<-s: String, -i: U32, -j: Nat> is Data:
  AtRoot{pre: String, tail: String, split: {s == pre ++ tail : String}, count: {String.length(pre) == j : Nat},
    early: N.le(U32.to_nat(i), U32.to_nat(Align.byte.pos(pre)))}
  AtEnd{count: {1n+String.length(s) == j : Nat}}

def cutoff(+s: String, +pos: Place.Place, +origin: Loop.Restart, +j: Nat, +limit: Nat, room: Limit.Limit<limit>,
    bound: N.lt(Nat.add(Route.bytes(s), 3n), limit), at: Route.Cursor<Input.source(s, limit), pos, origin>, cut: Cutoff<s, Place.index(pos), j>) ->
    N.le(U32.to_nat(Resume.scalar(pos)), j):
  match cut:
    case AtEnd{count}:
      +p = U32.to_nat(Resume.scalar(pos))
      %count : N.le(p, _)
      N.le_trans(p, String.length(s), 1n+String.length(s), Route.inside(Input.source(s, limit), pos, origin, at), N.le_succ(String.length(s)))
    case AtRoot{+pre, +tail, split, count, early}:
      %count : N.le(U32.to_nat(Resume.scalar(pos)), _)
      Route.before.root(Input.source(s, limit), pos, origin, pre, tail, limit, fit(limit, room), bound, split, at, early)

def aligned(+s: String, +n: R.Node, +g: U32, +pat: String, +pos: Place.Place, +origin: Loop.Restart, +limit: Nat,
    +j: Nat, setup: Ready<s, R.build(n, g), pat, limit>, +code: C.Bounded<Plain.insts(n)>,
    +cursor: Route.Cursor<Input.source(s, limit), pos, origin>, cut: Cutoff<s, Place.index(pos), j>, dead: First.Dead(j, s, Plain.insts(n), None{}, code)) ->
    {Byte.mapped(Input.source(s, limit), Byte.rooted(n, g, Resume.text(pos), Resume.scalar(pos), Saved.previous(origin))) ==
      Byte.mapped(Input.source(s, limit), Text.answer(n, g, s)) : Required.Answer()}:
  Prepared{_, +word, +bytes, _, _} = setup
  +src = Input.source(s, limit)
  +out = Byte.rooted(n, g, Resume.text(pos), Resume.scalar(pos), Saved.previous(origin))
  +base = Text.answer(n, g, s)
  Equal.cong(A.Answer(), Required.Answer(), answer => Byte.mapped(src, answer), out, base,
    Equal.sym(A.Answer(), base, out,
      Byte.at.cursor(src, n, g, pos, origin, limit, word, Align.bound.code(s, limit, bytes), j, code, cursor,
        cutoff(s, pos, origin, j, limit, word, bytes, cursor, cut), dead)))

def answer(+s: String, +n: R.Node, +g: U32, +limit: Nat) -> Required.Answer():
  Byte.mapped(Input.source(s, limit), Text.answer(n, g, s))

def restart.input(useDfa: Bool, re: R.Regex, b: Bytes.Bytes, +i: U32) -> Required.Answer():
  match useDfa:
    case True{}:
      Required.from(re, b, i)
    case False{}:
      Required.at(re, b, i)

def restart.entry(useDfa: Bool, +s: String, +n: R.Node, +g: U32, +pat: String, +pos: Place.Place, +origin: Loop.Restart, +limit: Nat,
    setup: Ready<s, R.build(n, g), pat, limit>, at: Loop.StartAt(origin, Input.source(s, limit), env(R.build(n, g)), pos)) ->
    {restart.input(useDfa, R.build(n, g), E.utf8.encode(s), Place.index(pos)) ==
      Byte.mapped(Input.source(s, limit), Byte.rooted(n, g, Resume.text(pos), Resume.scalar(pos), Saved.previous(origin))) : Required.Answer()}:
  match useDfa:
    case True{}:
      from(s, n, g, pat, pos, origin, limit, setup, at)
    case False{}:
      direct(s, n, g, pat, pos, origin, limit, setup, at)

def restarted(+useDfa: Bool, +s: String, +n: R.Node, +g: U32, +pat: String, +limit: Nat, +i: U32, +j: Nat,
    +setup: Ready<s, R.build(n, g), pat, limit>, +code: C.Bounded<Plain.insts(n)>,
    place: Route.Start<Input.source(s, limit), env(R.build(n, g)), i>, cut: Cutoff<s, i, j>, dead: First.Dead(j, s, Plain.insts(n), None{}, code)) ->
    {restart.input(useDfa, R.build(n, g), E.utf8.encode(s), i) == answer(s, n, g, limit) : Required.Answer()}:
  Route.Start{+origin, +pos, +at, +index} = place
  +src = Input.source(s, limit)
  +r = R.build(n, g)
  +k = Place.index(pos)
  -srcAnswer = restart.input(useDfa, r, E.utf8.encode(s), k)
  -mapped = Byte.mapped(src, Byte.rooted(n, g, Resume.text(pos), Resume.scalar(pos), Saved.previous(origin)))
  -out = answer(s, n, g, limit)
  Equal.trans(Required.Answer(), restart.input(useDfa, r, E.utf8.encode(s), i), srcAnswer, out,
    Equal.cong(U32, Required.Answer(), p => restart.input(useDfa, r, E.utf8.encode(s), p), i, k, index),
    Equal.trans(Required.Answer(), srcAnswer, mapped, out, restart.entry(useDfa, s, n, g, pat, pos, origin, limit, setup, at),
      aligned(s, n, g, pat, pos, origin, limit, j, setup, code, Route.cursor(origin, src, env(r), pos, at),
        (%index : Cutoff<s, _, j>; cut), dead)))

def split.start(+s: String, +re: R.Regex, +pat: String, +pre: String, +tail: String, +limit: Nat,
    setup: Ready<s, re, pat, limit>, split: {s == pre ++ tail : String}) ->
    Route.Start<Input.source(s, limit), env(re), Align.byte.pos(pre)>:
  Prepared{_, word, +bytes, _, _} = setup
  Route.from.split(Input.source(s, limit), env(re), Align.byte.pos(pre), pre, tail, limit, fit(limit, word), Align.bound.code(s, limit, bytes), split, {==})

def reverse.start(+s: String, +re: R.Regex, +pat: String, +limit: Nat, +i: U32, setup: Ready<s, re, pat, limit>,
    within: N.lt(U32.to_nat(i), U32.to_nat(Local.count(S.encode(s), 0))),
    boundary: {Required.round(Route.buffer(s), i) == (Route.buffer(s), Some{i}) : Bytes.Bytes & Maybe<&2, U32>}) ->
    Route.Start<Input.source(s, limit), env(re), i>:
  Prepared{_, word, +bytes, valid, _} = setup
  Route.aligned(Input.source(s, limit), env(re), i, limit, fit(limit, word), bytes, Align.bound.code(s, limit, bytes), valid, within, boundary)

def buffer.eq(+s: String, +re: R.Regex, +pat: String, +limit: Nat, setup: Ready<s, re, pat, limit>) ->
    {E.utf8.encode(s) == Route.buffer(s) : Bytes.Bytes}:
  Prepared{_, word, bytes, _, _} = setup
  Align.packed.source(s, limit, fit(limit, word), bytes)

def missing(+s: String, +n: R.Node, +g: U32, +limit: Nat, +code: C.Bounded<Plain.insts(n)>,
    dead: First.Dead(1n+String.length(s), s, Plain.insts(n), None{}, code)) ->
    {(E.utf8.encode(s), None{}) == answer(s, n, g, limit) : Required.Answer()}:
  Equal.cong(A.Answer(), Required.Answer(), a => Byte.mapped(Input.source(s, limit), a), None{}, Text.answer(n, g, s),
    Equal.sym(A.Answer(), Text.answer(n, g, s), None{}, Root.rejects(s, Plain.insts(n), 0, None{}, Slots.init(R.build(n, g)), code, Root.zero(n), dead)))

def packed.replay(+s: String, +re: R.Regex, +pat: String, +limit: Nat, setup: Ready<s, re, pat, limit>,
    f: Bytes.Bytes -> Required.Answer(), -raw: Required.Answer(), -out: Required.Answer(),
    eq: {raw == f(Route.buffer(s)) : Required.Answer()}, replay: {f(E.utf8.encode(s)) == out : Required.Answer()}) ->
    {raw == out : Required.Answer()}:
  -enc = E.utf8.encode(s)
  -buf = Route.buffer(s)
  Equal.trans(Required.Answer(), raw, f(buf), out, eq,
    Equal.trans(Required.Answer(), f(buf), f(enc), out,
      Equal.cong(Bytes.Bytes, Required.Answer(), f, buf, enc, Equal.sym(Bytes.Bytes, enc, buf, buffer.eq(s, re, pat, limit, setup))), replay))

def end(j: Nat) -> Nat:
  1n+j

def miss.required(+s: String, +n: R.Node, +g: U32, +pat: String, +limit: Nat, -raw: Required.Answer(),
    +setup: Ready<s, R.build(n, g), pat, limit>, +code: C.Bounded<Plain.insts(n)>,
    obs: Required.Observed<R.build(n, g), Route.buffer(s), raw>, dead: First.Dead(1n+String.length(s), s, Plain.insts(n), None{}, code)) ->
    {raw == answer(s, n, g, limit) : Required.Answer()}:
  match obs:
    case Required.Rejected{eq}:
      packed.replay(s, R.build(n, g), pat, limit, setup, b => (b, None{}), raw, answer(s, n, g, limit), eq, missing(s, n, g, limit, code, dead))
    case Required.Begin{eq}:
      packed.replay(s, R.build(n, g), pat, limit, setup, b => Required.run(R.build(n, g), b), raw, answer(s, n, g, limit), eq, whole(s, n, g, pat, limit, setup))
    case Required.Restart{+i, within, boundary, eq}:
      +r = R.build(n, g)
      packed.replay(s, r, pat, limit, setup, b => Required.at(r, b, i), raw, answer(s, n, g, limit), eq,
        restarted(False{}, s, n, g, pat, limit, i, end(String.length(s)), setup, code, reverse.start(s, r, pat, limit, i, setup, within, boundary), AtEnd{{==}}, dead))

def miss.must(m: Maybe<&2, U32>, +s: String, +n: R.Node, +g: U32, +pat: String, +limit: Nat,
    +setup: Ready<s, R.build(n, g), pat, limit>, +code: C.Bounded<Plain.insts(n)>,
    dead: First.Dead(1n+String.length(s), s, Plain.insts(n), None{}, code)) ->
    {Required.choose.maybe(R.build(n, g), E.utf8.encode(s), m, Reverse.reverse(R.build(n, g))) == answer(s, n, g, limit) : Required.Answer()}:
  match m:
    case None{}:
      +r = R.build(n, g)
      b = E.utf8.encode(s)
      +rev = Reverse.reverse(r)
      Equal.trans(Required.Answer(), Required.choose.maybe(r, b, None{}, rev), Required.run(r, b), answer(s, n, g, limit),
        Required.choose.none(r, b, rev), whole(s, n, g, pat, limit, setup))
    case Some{+c}:
      +r = R.build(n, g)
      b = E.utf8.encode(s)
      -buf = Route.buffer(s)
      +rev = Reverse.reverse(r)
      -out = answer(s, n, g, limit)
      -raw = Required.must(r, buf, rev, c)
      Equal.trans(Required.Answer(), Required.choose.maybe(r, b, Some{c}, rev), Required.must(r, b, rev, c), out,
        Required.choose.some(r, b, c, rev),
        Equal.trans(Required.Answer(), Required.must(r, b, rev, c), raw, out,
          Equal.cong(Bytes.Bytes, Required.Answer(), x => Required.must(r, x, rev, c), b, buf, buffer.eq(s, r, pat, limit, setup)),
          miss.required(s, n, g, pat, limit, raw, setup, code,
            Required.observe(rev, r, Pack.from_string(S.encode(s)), Local.count(S.encode(s), 0), c), dead)))

def pick.same(flag: Bool, -yes: Required.Answer(), -no: Required.Answer(), -want: Required.Answer(),
    same: {yes == want : Required.Answer()}, other: {no == want : Required.Answer()}) ->
    {Bool.pick(Required.Answer(), flag, yes, no) == want : Required.Answer()}:
  match flag:
    case True{}:
      same
    case False{}:
      other

def with.present(+s: String, +re: R.Regex, +i: U32, -at: Bytes.Bytes & Maybe<&2, U32>, -out: Required.Answer(),
    eq: {at == (E.utf8.encode(s), Some{i}) : Bytes.Bytes & Maybe<&2, U32>},
    yes: {Required.actual.must(re, E.utf8.encode(s)) == out : Required.Answer()},
    no: {Required.from(re, E.utf8.encode(s), i) == out : Required.Answer()}) ->
    {Required.pick.need(re, at) == out : Required.Answer()}:
  b = E.utf8.encode(s)
  -pick = Required.pick.need(re, (b, Some{i}))
  -test = Bool.pick(Required.Answer(), U32.is_eq(i, 0), Required.actual.must(re, b), Required.from(re, b, i))
  Equal.trans(Required.Answer(), Required.pick.need(re, at), pick, out,
    Equal.cong(Bytes.Bytes & Maybe<&2, U32>, Required.Answer(), x => Required.pick.need(re, x), at, (b, Some{i}), eq),
    Equal.trans(Required.Answer(), pick, test, out, Required.pick.some(re, b, i),
      pick.same(U32.is_eq(i, 0), Required.actual.must(re, b), Required.from(re, b, i), out, yes, no)))

def miss.literal(+s: String, +n: R.Node, +g: U32, +pat: String, +limit: Nat, -raw: Bytes.Bytes & Maybe<&2, U32>,
    +setup: Ready<s, R.build(n, g), pat, limit>, +code: C.Bounded<Plain.insts(n)>,
    obs: LiteralRange.RouteShape<s, raw>, +dead: First.Dead(1n+String.length(s), s, Plain.insts(n), None{}, code)) ->
    {Required.pick.need(R.build(n, g), raw) == answer(s, n, g, limit) : Required.Answer()}:
  match obs:
    case LiteralRange.NoHit{eq}:
      +r = R.build(n, g)
      b = E.utf8.encode(s)
      -v : Bytes.Bytes & Maybe<&2, U32> = (b, None{})
      -out = answer(s, n, g, limit)
      Equal.trans(Required.Answer(), Required.pick.need(r, raw), Required.pick.need(r, v), out,
        Equal.cong(Bytes.Bytes & Maybe<&2, U32>, Required.Answer(), x => Required.pick.need(r, x), raw, v, eq),
        Equal.trans(Required.Answer(), Required.pick.need(r, v), (b, None{}), out, Required.pick.none(r, b), missing(s, n, g, limit, code, dead)))
    case LiteralRange.From{+pre, +tail, split, eq}:
      +r = R.build(n, g)
      +i = Align.byte.pos(pre)
      with.present(s, r, i, raw, answer(s, n, g, limit), eq,
        miss.must(R.required(n), s, n, g, pat, limit, setup, code, dead),
        restarted(True{}, s, n, g, pat, limit, i, end(String.length(s)), setup, code, split.start(s, r, pat, pre, tail, limit, setup, split), AtEnd{{==}}, dead))

def literal.shape(+s: String, +n: R.Node, +g: U32, +pat: String, +limit: Nat, setup: Ready<s, R.build(n, g), pat, limit>) ->
    LiteralRange.RouteShape<s, R.need.atb(Required.byte.need(R.build(n, g)), E.utf8.encode(s))>:
  Prepared{_, word, bytes, valid, _} = setup
  LiteralRange.need(R.need.of(n, True{}), s, limit, LiteralRange.Capacity{fit(limit, word)}, bytes, valid, NeedShape.need(n, True{}))

def encoded.offset(+s: String, +re: R.Regex, +pat: String, +pre: String, +tail: String, +limit: Nat,
    setup: Ready<s, re, pat, limit>, +split: {s == pre ++ tail : String}) ->
    {Offset.offset(S.encode(pre)) == Align.byte.pos(pre) : U32}:
  Prepared{_, +word, +bytes, _, _} = setup
  +p = S.encode(pre)
  +t = S.encode(tail)
  +n = String.length(p)
  +k = Offset.offset(p)
  +i = Align.byte.pos(pre)
  +es = Align.encode.split(s, pre, tail, split)
  +pos = Offset.offset.nat(p, t, limit, fit(limit, word), (%es : N.lt(String.length(_), limit); Offset.payload(S.encode(s), limit, bytes)))
  L.u32_to_nat_inj(k, i, Equal.trans(Nat, U32.to_nat(k), n, U32.to_nat(i), pos,
    Equal.sym(Nat, U32.to_nat(i), n, Route.byte.coord(s, pre, tail, limit, fit(limit, word), bytes, split))))

def found.required(+s: String, +n: R.Node, +g: U32, +pat: String, +limit: Nat, +pre: String, +tail: String, -raw: Required.Answer(),
    +setup: Ready<s, R.build(n, g), pat, limit>, +code: C.Bounded<Plain.insts(n)>, +split: {s == pre ++ tail : String},
    obs: Required.Checked<R.build(n, g), Route.buffer(s), raw, Offset.offset(S.encode(pre))>,
    dead: First.Dead(String.length(pre), s, Plain.insts(n), None{}, code)) ->
    {raw == answer(s, n, g, limit) : Required.Answer()}:
  match obs:
    case Required.Whole{eq}:
      packed.replay(s, R.build(n, g), pat, limit, setup, b => Required.run(R.build(n, g), b), raw, answer(s, n, g, limit), eq, whole(s, n, g, pat, limit, setup))
    case Required.At{+i, early, within, boundary, eq}:
      +r = R.build(n, g)
      packed.replay(s, r, pat, limit, setup, b => Required.at(r, b, i), raw, answer(s, n, g, limit), eq,
        restarted(False{}, s, n, g, pat, limit, i, String.length(pre), setup, code, reverse.start(s, r, pat, limit, i, setup, within, boundary),
          AtRoot{pre, tail, split, {==}, (%encoded.offset(s, r, pat, pre, tail, limit, setup, split) : N.le(U32.to_nat(i), U32.to_nat(_)); early)}, dead))

def reverse.witness(+s: String, +n: R.Node, +g: U32, +pat: String, +limit: Nat, +pre: String, +tail: String, +c: U32,
    setup: Ready<s, R.build(n, g), pat, limit>, split: {s == pre ++ tail : String}, +fuel: Nat,
    hit: End.Witness(n, fuel, tail, Replay.last(pre, None{}), c)) ->
    RequiredWitness.Route(R.build(n, g), s, pre, c, Reverse.reverse(R.build(n, g))):
  Prepared{_, word, bytes, _, _} = setup
  +rev = Reverse.reverse(R.build(n, g))
  RequiredWitness.chosen(rev, R.build(n, g), n, s, pre, tail, Replay.last(pre, None{}), c, fuel, limit,
    Read.Capacity{fit(limit, word)}, bytes, split, Reverse.enabled(R.reverse.ok(n), n, {==}), hit)

def found.must.some(+s: String, +n: R.Node, +g: U32, +pat: String, +limit: Nat, +pre: String, +tail: String, +c: U32,
    +setup: Ready<s, R.build(n, g), pat, limit>, +code: C.Bounded<Plain.insts(n)>, +split: {s == pre ++ tail : String},
    dead: First.Dead(String.length(pre), s, Plain.insts(n), None{}, code), +fuel: Nat,
    hit: End.Witness(n, fuel, tail, Replay.last(pre, None{}), c)) ->
    {Required.choose.maybe(R.build(n, g), E.utf8.encode(s), Some{c}, Reverse.reverse(R.build(n, g))) == answer(s, n, g, limit) : Required.Answer()}:
  +r = R.build(n, g)
  b = E.utf8.encode(s)
  -buf = Route.buffer(s)
  +rev = Reverse.reverse(r)
  -out = answer(s, n, g, limit)
  -raw = Required.must(r, buf, rev, c)
  Equal.trans(Required.Answer(), Required.choose.maybe(r, b, Some{c}, rev), Required.must(r, b, rev, c), out,
    Required.choose.some(r, b, c, rev),
    Equal.trans(Required.Answer(), Required.must(r, b, rev, c), raw, out,
      Equal.cong(Bytes.Bytes, Required.Answer(), x => Required.must(r, x, rev, c), b, buf, buffer.eq(s, r, pat, limit, setup)),
      found.required(s, n, g, pat, limit, pre, tail, raw, setup, code, split,
        reverse.witness(s, n, g, pat, limit, pre, tail, c, setup, split, fuel, hit), dead)))

def initial(+n: R.Node, +g: U32, +pre: String, +tail: String) -> F.Point:
  F.Point{P.At{Pack.advance(String.length(pre), 0), Replay.last(pre, None{}), tail}, 0, Slots.init(R.build(n, g))}

def found.must(m: Maybe<&2, U32>, +s: String, +n: R.Node, +g: U32, +pat: String, +limit: Nat, +pre: String, +tail: String,
    +setup: Ready<s, R.build(n, g), pat, limit>, +code: C.Bounded<Plain.insts(n)>, +split: {s == pre ++ tail : String},
    dead: First.Dead(String.length(pre), s, Plain.insts(n), None{}, code), +dst: F.Point,
    cert: RequiredAst.RequiredAt(n, initial(n, g, pre, tail), dst, m)) ->
    {Required.choose.maybe(R.build(n, g), E.utf8.encode(s), m, Reverse.reverse(R.build(n, g))) == answer(s, n, g, limit) : Required.Answer()}:
  match m:
    case None{}:
      +r = R.build(n, g)
      b = E.utf8.encode(s)
      +rev = Reverse.reverse(r)
      Equal.trans(Required.Answer(), Required.choose.maybe(r, b, None{}, rev), Required.run(r, b), answer(s, n, g, limit),
        Required.choose.none(r, b, rev), whole(s, n, g, pat, limit, setup))
    case Some{+c}:
      (_, (_, (_, (+fuel, hit)))) = cert
      found.must.some(s, n, g, pat, limit, pre, tail, c, setup, code, split, dead, fuel, hit)

def literal.witness(+s: String, +re: R.Regex, +pat: String, +limit: Nat, +pre: String, +tail: String, +ls: Need.Lits(), +far: Maybe<&2, U32>,
    setup: Ready<s, re, pat, limit>, split: {s == pre ++ tail : String}, hit: Need.Located(ls, far, S.encode(tail))) ->
    LiteralRoute.Routed<s, R.Need{ls, far}, Offset.offset(S.encode(pre))>:
  Prepared{_, word, bytes, valid, _} = setup
  LiteralWitness.located(s, pre, tail, ls, far, limit, fit(limit, word), bytes, valid, split, hit)

def found.literal(+s: String, +n: R.Node, +g: U32, +pat: String, +limit: Nat, +pre: String, +tail: String, +ls: Need.Lits(), +far: Maybe<&2, U32>,
    +setup: Ready<s, R.build(n, g), pat, limit>, +code: C.Bounded<Plain.insts(n)>, +split: {s == pre ++ tail : String},
    dead: First.Dead(String.length(pre), s, Plain.insts(n), None{}, code),
    route: LiteralRoute.Routed<s, R.Need{ls, far}, Offset.offset(S.encode(pre))>,
    must: {Required.actual.must(R.build(n, g), E.utf8.encode(s)) == answer(s, n, g, limit) : Required.Answer()}) ->
    {Required.pick.need(R.build(n, g), R.need.atb(Some{R.Need{ls, far}}, E.utf8.encode(s))) == answer(s, n, g, limit) : Required.Answer()}:
  LiteralRoute.Routed{+p, +t, exact, early, eq} = route
  +r = R.build(n, g)
  +i = Align.byte.pos(p)
  -raw = R.need.atb(Some{R.Need{ls, far}}, E.utf8.encode(s))
  with.present(s, r, i, raw, answer(s, n, g, limit), eq, must,
    restarted(True{}, s, n, g, pat, limit, i, String.length(pre), setup, code, split.start(s, r, pat, p, t, limit, setup, exact),
      AtRoot{pre, tail, split, {==}, (%encoded.offset(s, r, pat, pre, tail, limit, setup, split) : N.le(U32.to_nat(i), U32.to_nat(_)); early)}, dead))

def found.need(m: Maybe<&2, R.Need>, +s: String, +n: R.Node, +g: U32, +pat: String, +limit: Nat, +pre: String, +tail: String,
    +setup: Ready<s, R.build(n, g), pat, limit>, +code: C.Bounded<Plain.insts(n)>, +split: {s == pre ++ tail : String},
    dead: First.Dead(String.length(pre), s, Plain.insts(n), None{}, code), hit: Need.Holds(m, S.encode(tail)),
    must: {Required.actual.must(R.build(n, g), E.utf8.encode(s)) == answer(s, n, g, limit) : Required.Answer()}) ->
    {Required.pick.need(R.build(n, g), R.need.atb(m, E.utf8.encode(s))) == answer(s, n, g, limit) : Required.Answer()}:
  match m:
    case None{}:
      with.present(s, R.build(n, g), 0, R.need.atb(None{}, E.utf8.encode(s)), answer(s, n, g, limit), {==}, must, whole(s, n, g, pat, limit, setup))
    case Some{R.Need{+ls, +far}}:
      found.literal(s, n, g, pat, limit, pre, tail, ls, far, setup, code, split, dead,
        literal.witness(s, R.build(n, g), pat, limit, pre, tail, ls, far, setup, split, hit), must)

def literal.valid(+s: String, +re: R.Regex, +pat: String, +limit: Nat, +pre: String, +tail: String,
    setup: Ready<s, re, pat, limit>, split: {s == pre ++ tail : String}) -> S.scalars(tail):
  Prepared{_, _, _, valid, _} = setup
  Dfa.suffix.valid(pre, tail, (%split : S.scalars(_); valid))

def derive(+s: String, +n: R.Node, +g: U32, +pat: String, +limit: Nat, +pre: String, +tail: String,
    +setup: Ready<s, R.build(n, g), pat, limit>, +code: C.Bounded<Plain.insts(n)>, +split: {s == pre ++ tail : String},
    +dead: First.Dead(String.length(pre), s, Plain.insts(n), None{}, code),
    proof: +Sigma<F.Point, dst => Compile.Match(n, initial(n, g, pre, tail), dst)>) ->
    {Required.pick.need(R.build(n, g), R.need.atb(Required.byte.need(R.build(n, g)), E.utf8.encode(s))) == answer(s, n, g, limit) : Required.Answer()}:
  (+dst, +trace) = proof
  +r = R.build(n, g)
  +src = initial(n, g, pre, tail)
  +m = R.need.of(n, True{})
  +c = R.required(n)
  found.need(m, s, n, g, pat, limit, pre, tail, setup, code, split, dead,
    LiteralAst.at(True{}, n, src, dst, literal.valid(s, r, pat, limit, pre, tail, setup, split), trace),
    found.must(c, s, n, g, pat, limit, pre, tail, setup, code, split, dead, dst, RequiredAst.build(c, n, src, dst, {==}, trace)))

def Prog(+n: R.Node) -> Data:
  +Sigma<Nat, max => +Sigma<Invert.Capacity<max>, _ => N.le(W.length(Plain.insts(n)), max)>>

def selected(+s: String, +n: R.Node, +g: U32, +pat: String, +limit: Nat, +setup: Ready<s, R.build(n, g), pat, limit>,
    +code: C.Bounded<Plain.insts(n)>, prog: Prog(n), roots: First.First<s, Plain.insts(n), None{}, code>) ->
    {Required.pick.need(R.build(n, g), R.need.atb(Required.byte.need(R.build(n, g)), E.utf8.encode(s))) == answer(s, n, g, limit) : Required.Answer()}:
  (+max, (cap, sized)) = prog
  match roots:
    case First.Absent{dead}:
      +r = R.build(n, g)
      miss.literal(s, n, g, pat, limit, R.need.atb(Required.byte.need(r), E.utf8.encode(s)), setup, code,
        literal.shape(s, n, g, pat, limit, setup), dead)
    case First.Found{+pre, +tail, split, dead, root}:
      derive(s, n, g, pat, limit, pre, tail, setup, code, split, dead,
        Root.derives(n, tail, Pack.advance(String.length(pre), 0), Replay.last(pre, None{}), Slots.init(R.build(n, g)), max, cap, sized, code, root))

def built(+s: String, +n: R.Node, +g: U32, +pat: String, +limit: Nat, setup: Ready<s, R.build(n, g), pat, limit>,
    +code: C.Bounded<Plain.insts(n)>, prog: Prog(n)) ->
    {R.exec.bytes(R.build(n, g), E.utf8.encode(s), False{}) == answer(s, n, g, limit) : Required.Answer()}:
  +r = R.build(n, g)
  b = E.utf8.encode(s)
  Equal.trans(Required.Answer(), R.exec.bytes(r, b, False{}), Required.pick.need(r, R.need.atb(Required.byte.need(r), b)), answer(s, n, g, limit),
    Required.exec(r, b), selected(s, n, g, pat, limit, setup, code, prog, First.first(s, Plain.insts(n), None{}, code)))
