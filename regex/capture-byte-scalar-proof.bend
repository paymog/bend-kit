import Base
import ./regex.bend as R
import ./capture-byte-entry-proof.bend as Entry
import ./capture-byte-required-proof.bend as Required
import ./capture-byte-go-proof.bend as Go
import ./capture-dfa-replay-proof.bend as Dfa
import ./capture-dfa-advance-proof.bend as A
import ./capture-dfa-saved-proof.bend as Saved
import ./capture-engine-agreement-proof.bend as Agree
import ./capture-str-restart-proof.bend as Text
import ./capture-scalar-replay-proof.bend as Scalar
import ./capture-proof.bend as Cap
import ./capture-str-witness-proof.bend as Witness
import ./pike-replay-proof.bend as Replay
import ./pike-closure-project-proof.bend as ReplayFuel
import ./capture-dfa-skip-proof.bend as Capture
import ./dfa-plain-trace-proof.bend as Plain
import ./pike-first-root-proof.bend as First
import ./pike-root-restart-proof.bend as Root
import ./closure-coverage-proof.bend as Code
import ./byte-route-restart-proof.bend as Route
import ../bytes/append-proof.bend as Pack
import bend-mathlib@0.8.0.0/nat.bend as N
import ./dfa-byte-skip-proof.bend as Place
import ./dfa-byte-loop-proof.bend as Loop
import ./dfa-byte-idle-round-proof.bend as Shift
import ./dfa-byte-resume-proof.bend as Resume
import ./byte-pike-run-proof.bend as Input
import ./pike-closure-mask-run-proof.bend as Run
import ../encoding/encoding.bend as E
import ../encoding/utf8-spec.bend as Utf8
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def rooted(+n: R.Node, +groups: U32, +s: String, +p: U32, +prev: Maybe<&2, Char>) -> A.Answer():
  Replay.rooted(s, Plain.insts(n), p, prev, Text.init(R.build(n, groups)))

def replay(+n: R.Node, +groups: U32, +s: String, +p: U32, +prev: Maybe<&2, Char>) -> A.Answer():
  +xs = Plain.insts(n)
  A.answer(A.Engine{Run.prog(xs), ReplayFuel.fuel(xs), False{}, Text.init(R.build(n, groups))}, A.At{s, p, prev, Nil{}})

def PackedAnswer() -> Type:
  Bytes.Bytes & A.Answer()

def mapped(+src: Input.Source, +answer: A.Answer()) -> PackedAnswer():
  +whole = Input.source.whole(src)
  (E.utf8.encode(whole), Cap.best(Cap.Utf8Offsets{whole}, answer))

def frame(+src: Input.Source, +answer: A.Answer()) -> PackedAnswer():
  R.exec.bytes.fin(Input.source.len(src), Input.output(Input.source.whole(src), answer))

def wanted(+src: Input.Source, +n: R.Node, +groups: U32, pos: Place.Place, +origin: Loop.Restart) ->
    {Dfa.from.want(src, R.build(n, groups), pos, origin, Text.init(R.build(n, groups))) ==
      frame(src, replay(n, groups, Resume.text(pos), Resume.scalar(pos), Saved.previous(origin))) : PackedAnswer()}:
  Place.Place{_, _, _, _} = pos
  {==}

def ref(+src: Input.Source, +n: R.Node, +groups: U32, +s: String, +p: U32, +prev: Maybe<&2, Char>, bound: Input.Bound(src)) ->
    {frame(src, replay(n, groups, s, p, prev)) == mapped(src, rooted(n, groups, s, p, prev)) : PackedAnswer()}:
  +r = replay(n, groups, s, p, prev)
  +want = rooted(n, groups, s, p, prev)
  Equal.trans(PackedAnswer(), frame(src, r), frame(src, want), mapped(src, want),
    Equal.cong(A.Answer(), PackedAnswer(), ans => frame(src, ans), r, want,
      Scalar.seed(Plain.insts(n), s, p, prev, Text.init(R.build(n, groups)))),
    Agree.encoded(src, want, bound))

def from.replay(+src: Input.Source, +n: R.Node, +groups: U32, +pos: Place.Place, +origin: Loop.Restart,
    bounds: Input.Bound(src),
    checked: {Entry.encoded.actual(src, R.build(n, groups), pos, Text.init(R.build(n, groups))) ==
      Dfa.from.want(src, R.build(n, groups), pos, origin, Text.init(R.build(n, groups))) : PackedAnswer()}) ->
    {Entry.encoded.actual(src, R.build(n, groups), pos, Text.init(R.build(n, groups))) ==
      mapped(src, rooted(n, groups, Resume.text(pos), Resume.scalar(pos), Saved.previous(origin))) : PackedAnswer()}:
  +re = R.build(n, groups)
  +init = Text.init(re)
  +s = Resume.text(pos)
  +p = Resume.scalar(pos)
  +prev = Saved.previous(origin)
  -want = mapped(src, rooted(n, groups, s, p, prev))
  -replayed = Dfa.from.want(src, re, pos, origin, init)
  Equal.trans(PackedAnswer(), Entry.encoded.actual(src, re, pos, init), replayed, want, checked,
    Equal.trans(PackedAnswer(), replayed, frame(src, replay(n, groups, s, p, prev)), want,
      wanted(src, n, groups, pos, origin), ref(src, n, groups, s, p, prev, bounds)))

def direct.packed(src: Input.Source, re: R.Regex, +i: U32,
    eq: {E.utf8.encode(Input.source.whole(src)) == Bytes.Bytes{Input.source.len(src), Place.buffer(src)} : Bytes.Bytes}) ->
    {Required.at(re, E.utf8.encode(Input.source.whole(src)), i) ==
      R.exec.bytes.fin(Input.source.len(src), Go.go(src, re, i, Text.init(re), False{})) : PackedAnswer()}:
  Input.Source{+whole, +len, +max} = src
  R.Regex{+prog, +fuel, +slots, +start, +lead, +bits, +asc, +plain, +must, +rev, +need, +needb, +gate} = re
  +init = Text.init(R.Regex{prog, fuel, slots, start, lead, bits, asc, plain, must, rev, need, needb, gate})
  -a = Place.buffer(Input.Source{whole, len, max})
  %Equal.sym(Bytes.Bytes, E.utf8.encode(whole), Bytes.Bytes{len, a}, eq) :
    {R.exec.bytes.at(_, i, plain, prog, fuel, init, start, asc, False{}, slots) ==
      R.exec.bytes.fin(len, R.exec.bytes.go(plain, len, i, a, prog, fuel, Cap.offsets(whole, init), start, asc, False{}, slots)) : PackedAnswer()}
  Equal.cong(List<&2, Maybe<&2, U32>>, PackedAnswer(),
    xs => R.exec.bytes.fin(len, R.exec.bytes.go(plain, len, i, Place.buffer(Input.Source{whole, len, max}), prog, fuel, xs, start, asc, False{}, slots)),
    init, Cap.offsets(whole, init), Equal.sym(List<&2, Maybe<&2, U32>>, Cap.offsets(whole, init), init, Entry.empty.offsets(slots, whole)))

def packed.eq(src: Input.Source, bounds: Input.Bound(src)) ->
    {E.utf8.encode(Input.source.whole(src)) == Bytes.Bytes{Input.source.len(src), Place.buffer(src)} : Bytes.Bytes}:
  Input.Source{_, _, _} = src
  (_, (_, (_, (_, eq)))) = bounds
  eq

def direct.checked(+src: Input.Source, +origin: Loop.Restart, re: R.Regex, +pos: Place.Place, +pat: String, +lim31: Nat,
    start: Loop.StartAt(origin, src, Shift.scan.env(Dfa.from.env(src, re, pos)), pos),
    ready: Dfa.Ready(src, re, pat, lim31)) ->
    {R.exec.bytes.fin(Input.source.len(src), Go.go(src, re, Place.index(pos), Text.init(re), False{})) ==
      Dfa.from.want(src, re, pos, origin, Text.init(re)) : PackedAnswer()}:
  R.Regex{+prog, +fuel, +slots, +seed, +lead, +bits, +asc, +plain, +must, +rev, +need, +needb, +gate} = re
  +r = {R.Regex{prog, fuel, slots, seed, lead, bits, asc, plain, must, rev, need, needb, gate} : R.Regex}
  +init = Text.init(r)
  +eng = Dfa.engine(r, R.asc.or(asc), R.lead.sets(lead))
  -got = Go.go(src, r, Place.index(pos), init, False{})
  -want = Input.output(Input.source.whole(src), Capture.fresh(eng, pos, Saved.previous(origin), init))
  Equal.cong(Input.Answer(), PackedAnswer(), x => R.exec.bytes.fin(Input.source.len(src), x), got, want,
    Dfa.got.origin(origin, src, r, R.asc.or(asc), R.lead.sets(lead), pat, init, lim31, pos, start, ready))

def direct(+src: Input.Source, +n: R.Node, +groups: U32, +pos: Place.Place, +origin: Loop.Restart, +pat: String, +lim31: Nat,
    +bounds: Input.Bound(src), ready: Dfa.Ready(src, R.build(n, groups), pat, lim31),
    start: Loop.StartAt(origin, src, Shift.scan.env(Dfa.from.env(src, R.build(n, groups), pos)), pos)) ->
    {Required.at(R.build(n, groups), E.utf8.encode(Input.source.whole(src)), Place.index(pos)) ==
      mapped(src, rooted(n, groups, Resume.text(pos), Resume.scalar(pos), Saved.previous(origin))) : PackedAnswer()}:
  +re = R.build(n, groups)
  +i = Place.index(pos)
  +s = Resume.text(pos)
  +p = Resume.scalar(pos)
  +prev = Saved.previous(origin)
  -go = R.exec.bytes.fin(Input.source.len(src), Go.go(src, re, i, Text.init(re), False{}))
  -replayed = Dfa.from.want(src, re, pos, origin, Text.init(re))
  -want = mapped(src, rooted(n, groups, s, p, prev))
  Equal.trans(PackedAnswer(), Required.at(re, E.utf8.encode(Input.source.whole(src)), i), go, want, direct.packed(src, re, i, packed.eq(src, bounds)),
    Equal.trans(PackedAnswer(), go, replayed, want, direct.checked(src, origin, re, pos, pat, lim31, start, ready),
      Equal.trans(PackedAnswer(), replayed, frame(src, replay(n, groups, s, p, prev)), want,
        wanted(src, n, groups, pos, origin), ref(src, n, groups, s, p, prev, bounds))))

def from(+src: Input.Source, +n: R.Node, +groups: U32, +pat: String, +pos: Place.Place, +origin: Loop.Restart,
    +lim31: Nat, +lim32: Nat, room: Witness.Limit<lim32>, ready: Dfa.Ready(src, R.build(n, groups), pat, lim31),
    bounds: Input.Bound(src), aligned: Input.At(Input.source.whole(src), Resume.text(pos), Resume.scalar(pos), Place.index(pos)),
    valid: Utf8.scalars(Resume.text(pos)), start: Loop.StartAt(origin, src, Shift.scan.env(Dfa.from.env(src, R.build(n, groups), pos)), pos)) ->
    {Entry.encoded.actual(src, R.build(n, groups), pos, Text.init(R.build(n, groups))) ==
      mapped(src, rooted(n, groups, Resume.text(pos), Resume.scalar(pos), Saved.previous(origin))) : PackedAnswer()}:
  +re = R.build(n, groups)
  from.replay(src, n, groups, pos, origin, bounds,
    Entry.encoded(src, re, pos, origin, pat, Text.init(re), lim31, lim32, Witness.word(lim32, room), ready, aligned, valid, start))

def resume(+n: R.Node, +groups: U32, +pre: String, +tail: String, +p: U32, +prev: Maybe<&2, Char>,
    index: {Pack.advance(String.length(pre), 0) == p : U32}, before: {Replay.last(pre, None{}) == prev : Maybe<&2, Char>},
    +code: Code.Bounded<Plain.insts(n)>, dead: First.Dead(String.length(pre), pre ++ tail, Plain.insts(n), None{}, code)) ->
    {rooted(n, groups, pre ++ tail, 0, None{}) == rooted(n, groups, tail, p, prev) : A.Answer()}:
  +xs = Plain.insts(n)
  +init = Text.init(R.build(n, groups))
  %before : {rooted(n, groups, pre ++ tail, 0, None{}) == rooted(n, groups, tail, p, _) : A.Answer()}
  %index : {rooted(n, groups, pre ++ tail, 0, None{}) == rooted(n, groups, tail, _, Replay.last(pre, None{})) : A.Answer()}
  Root.restart(pre, tail, xs, 0, None{}, init, code, Root.zero(n), dead)

def suffix(+n: R.Node, +groups: U32, +s: String, +pre: String, +tail: String, +p: U32, +prev: Maybe<&2, Char>,
    +limit: Nat, room: Witness.Limit<limit>, fit: N.lt(String.length(s), limit),
    +at: {U32.to_nat(p) == String.length(pre) : Nat}, before: {Replay.last(pre, None{}) == prev : Maybe<&2, Char>},
    +split: {s == pre ++ tail : String}, +code: Code.Bounded<Plain.insts(n)>,
    dead: First.Dead(String.length(pre), s, Plain.insts(n), None{}, code)) ->
    {rooted(n, groups, s, 0, None{}) == rooted(n, groups, tail, p, prev) : A.Answer()}:
  +full = pre ++ tail
  +within : N.lt(String.length(full), limit) = (%split : N.lt(String.length(_), limit); fit)
  +index = Scalar.prefix.word(pre, p, at, Scalar.word.limited(p, limit, Scalar.prefix.idx(pre, tail, p, limit, within, at), room))
  Equal.trans(A.Answer(), rooted(n, groups, s, 0, None{}), rooted(n, groups, full, 0, None{}), rooted(n, groups, tail, p, prev),
    Equal.cong(String, A.Answer(), text => rooted(n, groups, text, 0, None{}), s, full, split),
    resume(n, groups, pre, tail, p, prev, index, before, code,
      (%split : First.Dead(String.length(pre), _, Plain.insts(n), None{}, code); dead)))

def at.cursor(+src: Input.Source, +n: R.Node, +groups: U32, +pos: Place.Place, +origin: Loop.Restart,
    +limit: Nat, room: Witness.Limit<limit>, fit: N.lt(String.length(Input.source.whole(src)), limit),
    +j: Nat, +code: Code.Bounded<Plain.insts(n)>, cursor: Route.Cursor<src, pos, origin>,
    early: N.le(U32.to_nat(Resume.scalar(pos)), j), dead: First.Dead(j, Input.source.whole(src), Plain.insts(n), None{}, code)) ->
    {rooted(n, groups, Input.source.whole(src), 0, None{}) == rooted(n, groups, Resume.text(pos), Resume.scalar(pos), Saved.previous(origin)) : A.Answer()}:
  Route.Cursor{+pre, +split, +scalar, _, before} = cursor
  +s = Input.source.whole(src)
  +p = Resume.scalar(pos)
  +xs = Plain.insts(n)
  suffix(n, groups, s, pre, Resume.text(pos), p, Saved.previous(origin), limit, room, fit, scalar, before, split, code,
    First.shorten(String.length(pre), j, s, xs, None{}, code, (%scalar : N.le(_, j); early), dead))
