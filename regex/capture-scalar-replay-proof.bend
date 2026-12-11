import Base
import ./regex.bend as R
import ./pike-first-root-proof.bend as First
import ./pike-root-restart-proof.bend as Restart
import ./closure-coverage-proof.bend as C
import ./pike-replay-proof.bend as Replay
import ./dfa-plain-trace-proof.bend as Plain
import ./pike-compiled-entry-proof.bend as EntryProg
import ./pike-closure-project-proof.bend as ReplayFuel
import ./pike-closure-mask-run-proof.bend as Run
import ./pike-skip-proof.bend as Pike
import ./capture-str-restart-proof.bend as Text
import ./capture-dfa-advance-proof.bend as A
import ./capture-dfa-skip-proof.bend as Cap
import ./capture-byte-entry-proof.bend as Entry
import ./capture-str-witness-proof.bend as StringWitness
import ./capture-str-literal-proof.bend as Route
import ../bytes/append-proof.bend as Pack
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Split(+s: String, +k: Nat) -> Data:
  +Sigma<String, pre => +Sigma<{String.length(pre) == k : Nat}, _ => {s == pre ++ R.str.drop(k, s) : String}>>

def lift(+c: Char, +s: String, +k: Nat, cut: Split(s, k)) -> Split(SCon{c, s}, 1n+k):
  (+pre, (count, exact)) = cut
  (SCon{c, pre}, (Equal.cong(Nat, Nat, n => 1n+n, String.length(pre), k, count),
    Equal.cong(String, String, t => SCon{c, t}, s, pre ++ R.str.drop(k, s), exact)))

def split(k: Nat, +s: String, fit: N.le(k, String.length(s))) -> Split(s, k):
  match k s:
    case 0n +t:
      (SNil{}, ({==}, {==}))
    case 1n+ +f SNil{}:
      Empty.absurd(Split(SNil{}, 1n+f), N.internal_false_ne_true(fit))
    case 1n+f SCon{+c, +t}:
      lift(c, t, f, split(f, t, N.le_of_succ_le_succ(f, String.length(t), fit)))

def within(+pre: String, +t: String) -> N.le(String.length(pre), String.length(pre ++ t)):
  +a = String.length(pre)
  +b = String.length(t)
  %Equal.sym(Nat, String.length(pre ++ t), Nat.add(a, b), Pack.length_append(pre, t)) : N.le(a, _)
  N.le_add_right(a, b)

def previous(pre: String, +t: String, +c: Char) ->
    {String.get(SCon{c, pre ++ t}, String.length(pre)) == Replay.last(pre, Some{c}) : Maybe<&2, Char>}:
  match pre:
    case SNil{}:
      {==}
    case SCon{+h, tail}:
      previous(tail, t, h)

def prev(pre: String, +t: String, +p: U32, exact: {U32.to_nat(p) == String.length(pre) : Nat}) ->
    {R.str.prev.if(U32.is_eq(p, 0), p, pre ++ t) == Replay.last(pre, None{}) : Maybe<&2, Char>}:
  match pre:
    case SNil{}:
      %Equal.sym(Bool, U32.is_eq(p, 0), Nat.is_eq(U32.to_nat(p), 0n), L.u32_is_eq_nat(p, 0)) : {R.str.prev.if(_, p, t) == None{} : Maybe<&2, Char>}
      %Equal.sym(Nat, U32.to_nat(p), 0n, exact) : {R.str.prev.if(Nat.is_eq(_, 0n), p, t) == None{} : Maybe<&2, Char>}
      {==}
    case SCon{+c, +tail}:
      +n = String.length(tail)
      +s : String = SCon{c, tail ++ t}
      +idx = Equal.sym(Nat, U32.to_nat(p), 1n+n, exact)
      %Equal.sym(Bool, U32.is_eq(p, 0), Nat.is_eq(U32.to_nat(p), 0n), L.u32_is_eq_nat(p, 0)) :
        {R.str.prev.if(_, p, s) == Replay.last(tail, Some{c}) : Maybe<&2, Char>}
      %idx : {R.str.prev.if(Nat.is_eq(_, 0n), p, s) == Replay.last(tail, Some{c}) : Maybe<&2, Char>}
      %Equal.sym(Nat, U32.to_nat(U32.sub(p, 1)), Nat.sub(U32.to_nat(p), 1n), L.u32_sub_nat(p, 1, (%idx : N.le(1n, _); N.zero_le(n)))) :
        {String.get(s, _) == Replay.last(tail, Some{c}) : Maybe<&2, Char>}
      %idx : {String.get(s, Nat.sub(_, 1n)) == Replay.last(tail, Some{c}) : Maybe<&2, Char>}
      %Equal.sym(Nat, Nat.sub(n, 0n), n, N.sub_zero(n)) : {String.get(s, _) == Replay.last(tail, Some{c}) : Maybe<&2, Char>}
      previous(tail, t, c)

def compiled.tags(+node: R.Node, +groups: U32) -> Cap.Tags(Text.engine(R.build(node, groups))):
  Entry.context(Plain.plain(R.build(node, groups)), EntryProg.prog(node), ok => Plain.build(node, groups, ok))

def seed(+xs: List<&2, R.Inst>, +s: String, +p: U32, +before: Maybe<&2, Char>, +init: List<&2, Maybe<&2, U32>>) ->
    {A.answer(A.Engine{Run.prog(xs), ReplayFuel.fuel(xs), False{}, init}, A.At{s, p, before, Nil{}}) ==
      Replay.rooted(s, xs, p, before, init) : A.Answer()}:
  +prog = Run.prog(xs)
  +fuel = ReplayFuel.fuel(xs)
  +runner : Pike.Runner = Pike.Runner{Pike.Engine{prog, fuel, init, False{}}, None{}, None{}, None{}}
  %A.close.next(Nil{}, prog, fuel, init, p, before, String.get(s, 0n)) :
    {Pike.ref(s, runner, p, _) == Replay.rooted(s, xs, p, before, init) : A.Answer()}
  {==}

def at(+node: R.Node, +groups: U32, +pre: String, +tail: String, +p: U32,
    +fit: N.lt(String.length(pre ++ tail), L.pow2(32n)), +idx: {U32.to_nat(p) == String.length(pre) : Nat}) ->
    {Text.finish(pre ++ tail, p, Text.engine(R.build(node, groups)), Text.init(R.build(node, groups))) ==
      Replay.rooted(tail, Plain.insts(node), p, Replay.last(pre, None{}), Text.init(R.build(node, groups))) : A.Answer()}:
  +re = R.build(node, groups)
  +s = pre ++ tail
  +n = String.length(pre)
  +e = Text.engine(re)
  +init = Text.init(re)
  +prog = EntryProg.prog(node)
  +fuel = ReplayFuel.fuel(Plain.insts(node))
  +bound : N.le(U32.to_nat(p), String.length(s)) = (%Equal.sym(Nat, U32.to_nat(p), n, idx) : N.le(_, String.length(s)); within(pre, tail))
  +raw = R.exec.pike(s, p, U32.from_nat(String.length(s)), prog, fuel, init, None{}, None{}, None{}, False{})
  +before = R.str.prev.if(U32.is_eq(p, 0), p, s)
  +suffix = R.str.drop(U32.to_nat(p), s)
  +answer = A.answer(A.Engine{prog, fuel, False{}, init}, A.At{suffix, p, before, Nil{}})
  %Equal.sym(String, tail, suffix, StringWitness.suffix(pre, tail, s, p, idx, {==})) :
    {Text.finish(s, p, e, init) == Replay.rooted(_, Plain.insts(node), p, Replay.last(pre, None{}), init) : A.Answer()}
  %prev(pre, tail, p, idx) : {Text.finish(s, p, e, init) == Replay.rooted(suffix, Plain.insts(node), p, _, init) : A.Answer()}
  Equal.trans(A.Answer(), Text.finish(s, p, e, init), raw, answer,
    Text.plain.actual(re, s, p, init, fit, bound, compiled.tags(node, groups)),
    Equal.trans(A.Answer(), raw, answer, Replay.rooted(suffix, Plain.insts(node), p, before, init),
      Text.exact(s, p, prog, fuel, init, fit, bound), seed(Plain.insts(node), suffix, p, before, init)))


def word(+p: U32, +limit: Nat, fit: N.lt(U32.to_nat(p), limit), cap: N.le(limit, L.pow2(32n))) -> {Pack.advance(U32.to_nat(p), 0) == p : U32}:
  Pack.advance_value(p, limit, fit, cap)

def prefix.idx(+pre: String, +tail: String, +p: U32, +limit: Nat, fit: N.lt(String.length(pre ++ tail), limit),
    idx: {U32.to_nat(p) == String.length(pre) : Nat}) -> N.lt(U32.to_nat(p), limit):
  %Equal.sym(Nat, U32.to_nat(p), String.length(pre), idx) : N.lt(_, limit)
  N.lt_of_le_of_lt(String.length(pre), String.length(pre ++ tail), limit, within(pre, tail), fit)

def prefix.word(+pre: String, +p: U32, idx: {U32.to_nat(p) == String.length(pre) : Nat}, result: {Pack.advance(U32.to_nat(p), 0) == p : U32}) ->
    {Pack.advance(String.length(pre), 0) == p : U32}:
  %idx : {Pack.advance(_, 0) == p : U32}
  result

def before.root(+node: R.Node, +groups: U32, +pre: String, +tail: String, +p: U32,
    index: {Pack.advance(String.length(pre), 0) == p : U32}, +code: C.Bounded<Plain.insts(node)>,
    dead: First.Dead(String.length(pre), pre ++ tail, Plain.insts(node), None{}, code),
    resume: {Text.finish(pre ++ tail, p, Text.engine(R.build(node, groups)), Text.init(R.build(node, groups))) ==
      Replay.rooted(tail, Plain.insts(node), p, Replay.last(pre, None{}), Text.init(R.build(node, groups))) : A.Answer()}) ->
    {Text.finish(pre ++ tail, p, Text.engine(R.build(node, groups)), Text.init(R.build(node, groups))) ==
      Replay.rooted(pre ++ tail, Plain.insts(node), 0, None{}, Text.init(R.build(node, groups))) : A.Answer()}:
  +re = R.build(node, groups)
  +xs = Plain.insts(node)
  +s = pre ++ tail
  +init = Text.init(re)
  +lhs = Text.finish(s, p, Text.engine(re), init)
  +rhs = Replay.rooted(s, xs, 0, None{}, init)
  +prev = Replay.last(pre, None{})
  +goto = Replay.rooted(tail, xs, p, prev, init)
  Equal.trans(A.Answer(), lhs, goto, rhs, resume,
    Equal.sym(A.Answer(), rhs, goto,
      (%index : {rhs == Replay.rooted(tail, xs, _, prev, init) : A.Answer()}
        Restart.restart(pre, tail, xs, 0, None{}, init, code, Restart.zero(node), dead))))

def word.limited(+p: U32, +limit: Nat, fit: N.lt(U32.to_nat(p), limit), cap: StringWitness.Limit<limit>) ->
    {Pack.advance(U32.to_nat(p), 0) == p : U32}:
  word(p, limit, fit, Route.limit.le(limit, L.pow2(32n), StringWitness.word(limit, cap)))

def at.limited(+node: R.Node, +groups: U32, +pre: String, +tail: String, +p: U32, +limit: Nat,
    cap: StringWitness.Limit<limit>, fit: N.lt(String.length(pre ++ tail), limit), idx: {U32.to_nat(p) == String.length(pre) : Nat}) ->
    {Text.finish(pre ++ tail, p, Text.engine(R.build(node, groups)), Text.init(R.build(node, groups))) ==
      Replay.rooted(tail, Plain.insts(node), p, Replay.last(pre, None{}), Text.init(R.build(node, groups))) : A.Answer()}:
  at(node, groups, pre, tail, p, (%StringWitness.word(limit, cap) : N.lt(String.length(pre ++ tail), _); fit), idx)

def before.split(+node: R.Node, +groups: U32, +s: String, +p: U32, +limit: Nat, +cap: StringWitness.Limit<limit>, +fit: N.lt(String.length(s), limit),
    +code: C.Bounded<Plain.insts(node)>, cut: Split(s, U32.to_nat(p)), dead: First.Dead(U32.to_nat(p), s, Plain.insts(node), None{}, code)) ->
    {Text.finish(s, p, Text.engine(R.build(node, groups)), Text.init(R.build(node, groups))) ==
      Replay.rooted(s, Plain.insts(node), 0, None{}, Text.init(R.build(node, groups))) : A.Answer()}:
  (+pre, (+count, +same)) = cut
  +tail = R.str.drop(U32.to_nat(p), s)
  +r = R.build(node, groups)
  +xs = Plain.insts(node)
  +init = Text.init(r)
  +src = pre ++ tail
  +exact = Equal.sym(Nat, String.length(pre), U32.to_nat(p), count)
  +within : N.lt(String.length(src), limit) = (%same : N.lt(String.length(_), limit); fit)
  +index = prefix.word(pre, p, exact, word.limited(p, limit, prefix.idx(pre, tail, p, limit, within, exact), cap))
  +whole = Replay.rooted(s, xs, 0, None{}, init)
  +pref = Replay.rooted(src, xs, 0, None{}, init)
  +left = Text.finish(s, p, Text.engine(r), init)
  +right = Text.finish(src, p, Text.engine(r), init)
  Equal.trans(A.Answer(), left, right, whole,
    Equal.cong(String, A.Answer(), text => Text.finish(text, p, Text.engine(r), init), s, src, same),
    Equal.trans(A.Answer(), right, pref, whole,
      before.root(node, groups, pre, tail, p, index, code,
        (%same : First.Dead(String.length(pre), _, xs, None{}, code)
         %Equal.sym(Nat, String.length(pre), U32.to_nat(p), count) : First.Dead(_, s, xs, None{}, code)
         dead),
        at.limited(node, groups, pre, tail, p, limit, cap, within, exact)),
      Equal.cong(String, A.Answer(), text => Replay.rooted(text, xs, 0, None{}, init), src, s, Equal.sym(String, s, src, same))))

def earlier(+node: R.Node, +groups: U32, +s: String, +p: U32, +j: Nat, +limit: Nat, cap: StringWitness.Limit<limit>, fit: N.lt(String.length(s), limit),
    +code: C.Bounded<Plain.insts(node)>, inrange: N.le(U32.to_nat(p), String.length(s)), early: N.le(U32.to_nat(p), j), dead: First.Dead(j, s, Plain.insts(node), None{}, code)) ->
    {Text.finish(s, p, Text.engine(R.build(node, groups)), Text.init(R.build(node, groups))) ==
      Replay.rooted(s, Plain.insts(node), 0, None{}, Text.init(R.build(node, groups))) : A.Answer()}:
  before.split(node, groups, s, p, limit, cap, fit, code, split(U32.to_nat(p), s, inrange),
    First.shorten(U32.to_nat(p), j, s, Plain.insts(node), None{}, code, early, dead))
