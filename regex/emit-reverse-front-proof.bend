import Base
import ./regex.bend as R
import ./emit-accepting-path-proof.bend as E
import ./pike-path-forward-proof.bend as F
import ./pike-path-text-proof.bend as Text
import ./bit-dfa-context-proof.bend as Dfa
import ./closure-graph-proof.bend as G
import ./closure-coverage-proof.bend as C
import ./closure-sound-proof.bend as Sound
import ./closure-range-proof.bend as Range
import ./closure-reach-proof.bend as In
import ./dfa-lead-closure-proof.bend as Cover
import ./dfa-first-proof.bend as Member
import ./emit-target-proof.bend as Target
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def none(+q: U32, eq: {None{} == Some{q} : Maybe<&2, U32>}) -> Empty:
  B.false_ne_true()(Equal.cong(Maybe<&2, U32>, Bool, Maybe.is_some(&2, U32), None{}, Some{q}, eq))

def address(+x: U32, +q: U32, eq: {Some{x} == Some{q} : Maybe<&2, U32>}) -> {x == q : U32}:
  Equal.cong(Maybe<&2, U32>, U32, opt => Maybe.default(&2, U32, opt, 0), Some{x}, Some{q}, eq)

def member(op: R.Inst, side: F.Branch, +pc: U32, +dst: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    choice: {F.branch(op, side) == Some{dst} : Maybe<&2, U32>}) -> Cover.In(dst, G.edges(Some{op}, pc, prev, next)):
  match op side:
    case R.ISplit{+x, +y} F.Primary{}:
      %address(x, dst, choice) : Cover.In(_, [x, y])
      Member.ref.head(x, [y])
    case R.ISplit{+x, +y} F.Secondary{}:
      %address(y, dst, choice) : Cover.In(_, [x, y])
      In.skip(x, y, [y], Member.ref.head(y, Nil{}))
    case R.IJmp{+x} _:
      %address(x, dst, choice) : Cover.In(_, [x])
      Member.ref.head(x, Nil{})
    case R.ISet{_, _} _:
      Empty.absurd(Cover.In(dst, Nil{}), none(dst, choice))
    case R.ISave{_} _:
      Empty.absurd(Cover.In(dst, [(pc + 1 : U32)]), none(dst, choice))
    case R.IAssert{k} _:
      Empty.absurd(Cover.In(dst, G.assertions(R.assert.ok(k, prev, next), pc)), none(dst, choice))
    case R.IMatch{} _:
      Empty.absurd(Cover.In(dst, Nil{}), none(dst, choice))

def branch(+op: R.Inst, +side: F.Branch, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +pc: U32, +dst: U32,
    edge: E.Edge(F.Branch{op, side, dst}, Dfa.program(xs), pc)) -> Cover.In(dst, G.succ(C.graph(C.Context{xs, prev, next}), pc)):
  (inst, pick) = edge
  %Equal.sym(Maybe<&2, R.Inst>, R.trie.at(R.Inst, Dfa.program(xs), pc), Some{op}, inst) : Cover.In(dst, G.edges(_, pc, prev, next))
  member(op, side, pc, dst, prev, next, pick)

def Advance(+xs: List<&2, R.Inst>, +pc: U32, +c: U32, +rest: String, +end: U32) -> Data:
  +Sigma<Bool, neg => +Sigma<List<&2, R.Item>, items =>
    +Sigma<N.lt(U32.to_nat(pc), 32n), _ => +Sigma<{R.trie.at(R.Inst, Dfa.program(xs), pc) == Some{R.ISet{neg, items}} : Maybe<&2, R.Inst>}, _ =>
      +Sigma<{Bool.xor(neg, R.items.has(items, c)) == True{} : Bool}, _ => +Sigma<Target.At(Dfa.size(xs), (pc + 1 : U32)), _ =>
        E.Match(Dfa.program(xs), (pc + 1 : U32), end, rest)>>>>>>

def more(+xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +pc: U32, +c: U32, +neg: Bool, +items: List<&2, R.Item>,
    +rest: String, +end: U32, +code: C.Code(C.Context{xs, None{}, None{}}), +inside: Target.At(Dfa.size(xs), pc),
    edge: E.Edge(F.Char{c, neg, items}, Dfa.program(xs), pc), tail: E.Match(Dfa.program(xs), (pc + 1 : U32), end, rest)) ->
    Advance(xs, pc, c, rest, end):
  (+fit, program) = code
  (+inst, holds) = edge
  +range : N.lt(1n+U32.to_nat(pc), Dfa.size(xs)) = (
    %inst : Target.Lookup(_, U32.to_nat(pc), Dfa.size(xs))
    Target.trie(xs, pc, fit, inside, program))
  (neg, (items, (N.lt_of_lt_of_le(U32.to_nat(pc), Dfa.size(xs), 32n, inside, fit), (inst, (holds, (Range.inc(pc, Dfa.size(xs), fit, range), tail))))))

def Front(s: String, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +seed: U32, +end: U32) -> Data:
  match s:
    case SNil{}:
      Sound.Reach(C.graph(C.Context{xs, prev, next}), [seed], end)
    case SCon{Chr{+c}, +rest}:
      +Sigma<U32, pc => +Sigma<Sound.Reach(C.graph(C.Context{xs, prev, next}), [seed], pc), _ => Advance(xs, pc, c, rest, end)>>

def seek(ms: E.Moves(), +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +seed: U32, +pc: U32, +end: U32,
    +code: C.Code(C.Context{xs, None{}, None{}}), live: Target.At(Dfa.size(xs), pc),
    reach: Sound.Reach(C.graph(C.Context{xs, prev, next}), [seed], pc), trace: E.Trace(ms, Dfa.program(xs), pc, end)) ->
    Front(Text.text(ms), xs, prev, next, seed, end):
  match ms:
    case Nil{}:
      %trace : Sound.Reach(C.graph(C.Context{xs, prev, next}), [seed], _)
      reach
    case Con{F.Char{c, neg, items}, +tail}:
      (edge, rest) = trace
      (pc, (reach, more(xs, prev, next, pc, c, neg, items, Text.text(tail), end, code, live, edge, (tail, ({==}, rest)))))
    case Con{F.Branch{op, side, +dst}, tail}:
      (first, rest) = trace
      +ctx : C.Context = C.Context{xs, prev, next}
      +g = C.graph(ctx)
      +edge = branch(op, side, xs, prev, next, pc, dst, first)
      seek(tail, xs, prev, next, seed, dst, end, code,
        Range.at(G.succ(g, pc), Dfa.size(xs), dst, C.children(ctx, pc, code, live), edge), Sound.follow(g, [seed], pc, dst, reach, edge), rest)
    case Con{F.Save{_}, tail}:
      (bad, _) = trace
      Empty.absurd(Front(Text.text(tail), xs, prev, next, seed, end), bad)
    case Con{F.Assert{_}, tail}:
      (bad, _) = trace
      Empty.absurd(Front(Text.text(tail), xs, prev, next, seed, end), bad)

def first(+s: String, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +seed: U32, +end: U32,
    code: C.Code(C.Context{xs, None{}, None{}}), live: Target.At(Dfa.size(xs), seed), path: E.Match(Dfa.program(xs), seed, end, s)) ->
    Front(s, xs, prev, next, seed, end):
  (+ms, (exact, trace)) = path
  %exact : Front(_, xs, prev, next, seed, end)
  seek(ms, xs, prev, next, seed, seed, end, code, live, (Sound.Root{}, Member.ref.head(seed, Nil{})), trace)
