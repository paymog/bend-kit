import Base
import ./regex.bend as R
import ./byte-pike-run-proof.bend as Input
import ./capture-close-proof.bend as Close
import ./capture-learn-proof.bend as Learn
import ./capture-same-proof.bend as Same
import ./capture-seed-cover-proof.bend as Seed
import ./dfa-first-proof.bend as First
import ./dfa-search-proof.bend as Context
import ./pike-skip-proof.bend as Pike
import bend-mathlib@0.8.0.0/nat.bend as N

def Answer() -> Data:
  Maybe<&2, List<&2, Maybe<&2, U32>>>

def congruent(s: String, +r: Pike.Runner, +p: U32, +st: R.Vm, +ref: R.Vm,
    same: {Pike.observed(st, r, String.get(s, 0n)) == Pike.observed(ref, r, String.get(s, 0n)) : R.Sc}) ->
    {Pike.ref(s, r, p, st) == Pike.ref(s, r, p, ref) : Answer()}:
  match s r:
    case SNil{} Pike.Runner{+e, +start, +lead, +asc}:
      +runner = {Pike.Runner{e, start, lead, asc} : Pike.Runner}
      %Equal.sym(Answer(), Pike.ref(SNil{}, runner, p, st), R.run.end(Pike.observed(st, runner, None{})), Input.ref.eof(runner, p, st)) : {_ == Pike.ref(SNil{}, runner, p, ref) : Answer()}
      %Equal.sym(Answer(), Pike.ref(SNil{}, runner, p, ref), R.run.end(Pike.observed(ref, runner, None{})), Input.ref.eof(runner, p, ref)) : {R.run.end(Pike.observed(st, runner, None{})) == _ : Answer()}
      Equal.cong(R.Sc, Answer(), R.run.end, Pike.observed(st, runner, None{}), Pike.observed(ref, runner, None{}), same)
    case SCon{Chr{+c}, +tail} Pike.Runner{+e, +start, +lead, +asc}:
      +s0 = {SCon{Chr{c}, tail} : String}
      +runner = {Pike.Runner{e, start, lead, asc} : Pike.Runner}
      +sc = Pike.observed(st, runner, Some{Chr{c}})
      +l = Pike.ref(s0, runner, p, st)
      +r0 = Pike.ref(s0, runner, p, ref)
      +next = Pike.ref(tail, runner, (p + 1 : U32), Pike.next.vm(None{}, sc, e, (p + 1 : U32), c, tail))
      Equal.trans(Answer(), l, next, r0, Pike.ref.next(tail, c, e, start, lead, asc, p, st, sc, {==}),
        Equal.sym(Answer(), r0, next, Pike.ref.next(tail, c, e, start, lead, asc, p, ref, sc, same)))

def scan.eq(st: R.Vm, +prog: R.Trie<R.Inst>, +any: Bool, +c: Maybe<&2, Char>) ->
    {Seed.scan.vm(st, prog, any, c) == First.scan.vm(st, prog, c, any) : R.Sc}:
  R.Vm{_, _} = st
  {==}

def interior(+tail: String, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +ref: R.Vm,
    +slots: Nat, +last: U32, +lastEq: {last == R.seed.id() : U32}, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +d: U32, +p: U32, +any: Bool,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, fit: N.le(Same.count(xs), U32.to_nat(last)),
    code: Close.Code(slots, prog), tags: Context.ContextTags(False{}, prog), cover: First.RootCover(start, prog, Some{Chr{d}}),
    seedSafe: Pike.SeedAgrees(start, prog, fuel, (p + 1 : U32), Some{Chr{c}}, Some{Chr{d}}, any, init),
    same: {First.scan.vm(R.Vm{xs, best}, prog, Some{Chr{c}}, any) == First.scan.vm(ref, prog, Some{Chr{c}}, any) : R.Sc}) ->
    {Pike.ref(SCon{Chr{d}, tail}, Pike.Runner{Pike.Engine{prog, fuel, init, any}, start, None{}, None{}}, (p + 1 : U32),
      Learn.replay.lr(R.learn(R.Vm{xs, best}, c, prog, fuel, slots, any), R.Vm{xs, best}, init, (p + 1 : U32), start, Some{Chr{d}})) ==
      Pike.ref(SCon{Chr{c}, SCon{Chr{d}, tail}}, Pike.Runner{Pike.Engine{prog, fuel, init, any}, start, None{}, None{}}, p, ref) : Answer()}:
  +st = {R.Vm{xs, best} : R.Vm}
  +s = {SCon{Chr{d}, tail} : String}
  +e = {Pike.Engine{prog, fuel, init, any} : Pike.Engine}
  +r = {Pike.Runner{e, start, None{}, None{}} : Pike.Runner}
  +j = (p + 1 : U32)
  +current = {Some{Chr{c}} : Maybe<&2, Char>}
  +next = {Some{Chr{d}} : Maybe<&2, Char>}
  +sc = First.scan.vm(st, prog, current, any)
  +lr = R.learn(st, c, prog, fuel, slots, any)
  +after = Learn.replay.lr(lr, st, init, j, start, next)
  +actual = R.run.step(st, prog, fuel, init, start, any, j, Chr{c}, next)
  +model = Pike.next.vm(None{}, sc, e, j, c, s)
  +goal = Pike.ref(SCon{Chr{c}, s}, r, p, ref)
  +cont = Pike.ref(s, r, j, model)
  +skip = R.seed.skip(Nil{}, None{}, start, next)
  first : {First.scan.vm(after, prog, next, any) == First.scan.vm(actual, prog, next, any) : R.Sc} =
    (%scan.eq(after, prog, any, next) : {_ == First.scan.vm(actual, prog, next, any) : R.Sc};
      %scan.eq(actual, prog, any, next) : {Seed.scan.vm(after, prog, any, next) == _ : R.Sc};
      Seed.agrees(skip, xs, best, slots, last, lastEq, prog, fuel, c, d, j, any, init, start, fit, code, tags, cover, {==}))
  sameNext = Equal.trans(R.Sc, First.scan.vm(after, prog, next, any), First.scan.vm(actual, prog, next, any), First.scan.vm(model, prog, next, any), first,
    Input.step.observe(st, prog, fuel, init, start, any, j, c, next, seedSafe))
  Equal.trans(Answer(), Pike.ref(s, r, j, after), cont, goal, congruent(s, r, j, after, model, sameNext),
    Equal.sym(Answer(), goal, cont, Pike.ref.next(s, c, e, start, None{}, None{}, p, ref, sc, same)))
