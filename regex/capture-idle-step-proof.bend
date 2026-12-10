import Base
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Packed
import ./byte-pike-run-proof.bend as Input
import ./capture-activate-proof.bend as Activate
import ./capture-cache-table-proof.bend as Cache
import ./capture-exit-proof.bend as Exit
import ./capture-loop-idle-proof.bend as Move
import ./capture-proof.bend as Cap
import ./capture-spin-refine-proof.bend as Refine
import ./pike-skip-proof.bend as Pike
import ../encoding/utf8-spec.bend as S
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

type Fixed is Data:
  Fixed{src: Input.Source, env: Cache.Machine, init: List<&2, Maybe<&2, U32>>, start: Maybe<&2, List<&2, R.Inst>>,
    lead: Maybe<&2, List<&2, R.Inst>>, asc: Maybe<&2, R.Asc>, cap: U32, depth: Nat}

def runner(fix: Fixed) -> Pike.Runner:
  Fixed{_, env, init, start, lead, asc, _, _} = fix
  Pike.Runner{Refine.engine(env, init), start, lead, asc}

def source(fix: Fixed) -> Input.Source:
  Fixed{src, _, _, _, _, _, _, _} = fix
  src

def whole(fix: Fixed) -> String:
  Fixed{src, _, _, _, _, _, _, _} = fix
  Input.source.whole(src)

def iterate(+fuel: Nat, fix: Fixed, state: R.Qa) -> Input.Answer():
  Fixed{+src, env, init, start, _, asc, cap, _} = fix
  Exit.run(fuel, state, Input.source.len(src), env, Cap.offsets(Input.source.whole(src), init), start, asc, cap)

def after(fix: Fixed, rb: R.Rb, snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, -ar: R.Ar, +min: Nat) -> Type:
  Fixed{+src, env, init, start, _, _, cap, d} = fix
  Activate.After(rb, snap, hist, d, cap, ix, env, ar, min, Cap.offsets(Input.source.whole(src), init), start)

def resume(fix: Fixed, rb: R.Rb, snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, ar: R.Ar) -> R.Qa:
  Fixed{src, _, init, _, _, _, +cap, _} = fix
  Cache.Snapshot{_, tab, n} = snap
  R.qa.from(R.rq.of(rb, T.reify(R.Tr, tab), ix, n, cap), ar, Cap.offsets(Input.source.whole(src), init), cap)

def idle(fix: Fixed, snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +i: U32, +c: U32, +w: U32, ar: R.Ar, +same: Bool) -> R.Qa:
  Cache.Snapshot{_, tab, n} = snap
  R.Qa{T.reify(U32, Packed.tree(whole(fix))), T.reify(R.Tr, tab), ix, n, row, i, R.Dc{c, w}, R.QIdle{ar}, same}

def ready(fix: Fixed, +i: U32, +c: U32) -> R.Rb:
  Fixed{src, env, init, start, _, asc, _, _} = fix
  Move.restart(src, Refine.engine(env, init), start, asc, i, c)

def IdleRound(+fuel: Nat, +fix: Fixed, +snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +i: U32, +c: U32, +w: U32,
    -ar: R.Ar, +same: Bool) -> Type:
  {iterate(1n+fuel, fix, idle(fix, snap, ix, row, i, c, w, ar, same)) == iterate(fuel, fix, resume(fix, ready(fix, (i + w : U32), c), snap, ix, ar)) : Input.Answer()}

def drive(+fuel: Nat, fix: Fixed, snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +i: U32, +c: U32, +w: U32,
    -ar: R.Ar, +same: Bool) -> IdleRound(fuel, fix, snap, ix, row, i, c, w, ar, same):
  Fixed{+src, +env, +init, +start, _, +asc, +cap, _} = fix
  Cache.Snapshot{_, +tab, +n} = snap
  Move.round(env, src, fuel, init, start, asc, cap, T.reify(R.Tr, tab), ix, n, row, i, c, w, ar, same)

def model(+fix: Fixed, +tail: String, +p: U32, +st: R.Vm) -> Input.Answer():
  Input.output(whole(fix), Pike.ref(tail, runner(fix), p, st))

def rb(+fix: Fixed, +i: U32, +dc: R.Dc, +st: R.Vm) -> R.Rb:
  +s = whole(fix)
  R.Rb{T.reify(U32, Packed.tree(s)), i, dc, Cap.vm.state(Cap.Utf8Offsets{s}, st)}

def Below(+fuel: Nat, fix: Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, -ar: R.Ar, +min: Nat) -> Type:
  Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +d} = fix
  +fix0 = {Fixed{src, env, init, start, lead, asc, cap, d} : Fixed}
  (@+tail:String -> @+p:U32 -> @+i:U32 -> @+dc:R.Dc -> @+st:R.Vm -> @+ref:R.Vm -> N.le(1n+String.length(tail), fuel) -> S.scalars(tail) ->
    Input.At(Input.source.whole(src), tail, p, i) -> Input.Read(src, i, dc) -> Input.Aligned(src, tail, p, i, dc) ->
    {Pike.observed(st, runner(fix0), String.get(tail, 0n)) == Pike.observed(ref, runner(fix0), String.get(tail, 0n)) : R.Sc} ->
    after(fix0, rb(fix0, i, dc, st), snap, hist, ix, ar, min) ->
    {iterate(fuel, fix0, resume(fix0, rb(fix0, i, dc, st), snap, ix, ar)) == model(fix0, tail, p, ref) : Input.Answer()})

def move.after(+fix: Fixed, -before: R.Rb, -next: R.Rb, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, -ar: R.Ar, +min: Nat,
    link: {before == next : R.Rb}, fact: after(fix, before, snap, hist, ix, ar, min)) -> after(fix, next, snap, hist, ix, ar, min):
  %link : after(fix, _, snap, hist, ix, ar, min)
  fact

def resume.correct(+fuel: Nat, fix: Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, -ar: R.Ar, +min: Nat,
    +tail: String, +p: U32, +j: U32, +c: U32, below: Below(fuel, fix, snap, hist, ix, ar, min),
    act: after(fix, ready(fix, j, c), snap, hist, ix, ar, min),
    next: Move.Next(source(fix), runner(fix), fuel, tail, p, c, ready(fix, j, c))) ->
    {iterate(fuel, fix, resume(fix, ready(fix, j, c), snap, ix, ar)) == Input.output(whole(fix), Pike.plain.at(tail, p, c, Move.runner.engine(runner(fix)))) : Input.Answer()}:
  Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +d} = fix
  (+suffix, (+pos, (+i, (+dc, (+st, (+ref, (budget, (valid, (at, (rd, (aligned, (+link, (scan, answer))))))))))))) = next
  +k = {Fixed{src, env, init, start, lead, asc, cap, d} : Fixed}
  -before = ready(k, j, c)
  -new = rb(k, i, dc, st)
  -want = Input.output(whole(k), Pike.plain.at(tail, p, c, Refine.engine(env, init)))
  %Equal.sym(R.Rb, before, new, link) : {iterate(fuel, k, resume(k, _, snap, ix, ar)) == want : Input.Answer()}
  %Equal.sym(Move.InputAnswer(), Pike.plain.at(tail, p, c, Refine.engine(env, init)), Pike.ref(suffix, runner(k), pos, ref), answer) :
    {iterate(fuel, k, resume(k, new, snap, ix, ar)) == Input.output(whole(k), _) : Input.Answer()}
  below(suffix, pos, i, dc, st, ref, budget, valid, at, rd, aligned, scan, move.after(k, before, new, snap, hist, ix, ar, min, link, act))

def step(+fuel: Nat, fix: Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, -ar: R.Ar, +min: Nat,
    +tail: String, +p: U32, +i: U32, +c: U32, +w: U32, +row: U32, +same: Bool, +ref: R.Vm,
    scan: {R.Sc{Nil{}, None{}, False{}} == Pike.observed(ref, runner(fix), Some{Chr{c}}) : R.Sc},
    below: Below(fuel, fix, snap, hist, ix, ar, min),
    act: after(fix, ready(fix, (i + w : U32), c), snap, hist, ix, ar, min),
    next: Move.Next(source(fix), runner(fix), fuel, tail, (p + 1 : U32), c, ready(fix, (i + w : U32), c))) ->
    {iterate(1n+fuel, fix, idle(fix, snap, ix, row, i, c, w, ar, same)) == model(fix, SCon{Chr{c}, tail}, p, ref) : Input.Answer()}:
  Fixed{+src, Cache.Machine{+prog, +closeFuel, +slots, +any}, +init, +start, +lead, +asc, +cap, +d} = fix
  +k = {Fixed{src, Cache.Machine{prog, closeFuel, slots, any}, init, start, lead, asc, cap, d} : Fixed}
  +e = {Pike.Engine{prog, closeFuel, init, any} : Pike.Engine}
  +j = (i + w : U32)
  +pos = (p + 1 : U32)
  -call = iterate(1n+fuel, k, idle(k, snap, ix, row, i, c, w, ar, same))
  -rest = iterate(fuel, k, resume(k, ready(k, j, c), snap, ix, ar))
  -at = Input.output(whole(k), Pike.plain.at(tail, pos, c, e))
  -want = model(k, SCon{Chr{c}, tail}, p, ref)
  +seed = Pike.ref.next(tail, c, e, start, lead, asc, p, ref, R.Sc{Nil{}, None{}, False{}}, scan)
  Equal.trans(Input.Answer(), call, rest, want, drive(fuel, k, snap, ix, row, i, c, w, ar, same),
    Equal.trans(Input.Answer(), rest, at, want, resume.correct(fuel, k, snap, hist, ix, ar, min, tail, pos, j, c, below, act, next),
      Equal.cong(Move.InputAnswer(), Input.Answer(), Input.output(whole(k)), Pike.plain.at(tail, pos, c, e), Pike.ref(SCon{Chr{c}, tail}, runner(k), p, ref),
        Equal.sym(Move.InputAnswer(), Pike.ref(SCon{Chr{c}, tail}, runner(k), p, ref), Pike.plain.at(tail, pos, c, e), seed))))
