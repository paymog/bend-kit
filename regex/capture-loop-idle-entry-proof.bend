import Base
import ./regex.bend as R
import ./capture-activate-proof.bend as Activate
import ./byte-pike-run-proof.bend as Input
import ./capture-cache-round-proof.bend as Round
import ./capture-idle-cache-proof.bend as Idle
import ./capture-idle-step-proof.bend as Loop
import ./capture-live-same-proof.bend as Live
import ./capture-live-warm-proof.bend as Warm
import ./capture-loop-idle-proof.bend as Move
import ./capture-loop-induct-proof.bend as Induct
import ./capture-loop-resume-proof.bend as Resume
import ./capture-loop-terminal-proof.bend as Term
import ./pike-skip-proof.bend as Pike
import ./capture-spin-refine-proof.bend as Refine
import ./capture-cache-capacity-proof.bend as Capacity
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-buffer-proof.bend as Buffer
import ./capture-cold-round-proof.bend as Cold
import ./capture-reset-proof.bend as Reset
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def EmptyBuffers(-ar: R.Ar, +hist: Cache.History, +env: Cache.Machine) -> Type:
  (&d: Nat -> &old: T.Tree<R.Th> -> &spare: T.Tree<R.Th> -> &used: U32 ->
    {ar == Cold.old.buffer(old, spare, used, d, None{}) : R.Ar} & Activate.Buffers(old, spare, d, hist, env))

def reserve(-ar: R.Ar, +d: Nat, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +used: U32, +hist: Cache.History, +env: Cache.Machine,
    exact: {ar == Cold.old.buffer(old, spare, used, d, None{}) : R.Ar}, depth: N.lt(d, 32n),
    holds: Capacity.Reserves(hist, env, Buffer.capacity(ar))) -> Capacity.Reserves(hist, env, L.pow2(d)):
  %Reset.cap.nat(d, depth) : Capacity.Reserves(hist, env, _)
  %exact : Capacity.Reserves(hist, env, Buffer.capacity(_))
  holds

def buffers(-ar: R.Ar, -q: R.Qst, +room: Nat, +hist: Cache.History, +env: Cache.Machine,
    pre: Cold.ready(ar, q, R.Vm{Nil{}, None{}}, room, hist, env)) -> {q == R.QIdle{ar} : R.Qst} & EmptyBuffers(ar, hist, env):
  ((status, (+d, (+old, (+spare, (+used, (+exact, (+depth, (_, (_, (a, (b, _))))))))))), history) = pre
  (status, (d, (old, (spare, (used, (exact, (depth, (a, (b, reserve(ar, d, old, spare, used, hist, env, exact, depth, history))))))))))

def resume(+f: Nat, fix: Loop.Fixed, snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>,
    +tail: String, +p: U32, +i: U32, +c: U32, +row: U32, +dc: R.Dc, -ar: R.Ar, -q: R.Qst, +same: Bool, +lim: Nat,
    dep: N.lt(Live.Depth(fix), 32n), cap: N.le(U32.to_nat(Live.CacheCap(fix)), L.pow2(Live.Depth(fix))),
    max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(R.seed.id())),
    ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    sized: {lim == L.pow2(31n) : Nat}, fit: N.lt(Cold.fuel(Live.Engine(fix)), lim),
    first: Idle.FirstSet(Warm.start(fix), Warm.program(fix), Cold.fuel(Live.Engine(fix))),
    loaded: {q == R.QIdle{ar} : R.Qst} & EmptyBuffers(ar, hist, Live.Engine(fix)),
    next: (&w: U32 -> {dc == R.Dc{c, w} : R.Dc} &
      Move.Next(Loop.source(fix), Loop.runner(fix), f, tail, (p + 1 : U32), c, Loop.ready(fix, (i + w : U32), c))),
    pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), below: Induct.Goal(f, fix)) ->
    {Loop.iterate(1n+f, fix, Term.qa(fix, snap, ix, row, i, dc, q, same)) == Loop.model(fix, SCon{Chr{c}, tail}, p, R.Vm{Nil{}, None{}}) : Input.Answer()}:
  Cache.Snapshot{+rows, +tab, +n} = snap
  (status, (+d, (+old, (+spare, (+used, (exact, buffers)))))) = loaded
  (+w, (decoded, relocated)) = next
  +s = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
  -known = Cold.old.buffer(old, spare, used, d, None{})
  -qa = Term.qa(fix, s, ix, row, i, dc, q, same)
  -actual = Loop.idle(fix, s, ix, row, i, c, w, known, same)
  -want = Loop.model(fix, SCon{Chr{c}, tail}, p, R.Vm{Nil{}, None{}})
  came : {qa == actual : R.Qa} = (
    %Equal.sym(R.Dc, dc, R.Dc{c, w}, decoded) :
      {Term.qa(fix, s, ix, row, i, _, q, same) == actual : R.Qa}
    %Equal.sym(R.Qst, q, R.QIdle{ar}, status) :
      {Term.qa(fix, s, ix, row, i, R.Dc{c, w}, _, same) == actual : R.Qa}
    Equal.cong(R.Ar, R.Qa, a => Loop.idle(fix, s, ix, row, i, c, w, a, same), ar, known, exact))
  Equal.trans(Input.Answer(), Loop.iterate(1n+f, fix, qa), Loop.iterate(1n+f, fix, actual), want,
    Equal.cong(R.Qa, Input.Answer(), a => Loop.iterate(1n+f, fix, a), qa, actual, came),
    Resume.idle.step(f, fix, s, hist, ix, tail, p, i, c, w, row, same, old, spare, used, d, lim, dep, cap, max, ready,
      buffers, sized, fit, first, relocated, pike, below))

def advanced(+f: Nat, src: Input.Source, e: Pike.Engine, +start: Maybe<&2, List<&2, R.Inst>>, +lead: Maybe<&2, List<&2, R.Inst>>,
    +asc: Maybe<&2, R.Asc>, +tail: String, +p: U32, +i: U32, +dc: R.Dc, +c: U32,
    bound: Input.Bound(src), seed: Input.CanSeed(Pike.Runner{e, start, lead, asc}), shape: Input.Coherent(Pike.Runner{e, start, lead, asc}),
    safe: Pike.SafeLead(lead, asc, tail, (p + 1 : U32), c, e), moved: Induct.Moved(f, src, tail, c, p, i, dc)) ->
    (&w: U32 -> {dc == R.Dc{c, w} : R.Dc} &
      Move.Next(src, Pike.Runner{e, start, lead, asc}, f, tail, (p + 1 : U32), c, Move.restart(src, e, start, asc, (i + w : U32), c))):
  Input.Source{+whole, +len, +limit} = src
  Pike.Engine{+prog, +fuel, +init, +any} = e
  (+w, (same, (+peek, ((budget, (valid, (_, (read, cur)))), (at, (off, head)))))) = moved
  +x = {Input.Source{whole, len, limit} : Input.Source}
  +eng = {Pike.Engine{prog, fuel, init, any} : Pike.Engine}
  next = Move.next(lead, asc, x, eng, start, f, tail, (p + 1 : U32), (i + w : U32), c, peek,
    bound, budget, valid, at, read, cur, off, head, seed, safe, shape)
  (w, (same, next))

def next(+f: Nat, fix: Loop.Fixed, +tail: String, +p: U32, +i: U32, +dc: R.Dc, +c: U32,
    bound: Input.Bound(Loop.source(fix)), seed: Input.CanSeed(Loop.runner(fix)), shape: Input.Coherent(Loop.runner(fix)),
    safe: Pike.LeadOK(Loop.runner(fix), tail, (p + 1 : U32), c), moved: Induct.Moved(f, Loop.source(fix), tail, c, p, i, dc)) ->
    (&w: U32 -> {dc == R.Dc{c, w} : R.Dc} &
      Move.Next(Loop.source(fix), Loop.runner(fix), f, tail, (p + 1 : U32), c, Loop.ready(fix, (i + w : U32), c))):
  Loop.Fixed{+src, +env, +init, +start, +lead, +asc, _, _} = fix
  advanced(f, src, Refine.engine(env, init), start, lead, asc, tail, p, i, dc, c, bound, seed, shape, safe, moved)

def round(+f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>,
    +tail: String, +p: U32, +i: U32, +c: U32, +row: U32, +dc: R.Dc, -ar: R.Ar, -q: R.Qst, +same: Bool, +lim: Nat, +room: Nat,
    dep: N.lt(Live.Depth(fix), 32n), cap: N.le(U32.to_nat(Live.CacheCap(fix)), L.pow2(Live.Depth(fix))),
    max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(R.seed.id())),
    ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    sized: {lim == L.pow2(31n) : Nat}, fit: N.lt(Cold.fuel(Live.Engine(fix)), lim),
    first: Idle.FirstSet(Warm.start(fix), Warm.program(fix), Cold.fuel(Live.Engine(fix))),
    loaded: Cold.ready(ar, q, R.Vm{Nil{}, None{}}, room, hist, Live.Engine(fix)),
    cursor: Induct.Cursor(1n+f, Loop.source(fix), SCon{Chr{c}, tail}, p, i, dc),
    +bound: Input.Bound(Loop.source(fix)), seed: Input.CanSeed(Loop.runner(fix)), shape: Input.Coherent(Loop.runner(fix)),
    safe: Pike.LeadOK(Loop.runner(fix), tail, (p + 1 : U32), c),
    pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), below: Induct.Goal(f, fix)) ->
    {Loop.iterate(1n+f, fix, Term.qa(fix, snap, ix, row, i, dc, q, same)) == Loop.model(fix, SCon{Chr{c}, tail}, p, R.Vm{Nil{}, None{}}) : Input.Answer()}:
  resume(f, fix, snap, hist, ix, tail, p, i, c, row, dc, ar, q, same, lim, dep, cap, max, ready, sized, fit, first,
    buffers(ar, q, room, hist, Live.Engine(fix), loaded),
    next(f, fix, tail, p, i, dc, c, bound, seed, shape, safe, Induct.move(f, Loop.source(fix), tail, c, p, i, dc, bound, cursor)), pike, below)
