import Base
import ./regex.bend as R
import ./byte-pike-run-proof.bend as Input
import ./capture-cache-table-proof.bend as Cache
import ./capture-idle-step-proof.bend as Loop
import ./capture-live-same-proof.bend as Live
import ./capture-loop-dispatch-proof.bend as Dispatch
import ./capture-loop-idle-entry-proof.bend as Idle
import ./capture-loop-induct-proof.bend as Induct
import ./capture-loop-live-step-proof.bend as Step
import ./capture-loop-terminal-proof.bend as Term
import ./pike-skip-proof.bend as Pike
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def any(fix: Loop.Fixed) -> Bool:
  Loop.Fixed{_, Cache.Machine{_, _, _, b}, _, _, _, _, _, _} = fix
  b

type Compiled<-fix: Loop.Fixed, -pat: String, -re: R.Regex> is Data:
  Compiled{made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>},
    runner: {Loop.runner(fix) == Pike.runner(re, Live.Init(fix), any(fix)) : Pike.Runner}, coherent: Input.Coherent(Loop.runner(fix))}

def pike(+f: Nat, +fix: Loop.Fixed, +pat: String, +re: R.Regex, bound: Input.Bound(Loop.source(fix)), certificate: Compiled<fix, pat, re>) ->
    Input.Goal(f, Loop.source(fix), Loop.runner(fix)):
  Compiled{made, runner, _} = certificate
  %Equal.sym(Pike.Runner, Loop.runner(fix), Pike.runner(re, Live.Init(fix), any(fix)), runner) : Input.Goal(f, Loop.source(fix), _)
  Input.compiled.loop(f, Loop.source(fix), pat, re, Live.Init(fix), any(fix), bound, made)

def lead(+fix: Loop.Fixed, +pat: String, +re: R.Regex, +s: String, +p: U32, +c: U32, certificate: Compiled<fix, pat, re>) ->
    Pike.LeadOK(Loop.runner(fix), s, p, c):
  Compiled{made, runner, _} = certificate
  %Equal.sym(Pike.Runner, Loop.runner(fix), Pike.runner(re, Live.Init(fix), any(fix)), runner) : Pike.LeadOK(_, s, p, c)
  Pike.lead.for(pat, re, s, p, c, Live.Init(fix), any(fix), made)

def max(+last: U32, bound: N.le(L.pow2(32n), 1n+U32.to_nat(last)), +n: U32) -> N.le(U32.to_nat(n), U32.to_nat(last)):
  N.le_of_lt_succ(U32.to_nat(n), U32.to_nat(last),
    N.lt_of_lt_of_le(U32.to_nat(n), L.pow2(32n), 1n+U32.to_nat(last), L.u32_to_nat_lt(n), bound))

def idle(+c: U32, +tail: String, +f: Nat, +fix: Loop.Fixed, +lim: Nat, +last: U32, +pat: String, +re: R.Regex,
    +cfg: Step.Bounds<fix, lim, last>, +compiled: Compiled<fix, pat, re>,
    +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +p: U32, +i: U32, +dc: R.Dc,
    -ar: R.Ar, -q: R.Qst, +room: Nat, +flag: Bool,
    cursor: Induct.Cursor(1n+f, Loop.source(fix), SCon{Chr{c}, tail}, p, i, dc),
    ready: Induct.Ready(fix, snap, hist, ix, row, R.Vm{Nil{}, None{}}, ar, q, room),
    goal: Induct.Goal(f, fix)) ->
    {Loop.iterate(1n+f, fix, Term.qa(fix, snap, ix, row, i, dc, q, flag)) ==
      Loop.model(fix, SCon{Chr{c}, tail}, p, R.Vm{Nil{}, None{}}) : Input.Answer()}:
  Step.Bounds{+bound, dep, cap, _, _, eq, fuel, +first, _, _} = cfg
  Compiled{+made, +runner, +coherent} = compiled
  (run, (buffers, _)) = ready
  +certificate : Compiled<fix, pat, re> = Compiled{made, runner, coherent}
  nextSeed : Input.CanSeed(Loop.runner(fix)) = pos => prev => next => Step.seed(fix, pos, prev, next, first)
  safe : Pike.LeadOK(Loop.runner(fix), tail, (p + 1 : U32), c) = lead(fix, pat, re, tail, (p + 1 : U32), c, certificate)
  belowPike : Input.Goal(f, Loop.source(fix), Loop.runner(fix)) = pike(f, fix, pat, re, bound, certificate)
  Idle.round(f, fix, snap, hist, ix, tail, p, i, c, row, dc, ar, q, flag, lim, room,
    N.lt_of_le_of_lt(Live.Depth(fix), Nat.add(Live.Depth(fix), 7n), 32n, N.le_add_right(Live.Depth(fix), 7n), dep),
    cap, run, eq, fuel, first, buffers, cursor, bound, nextSeed, coherent, safe, belowPike, goal)

def Verdict(+f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +p: U32, +i: U32,
    +dc: R.Dc, -q: R.Qst, +flag: Bool, +s: String, +st: R.Vm) -> Type:
  {Loop.iterate(f, fix, Term.qa(fix, snap, ix, row, i, dc, q, flag)) == Loop.model(fix, s, p, st) : Input.Answer()}

def eof(+f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>,
    +row: U32, +p: U32, +i: U32, +dc: R.Dc, +st: R.Vm, -ar: R.Ar, -q: R.Qst, +room: Nat, +flag: Bool,
    cursor: Induct.Cursor(1n+f, Loop.source(fix), SNil{}, p, i, dc), ready: Induct.Ready(fix, snap, hist, ix, row, st, ar, q, room)) ->
    Verdict(1n+f, fix, snap, ix, row, p, i, dc, q, flag, SNil{}, st):
  (_, ((loaded, _), _)) = ready
  Dispatch.eof(f, fix, snap, ix, row, i, p, dc, st, ar, q, room, flag, cursor, loaded)

def done(+f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>,
    +row: U32, +p: U32, +i: U32, +dc: R.Dc, +s: String, +best: List<&2, Maybe<&2, U32>>,
    -ar: R.Ar, -q: R.Qst, +room: Nat, +flag: Bool,
    ready: Induct.Ready(fix, snap, hist, ix, row, R.Vm{Nil{}, Some{best}}, ar, q, room)) ->
    Verdict(1n+f, fix, snap, ix, row, p, i, dc, q, flag, s, R.Vm{Nil{}, Some{best}}):
  (_, ((loaded, _), _)) = ready
  Dispatch.done(f, fix, snap, ix, row, i, p, dc, s, best, ar, q, room, flag, loaded)

def live(+c: U32, +tail: String, +h: R.Th, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +f: Nat, +fix: Loop.Fixed, +lim: Nat, +last: U32, +pat: String, +re: R.Regex,
    +cfg: Step.Bounds<fix, lim, last>, +compiled: Compiled<fix, pat, re>, top: N.le(L.pow2(32n), 1n+U32.to_nat(last)),
    +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +p: U32, +i: U32, +dc: R.Dc,
    -ar: R.Ar, -q: R.Qst, +room: Nat, +flag: Bool,
    cursor: Induct.Cursor(1n+f, Loop.source(fix), SCon{Chr{c}, tail}, p, i, dc),
    ready: Induct.Ready(fix, snap, hist, ix, row, R.Vm{Con{h, xs}, best}, ar, q, room), goal: Induct.Goal(f, fix)) ->
    Verdict(1n+f, fix, snap, ix, row, p, i, dc, q, flag, SCon{Chr{c}, tail}, R.Vm{Con{h, xs}, best}):
  belowPike : Input.Goal(f, Loop.source(fix), Loop.runner(fix)) = pike(f, fix, pat, re, Step.bounds(fix, lim, last, cfg), compiled)
  Step.round(f, fix, snap, hist, ix, row, i, c, p, tail, dc, h, xs, best, flag, ar, q, room, lim, last,
    cfg, ready, cursor, (n => max(last, top, n)), belowPike, goal)

def positive(s: String, st: R.Vm, +f: Nat, +fix: Loop.Fixed, +lim: Nat, +last: U32, +pat: String, +re: R.Regex,
    +cfg: Step.Bounds<fix, lim, last>, +compiled: Compiled<fix, pat, re>, top: N.le(L.pow2(32n), 1n+U32.to_nat(last)),
    +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +p: U32, +i: U32, +dc: R.Dc,
    -ar: R.Ar, -q: R.Qst, +room: Nat, +flag: Bool,
    cursor: Induct.Cursor(1n+f, Loop.source(fix), s, p, i, dc), ready: Induct.Ready(fix, snap, hist, ix, row, st, ar, q, room),
    goal: Induct.Goal(f, fix)) ->
    Verdict(1n+f, fix, snap, ix, row, p, i, dc, q, flag, s, st):
  match s st:
    case SNil{} vm:
      eof(f, fix, snap, hist, ix, row, p, i, dc, vm, ar, q, room, flag, cursor, ready)
    case SCon{Chr{+c}, +tail} R.Vm{Nil{}, None{}}:
      idle(c, tail, f, fix, lim, last, pat, re, cfg, compiled, snap, hist, ix, row, p, i, dc, ar, q, room, flag, cursor, ready, goal)
    case SCon{Chr{+c}, +tail} R.Vm{Nil{}, Some{+best}}:
      done(f, fix, snap, hist, ix, row, p, i, dc, SCon{Chr{c}, tail}, best, ar, q, room, flag, ready)
    case SCon{Chr{+c}, +tail} R.Vm{Con{+h, +xs}, +best}:
      live(c, tail, h, xs, best, f, fix, lim, last, pat, re, cfg, compiled, top, snap, hist, ix, row, p, i, dc, ar, q, room, flag, cursor, ready, goal)

def zero(+fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +row: U32,
    +s: String, +p: U32, +i: U32, +dc: R.Dc, +st: R.Vm, -ar: R.Ar, -q: R.Qst, +room: Nat, +flag: Bool,
    cursor: Induct.Cursor(0n, Loop.source(fix), s, p, i, dc), ready: Induct.Ready(fix, snap, hist, ix, row, st, ar, q, room)) ->
    {Loop.iterate(0n, fix, Term.qa(fix, snap, ix, row, i, dc, q, flag)) == Loop.model(fix, s, p, st) : Input.Answer()}:
  Dispatch.zero(fix, snap, ix, row, s, p, i, dc, st, q, flag, cursor)

# The physical loop has exactly these terminal, idle and live cases.
def run(+f: Nat, +fix: Loop.Fixed, +lim: Nat, +last: U32, +pat: String, +re: R.Regex, +cfg: Step.Bounds<fix, lim, last>,
    +compiled: Compiled<fix, pat, re>, +top: N.le(L.pow2(32n), 1n+U32.to_nat(last))) -> Induct.Goal(f, fix):
  match f:
    case 0n:
      zero(fix)
    case 1n+n:
      +snap => +hist => +ix => +row => +s => +p => +i => +dc => +st => ar => q => +room => +flag => cursor => ready =>
        positive(s, st, n, fix, lim, last, pat, re, cfg, compiled, top, snap, hist, ix, row, p, i, dc, ar, q, room, flag, cursor, ready,
          run(n, fix, lim, last, pat, re, cfg, compiled, top))
