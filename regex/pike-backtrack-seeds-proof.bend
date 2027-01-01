import Base
import ./regex.bend as R
import ./backtrack-model.bend as Model
import ./pike-priority-scan-proof.bend as O
import ./pike-priority-prefix-proof.bend as Prefix
import ./pike-backtrack-closure-proof.bend as B
import ./pike-backtrack-live-proof.bend as Alive
import ./pike-closure-mask-proof.bend as Mask
import ./pike-closure-mask-run-proof.bend as Run
import ./pike-closure-project-proof.bend as Project
import ./pike-frontier-bound-proof.bend as Frontier
import ./pike-liveness-proof.bend as Live
import ./pike-liveness-chain-proof.bend as Chain
import ./pike-replay-proof.bend as Replay
import ./closure-coverage-proof.bend as C
import ./closure-budget-proof.bend as Budget
import ./closure-drain-proof.bend as Drain
import ./scan-successor-proof.bend as Bounds
import ./emit-target-proof.bend as Target
import ./emit-width-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N

def stage(+s: String, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +code: C.Bounded<xs>) -> Live.Stage:
  Live.Stage{xs, prev, String.get(s, 0n), Alive.after(s, xs, code), code}

def term(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +p: U32, caps: List<&2, Maybe<&2, U32>>) -> Model.Answer():
  O.terminal(B.Env, B.next, Alive.env(s, xs, pos, prev), R.trie.at(R.Inst, Run.prog(xs), p), p, caps, String.get(s, 0n))

def or.false(b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def terminal.live(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +code: C.Bounded<xs>,
    valid: Target.At(W.length(xs), p)) -> {Alive.success(term(s, xs, pos, prev, p, caps)) == Live.qualifying(Alive.location(s, xs, prev, code), p) : Bool}:
  +t = term(s, xs, pos, prev, p, caps)
  +i = Alive.terminal.list(s, xs, pos, prev, [R.Th{p, caps}])
  +q = Live.qualifying(Alive.location(s, xs, prev, code), p)
  Equal.trans(Bool, Alive.success(t), Alive.success(i), q,
    Equal.cong(Model.Answer(), Bool, Alive.success, t, i, Equal.sym(Model.Answer(), i, t, B.right.none(t))),
    Equal.trans(Bool, Alive.success(i), Bool.or(q, False{}), q, Alive.cert(s, 0n, [R.Th{p, caps}], xs, pos, prev, code, (valid, Unit{})), or.false(q)))

def dead(a: Model.Answer(), off: {Alive.success(a) == False{} : Bool}) -> {a == None{} : Model.Answer()}:
  match a:
    case None{}:
      {==}
    case Some{caps}:
      Empty.absurd({Some{caps} == None{} : Model.Answer()}, Budget.impossible(off))

def filtered.one(on: Bool, +s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +p: U32, +caps: List<&2, Maybe<&2, U32>>,
    +rest: List<&2, R.Th>, +code: C.Bounded<xs>, +valid: Target.At(W.length(xs), p), eq: {Budget.marked(Live.mask(stage(s, xs, prev, code)), p) == on : Bool},
    same: {Alive.terminal.list(s, xs, pos, prev, rest) == Alive.terminal.list(s, xs, pos, prev, Mask.filter(rest, Live.mask(stage(s, xs, prev, code)))) : Model.Answer()}) ->
    {Alive.terminal.list(s, xs, pos, prev, R.Th{p, caps} <> rest) ==
      Alive.terminal.list(s, xs, pos, prev, Mask.keep(on, R.Th{p, caps}, Mask.filter(rest, Live.mask(stage(s, xs, prev, code))))) : Model.Answer()}:
  match on:
    case True{}:
      Equal.cong(Model.Answer(), Model.Answer(), r => O.prefer(term(s, xs, pos, prev, p, caps), r), Alive.terminal.list(s, xs, pos, prev, rest),
        Alive.terminal.list(s, xs, pos, prev, Mask.filter(rest, Live.mask(stage(s, xs, prev, code)))), same)
    case False{}:
      +t = term(s, xs, pos, prev, p, caps)
      +q = Live.qualifying(Alive.location(s, xs, prev, code), p)
      +no = dead(t, Equal.trans(Bool, Alive.success(t), q, False{}, terminal.live(s, xs, pos, prev, p, caps, code, valid),
        Live.no.emit(stage(s, xs, prev, code), p, valid, eq)))
      Equal.trans(Model.Answer(), O.prefer(t, Alive.terminal.list(s, xs, pos, prev, rest)), Alive.terminal.list(s, xs, pos, prev, rest),
        Alive.terminal.list(s, xs, pos, prev, Mask.filter(rest, Live.mask(stage(s, xs, prev, code)))),
        Equal.cong(Model.Answer(), Model.Answer(), v => O.prefer(v, Alive.terminal.list(s, xs, pos, prev, rest)), t, None{}, no), same)

def filtered(ts: List<&2, R.Th>, +s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +code: C.Bounded<xs>,
    valid: Drain.Live(ts, W.length(xs))) ->
    {Alive.terminal.list(s, xs, pos, prev, ts) == Alive.terminal.list(s, xs, pos, prev, Mask.filter(ts, Live.mask(stage(s, xs, prev, code)))) : Model.Answer()}:
  match ts:
    case Nil{}:
      {==}
    case Con{R.Th{+p, +caps}, +rest}:
      (head, tail) = valid
      filtered.one(Budget.marked(Live.mask(stage(s, xs, prev, code)), p), s, xs, pos, prev, p, caps, rest, code, head, {==},
        filtered(rest, s, xs, pos, prev, code, tail))

def closure.value(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +seeds: List<&2, R.Th>) ->
    {Alive.terminal.list(s, xs, pos, prev, Alive.frontier(s, xs, pos, prev, seeds)) == Alive.evaluated(s, xs, pos, prev, seeds) : Model.Answer()}:
  B.agrees(s, Project.fuel(xs), Run.prog(xs), pos, prev, seeds)

def closure.live(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +seeds: List<&2, R.Th>, +code: C.Bounded<xs>,
    valid: Frontier.Bounds(seeds, W.length(xs))) -> Drain.Live(Alive.frontier(s, xs, pos, prev, seeds), W.length(xs)):
  Bounds.closure.bounded(Project.fuel(xs), xs, pos, prev, String.get(s, 0n), Project.start(seeds), code, Project.bounds.live(seeds, W.length(xs), valid), Unit{})

def projected(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +seeds: List<&2, R.Th>, +code: C.Bounded<xs>,
    valid: Frontier.Bounds(seeds, W.length(xs))) ->
    {Alive.evaluated(s, xs, pos, prev, seeds) ==
      Alive.terminal.list(s, xs, pos, prev, Mask.filter(Alive.frontier(s, xs, pos, prev, seeds), Live.mask(stage(s, xs, prev, code)))) : Model.Answer()}:
  +ts = Alive.frontier(s, xs, pos, prev, seeds)
  Equal.trans(Model.Answer(), Alive.evaluated(s, xs, pos, prev, seeds), Alive.terminal.list(s, xs, pos, prev, ts),
    Alive.terminal.list(s, xs, pos, prev, Mask.filter(ts, Live.mask(stage(s, xs, prev, code)))),
    Equal.sym(Model.Answer(), Alive.terminal.list(s, xs, pos, prev, ts), Alive.evaluated(s, xs, pos, prev, seeds), closure.value(s, xs, pos, prev, seeds)),
    filtered(ts, s, xs, pos, prev, code, closure.live(s, xs, pos, prev, seeds, code, valid)))

def projected.same(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +a: List<&2, R.Th>, +b: List<&2, R.Th>, +code: C.Bounded<xs>,
    +av: Frontier.Bounds(a, W.length(xs)), +bv: Frontier.Bounds(b, W.length(xs)),
    eq: {Mask.filter(a, Live.mask(stage(s, xs, prev, code))) == Mask.filter(b, Live.mask(stage(s, xs, prev, code))) : List<&2, R.Th>}) ->
    {Alive.evaluated(s, xs, pos, prev, a) == Alive.evaluated(s, xs, pos, prev, b) : Model.Answer()}:
  +e = stage(s, xs, prev, code)
  +m = Live.mask(e)
  +u = Mask.filter(Alive.frontier(s, xs, pos, prev, a), m)
  +v = Mask.filter(Alive.frontier(s, xs, pos, prev, b), m)
  Equal.trans(Model.Answer(), Alive.evaluated(s, xs, pos, prev, a), Alive.terminal.list(s, xs, pos, prev, u), Alive.evaluated(s, xs, pos, prev, b),
    projected(s, xs, pos, prev, a, code, av),
    Equal.trans(Model.Answer(), Alive.terminal.list(s, xs, pos, prev, u), Alive.terminal.list(s, xs, pos, prev, v), Alive.evaluated(s, xs, pos, prev, b),
      Equal.cong(List<&2, R.Th>, Model.Answer(), ys => Alive.terminal.list(s, xs, pos, prev, ys), u, v,
        Project.close(xs, pos, prev, String.get(s, 0n), m, a, b, code, Live.stable(e), av, bv, eq)),
      Equal.sym(Model.Answer(), Alive.evaluated(s, xs, pos, prev, b), Alive.terminal.list(s, xs, pos, prev, v), projected(s, xs, pos, prev, b, code, bv))))

def suffix.winner(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +p: U32, +caps: List<&2, Maybe<&2, U32>>,
    +rest: List<&2, R.Th>, +win: List<&2, Maybe<&2, U32>>, won: {Alive.evaluated(s, xs, pos, prev, [R.Th{p, caps}]) == Some{win} : Model.Answer()},
    cert: +Sigma<List<&2, R.Th>, tail => {Alive.frontier(s, xs, pos, prev, R.Th{p, caps} <> rest) ==
      List.append(&2, R.Th, Alive.frontier(s, xs, pos, prev, [R.Th{p, caps}]), tail) : List<&2, R.Th>}>) ->
    {Alive.evaluated(s, xs, pos, prev, R.Th{p, caps} <> rest) == Some{win} : Model.Answer()}:
  (+tail, eq) = cert
  +head = Alive.frontier(s, xs, pos, prev, [R.Th{p, caps}])
  +all = Alive.frontier(s, xs, pos, prev, R.Th{p, caps} <> rest)
  +a = Alive.terminal.list(s, xs, pos, prev, head)
  +b = Alive.terminal.list(s, xs, pos, prev, tail)
  +r = Alive.terminal.list(s, xs, pos, prev, all)
  +e = Alive.env(s, xs, pos, prev)
  +app = List.append(&2, R.Th, head, tail)
  %closure.value(s, xs, pos, prev, R.Th{p, caps} <> rest) : {_ == Some{win} : Model.Answer()}
  Equal.trans(Model.Answer(), r, Alive.terminal.list(s, xs, pos, prev, app), Some{win},
    Equal.cong(List<&2, R.Th>, Model.Answer(), ys => Alive.terminal.list(s, xs, pos, prev, ys), all, app, eq),
    Equal.trans(Model.Answer(), Alive.terminal.list(s, xs, pos, prev, app), O.prefer(a, b), Some{win},
      O.interpret.append(B.Env, B.next, e, head, tail, Run.prog(xs), String.get(s, 0n), None{}),
      Equal.cong(Model.Answer(), Model.Answer(), v => O.prefer(v, b), a, Some{win},
        Equal.trans(Model.Answer(), a, Alive.evaluated(s, xs, pos, prev, [R.Th{p, caps}]), Some{win}, closure.value(s, xs, pos, prev, [R.Th{p, caps}]), won))))

def tail.bounds(+p: U32, +caps: List<&2, Maybe<&2, U32>>, +rest: List<&2, R.Th>, +n: Nat, full: Frontier.Bounds(R.Th{p, caps} <> rest, n)) ->
    Frontier.Bounds(rest, n):
  ((_, live), size) = full
  (live, N.le_trans(Drain.count(rest), n, 1n+n, size, N.le_succ(n)))

def dropped(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +p: U32, +caps: List<&2, Maybe<&2, U32>>,
    +rest: List<&2, R.Th>, +code: C.Bounded<xs>, +valid: Frontier.Bounds(R.Th{p, caps} <> rest, W.length(xs)),
    off: {Alive.evaluated(s, xs, pos, prev, [R.Th{p, caps}]) == None{} : Model.Answer()}) ->
    {Alive.evaluated(s, xs, pos, prev, R.Th{p, caps} <> rest) == Alive.evaluated(s, xs, pos, prev, rest) : Model.Answer()}:
  ((+inrange, _), _) = valid
  +n = W.length(xs)
  +h : R.Th = R.Th{p, caps}
  +m = Live.mask(stage(s, xs, prev, code))
  +now = Replay.head(Chain.masks(s, xs, prev, code))
  +a = Alive.evaluated(s, xs, pos, prev, [h])
  +seen = Alive.singleton(s, xs, pos, prev, p, caps, code, inrange, Alive.cert(s, 1n, [h], xs, pos, prev, code, (inrange, Unit{})))
  +mark = Equal.trans(Bool, Budget.marked(m, p), Budget.marked(now, p), False{},
    Equal.cong(R.Trie<Unit>, Bool, k => Budget.marked(k, p), m, now, Equal.sym(R.Trie<Unit>, now, m, Alive.here(s, xs, prev, code))),
    Equal.trans(Bool, Budget.marked(now, p), Alive.success(a), False{}, Equal.sym(Bool, Alive.success(a), Budget.marked(now, p), seen),
      Equal.cong(Model.Answer(), Bool, Alive.success, a, None{}, off)))
  projected.same(s, xs, pos, prev, h <> rest, rest, code, valid, tail.bounds(p, caps, rest, n, valid),
    Equal.cong(Bool, List<&2, R.Th>, b => Mask.keep(b, h, Mask.filter(rest, m)), Budget.marked(m, p), False{}, mark))

def anchor(+e: B.Env, th: R.Th) -> Model.Answer():
  B.At{s, f, prog, pos, prev} = e
  Model.anchored(s, f, prog, pos, prev, th)

def choose(r: Model.Answer(), +s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +p: U32, +caps: List<&2, Maybe<&2, U32>>,
    +rest: List<&2, R.Th>, +code: C.Bounded<xs>, valid: Frontier.Bounds(R.Th{p, caps} <> rest, W.length(xs)),
    eq: {Alive.evaluated(s, xs, pos, prev, [R.Th{p, caps}]) == r : Model.Answer()}) ->
    {Alive.evaluated(s, xs, pos, prev, R.Th{p, caps} <> rest) == O.prefer(r, Alive.evaluated(s, xs, pos, prev, rest)) : Model.Answer()}:
  match r:
    case None{}:
      dropped(s, xs, pos, prev, p, caps, rest, code, valid, eq)
    case Some{+win}:
      suffix.winner(s, xs, pos, prev, p, caps, rest, win, eq,
        Prefix.close.prefix(Project.fuel(xs), Run.prog(xs), pos, prev, String.get(s, 0n), [R.Th{p, caps}], rest))

def split(seeds: List<&2, R.Th>, +s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +code: C.Bounded<xs>,
    +valid: Frontier.Bounds(seeds, W.length(xs))) ->
    {Alive.evaluated(s, xs, pos, prev, seeds) == O.first(B.Env, anchor, Alive.env(s, xs, pos, prev), seeds, None{}) : Model.Answer()}:
  match seeds:
    case Nil{}:
      B.stopped(s, Project.fuel(xs), Project.fuel(xs), Run.prog(xs), pos, prev, R.TTip{})
    case Con{R.Th{+p, +caps}, +rest}:
      +r = Alive.evaluated(s, xs, pos, prev, [R.Th{p, caps}])
      +a = Alive.evaluated(s, xs, pos, prev, rest)
      +b = O.first(B.Env, anchor, Alive.env(s, xs, pos, prev), rest, None{})
      Equal.trans(Model.Answer(), Alive.evaluated(s, xs, pos, prev, R.Th{p, caps} <> rest), O.prefer(r, a), O.prefer(r, b),
        choose(r, s, xs, pos, prev, p, caps, rest, code, valid, {==}),
        Equal.cong(Model.Answer(), Model.Answer(), z => O.prefer(r, z), a, b,
          split(rest, s, xs, pos, prev, code, tail.bounds(p, caps, rest, W.length(xs), valid))))
