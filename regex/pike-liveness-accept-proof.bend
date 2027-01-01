import Base
import ./regex.bend as R
import ./pike-liveness-proof.bend as Live
import ./pike-liveness-chain-proof.bend as Chain
import ./pike-liveness-trace-proof.bend as Eps
import ./pike-replay-proof.bend as Replay
import ./pike-closure-mask-run-proof.bend as Run
import ./pike-path-proof.bend as P
import ./pike-path-forward-proof.bend as F
import ./pike-path-decode-proof.bend as Decode
import ./pike-scan-mask-proof.bend as Scan
import ./closure-budget-proof.bend as Budget
import ./closure-graph-proof.bend as G
import ./closure-union-proof.bend as U
import ./closure-sound-proof.bend as Sound
import ./closure-coverage-proof.bend as C
import ./closure-range-proof.bend as Range
import ./emit-target-proof.bend as Target
import ./emit-width-proof.bend as W

def Accepted(+prog: R.Trie<R.Inst>, +src: F.Point) -> Data:
  +Sigma<F.Point, dst => +Sigma<List<&2, F.Move>, ms =>
    +Sigma<{R.trie.at(R.Inst, prog, Decode.pc(dst)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>}, _ => F.Trace(ms, prog, src, dst)>>>

def prepend(+prog: R.Trie<R.Inst>, +src: F.Point, +mid: F.Point, +ms: List<&2, F.Move>, prefix: F.Trace(ms, prog, src, mid), rest: Accepted(prog, mid)) ->
    Accepted(prog, src):
  (+dst, (+ns, (accept, trace))) = rest
  (dst, (List.append(&2, F.Move, ms, ns), (accept, Eps.append(ms, ns, prog, src, mid, dst, prefix, trace))))

def consume(+prog: R.Trie<R.Inst>, +at: P.At, +p: U32, +caps: Eps.Caps(), +m: F.Move, first: F.Step(m, prog, F.Point{at, p, caps}),
    tail: Accepted(prog, F.next(m, F.Point{at, p, caps}))) -> Accepted(prog, F.Point{at, p, caps}):
  (dst, (ms, (accept, trace))) = tail
  (dst, (m <> ms, (accept, (first, trace))))

def split.and(a: Bool, +b: Bool, yes: {Bool.and(a, b) == True{} : Bool}) -> +Sigma<{a == True{} : Bool}, _ => {b == True{} : Bool}>:
  match a:
    case True{}:
      ({==}, yes)
    case False{}:
      Empty.absurd(+Sigma<{False{} == True{} : Bool}, _ => {b == True{} : Bool}>, Budget.impossible(Equal.sym(Bool, False{}, True{}, yes)))

def end(i: Maybe<&2, R.Inst>, +prog: R.Trie<R.Inst>, +at: P.At, +p: U32, +caps: Eps.Caps(), +after: R.Trie<Unit>,
    lookup: {R.trie.at(R.Inst, prog, p) == i : Maybe<&2, R.Inst>}, good: {Scan.matters(i, None{}, p, after) == True{} : Bool}) ->
    Accepted(prog, F.Point{at, p, caps}):
  match i:
    case Some{R.IMatch{}}:
      (F.Point{at, p, caps}, (Nil{}, (lookup, {==})))
    case Some{R.ISet{_, _}}:
      Empty.absurd(Accepted(prog, F.Point{at, p, caps}), Budget.impossible(Equal.sym(Bool, False{}, True{}, good)))
    case Some{R.IAssert{_}}:
      Empty.absurd(Accepted(prog, F.Point{at, p, caps}), Budget.impossible(Equal.sym(Bool, False{}, True{}, good)))
    case Some{R.ISave{_}}:
      Empty.absurd(Accepted(prog, F.Point{at, p, caps}), Budget.impossible(Equal.sym(Bool, False{}, True{}, good)))
    case Some{R.ISplit{_, _}}:
      Empty.absurd(Accepted(prog, F.Point{at, p, caps}), Budget.impossible(Equal.sym(Bool, False{}, True{}, good)))
    case Some{R.IJmp{_}}:
      Empty.absurd(Accepted(prog, F.Point{at, p, caps}), Budget.impossible(Equal.sym(Bool, False{}, True{}, good)))
    case None{}:
      Empty.absurd(Accepted(prog, F.Point{at, p, caps}), Budget.impossible(Equal.sym(Bool, False{}, True{}, good)))

def after.set(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +x: U32, +s: String, +p: U32, +caps: Eps.Caps(),
    +neg: Bool, +items: List<&2, R.Item>, +after: R.Trie<Unit>, +code: C.Bounded<xs>, valid: Target.At(W.length(xs), p),
    +op: {R.trie.at(R.Inst, Run.prog(xs), p) == Some{R.ISet{neg, items}} : Maybe<&2, R.Inst>},
    evidence: +Sigma<{Bool.xor(neg, R.items.has(items, x)) == True{} : Bool}, _ => {Budget.marked(after, (p + 1 : U32)) == True{} : Bool}>,
    tail: Target.At(W.length(xs), (p + 1 : U32)) -> {Budget.marked(after, (p + 1 : U32)) == True{} : Bool} ->
      Accepted(Run.prog(xs), F.Point{P.At{(pos + 1 : U32), Some{Chr{x}}, s}, (p + 1 : U32), caps})) ->
    Accepted(Run.prog(xs), F.Point{P.At{pos, prev, SCon{Chr{x}, s}}, p, caps}):
  (hit, live) = evidence
  +src : P.At = P.At{pos, prev, SCon{Chr{x}, s}}
  +n = W.length(xs)
  +room : Target.Lookup(Some{R.ISet{neg, items}}, U32.to_nat(p), n) = (
    %op : Target.Lookup(_, U32.to_nat(p), n)
    C.bounded.lookup(xs, p, code, valid))
  consume(Run.prog(xs), src, p, caps, F.Char{x, neg, items}, (op, ({==}, hit)),
    tail(Range.inc.bounded(p, n, C.bounded.room(xs, code), room), live))

def scanned(i: Maybe<&2, R.Inst>, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +x: U32, +s: String, +p: U32, +caps: Eps.Caps(),
    +after: R.Trie<Unit>, code: C.Bounded<xs>, valid: Target.At(W.length(xs), p),
    lookup: {R.trie.at(R.Inst, Run.prog(xs), p) == i : Maybe<&2, R.Inst>}, good: {Scan.matters(i, Some{Chr{x}}, p, after) == True{} : Bool},
    tail: Target.At(W.length(xs), (p + 1 : U32)) -> {Budget.marked(after, (p + 1 : U32)) == True{} : Bool} ->
      Accepted(Run.prog(xs), F.Point{P.At{(pos + 1 : U32), Some{Chr{x}}, s}, (p + 1 : U32), caps})) ->
    Accepted(Run.prog(xs), F.Point{P.At{pos, prev, SCon{Chr{x}, s}}, p, caps}):
  match i:
    case Some{R.IMatch{}}:
      (F.Point{P.At{pos, prev, SCon{Chr{x}, s}}, p, caps}, (Nil{}, (lookup, {==})))
    case Some{R.ISet{+neg, +items}}:
      after.set(xs, pos, prev, x, s, p, caps, neg, items, after, code, valid, lookup,
        split.and(Bool.xor(neg, R.items.has(items, x)), Budget.marked(after, (p + 1 : U32)), good), tail)
    case Some{R.IAssert{_}}:
      Empty.absurd(Accepted(Run.prog(xs), F.Point{P.At{pos, prev, SCon{Chr{x}, s}}, p, caps}), Budget.impossible(Equal.sym(Bool, False{}, True{}, good)))
    case Some{R.ISave{_}}:
      Empty.absurd(Accepted(Run.prog(xs), F.Point{P.At{pos, prev, SCon{Chr{x}, s}}, p, caps}), Budget.impossible(Equal.sym(Bool, False{}, True{}, good)))
    case Some{R.ISplit{_, _}}:
      Empty.absurd(Accepted(Run.prog(xs), F.Point{P.At{pos, prev, SCon{Chr{x}, s}}, p, caps}), Budget.impossible(Equal.sym(Bool, False{}, True{}, good)))
    case Some{R.IJmp{_}}:
      Empty.absurd(Accepted(Run.prog(xs), F.Point{P.At{pos, prev, SCon{Chr{x}, s}}, p, caps}), Budget.impossible(Equal.sym(Bool, False{}, True{}, good)))
    case None{}:
      Empty.absurd(Accepted(Run.prog(xs), F.Point{P.At{pos, prev, SCon{Chr{x}, s}}, p, caps}), Budget.impossible(Equal.sym(Bool, False{}, True{}, good)))

def Terminal(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +s: String, +p: U32, +init: Eps.Caps(), +after: R.Trie<Unit>) -> Data:
  +Sigma<U32, q => +Sigma<Target.At(W.length(xs), q), _ =>
    +Sigma<{Live.qualifying(Live.Where{C.Context{xs, prev, String.get(s, 0n)}, after}, q) == True{} : Bool}, _ =>
      Eps.Epsilon(Run.prog(xs), P.At{pos, prev, s}, p, q, init)>>>

def path.bound(+ctx: C.Context, +p: U32, +q: U32, evidence: U.Reached(ctx, [p], q)) -> Target.At(C.size(ctx), q):
  (bound, _) = evidence
  bound

def candidate.path(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +s: String, +p: U32, +init: Eps.Caps(), +after: R.Trie<Unit>,
    +code: C.Bounded<xs>, +valid: Target.At(W.length(xs), p), +q: U32,
    good: {Live.qualifying(Live.Where{C.Context{xs, prev, String.get(s, 0n)}, after}, q) == True{} : Bool},
    reach: Sound.Reach(C.graph(C.Context{xs, prev, String.get(s, 0n)}), [p], q)) -> Terminal(xs, pos, prev, s, p, init, after):
  (+route, +path) = reach
  +ctx : C.Context = C.Context{xs, prev, String.get(s, 0n)}
  +at : P.At = P.At{pos, prev, s}
  (q, (path.bound(ctx, p, q, U.reached(route, ctx, [p], q, code, (valid, Unit{}), U.one.drains.bounded(ctx, p, code, valid), path)),
    (good, Eps.trace(route, Run.prog(xs), at, p, q, init, path))))

def candidate(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +s: String, +p: U32, +init: Eps.Caps(), +after: R.Trie<Unit>,
    code: C.Bounded<xs>, valid: Target.At(W.length(xs), p),
    witness: Live.Hit(Live.terminals(Live.Where{C.Context{xs, prev, String.get(s, 0n)}, after}, p), Live.Where{C.Context{xs, prev, String.get(s, 0n)}, after})) ->
    Terminal(xs, pos, prev, s, p, init, after):
  (+q, (found, good)) = witness
  +ctx : C.Context = C.Context{xs, prev, String.get(s, 0n)}
  +g = C.graph(ctx)
  candidate.path(xs, pos, prev, s, p, init, after, code, valid, q, good, U.pc.list(ctx, [p], q, found))

def using.terminal(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +s: String, +p: U32, +init: Eps.Caps(), +after: R.Trie<Unit>,
    witness: Terminal(xs, pos, prev, s, p, init, after),
    finish: @+q:U32 -> @+caps:Eps.Caps() -> Target.At(W.length(xs), q) ->
      {Live.qualifying(Live.Where{C.Context{xs, prev, String.get(s, 0n)}, after}, q) == True{} : Bool} ->
      Accepted(Run.prog(xs), F.Point{P.At{pos, prev, s}, q, caps})) -> Accepted(Run.prog(xs), F.Point{P.At{pos, prev, s}, p, init}):
  (+q, (valid, (good, (+ms, (+caps, trace))))) = witness
  +at : P.At = P.At{pos, prev, s}
  prepend(Run.prog(xs), F.Point{at, p, init}, F.Point{at, q, caps}, ms, trace, finish(q, caps, valid, good))

def initial(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +s: String, +p: U32, +init: Eps.Caps(), +after: R.Trie<Unit>,
    +code: C.Bounded<xs>, +valid: Target.At(W.length(xs), p),
    live: {Budget.marked(Live.mask(Live.Stage{xs, prev, String.get(s, 0n), after, code}), p) == True{} : Bool}) ->
    Terminal(xs, pos, prev, s, p, init, after):
  +loc : Live.Where = Live.Where{C.Context{xs, prev, String.get(s, 0n)}, after}
  +env : Live.Stage = Live.Stage{xs, prev, String.get(s, 0n), after, code}
  +found = Equal.trans(Bool, Live.accepts(loc, p), Budget.marked(Live.mask(env), p), True{},
    Equal.sym(Bool, Budget.marked(Live.mask(env), p), Live.accepts(loc, p), Live.exact(env, p, valid)), live)
  candidate(xs, pos, prev, s, p, init, after, code, valid, Live.some(Live.terminals(loc, p), loc, found))

def witness(s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +p: U32, +init: Eps.Caps(), +code: C.Bounded<xs>,
    valid: Target.At(W.length(xs), p), live: {Budget.marked(Replay.head(Chain.masks(s, xs, prev, code)), p) == True{} : Bool}) ->
    Accepted(Run.prog(xs), F.Point{P.At{pos, prev, s}, p, init}):
  match s:
    case SNil{}:
      +at : P.At = P.At{pos, prev, SNil{}}
      +prog = Run.prog(xs)
      using.terminal(xs, pos, prev, SNil{}, p, init, R.TTip{}, initial(xs, pos, prev, SNil{}, p, init, R.TTip{}, code, valid, live),
        q => caps => _ => good => end(R.trie.at(R.Inst, prog, q), prog, at, q, caps, R.TTip{}, {==}, good))
    case SCon{Chr{+x}, +tail}:
      +s : String = SCon{Chr{x}, tail}
      +c : Maybe<&2, Char> = Some{Chr{x}}
      +after = Replay.head(Chain.masks(tail, xs, c, code))
      using.terminal(xs, pos, prev, s, p, init, after, initial(xs, pos, prev, s, p, init, after, code, valid, live),
        q => caps => ok => good => scanned(R.trie.at(R.Inst, Run.prog(xs), q), xs, pos, prev, x, tail, q, caps, after, code, ok, {==}, good,
          next_ok => next_live => witness(tail, xs, (pos + 1 : U32), c, (q + 1 : U32), caps, code, next_ok, next_live)))
