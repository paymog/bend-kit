import Base
import ./regex.bend as R
import ./backtrack-model.bend as Model
import ./pike-backtrack-closure-proof.bend as B
import ./pike-backtrack-live-proof.bend as Alive
import ./pike-backtrack-seeds-proof.bend as Seeds
import ./pike-priority-scan-proof.bend as O
import ./pike-replay-proof.bend as Replay
import ./pike-closure-mask-run-proof.bend as Run
import ./pike-closure-project-proof.bend as Project
import ./pike-frontier-bound-proof.bend as Frontier
import ./closure-coverage-proof.bend as C
import ./closure-drain-proof.bend as Drain
import ./scan-successor-proof.bend as Bounds
import ./emit-target-proof.bend as Target
import ./emit-width-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N

def root(+s: String, +xs: List<&2, R.Inst>, pos: U32, prev: Maybe<&2, Char>, init: List<&2, Maybe<&2, U32>>) -> Model.Answer():
  Model.find(s, Project.fuel(xs), Run.prog(xs), pos, prev, init)

def later(s: String, +xs: List<&2, R.Inst>, +pos: U32, init: List<&2, Maybe<&2, U32>>) -> Model.Answer():
  match s:
    case SNil{}:
      None{}
    case SCon{h, t}:
      root(t, xs, (pos + 1 : U32), Some{h}, init)

def reference(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, seeds: List<&2, R.Th>,
    init: List<&2, Maybe<&2, U32>>, best: Model.Answer()) -> Model.Answer():
  O.first(B.Env, Seeds.anchor, Alive.env(s, xs, pos, prev), seeds, O.prefer(best, later(s, xs, pos, init)))

def first.fallback(~E: Data, ~next: @+env:E -> R.Th -> Model.Answer(), +e: E, ts: List<&2, R.Th>, +a: Model.Answer(), +b: Model.Answer()) ->
    {O.first(E, next, e, ts, O.prefer(a, b)) == O.prefer(O.first(E, next, e, ts, a), b) : Model.Answer()}:
  match ts:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +x = next(e, h)
      +y = O.first(E, next, e, t, a)
      +z = O.first(E, next, e, t, O.prefer(a, b))
      Equal.trans(Model.Answer(), O.prefer(x, z), O.prefer(x, O.prefer(y, b)), O.prefer(O.prefer(x, y), b),
        Equal.cong(Model.Answer(), Model.Answer(), v => O.prefer(x, v), z, O.prefer(y, b), first.fallback(E, next, e, t, a, b)), O.prefer.assoc(x, y, b))

def first.append(~E: Data, ~next: @+env:E -> R.Th -> Model.Answer(), +e: E, ts: List<&2, R.Th>, +more: List<&2, R.Th>, +f: Model.Answer()) ->
    {O.first(E, next, e, List.append(&2, R.Th, ts, more), f) == O.first(E, next, e, ts, O.first(E, next, e, more, f)) : Model.Answer()}:
  match ts:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Model.Answer(), Model.Answer(), v => O.prefer(next(e, h), v), O.first(E, next, e, List.append(&2, R.Th, t, more), f),
        O.first(E, next, e, t, O.first(E, next, e, more, f)), first.append(E, next, e, t, more, f))

def root.fallback(s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +init: List<&2, Maybe<&2, U32>>) ->
    {reference(s, xs, pos, prev, Replay.root(init), init, None{}) == root(s, xs, pos, prev, init) : Model.Answer()}:
  match s:
    case SNil{}:
      B.right.none(Seeds.anchor(Alive.env(SNil{}, xs, pos, prev), R.Th{0, init}))
    case SCon{+h, +t}:
      Equal.sym(Model.Answer(), Model.or_else(Seeds.anchor(Alive.env(SCon{h, t}, xs, pos, prev), R.Th{0, init}), _ => root(t, xs, (pos + 1 : U32), Some{h}, init)),
        O.prefer(Seeds.anchor(Alive.env(SCon{h, t}, xs, pos, prev), R.Th{0, init}), root(t, xs, (pos + 1 : U32), Some{h}, init)),
        B.or_else(Seeds.anchor(Alive.env(SCon{h, t}, xs, pos, prev), R.Th{0, init}), root(t, xs, (pos + 1 : U32), Some{h}, init)))

def prepare(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +init: List<&2, Maybe<&2, U32>>, sc: R.Sc) ->
    {reference(s, xs, pos, prev, Frontier.prepared(sc, init), init, R.run.end(sc)) ==
      O.prefer(O.ordered(B.Env, Seeds.anchor, Alive.env(s, xs, pos, prev), sc), root(s, xs, pos, prev, init)) : Model.Answer()}:
  match sc:
    case R.Sc{+items, None{}, _}:
      +e = Alive.env(s, xs, pos, prev)
      +l = List.reverse(&2, R.Th, items)
      +r = root(s, xs, pos, prev, init)
      +old = reference(s, xs, pos, prev, Replay.root(init), init, None{})
      +future = later(s, xs, pos, init)
      Equal.trans(Model.Answer(), O.first(B.Env, Seeds.anchor, e, List.append(&2, R.Th, l, Replay.root(init)), future), O.first(B.Env, Seeds.anchor, e, l, old),
        O.prefer(O.first(B.Env, Seeds.anchor, e, l, None{}), r), first.append(B.Env, Seeds.anchor, e, l, Replay.root(init), future),
        Equal.trans(Model.Answer(), O.first(B.Env, Seeds.anchor, e, l, old), O.first(B.Env, Seeds.anchor, e, l, r),
          O.prefer(O.first(B.Env, Seeds.anchor, e, l, None{}), r),
          Equal.cong(Model.Answer(), Model.Answer(), v => O.first(B.Env, Seeds.anchor, e, l, v), old, r, root.fallback(s, xs, pos, prev, init)),
          first.fallback(B.Env, Seeds.anchor, e, l, None{}, r)))
    case R.Sc{+items, Some{+caps}, _}:
      first.fallback(B.Env, Seeds.anchor, Alive.env(s, xs, pos, prev), List.reverse(&2, R.Th, items), Some{caps}, root(s, xs, pos, prev, init))

def terminal.fallback(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +seeds: List<&2, R.Th>, +best: Model.Answer()) ->
    {O.interpret(B.Env, B.next, Alive.env(s, xs, pos, prev), Alive.frontier(s, xs, pos, prev, seeds), Run.prog(xs), String.get(s, 0n), best) ==
      O.prefer(Alive.evaluated(s, xs, pos, prev, seeds), best) : Model.Answer()}:
  +ts = Alive.frontier(s, xs, pos, prev, seeds)
  +e = Alive.env(s, xs, pos, prev)
  +c = String.get(s, 0n)
  +raw = Alive.terminal.list(s, xs, pos, prev, ts)
  +b = Alive.evaluated(s, xs, pos, prev, seeds)
  +plus = List.append(&2, R.Th, ts, Nil{})
  +left = O.interpret(B.Env, B.next, e, ts, Run.prog(xs), c, best)
  +mid = O.interpret(B.Env, B.next, e, plus, Run.prog(xs), c, best)
  Equal.trans(Model.Answer(), left, mid, O.prefer(b, best),
    Equal.cong(List<&2, R.Th>, Model.Answer(), ys => O.interpret(B.Env, B.next, e, ys, Run.prog(xs), c, best),
      ts, plus, Equal.sym(List<&2, R.Th>, plus, ts, Replay.append.nil(ts))),
    Equal.trans(Model.Answer(), mid, O.prefer(raw, best), O.prefer(b, best),
      O.interpret.append(B.Env, B.next, e, ts, Nil{}, Run.prog(xs), c, best),
      Equal.cong(Model.Answer(), Model.Answer(), v => O.prefer(v, best), raw, b, Seeds.closure.value(s, xs, pos, prev, seeds))))

def scan(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +seeds: List<&2, R.Th>, +best: Model.Answer()) ->
    {O.ordered(B.Env, B.next, Alive.env(s, xs, pos, prev), Replay.raw(xs, pos, prev, String.get(s, 0n), seeds, best)) ==
      O.prefer(Alive.evaluated(s, xs, pos, prev, seeds), best) : Model.Answer()}:
  +ts = Alive.frontier(s, xs, pos, prev, seeds)
  +e = Alive.env(s, xs, pos, prev)
  +c = String.get(s, 0n)
  Equal.trans(Model.Answer(), O.ordered(B.Env, B.next, e, Replay.raw(xs, pos, prev, c, seeds, best)),
    O.interpret(B.Env, B.next, e, ts, Run.prog(xs), c, best), O.prefer(Alive.evaluated(s, xs, pos, prev, seeds), best),
    O.scan(B.Env, B.next, e, ts, Run.prog(xs), c, R.Sc{Nil{}, best, False{}}), terminal.fallback(s, xs, pos, prev, seeds, best))

def final.first(ts: List<&2, R.Th>, +f: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +best: Model.Answer()) ->
    {O.first(B.Env, B.next, B.At{SNil{}, f, prog, pos, prev}, ts, best) == best : Model.Answer()}:
  match ts:
    case Nil{}:
      {==}
    case Con{_, t}:
      final.first(t, f, prog, pos, prev, best)

def final.scan(st: R.Sc, +f: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>) ->
    {O.ordered(B.Env, B.next, B.At{SNil{}, f, prog, pos, prev}, st) == R.run.end(st) : Model.Answer()}:
  R.Sc{items, best, _} = st
  final.first(List.reverse(&2, R.Th, items), f, prog, pos, prev, best)

def with.fallback(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +seeds: List<&2, R.Th>,
    +best: Model.Answer(), +future: Model.Answer(), +code: C.Bounded<xs>, valid: Frontier.Bounds(seeds, W.length(xs))) ->
    {O.prefer(O.ordered(B.Env, B.next, Alive.env(s, xs, pos, prev), Replay.raw(xs, pos, prev, String.get(s, 0n), seeds, best)), future) ==
      O.first(B.Env, Seeds.anchor, Alive.env(s, xs, pos, prev), seeds, O.prefer(best, future)) : Model.Answer()}:
  +e = Alive.env(s, xs, pos, prev)
  +plain = Alive.evaluated(s, xs, pos, prev, seeds)
  +each = O.first(B.Env, Seeds.anchor, e, seeds, None{})
  +raw = O.ordered(B.Env, B.next, e, Replay.raw(xs, pos, prev, String.get(s, 0n), seeds, best))
  +goal = O.first(B.Env, Seeds.anchor, e, seeds, O.prefer(best, future))
  Equal.trans(Model.Answer(), O.prefer(raw, future), O.prefer(O.prefer(plain, best), future), goal,
    Equal.cong(Model.Answer(), Model.Answer(), x => O.prefer(x, future), raw, O.prefer(plain, best), scan(s, xs, pos, prev, seeds, best)),
    Equal.trans(Model.Answer(), O.prefer(O.prefer(plain, best), future), O.prefer(plain, O.prefer(best, future)), goal,
      Equal.sym(Model.Answer(), O.prefer(plain, O.prefer(best, future)), O.prefer(O.prefer(plain, best), future), O.prefer.assoc(plain, best, future)),
      Equal.trans(Model.Answer(), O.prefer(plain, O.prefer(best, future)), O.prefer(each, O.prefer(best, future)), goal,
        Equal.cong(Model.Answer(), Model.Answer(), x => O.prefer(x, O.prefer(best, future)), plain, each, Seeds.split(seeds, s, xs, pos, prev, code, valid)),
        Equal.sym(Model.Answer(), goal, O.prefer(each, O.prefer(best, future)), first.fallback(B.Env, Seeds.anchor, e, seeds, None{}, O.prefer(best, future))))))

def end(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +seeds: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>,
    +best: Model.Answer(), +code: C.Bounded<xs>, valid: Frontier.Bounds(seeds, W.length(xs))) ->
    {Replay.answer(SNil{}, xs, pos, prev, seeds, init, best) == reference(SNil{}, xs, pos, prev, seeds, init, best) : Model.Answer()}:
  +e = Alive.env(SNil{}, xs, pos, prev)
  +sc = Replay.raw(xs, pos, prev, None{}, seeds, best)
  +a = R.run.end(sc)
  +b = O.ordered(B.Env, B.next, e, sc)
  +r = reference(SNil{}, xs, pos, prev, seeds, init, best)
  Equal.trans(Model.Answer(), a, b, r,
    Equal.sym(Model.Answer(), b, a, final.scan(sc, Project.fuel(xs), Run.prog(xs), pos, prev)),
    Equal.trans(Model.Answer(), b, O.prefer(b, None{}), r, Equal.sym(Model.Answer(), O.prefer(b, None{}), b, B.right.none(b)),
      with.fallback(SNil{}, xs, pos, prev, seeds, best, None{}, code, valid)))

def first.next(ts: List<&2, R.Th>, +tail: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +x: U32, +best: Model.Answer()) ->
    {O.first(B.Env, Seeds.anchor, Alive.env(tail, xs, (pos + 1 : U32), Some{Chr{x}}), ts, best) ==
      O.first(B.Env, B.next, Alive.env(SCon{Chr{x}, tail}, xs, pos, prev), ts, best) : Model.Answer()}:
  match ts:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +a = Alive.env(tail, xs, (pos + 1 : U32), Some{Chr{x}})
      +b = Alive.env(SCon{Chr{x}, tail}, xs, pos, prev)
      Equal.cong(Model.Answer(), Model.Answer(), z => O.prefer(Seeds.anchor(a, h), z),
        O.first(B.Env, Seeds.anchor, a, t, best), O.first(B.Env, B.next, b, t, best), first.next(t, tail, xs, pos, prev, x, best))

def ordered.next(st: R.Sc, +tail: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +x: U32) ->
    {O.ordered(B.Env, Seeds.anchor, Alive.env(tail, xs, (pos + 1 : U32), Some{Chr{x}}), st) ==
      O.ordered(B.Env, B.next, Alive.env(SCon{Chr{x}, tail}, xs, pos, prev), st) : Model.Answer()}:
  R.Sc{items, best, _} = st
  first.next(List.reverse(&2, R.Th, items), tail, xs, pos, prev, x, best)

def step(+tail: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +x: U32, +seeds: List<&2, R.Th>,
    +init: List<&2, Maybe<&2, U32>>, +best: Model.Answer(), +code: C.Bounded<xs>, valid: Frontier.Bounds(seeds, W.length(xs))) ->
    {reference(tail, xs, (pos + 1 : U32), Some{Chr{x}}, Frontier.prepared(Replay.raw(xs, pos, prev, Some{Chr{x}}, seeds, best), init), init,
        R.run.end(Replay.raw(xs, pos, prev, Some{Chr{x}}, seeds, best))) ==
      reference(SCon{Chr{x}, tail}, xs, pos, prev, seeds, init, best) : Model.Answer()}:
  +c : Maybe<&2, Char> = Some{Chr{x}}
  +s : String = SCon{Chr{x}, tail}
  +q = (pos + 1 : U32)
  +sc = Replay.raw(xs, pos, prev, c, seeds, best)
  +future = root(tail, xs, q, c, init)
  Equal.trans(Model.Answer(), reference(tail, xs, q, c, Frontier.prepared(sc, init), init, R.run.end(sc)),
    O.prefer(O.ordered(B.Env, Seeds.anchor, Alive.env(tail, xs, q, c), sc), future), reference(s, xs, pos, prev, seeds, init, best),
    prepare(tail, xs, q, c, init, sc),
    Equal.trans(Model.Answer(), O.prefer(O.ordered(B.Env, Seeds.anchor, Alive.env(tail, xs, q, c), sc), future),
      O.prefer(O.ordered(B.Env, B.next, Alive.env(s, xs, pos, prev), sc), future), reference(s, xs, pos, prev, seeds, init, best),
      Equal.cong(Model.Answer(), Model.Answer(), z => O.prefer(z, future), O.ordered(B.Env, Seeds.anchor, Alive.env(tail, xs, q, c), sc),
        O.ordered(B.Env, B.next, Alive.env(s, xs, pos, prev), sc), ordered.next(sc, tail, xs, pos, prev, x)),
      with.fallback(s, xs, pos, prev, seeds, best, future, code, valid)))

def agrees(s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +seeds: List<&2, R.Th>,
    +init: List<&2, Maybe<&2, U32>>, +best: Model.Answer(), +code: C.Bounded<xs>, +zero: Target.At(W.length(xs), 0),
    +valid: Frontier.Bounds(seeds, W.length(xs))) ->
    {Replay.answer(s, xs, pos, prev, seeds, init, best) == reference(s, xs, pos, prev, seeds, init, best) : Model.Answer()}:
  match s:
    case SNil{}:
      end(xs, pos, prev, seeds, init, best, code, valid)
    case SCon{Chr{+x}, +tail}:
      +w : String = SCon{Chr{x}, tail}
      +c : Maybe<&2, Char> = Some{Chr{x}}
      +q = (pos + 1 : U32)
      +sc = Replay.raw(xs, pos, prev, c, seeds, best)
      +next = Frontier.prepared(sc, init)
      +b = R.run.end(sc)
      +n = W.length(xs)
      %Equal.sym(Model.Answer(), Replay.answer(w, xs, pos, prev, seeds, init, best), Replay.answer(tail, xs, q, c, next, init, b),
        Replay.one(tail, xs, pos, prev, x, seeds, init, best)) :
        {_ == reference(w, xs, pos, prev, seeds, init, best) : Model.Answer()}
      Equal.trans(Model.Answer(), Replay.answer(tail, xs, q, c, next, init, b), reference(tail, xs, q, c, next, init, b), reference(w, xs, pos, prev, seeds, init, best),
        agrees(tail, xs, q, c, next, init, b, code, zero, Frontier.prepare(sc, init, n,
          Bounds.successors.bounded(xs, pos, prev, c, False{}, seeds, best, code, Project.bounds.live(seeds, n, valid)), zero)),
        step(tail, xs, pos, prev, x, seeds, init, best, code, valid))

def rooted(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +init: List<&2, Maybe<&2, U32>>,
    +code: C.Bounded<xs>, +zero: Target.At(W.length(xs), 0)) ->
    {Replay.rooted(s, xs, pos, prev, init) == root(s, xs, pos, prev, init) : Model.Answer()}:
  +seeds = Replay.root(init)
  +n = W.length(xs)
  Equal.trans(Model.Answer(), Replay.answer(s, xs, pos, prev, seeds, init, None{}), reference(s, xs, pos, prev, seeds, init, None{}), root(s, xs, pos, prev, init),
    agrees(s, xs, pos, prev, seeds, init, None{}, code, zero, ((zero, Unit{}), N.succ_le_succ(0n, n, N.zero_le(n)))),
    root.fallback(s, xs, pos, prev, init))
