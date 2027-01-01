import Base
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Idle
import ./byte-pike-run-proof.bend as Input
import ./capture-cache-table-proof.bend as Cache
import ./capture-same-proof.bend as Same
import ./capture-spin-cursor-proof.bend as Walk
import ./capture-spin-refine-proof.bend as Refine
import ./pike-skip-proof.bend as Pike
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Answer(+s: String, +p: U32, +env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>, +st: R.Vm, +n: Nat) -> Data:
  {Pike.ref(s, Refine.runner(env, init), p, st) ==
    Pike.ref(String.drop(s, n), Refine.runner(env, init), Packed.advance(n, p), st) : Refine.Answer()}

def After(+fuel: Nat, +src: Input.Source, +s: String, +p: U32, +i: U32, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>,
    +n: U32, +row: U32, +cap: U32, -q: R.Qst, -r: R.Qa, +env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>, +st: R.Vm) -> Type:
  &walked: Nat -> N.le(walked, fuel) & Answer(s, p, env, init, st, walked) &
    (&d:R.Dc -> Input.At(Input.source.whole(src), String.drop(s, walked), Packed.advance(walked, p), Packed.advance(walked, i)) &
      Input.Read(src, Packed.advance(walked, i), d) & Input.Aligned(src, String.drop(s, walked), Packed.advance(walked, p), Packed.advance(walked, i), d) &
      {r == Walk.qa(src, tab, ix, n, row, Packed.advance(walked, i), d, q) : R.Qa})

def checked(+fuel: Nat, +src: Input.Source, +s: String, +p: U32, +i: U32, +rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>,
    +n: U32, +row: U32, +cap: U32, -q: R.Qst, -r: R.Qa, +env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>,
    +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +hist: Cache.History, +depth: Nat, +last: U32,
    lastEq: {last == R.seed.id() : U32}, fit: N.le(Same.count(xs), U32.to_nat(last)), named: {R.vm.key(R.Vm{xs, best}) == T.read(R.Sk, rows, row) : R.Sk},
    code: Refine.Code(env), tags: Refine.Tags(env), dep: N.lt(Nat.add(depth, 7n), 32n), capFit: N.le(U32.to_nat(cap), L.pow2(depth)),
    sound: Cache.Sound(hist, Cache.Snapshot{rows, tab, n}, depth, env), found: Walk.Found(fuel, src, s, p, i, tab, ix, n, row, cap, q, r)) ->
    After(fuel, src, s, p, i, tab, ix, n, row, cap, q, r, env, init, R.Vm{xs, best}):
  (+walked, (bound, (crossed, cursor))) = found
  (walked, (bound, (Refine.prefix(walked, s, p, env, xs, best, init, rows, tab, n, hist, depth, cap, row, last, lastEq, fit, named, code, tags, dep, capFit, sound, crossed), cursor)))

def drop.zero(s: String) -> {String.drop(s, 0n) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{_, _}:
      {==}

def stopped(+fuel: Nat, +src: Input.Source, +s: String, +p: U32, +i: U32, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>,
    +n: U32, +row: U32, +cap: U32, +dc: R.Dc, -q: R.Qst, +env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>, +st: R.Vm,
    answer: Answer(s, p, env, init, st, 0n), rd: Input.Read(src, i, dc),
    cursor: Input.At(Input.source.whole(src), String.drop(s, 0n), p, i) & Input.Aligned(src, String.drop(s, 0n), p, i, dc)) ->
    After(fuel, src, s, p, i, tab, ix, n, row, cap, q, Walk.qa(src, tab, ix, n, row, i, dc, q), env, init, st):
  (at, cur) = cursor
  (0n, (N.zero_le(fuel), (answer, (dc, (at, (rd, (cur, {==})))))))

def ready(+src: Input.Source, +s: String, +p: U32, +i: U32, +dc: R.Dc, at: Input.At(Input.source.whole(src), s, p, i),
    rd: Input.Read(src, i, dc), head: {R.Dc.char(dc) == String.get(s, 0n) : Maybe<&2, Char>}, cur: Input.Aligned(src, s, p, i, dc)) ->
    Walk.Ready(src, s, p, i):
  Input.Source{_, _, _} = src
  (at, (dc, (rd, (head, cur))))

def run(same: Bool, +fuel: Nat, +src: Input.Source, +s: String, +p: U32, +i: U32, +rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>,
    +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, +cap: U32, +dc: R.Dc, -q: R.Qst, +env: Cache.Machine,
    +init: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +hist: Cache.History, +depth: Nat, +last: U32, lastEq: {last == R.seed.id() : U32},
    fit: N.le(Same.count(xs), U32.to_nat(last)), named: {R.vm.key(R.Vm{xs, best}) == T.read(R.Sk, rows, row) : R.Sk},
    code: Refine.Code(env), tags: Refine.Tags(env), dep: N.lt(Nat.add(depth, 7n), 32n), capFit: N.le(U32.to_nat(cap), L.pow2(depth)),
    sound: Cache.Sound(hist, Cache.Snapshot{rows, tab, n}, depth, env), bounds: Input.Bound(src),
    at: Input.At(Input.source.whole(src), s, p, i), +rd: Input.Read(src, i, dc),
    head: {R.Dc.char(dc) == String.get(s, 0n) : Maybe<&2, Char>}, cur: Input.Aligned(src, s, p, i, dc)) ->
    After(fuel, src, s, p, i, tab, ix, n, row, cap, q,
      R.qa.spin.if(same, T.reify(U32, Idle.tree(Input.source.whole(src))), T.reify(R.Tr, tab), ix, n, row, i, dc, q, fuel, Input.source.len(src), cap),
      env, init, R.Vm{xs, best}):
  match same:
    case False{}:
      +st = {R.Vm{xs, best} : R.Vm}
      +r = Refine.runner(env, init)
      +zero = Equal.sym(String, String.drop(s, 0n), s, drop.zero(s))
      answer : Answer(s, p, env, init, st, 0n) =
        (%zero : {Pike.ref(s, r, p, st) == Pike.ref(_, r, p, st) : Refine.Answer()}; {==})
      cursor : Input.At(Input.source.whole(src), String.drop(s, 0n), p, i) & Input.Aligned(src, String.drop(s, 0n), p, i, dc) =
        (%zero : Input.At(Input.source.whole(src), _, p, i) & Input.Aligned(src, _, p, i, dc); (at, cur))
      stopped(fuel, src, s, p, i, tab, ix, n, row, cap, dc, q, env, init, st, answer, rd, cursor)
    case True{}:
      -got = R.qa.spin.if(True{}, T.reify(U32, Idle.tree(Input.source.whole(src))), T.reify(R.Tr, tab), ix, n, row, i, dc, q, fuel, Input.source.len(src), cap)
      checked(fuel, src, s, p, i, rows, tab, ix, n, row, cap, q, got, env, init, xs, best, hist, depth, last, lastEq, fit, named, code, tags, dep, capFit, sound,
        Walk.initial(fuel, src, s, p, i, tab, ix, n, row, cap, dc, q, bounds, rd, ready(src, s, p, i, dc, at, rd, head, cur)))
