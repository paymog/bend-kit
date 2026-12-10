import Base
import ./regex.bend as R
import ./pike-closure-mask-proof.bend as M
import ./pike-closure-mask-run-proof.bend as Run
import ./pike-seen-proof.bend as Seen
import ./pike-mask-stable-proof.bend as Stable
import ./pike-frontier-bound-proof.bend as Frontier
import ./closure-drain-proof.bend as Drain
import ./closure-coverage-proof.bend as C
import ./closure-budget-proof.bend as Budget
import ./emit-width-proof.bend as W

def Rev(+a: List<&2, R.Th>, +b: List<&2, R.Th>, +mask: R.Trie<Unit>) -> Data:
  {M.filter(List.reverse.go(&2, R.Th, a, b), mask) == List.reverse.go(&2, R.Th, M.filter(a, mask), M.filter(b, mask)) : List<&2, R.Th>}

def keep.rev(on: Bool, +t: R.Th, +a: List<&2, R.Th>, +b: List<&2, R.Th>) ->
    {List.reverse.go(&2, R.Th, a, M.keep(on, t, b)) == List.reverse.go(&2, R.Th, M.keep(on, t, a), b) : List<&2, R.Th>}:
  match on:
    case False{}:
      {==}
    case True{}:
      {==}

def reverse(a: List<&2, R.Th>, +b: List<&2, R.Th>, +mask: R.Trie<Unit>) -> Rev(a, b, mask):
  match a:
    case Nil{}:
      {==}
    case Con{R.Th{+p, +caps}, +a}:
      +h : R.Th = R.Th{p, caps}
      +on = Budget.marked(mask, p)
      +r = List.reverse.go(&2, R.Th, a, h <> b)
      +fa = M.filter(a, mask)
      +fb = M.filter(b, mask)
      Equal.trans(List<&2, R.Th>, M.filter(r, mask), List.reverse.go(&2, R.Th, fa, M.keep(on, h, fb)),
        List.reverse.go(&2, R.Th, M.keep(on, h, fa), fb), reverse(a, h <> b, mask), keep.rev(on, h, fa, fb))
def observe.raw(a: R.Cl, +mask: R.Trie<Unit>) ->
    {M.filter(Drain.output(a), mask) == List.reverse(&2, R.Th, M.filter(M.raw(a), mask)) : List<&2, R.Th>}:
  R.Cl{_, _, out} = a
  reverse(out, Nil{}, mask)

def observe(+f: Nat, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +mask: R.Trie<Unit>, +a: R.Cl) ->
    {M.filter(R.close(f, Run.prog(xs), pos, prev, next, a), mask) == List.reverse(&2, R.Th, Run.output(f, xs, pos, prev, next, mask, a)) : List<&2, R.Th>}:
  +end = Drain.finish(f, Run.prog(xs), pos, prev, next, a)
  %Drain.finish.out(f, Run.prog(xs), pos, prev, next, a) :
    {M.filter(_, mask) == List.reverse(&2, R.Th, Run.output(f, xs, pos, prev, next, mask, a)) : List<&2, R.Th>}
  observe.raw(end, mask)

def start(xs: List<&2, R.Th>) -> R.Cl:
  R.Cl{xs, R.TTip{}, Nil{}}

def fuel(xs: List<&2, R.Inst>) -> Nat:
  Nat.add(Nat.mul(3n, W.length(xs)), 2n)

def bounds.live(+seeds: List<&2, R.Th>, +n: Nat, bounds: Frontier.Bounds(seeds, n)) -> Drain.Live(seeds, n):
  (live, _) = bounds
  live

# Equality preserves the order and every capture of the kept threads.
def close(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +mask: R.Trie<Unit>,
    +left: List<&2, R.Th>, +right: List<&2, R.Th>, +code: C.Bounded<xs>, stable: Stable.Closed(W.length(xs), Run.graph(xs, prev, next), mask),
    +la: Frontier.Bounds(left, W.length(xs)), +lb: Frontier.Bounds(right, W.length(xs)),
    kept: {M.filter(left, mask) == M.filter(right, mask) : List<&2, R.Th>}) ->
    {M.filter(R.close(fuel(xs), Run.prog(xs), pos, prev, next, start(left)), mask) ==
      M.filter(R.close(fuel(xs), Run.prog(xs), pos, prev, next, start(right)), mask) : List<&2, R.Th>}:
  +f = fuel(xs)
  +l = start(left)
  +r = start(right)
  +a = Run.output(f, xs, pos, prev, next, mask, l)
  +b = Run.output(f, xs, pos, prev, next, mask, r)
  +right_out = M.filter(R.close(f, Run.prog(xs), pos, prev, next, r), mask)
  %Equal.sym(List<&2, R.Th>, M.filter(R.close(f, Run.prog(xs), pos, prev, next, l), mask), List.reverse(&2, R.Th, a),
    observe(f, xs, pos, prev, next, mask, l)) : {_ == right_out : List<&2, R.Th>}
  %Equal.sym(List<&2, R.Th>, right_out, List.reverse(&2, R.Th, b), observe(f, xs, pos, prev, next, mask, r)) :
    {List.reverse(&2, R.Th, a) == _ : List<&2, R.Th>}
  Equal.cong(List<&2, R.Th>, List<&2, R.Th>, List.reverse(&2, R.Th), a, b,
    Run.walk(f, f, l, r, xs, prev, next, mask, stable, pos, code,
      bounds.live(left, W.length(xs), la), bounds.live(right, W.length(xs), lb),
      Frontier.drained(xs, pos, prev, next, left, code, la), Frontier.drained(xs, pos, prev, next, right, code, lb),
      ((kept, {==}), Seen.refl(W.length(xs), mask, R.TTip{}))))
