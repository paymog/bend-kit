import Base
import ./regex.bend as R
import ./pike-closure-mask-proof.bend as Mask
import ./pike-seen-proof.bend as Seen
import ./pike-mask-stable-proof.bend as Stable
import ./closure-graph-proof.bend as G
import ./closure-budget-proof.bend as Budget
import ./closure-coverage-proof.bend as C
import ./closure-drain-proof.bend as Drain
import ./emit-target-proof.bend as Target
import ./emit-width-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N

# Two closures may advance at different rates when one has dead work on top.
def Related(+n: Nat, +mask: R.Trie<Unit>, +a: R.Cl, +b: R.Cl) -> Data:
  +Sigma<Mask.Lists(mask, a, b), _ => Seen.Table(n, mask, Mask.seen(a), Mask.seen(b))>

def flip(+n: Nat, +mask: R.Trie<Unit>, +a: R.Cl, +b: R.Cl, related: Related(n, mask, a, b)) -> Related(n, mask, b, a):
  ((todo, out), seen) = related
  ((Equal.sym(List<&2, R.Th>, Mask.filter(Drain.waiting(a), mask), Mask.filter(Drain.waiting(b), mask), todo),
    Equal.sym(List<&2, R.Th>, Mask.filter(Mask.raw(a), mask), Mask.filter(Mask.raw(b), mask), out)),
    Seen.flip(n, mask, Mask.seen(a), Mask.seen(b), seen))

def lists.trans(+mask: R.Trie<Unit>, +a: R.Cl, +b: R.Cl, +c: R.Cl, left: Mask.Lists(mask, a, b), right: Mask.Lists(mask, b, c)) -> Mask.Lists(mask, a, c):
  (l, x) = left
  (r, y) = right
  (Equal.trans(List<&2, R.Th>, Mask.filter(Drain.waiting(a), mask), Mask.filter(Drain.waiting(b), mask), Mask.filter(Drain.waiting(c), mask), l, r),
    Equal.trans(List<&2, R.Th>, Mask.filter(Mask.raw(a), mask), Mask.filter(Mask.raw(b), mask), Mask.filter(Mask.raw(c), mask), x, y))

def no.thread(+mask: R.Trie<Unit>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, off: {Budget.marked(mask, pc) == False{} : Bool}) ->
    {Mask.filter(R.Th{pc, caps} <> todo, mask) == Mask.filter(todo, mask) : List<&2, R.Th>}:
  %Equal.sym(Bool, Budget.marked(mask, pc), False{}, off) : {Mask.keep(_, R.Th{pc, caps}, Mask.filter(todo, mask)) == Mask.filter(todo, mask) : List<&2, R.Th>}
  {==}
def omit.mark(hit: Bool, +xs: List<&2, R.Inst>, +mask: R.Trie<Unit>, +p: U32, +past: R.Trie<Unit>, +other: R.Trie<Unit>, code: C.Bounded<xs>,
    live: Target.At(W.length(xs), p), gone: {Budget.marked(mask, p) == False{} : Bool}, same: Seen.Table(W.length(xs), mask, past, other)) ->
    Seen.Table(W.length(xs), mask, Mask.written(hit, p, past), other):
  match hit:
    case True{}:
      same
    case False{}:
      Seen.update(xs, code, Seen.Skip{}, mask, p, past, other, live, gone, same)

def use.mark(hit: Bool, +xs: List<&2, R.Inst>, +mask: R.Trie<Unit>, +p: U32, +a: R.Trie<Unit>, +b: R.Trie<Unit>, code: C.Bounded<xs>,
    live: Target.At(W.length(xs), p), same: Seen.Table(W.length(xs), mask, a, b)) ->
    Seen.Table(W.length(xs), mask, Mask.written(hit, p, a), Mask.written(hit, p, b)):
  match hit:
    case True{}:
      same
    case False{}:
      Seen.update(xs, code, Seen.Sync{}, mask, p, a, b, live, Unit{}, same)


def graph(+xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) -> G.Graph:
  C.graph(C.Context{xs, prev, next})

def prog(xs: List<&2, R.Inst>) -> R.Trie<R.Inst>:
  R.trie.from(R.Inst, xs, 0, R.TTip{})

def step(+xs: List<&2, R.Inst>, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    +todo: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>) -> R.Cl:
  R.close.step(R.Th{p, caps}, todo, seen, out, prog(xs), pos, prev, next)

def omit(+xs: List<&2, R.Inst>, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    +todo: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +b: R.Cl, +mask: R.Trie<Unit>, +code: C.Bounded<xs>,
    live: Target.At(W.length(xs), p), +gone: {Budget.marked(mask, p) == False{} : Bool},
    kids: Mask.EmptyMask(G.succ(graph(xs, prev, next), p), mask), pair: Related(W.length(xs), mask, R.Cl{R.Th{p, caps} <> todo, seen, out}, b)) ->
    Related(W.length(xs), mask, step(xs, p, caps, pos, prev, next, todo, seen, out), b):
  ((stack, emitted), marks) = pair
  +now = step(xs, p, caps, pos, prev, next, todo, seen, out)
  +hit = Budget.marked(seen, p)
  +g = graph(xs, prev, next)
  +from : Mask.Lists(mask, R.Cl{todo, seen, out}, b) = ((%no.thread(mask, p, caps, todo, gone) : {_ == Mask.filter(Drain.waiting(b), mask) : List<&2, R.Th>}; stack), emitted)
  (lists.trans(mask, now, R.Cl{todo, seen, out}, b, Mask.drop.step(hit, g, p, caps, pos, todo, seen, out, mask, gone, kids), from),
    (%Equal.sym(R.Trie<Unit>, Mask.seen(now), Mask.written(hit, p, seen), Mask.seen.step(hit, g, p, caps, todo, seen, out, pos)) :
       Seen.Table(W.length(xs), mask, _, Mask.seen(b))
      omit.mark(hit, xs, mask, p, seen, Mask.seen(b), code, live, gone, marks)))

def use(+xs: List<&2, R.Inst>, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    +a: List<&2, R.Th>, +sa: R.Trie<Unit>, +oa: List<&2, R.Th>, +b: List<&2, R.Th>, +sb: R.Trie<Unit>, +ob: List<&2, R.Th>, +mask: R.Trie<Unit>,
    +code: C.Bounded<xs>, +live: Target.At(W.length(xs), p),
    equal: {Budget.marked(sa, p) == Budget.marked(sb, p) : Bool},
    tail: Mask.Lists(mask, R.Cl{a, sa, oa}, R.Cl{b, sb, ob}), marks: Seen.Table(W.length(xs), mask, sa, sb)) ->
    Related(W.length(xs), mask, step(xs, p, caps, pos, prev, next, a, sa, oa), step(xs, p, caps, pos, prev, next, b, sb, ob)):
  +g = graph(xs, prev, next)
  +l = Budget.marked(sa, p)
  +after_a = R.close.seen(l, prog(xs), p, caps, a, sa, oa, pos, prev, next)
  +after_b = R.close.seen(l, prog(xs), p, caps, b, sb, ob, pos, prev, next)
  %equal : Related(W.length(xs), mask, after_a, R.close.seen(_, prog(xs), p, caps, b, sb, ob, pos, prev, next))
  (Mask.use.step(l, g, p, caps, pos, a, sa, oa, b, sb, ob, mask, tail),
    (%Equal.sym(R.Trie<Unit>, Mask.seen(after_a), Mask.written(l, p, sa), Mask.seen.step(l, g, p, caps, a, sa, oa, pos)) :
       Seen.Table(W.length(xs), mask, _, Mask.seen(after_b))
      %Equal.sym(R.Trie<Unit>, Mask.seen(after_b), Mask.written(l, p, sb), Mask.seen.step(l, g, p, caps, b, sb, ob, pos)) :
        Seen.Table(W.length(xs), mask, Mask.written(l, p, sa), _)
      use.mark(l, xs, mask, p, sa, sb, code, live, marks)))

def masking(+left: Bool, +right: Bool, -T: Type, ta: @+off:{left == False{} : Bool} -> T, tb: @+off:{right == False{} : Bool} -> T,
    both: {left == True{} : Bool} -> {right == True{} : Bool} -> T) -> T:
  match left right:
    case False{} _:
      ta({==})
    case True{} False{}:
      tb({==})
    case True{} True{}:
      both({==}, {==})

def output(+f: Nat, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +mask: R.Trie<Unit>, +a: R.Cl) ->
    List<&2, R.Th>:
  Mask.filter(Mask.raw(Drain.finish(f, prog(xs), pos, prev, next, a)), mask)

def empty.wait(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +a: R.Cl, +f: Nat) -> Data:
  {Drain.waiting(Drain.finish(f, prog(xs), pos, prev, next, a)) == Nil{} : List<&2, R.Th>}

def after.live(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +p: U32, +caps: List<&2, Maybe<&2, U32>>,
    +todo: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +code: C.Bounded<xs>,
    bound: Drain.Live(R.Th{p, caps} <> todo, W.length(xs))) ->
    Drain.Pending(step(xs, p, caps, pos, prev, next, todo, seen, out), W.length(xs)):
  (head, tail) = bound
  +hit = Budget.marked(seen, p)
  +n = W.length(xs)
  +b : Nat = 1n+Nat.add(Drain.count(todo), Drain.twice(Budget.free(n, seen)))
  Drain.valid(step(xs, p, caps, pos, prev, next, todo, seen, out), n, b,
    Drain.round(hit, xs, p, caps, todo, seen, out, pos, prev, next, n, N.le_refl(n), C.bounded.high(xs, code), C.bounded.targets(xs, code),
      head, tail, {==}))

def head.live(+xs: List<&2, R.Inst>, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>,
    bound: Drain.Live(R.Th{p, caps} <> todo, W.length(xs))) -> Target.At(W.length(xs), p):
  (head, _) = bound
  head

def no.front(flag: Bool, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +mask: R.Trie<Unit>,
    +p: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +f: Nat,
    check: {Budget.marked(mask, p) == flag : Bool}, nil: {Mask.filter(R.Th{p, caps} <> todo, mask) == Nil{} : List<&2, R.Th>},
    tail: @+off:{Budget.marked(mask, p) == False{} : Bool} -> {output(1n+f, xs, pos, prev, next, mask, R.Cl{R.Th{p, caps} <> todo, seen, out}) == Mask.filter(out, mask) : List<&2, R.Th>}) ->
    {output(1n+f, xs, pos, prev, next, mask, R.Cl{R.Th{p, caps} <> todo, seen, out}) == Mask.filter(out, mask) : List<&2, R.Th>}:
  match flag:
    case True{}:
      Empty.absurd({output(1n+f, xs, pos, prev, next, mask, R.Cl{R.Th{p, caps} <> todo, seen, out}) == Mask.filter(out, mask) : List<&2, R.Th>},
        Mask.stop(mask, R.Th{p, caps}, todo, check, Equal.sym(List<&2, R.Th>, Mask.filter(R.Th{p, caps} <> todo, mask), Nil{}, nil)))
    case False{}:
      tail(check)

def empty.moved(+mask: R.Trie<Unit>, +next: R.Cl, +before: R.Cl, edge: Mask.Lists(mask, next, before),
    nil: {Mask.filter(Drain.waiting(before), mask) == Nil{} : List<&2, R.Th>},
    +result: List<&2, R.Th>, run: {Mask.filter(Drain.waiting(next), mask) == Nil{} : List<&2, R.Th>} -> {result == Mask.filter(Mask.raw(next), mask) : List<&2, R.Th>}) ->
    {result == Mask.filter(Mask.raw(before), mask) : List<&2, R.Th>}:
  (q, e) = edge
  +a = Mask.filter(Drain.waiting(next), mask)
  +b = Mask.filter(Drain.waiting(before), mask)
  Equal.trans(List<&2, R.Th>, result, Mask.filter(Mask.raw(next), mask), Mask.filter(Mask.raw(before), mask),
    run(Equal.trans(List<&2, R.Th>, a, b, Nil{}, q, nil)), e)

def output.masked(f: Nat, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +mask: R.Trie<Unit>,
    +stable: Stable.Closed(W.length(xs), graph(xs, prev, next), mask), +pos: U32, a: R.Cl, +code: C.Bounded<xs>, +valid: Drain.Pending(a, W.length(xs)),
    +nil: {Mask.filter(Drain.waiting(a), mask) == Nil{} : List<&2, R.Th>}) ->
    {output(f, xs, pos, prev, next, mask, a) == Mask.filter(Mask.raw(a), mask) : List<&2, R.Th>}:
  match f a:
    case 0n _:
      {==}
    case 1n+ +unused R.Cl{Nil{}, _, _}:
      {==}
    case 1n+ +f R.Cl{Con{R.Th{+p, +caps}, +todo}, +seen, +out}:
      +s = step(xs, p, caps, pos, prev, next, todo, seen, out)
      +g = graph(xs, prev, next)
      +now : R.Cl = R.Cl{todo, seen, out}
      no.front(Budget.marked(mask, p), xs, pos, prev, next, mask, p, caps, todo, seen, out, f, {==}, nil,
        off => empty.moved(mask, s, now,
          Mask.drop.step(Budget.marked(seen, p), g, p, caps, pos, todo, seen, out, mask, off,
            Stable.next(W.length(xs), g, mask, p, head.live(xs, p, caps, todo, valid), off, stable)),
          (%no.thread(mask, p, caps, todo, off) : {_ == Nil{} : List<&2, R.Th>}; nil), output(f, xs, pos, prev, next, mask, s),
          empty => output.masked(f, xs, prev, next, mask, stable, pos, s, code, after.live(xs, pos, prev, next, p, caps, todo, seen, out, code, valid), empty)))

def OutputEq(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +mask: R.Trie<Unit>,
    +f: Nat, +g: Nat, +a: R.Cl, +b: R.Cl) -> Data:
  {output(f, xs, pos, prev, next, mask, a) == output(g, xs, pos, prev, next, mask, b) : List<&2, R.Th>}

def left.idle(+xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +mask: R.Trie<Unit>,
    stable: Stable.Closed(W.length(xs), graph(xs, prev, next), mask), +pos: U32, +f: Nat, +g: Nat, +a: R.Cl, +b: R.Cl,
    code: C.Bounded<xs>, valid: Drain.Pending(b, W.length(xs)),
    own: {output(f, xs, pos, prev, next, mask, a) == Mask.filter(Mask.raw(a), mask) : List<&2, R.Th>},
    idle: {Drain.waiting(a) == Nil{} : List<&2, R.Th>}, rel: Related(W.length(xs), mask, a, b)) ->
    OutputEq(xs, pos, prev, next, mask, f, g, a, b):
  ((todo, out), _) = rel
  +la = Mask.filter(Drain.waiting(a), mask)
  +lb = Mask.filter(Drain.waiting(b), mask)
  +oa = Mask.filter(Mask.raw(a), mask)
  +ob = Mask.filter(Mask.raw(b), mask)
  +rb = output(g, xs, pos, prev, next, mask, b)
  +done : {lb == Nil{} : List<&2, R.Th>} = (
    %Equal.cong(List<&2, R.Th>, List<&2, R.Th>, q => Mask.filter(q, mask), Drain.waiting(a), Nil{}, idle) : {lb == _ : List<&2, R.Th>}
    Equal.sym(List<&2, R.Th>, la, lb, todo))
  Equal.trans(List<&2, R.Th>, output(f, xs, pos, prev, next, mask, a), oa, rb, own,
    Equal.trans(List<&2, R.Th>, oa, ob, rb, out,
      Equal.sym(List<&2, R.Th>, rb, ob, output.masked(g, xs, prev, next, mask, stable, pos, b, code, valid, done))))

def right.idle(+xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +mask: R.Trie<Unit>,
    stable: Stable.Closed(W.length(xs), graph(xs, prev, next), mask), +pos: U32, +f: Nat, +g: Nat, +a: R.Cl, +b: R.Cl,
    code: C.Bounded<xs>, valid: Drain.Pending(a, W.length(xs)),
    own: {output(g, xs, pos, prev, next, mask, b) == Mask.filter(Mask.raw(b), mask) : List<&2, R.Th>},
    idle: {Drain.waiting(b) == Nil{} : List<&2, R.Th>}, rel: Related(W.length(xs), mask, a, b)) ->
    OutputEq(xs, pos, prev, next, mask, f, g, a, b):
  Equal.sym(List<&2, R.Th>, output(g, xs, pos, prev, next, mask, b), output(f, xs, pos, prev, next, mask, a),
    left.idle(xs, prev, next, mask, stable, pos, g, f, b, a, code, valid, own, idle, flip(W.length(xs), mask, a, b, rel)))

def next.cl(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, h: R.Th,
    todo: List<&2, R.Th>, seen: R.Trie<Unit>, out: List<&2, R.Th>) -> R.Cl:
  R.close.step(h, todo, seen, out, prog(xs), pos, prev, next)

def use.heads(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +mask: R.Trie<Unit>, +code: C.Bounded<xs>,
    x: R.Th, +y: R.Th, +a: List<&2, R.Th>, +sa: R.Trie<Unit>, +oa: List<&2, R.Th>, +b: List<&2, R.Th>, +sb: R.Trie<Unit>, +ob: List<&2, R.Th>,
    +lx: Target.At(W.length(xs), Mask.pc(x)), +on: {Budget.marked(mask, Mask.pc(x)) == True{} : Bool}, eq: {x == y : R.Th},
    tails: Mask.Lists(mask, R.Cl{a, sa, oa}, R.Cl{b, sb, ob}), +seen: Seen.Table(W.length(xs), mask, sa, sb)) ->
    Related(W.length(xs), mask, next.cl(xs, pos, prev, next, x, a, sa, oa), next.cl(xs, pos, prev, next, y, b, sb, ob)):
  R.Th{+p, +caps} = x
  %eq : Related(W.length(xs), mask, step(xs, p, caps, pos, prev, next, a, sa, oa), next.cl(xs, pos, prev, next, _, b, sb, ob))
  use(xs, p, caps, pos, prev, next, a, sa, oa, b, sb, ob, mask, code, lx, Seen.equal(W.length(xs), mask, sa, sb, seen)(p, lx, on), tails, seen)

def join(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +mask: R.Trie<Unit>, +code: C.Bounded<xs>,
    +x: R.Th, +y: R.Th, +a: List<&2, R.Th>, +sa: R.Trie<Unit>, +oa: List<&2, R.Th>, +b: List<&2, R.Th>, +sb: R.Trie<Unit>, +ob: List<&2, R.Th>,
    live: Target.At(W.length(xs), Mask.pc(x)), kx: {Budget.marked(mask, Mask.pc(x)) == True{} : Bool},
    exact: +Sigma<{x == y : R.Th}, _ => {Mask.filter(a, mask) == Mask.filter(b, mask) : List<&2, R.Th>}>,
    out: {Mask.filter(oa, mask) == Mask.filter(ob, mask) : List<&2, R.Th>}, marks: Seen.Table(W.length(xs), mask, sa, sb)) ->
    Related(W.length(xs), mask, next.cl(xs, pos, prev, next, x, a, sa, oa), next.cl(xs, pos, prev, next, y, b, sb, ob)):
  (same, tails) = exact
  use.heads(xs, pos, prev, next, mask, code, x, y, a, sa, oa, b, sb, ob, live, kx, same, (tails, out), marks)

def synchronize(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +mask: R.Trie<Unit>, +code: C.Bounded<xs>,
    +x: R.Th, +y: R.Th, +a: List<&2, R.Th>, +sa: R.Trie<Unit>, +oa: List<&2, R.Th>, +b: List<&2, R.Th>, +sb: R.Trie<Unit>, +ob: List<&2, R.Th>,
    live: Target.At(W.length(xs), Mask.pc(x)), +kx: {Budget.marked(mask, Mask.pc(x)) == True{} : Bool}, ky: {Budget.marked(mask, Mask.pc(y)) == True{} : Bool},
    before: Related(W.length(xs), mask, R.Cl{x <> a, sa, oa}, R.Cl{y <> b, sb, ob})) ->
    Related(W.length(xs), mask, next.cl(xs, pos, prev, next, x, a, sa, oa), next.cl(xs, pos, prev, next, y, b, sb, ob)):
  ((stack, out), marks) = before
  join(xs, pos, prev, next, mask, code, x, y, a, sa, oa, b, sb, ob, live, kx, Mask.heads(mask, x, y, a, b, kx, ky, stack), out, marks)

# The raw step count differs if one side has extra excluded work. Each
# recursive call consumes fuel on one side or both, preserving live order.
def walk(f: Nat, g: Nat, a: R.Cl, b: R.Cl, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +mask: R.Trie<Unit>,
    +stable: Stable.Closed(W.length(xs), graph(xs, prev, next), mask), +pos: U32, +code: C.Bounded<xs>,
    +va: Drain.Pending(a, W.length(xs)), +vb: Drain.Pending(b, W.length(xs)), +done_a: empty.wait(xs, pos, prev, next, a, f),
    +done_b: empty.wait(xs, pos, prev, next, b, g), +rel: Related(W.length(xs), mask, a, b)) ->
    OutputEq(xs, pos, prev, next, mask, f, g, a, b):
  match f g a b:
    case 0n +g +a +b:
      left.idle(xs, prev, next, mask, stable, pos, 0n, g, a, b, code, vb, {==}, done_a, rel)
    case 1n+ +f 0n +a +b:
      right.idle(xs, prev, next, mask, stable, pos, 1n+f, 0n, a, b, code, va, {==}, done_b, rel)
    case 1n+ +f 1n+ +g R.Cl{Nil{}, +sa, +oa} +b:
      left.idle(xs, prev, next, mask, stable, pos, 1n+f, 1n+g, R.Cl{Nil{}, sa, oa}, b, code, vb, {==}, {==}, rel)
    case 1n+ +f 1n+ +g +a R.Cl{Nil{}, +sb, +ob}:
      right.idle(xs, prev, next, mask, stable, pos, 1n+f, 1n+g, a, R.Cl{Nil{}, sb, ob}, code, va, {==}, {==}, rel)
    case 1n+ +f 1n+ +g R.Cl{Con{R.Th{+p, +cp}, +ka}, +sa, +oa} R.Cl{Con{R.Th{+q, +cq}, +kb}, +sb, +ob}:
      +x : R.Th = R.Th{p, cp}
      +y : R.Th = R.Th{q, cq}
      +old_a : R.Cl = R.Cl{x <> ka, sa, oa}
      +old_b : R.Cl = R.Cl{y <> kb, sb, ob}
      +new_a = step(xs, p, cp, pos, prev, next, ka, sa, oa)
      +new_b = step(xs, q, cq, pos, prev, next, kb, sb, ob)
      +n = W.length(xs)
      +live_a = head.live(xs, p, cp, ka, va)
      +live_b = head.live(xs, q, cq, kb, vb)
      masking(Budget.marked(mask, p), Budget.marked(mask, q),
        OutputEq(xs, pos, prev, next, mask, f, g, new_a, new_b),
        off => walk(f, 1n+g, new_a, old_b, xs, prev, next, mask, stable, pos, code,
          after.live(xs, pos, prev, next, p, cp, ka, sa, oa, code, va), vb, done_a, done_b,
          omit(xs, p, cp, pos, prev, next, ka, sa, oa, old_b, mask, code, live_a, off,
            Stable.next(n, graph(xs, prev, next), mask, p, live_a, off, stable), rel)),
        off => walk(1n+f, g, old_a, new_b, xs, prev, next, mask, stable, pos, code,
          va, after.live(xs, pos, prev, next, q, cq, kb, sb, ob, code, vb), done_a, done_b,
          flip(n, mask, new_b, old_a, omit(xs, q, cq, pos, prev, next, kb, sb, ob, old_a, mask, code, live_b, off,
            Stable.next(n, graph(xs, prev, next), mask, q, live_b, off, stable),
            flip(n, mask, old_a, old_b, rel)))),
        on_a => on_b => walk(f, g, new_a, new_b, xs, prev, next, mask, stable, pos, code,
          after.live(xs, pos, prev, next, p, cp, ka, sa, oa, code, va), after.live(xs, pos, prev, next, q, cq, kb, sb, ob, code, vb),
          done_a, done_b, synchronize(xs, pos, prev, next, mask, code, x, y, ka, sa, oa, kb, sb, ob, live_a, on_a, on_b, rel)))
