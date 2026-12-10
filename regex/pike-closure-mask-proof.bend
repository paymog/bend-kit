import Base
import ./regex.bend as R
import ./closure-graph-proof.bend as G
import ./closure-budget-proof.bend as Budget
import ./closure-coverage-proof.bend as C
import ./emit-width-proof.bend as W
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-mathlib@0.8.0.0/bool.bend as B
import ./closure-drain-proof.bend as Drain
import bend-mathlib@0.8.0.0/nat.bend as N

# A mask may discard a PC only if its epsilon successors are discarded too.
def EmptyMask(xs: List<&2, U32>, +mask: R.Trie<Unit>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+p, tail}:
      +Sigma<{Budget.marked(mask, p) == False{} : Bool}, _ => EmptyMask(tail, mask)>

def ClosedMask(+g: G.Graph, +mask: R.Trie<Unit>) -> Type:
  @p:U32 -> {Budget.marked(mask, p) == False{} : Bool} -> EmptyMask(G.succ(g, p), mask)

def keep(flag: Bool, h: R.Th, tail: List<&2, R.Th>) -> List<&2, R.Th>:
  match flag:
    case True{}:
      h <> tail
    case False{}:
      tail

def filter(xs: List<&2, R.Th>, +mask: R.Trie<Unit>) -> List<&2, R.Th>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{R.Th{+p, +caps}, tail}:
      keep(Budget.marked(mask, p), R.Th{p, caps}, filter(tail, mask))

def drop.all(xs: List<&2, R.Th>, +mask: R.Trie<Unit>, no: EmptyMask(R.vm.pcs(xs), mask)) ->
    {filter(xs, mask) == Nil{} : List<&2, R.Th>}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{+p, +caps}, +tail}:
      (off, more) = no
      %Equal.sym(Bool, Budget.marked(mask, p), False{}, off) : {keep(_, R.Th{p, caps}, filter(tail, mask)) == Nil{} : List<&2, R.Th>}
      drop.all(tail, mask, more)

def append.flag(flag: Bool, +h: R.Th, +tail: List<&2, R.Th>, +rest: List<&2, R.Th>, +mask: R.Trie<Unit>,
    same: {filter(List.append(&2, R.Th, tail, rest), mask) == List.append(&2, R.Th, filter(tail, mask), filter(rest, mask)) : List<&2, R.Th>}) ->
    {keep(flag, h, filter(List.append(&2, R.Th, tail, rest), mask)) == List.append(&2, R.Th, keep(flag, h, filter(tail, mask)), filter(rest, mask)) : List<&2, R.Th>}:
  match flag:
    case False{}:
      same
    case True{}:
      Equal.cong(List<&2, R.Th>, List<&2, R.Th>, xs => h <> xs, filter(List.append(&2, R.Th, tail, rest), mask),
        List.append(&2, R.Th, filter(tail, mask), filter(rest, mask)), same)

def append(xs: List<&2, R.Th>, +ys: List<&2, R.Th>, +mask: R.Trie<Unit>) ->
    {filter(List.append(&2, R.Th, xs, ys), mask) == List.append(&2, R.Th, filter(xs, mask), filter(ys, mask)) : List<&2, R.Th>}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{+p, +caps}, +rest}:
      append.flag(Budget.marked(mask, p), R.Th{p, caps}, rest, ys, mask, append(rest, ys, mask))

def fork(ok: Bool, +pc: U32, caps: List<&2, Maybe<&2, U32>>) -> List<&2, R.Th>:
  match ok:
    case True{}:
      [R.Th{(pc + 1 : U32), caps}]
    case False{}:
      Nil{}

def caps.at(+caps: List<&2, Maybe<&2, U32>>, +slot: U32, +pos: U32) -> List<&2, Maybe<&2, U32>>:
  List.set(&2, Maybe<&2, U32>, caps, U32.to_nat(slot), Some{pos})

def push(op: Maybe<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) -> List<&2, R.Th>:
  match op:
    case Some{R.IJmp{x}}:
      [R.Th{x, caps}]
    case Some{R.ISplit{x, y}}:
      [R.Th{x, caps}, R.Th{y, caps}]
    case Some{R.ISave{k}}:
      [R.Th{(pc + 1 : U32), caps.at(caps, k, pos)}]
    case Some{R.IAssert{k}}:
      fork(R.assert.ok(k, prev, next), pc, caps)
    case _:
      Nil{}

def pushed.flag(ok: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>) -> {R.vm.pcs(fork(ok, pc, caps)) == G.assertions(ok, pc) : List<&2, U32>}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def pushed(op: Maybe<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {R.vm.pcs(push(op, pc, caps, pos, prev, next)) == G.edges(op, pc, prev, next) : List<&2, U32>}:
  match op:
    case Some{R.IAssert{k}}:
      pushed.flag(R.assert.ok(k, prev, next), pc, caps)
    case None{}:
      {==}
    case Some{R.IJmp{_}}:
      {==}
    case Some{R.ISplit{_, _}}:
      {==}
    case Some{R.ISave{_}}:
      {==}
    case Some{R.IMatch{}}:
      {==}
    case Some{R.ISet{_, _}}:
      {==}

def surface(+op: Maybe<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    +todo: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>) -> R.Cl:
  R.Cl{List.append(&2, R.Th, push(op, pc, caps, pos, prev, next), todo), seen, keep(G.terminal(op), R.Th{pc, caps}, out)}

def surface.assert(ok: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>) ->
    {R.close.assert(ok, pc, caps, todo, seen, out) == R.Cl{List.append(&2, R.Th, fork(ok, pc, caps), todo), seen, out} : R.Cl}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def surface.exact(op: Maybe<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    +todo: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>) ->
    {R.close.inst(op, pc, caps, todo, seen, out, pos, prev, next) == surface(op, pc, caps, pos, prev, next, todo, seen, out) : R.Cl}:
  match op:
    case Some{R.IAssert{k}}:
      surface.assert(R.assert.ok(k, prev, next), pc, caps, todo, seen, out)
    case None{}:
      {==}
    case Some{R.IJmp{_}}:
      {==}
    case Some{R.ISplit{_, _}}:
      {==}
    case Some{R.ISave{_}}:
      {==}
    case Some{R.IMatch{}}:
      {==}
    case Some{R.ISet{_, _}}:
      {==}

def raw(st: R.Cl) -> List<&2, R.Th>:
  R.Cl{_, _, out} = st
  out

def Seen(+n: Nat, +mask: R.Trie<Unit>, +left: R.Trie<Unit>, +right: R.Trie<Unit>) -> Type:
  @+p:U32 -> @+live:N.lt(U32.to_nat(p), n) -> @+kept:{Budget.marked(mask, p) == True{} : Bool} ->
    {Budget.marked(left, p) == Budget.marked(right, p) : Bool}

def Lists(+mask: R.Trie<Unit>, +left: R.Cl, +right: R.Cl) -> Data:
  +Sigma<{filter(Drain.waiting(left), mask) == filter(Drain.waiting(right), mask) : List<&2, R.Th>}, _ =>
    {filter(raw(left), mask) == filter(raw(right), mask) : List<&2, R.Th>}>

def pc(th: R.Th) -> U32:
  R.Th{p, _} = th
  p

def keep.filter(flag: Bool, +h: R.Th, +keep_h: Bool, +tail: List<&2, R.Th>, +mask: R.Trie<Unit>,
    exact: {Budget.marked(mask, pc(h)) == keep_h : Bool}) ->
    {filter(keep(flag, h, tail), mask) == keep(flag && keep_h, h, filter(tail, mask)) : List<&2, R.Th>}:
  match flag h:
    case False{} _:
      {==}
    case True{} R.Th{+p, +caps}:
      Equal.cong(Bool, List<&2, R.Th>, b => keep(b, R.Th{p, caps}, filter(tail, mask)), Budget.marked(mask, p), keep_h, exact)

def and.false(flag: Bool) -> {flag && False{} == False{} : Bool}:
  match flag:
    case True{}:
      {==}
    case False{}:
      {==}

def drop.fresh(+op: Maybe<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    +todo: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +mask: R.Trie<Unit>,
    no: {Budget.marked(mask, pc) == False{} : Bool}, kids: EmptyMask(G.edges(op, pc, prev, next), mask)) ->
    Lists(mask, R.close.inst(op, pc, caps, todo, seen, out, pos, prev, next), R.Cl{todo, seen, out}):
  +h : R.Th = R.Th{pc, caps}
  +added = push(op, pc, caps, pos, prev, next)
  +emit = G.terminal(op)
  +dropped = drop.all(added, mask,
    (%Equal.sym(List<&2, U32>, R.vm.pcs(added), G.edges(op, pc, prev, next), pushed(op, pc, caps, pos, prev, next)) : EmptyMask(_, mask); kids))
  %Equal.sym(R.Cl, R.close.inst(op, pc, caps, todo, seen, out, pos, prev, next), surface(op, pc, caps, pos, prev, next, todo, seen, out),
    surface.exact(op, pc, caps, pos, prev, next, todo, seen, out)) : Lists(mask, _, R.Cl{todo, seen, out})
  (Equal.trans(List<&2, R.Th>, filter(List.append(&2, R.Th, added, todo), mask),
    List.append(&2, R.Th, filter(added, mask), filter(todo, mask)), filter(todo, mask), append(added, todo, mask),
    (%Equal.sym(List<&2, R.Th>, filter(added, mask), Nil{}, dropped) : {List.append(&2, R.Th, _, filter(todo, mask)) == filter(todo, mask) : List<&2, R.Th>}; {==})),
    Equal.trans(List<&2, R.Th>, filter(keep(emit, h, out), mask), keep(emit && False{}, h, filter(out, mask)), filter(out, mask),
      keep.filter(emit, h, False{}, out, mask, no),
      Equal.cong(Bool, List<&2, R.Th>, b => keep(b, h, filter(out, mask)), emit && False{}, False{}, and.false(emit))))

def DropAt(hit: Bool, g: G.Graph, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +pos: U32,
    +todo: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +mask: R.Trie<Unit>) -> Data:
  G.Graph{prog, prev, next} = g
  Lists(mask, R.close.seen(hit, prog, pc, caps, todo, seen, out, pos, prev, next), R.Cl{todo, seen, out})

def drop.step(hit: Bool, g: G.Graph, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +pos: U32,
    +todo: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +mask: R.Trie<Unit>,
    off: {Budget.marked(mask, pc) == False{} : Bool}, rest: EmptyMask(G.succ(g, pc), mask)) ->
    DropAt(hit, g, pc, caps, pos, todo, seen, out, mask):
  match hit g:
    case True{} G.Graph{_, _, _}:
      ({==}, {==})
    case False{} G.Graph{+prog, +prev, +next}:
      drop.fresh(R.trie.at(R.Inst, prog, pc), pc, caps, pos, prev, next, todo, R.trie.set(Unit, seen, pc, Unit{}), out, mask, off, rest)

def stack.same(+mask: R.Trie<Unit>, +add: List<&2, R.Th>, +left: List<&2, R.Th>, +right: List<&2, R.Th>,
    eq: {filter(left, mask) == filter(right, mask) : List<&2, R.Th>}) ->
    {filter(List.append(&2, R.Th, add, left), mask) == filter(List.append(&2, R.Th, add, right), mask) : List<&2, R.Th>}:
  +a = List.append(&2, R.Th, add, left)
  +b = List.append(&2, R.Th, add, right)
  +x = List.append(&2, R.Th, filter(add, mask), filter(left, mask))
  +y = List.append(&2, R.Th, filter(add, mask), filter(right, mask))
  Equal.trans(List<&2, R.Th>, filter(a, mask), x, filter(b, mask), append(add, left, mask),
    Equal.trans(List<&2, R.Th>, x, y, filter(b, mask), Equal.cong(List<&2, R.Th>, List<&2, R.Th>,
      t => List.append(&2, R.Th, filter(add, mask), t), filter(left, mask), filter(right, mask), eq),
      Equal.sym(List<&2, R.Th>, filter(b, mask), y, append(add, right, mask))))

def output.same(flag: Bool, +h: R.Th, +mask: R.Trie<Unit>, +left: List<&2, R.Th>, +right: List<&2, R.Th>,
    eq: {filter(left, mask) == filter(right, mask) : List<&2, R.Th>}) ->
    {filter(keep(flag, h, left), mask) == filter(keep(flag, h, right), mask) : List<&2, R.Th>}:
  match flag h:
    case False{} _:
      eq
    case True{} R.Th{+p, +caps}:
      Equal.cong(List<&2, R.Th>, List<&2, R.Th>, xs => keep(Budget.marked(mask, p), R.Th{p, caps}, xs), filter(left, mask), filter(right, mask), eq)

def use.fresh(+op: Maybe<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    +a: List<&2, R.Th>, +sa: R.Trie<Unit>, +oa: List<&2, R.Th>, +b: List<&2, R.Th>, +sb: R.Trie<Unit>, +ob: List<&2, R.Th>, +mask: R.Trie<Unit>,
    eq: Lists(mask, R.Cl{a, sa, oa}, R.Cl{b, sb, ob})) ->
    Lists(mask, R.close.inst(op, pc, caps, a, sa, oa, pos, prev, next), R.close.inst(op, pc, caps, b, sb, ob, pos, prev, next)):
  (stack, out) = eq
  +ca = R.close.inst(op, pc, caps, a, sa, oa, pos, prev, next)
  +cb = R.close.inst(op, pc, caps, b, sb, ob, pos, prev, next)
  %Equal.sym(R.Cl, ca, surface(op, pc, caps, pos, prev, next, a, sa, oa), surface.exact(op, pc, caps, pos, prev, next, a, sa, oa)) :
    Lists(mask, _, cb)
  %Equal.sym(R.Cl, cb, surface(op, pc, caps, pos, prev, next, b, sb, ob), surface.exact(op, pc, caps, pos, prev, next, b, sb, ob)) :
    Lists(mask, surface(op, pc, caps, pos, prev, next, a, sa, oa), _)
  (stack.same(mask, push(op, pc, caps, pos, prev, next), a, b, stack), output.same(G.terminal(op), R.Th{pc, caps}, mask, oa, ob, out))

def UseAt(+hit: Bool, g: G.Graph, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +pos: U32,
    +a: List<&2, R.Th>, +sa: R.Trie<Unit>, +oa: List<&2, R.Th>, +b: List<&2, R.Th>, +sb: R.Trie<Unit>, +ob: List<&2, R.Th>, +mask: R.Trie<Unit>) -> Data:
  G.Graph{+prog, +prev, +next} = g
  Lists(mask, R.close.seen(hit, prog, pc, caps, a, sa, oa, pos, prev, next), R.close.seen(hit, prog, pc, caps, b, sb, ob, pos, prev, next))

def use.step(hit: Bool, g: G.Graph, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +pos: U32,
    +a: List<&2, R.Th>, +sa: R.Trie<Unit>, +oa: List<&2, R.Th>, +b: List<&2, R.Th>, +sb: R.Trie<Unit>, +ob: List<&2, R.Th>, +mask: R.Trie<Unit>,
    eq: Lists(mask, R.Cl{a, sa, oa}, R.Cl{b, sb, ob})) -> UseAt(hit, g, pc, caps, pos, a, sa, oa, b, sb, ob, mask):
  match hit g:
    case True{} G.Graph{_, _, _}:
      eq
    case False{} G.Graph{+prog, +prev, +next}:
      use.fresh(R.trie.at(R.Inst, prog, pc), pc, caps, pos, prev, next, a, R.trie.set(Unit, sa, pc, Unit{}), oa,
        b, R.trie.set(Unit, sb, pc, Unit{}), ob, mask, eq)

def different(same: Bool, +mask: R.Trie<Unit>, +p: U32, +q: U32, off: {Budget.marked(mask, p) == False{} : Bool},
    on: {Budget.marked(mask, q) == True{} : Bool}, eq: {U32.is_eq(p, q) == same : Bool}) -> {same == False{} : Bool}:
  match same:
    case False{}:
      {==}
    case True{}:
      +equal = Word.eq.word(p, q, eq)
      Empty.absurd({True{} == False{} : Bool}, B.false_ne_true()(Equal.trans(Bool, False{}, Budget.marked(mask, p), True{},
        Equal.sym(Bool, Budget.marked(mask, p), False{}, off), (%Equal.sym(U32, p, q, equal) : {Budget.marked(mask, _) == True{} : Bool}; on))))

def skip.write(+xs: List<&2, R.Inst>, +mask: R.Trie<Unit>, +p: U32, +seen: R.Trie<Unit>, +bound: C.Bounded<xs>,
    +within: N.lt(U32.to_nat(p), W.length(xs)), +off: {Budget.marked(mask, p) == False{} : Bool}) ->
    Seen(W.length(xs), mask, R.trie.set(Unit, seen, p, Unit{}), seen):
  q => live => kept => Budget.mark.bounded(seen, p, q, False{}, W.length(xs), within, live, C.bounded.high(xs, bound),
    different(U32.is_eq(p, q), mask, p, q, off, kept, {==}))

def keep.write(+xs: List<&2, R.Inst>, +mask: R.Trie<Unit>, +p: U32, +a: R.Trie<Unit>, +b: R.Trie<Unit>, +bound: C.Bounded<xs>,
    +within: N.lt(U32.to_nat(p), W.length(xs)), agree: Seen(W.length(xs), mask, a, b)) ->
    Seen(W.length(xs), mask, R.trie.set(Unit, a, p, Unit{}), R.trie.set(Unit, b, p, Unit{})):
  q => live => keep => (
    +k = W.length(xs)
    +same = U32.is_eq(p, q)
    +l = Budget.marked(a, q)
    +r = Budget.marked(b, q)
    +s = Budget.marked(R.trie.set(Unit, a, p, Unit{}), q)
    +t = Budget.marked(R.trie.set(Unit, b, p, Unit{}), q)
    %Equal.sym(Bool, s, same || l, Budget.mark.bounded(a, p, q, same, k, within, live, C.bounded.high(xs, bound), {==})) : {_ == t : Bool}
    %Equal.sym(Bool, t, same || r, Budget.mark.bounded(b, p, q, same, k, within, live, C.bounded.high(xs, bound), {==})) : {same || l == _ : Bool}
    Equal.cong(Bool, Bool, v => same || v, l, r, agree(q, live, keep)))

def first(xs: List<&2, R.Th>) -> R.Th:
  match xs:
    case Nil{}:
      R.Th{0, Nil{}}
    case Con{h, _}:
      h

def tail(xs: List<&2, R.Th>) -> List<&2, R.Th>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, t}:
      t

def nonempty(xs: List<&2, R.Th>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def stop(+mask: R.Trie<Unit>, +h: R.Th, +a: List<&2, R.Th>, on: {Budget.marked(mask, pc(h)) == True{} : Bool},
    eq: {Nil{} == filter(h <> a, mask) : List<&2, R.Th>}) -> Empty:
  R.Th{+p, +caps} = h
  +th : R.Th = R.Th{p, caps}
  +fa = filter(a, mask)
  +yes : {Nil{} == th <> fa : List<&2, R.Th>} =
    (%on : {Nil{} == keep(_, th, fa) : List<&2, R.Th>}; eq)
  B.false_ne_true()(Equal.cong(List<&2, R.Th>, Bool, nonempty, Nil{}, th <> fa, yes))

def heads(+mask: R.Trie<Unit>, +x: R.Th, +y: R.Th, +a: List<&2, R.Th>, +b: List<&2, R.Th>,
    kx: {Budget.marked(mask, pc(x)) == True{} : Bool}, ky: {Budget.marked(mask, pc(y)) == True{} : Bool},
    eq: {filter(x <> a, mask) == filter(y <> b, mask) : List<&2, R.Th>}) ->
    +Sigma<{x == y : R.Th}, _ => {filter(a, mask) == filter(b, mask) : List<&2, R.Th>}>:
  R.Th{+px, +cx} = x
  R.Th{+py, +cy} = y
  +l : R.Th = R.Th{px, cx}
  +r : R.Th = R.Th{py, cy}
  +fa = filter(a, mask)
  +fb = filter(b, mask)
  +parts : {l <> fa == r <> fb : List<&2, R.Th>} = (
    %kx : {keep(_, l, fa) == r <> fb : List<&2, R.Th>}
    %ky : {keep(Budget.marked(mask, px), l, fa) == keep(_, r, fb) : List<&2, R.Th>}
    eq)
  (Equal.cong(List<&2, R.Th>, R.Th, first, l <> fa, r <> fb, parts),
    Equal.cong(List<&2, R.Th>, List<&2, R.Th>, tail, l <> fa, r <> fb, parts))

def seen(st: R.Cl) -> R.Trie<Unit>:
  R.Cl{_, past, _} = st
  past

def SeenCl(+n: Nat, +mask: R.Trie<Unit>, +a: R.Cl, +b: R.Cl) -> Type:
  Seen(n, mask, seen(a), seen(b))

def seen.inst(op: Maybe<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, +past: R.Trie<Unit>, +out: List<&2, R.Th>,
    +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {seen(R.close.inst(op, pc, caps, todo, past, out, pos, prev, next)) == past : R.Trie<Unit>}:
  Equal.cong(R.Cl, R.Trie<Unit>, seen, R.close.inst(op, pc, caps, todo, past, out, pos, prev, next),
    surface(op, pc, caps, pos, prev, next, todo, past, out), surface.exact(op, pc, caps, pos, prev, next, todo, past, out))

def written(hit: Bool, +p: U32, past: R.Trie<Unit>) -> R.Trie<Unit>:
  match hit:
    case True{}:
      past
    case False{}:
      R.trie.set(Unit, past, p, Unit{})

def SeenStep(+hit: Bool, g: G.Graph, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>,
    +past: R.Trie<Unit>, +out: List<&2, R.Th>, +pos: U32) -> Data:
  G.Graph{prog, prev, next} = g
  {seen(R.close.seen(hit, prog, p, caps, todo, past, out, pos, prev, next)) == written(hit, p, past) : R.Trie<Unit>}

def seen.step(hit: Bool, g: G.Graph, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>,
    +past: R.Trie<Unit>, +out: List<&2, R.Th>, +pos: U32) -> SeenStep(hit, g, p, caps, todo, past, out, pos):
  match hit g:
    case True{} G.Graph{_, _, _}:
      {==}
    case False{} G.Graph{+prog, +prev, +next}:
      seen.inst(R.trie.at(R.Inst, prog, p), p, caps, todo, R.trie.set(Unit, past, p, Unit{}), out, pos, prev, next)
