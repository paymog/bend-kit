import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-kit-collections@0.4.2.0/heap.bend as H
import ./queue.bend as Q
import ./queue_laws.bend as L
import ./heap-inventory-proof.bend as Heap
import ./queue_proof.bend as Queue

def HeapInv(~A: Data, ~w: Q.Ticket<A> -> Nat, +h: H.Heap<Q.Ticket<A>>, m: Nat) -> Data:
  L.Both<L.sized(A, h), {L.mass.heap(~A, ~w, h) == m : Nat}>

def forget_size(~A: Data, ~w: Q.Ticket<A> -> Nat, +h: H.Heap<Q.Ticket<A>>, size: Nat, m: Nat, p: Heap.result(~A, ~w, h, size, m)) -> HeapInv(~A, ~w, h, m):
  match p:
    case L.Both{s, L.Both{n, e}}:
      L.Both{s, e}

def add_swap(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  %N.add_assoc(a, b, c) : {_ == Nat.add(b, Nat.add(a, c)) : Nat}
  %Equal.sym(Nat, Nat.add(a, b), Nat.add(b, a), N.add_comm(a, b)) : {Nat.add(_, c) == Nat.add(b, Nat.add(a, c)) : Nat}
  N.add_assoc(b, a, c)

# A push merges the losing ticket into the right subtree with the original
# node size as fuel. The cached size leaves room for that singleton.
def push_node(~A: Data, ~w: Q.Ticket<A> -> Nat, +n: Nat, +x: Q.Ticket<A>, +y: Q.Ticket<A>,
    +l: H.Heap<Q.Ticket<A>>, +r: H.Heap<Q.Ticket<A>>, +e: {n == 1n+Nat.add(L.hs(A, l), L.hs(A, r)) : Nat},
    sl: L.sized(A, l), sr: L.sized(A, r)) ->
    HeapInv(~A, ~w, H.Heap.push.node(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), n, x, y, l, r),
      Nat.add(w(y), L.mass.heap(~A, ~w, H.HNode{n, x, l, r}))):
  +one: H.Heap<Q.Ticket<A>> = H.HNode{1n, y, H.HLeaf{}, H.HLeaf{}}
  +out = H.Heap.push.node(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), n, x, y, l, r)
  +m = L.mass.heap(~A, ~w, H.HNode{n, x, l, r})
  %N.add_comm(m, w(y)) : HeapInv(~A, ~w, out, _)
  %N.add_zero(w(y)) : HeapInv(~A, ~w, out, Nat.add(m, _))
  forget_size(~A, ~w, out, Nat.add(n, 1n), Nat.add(m, Nat.add(w(y), 0n)),
    Heap.winner(~A, ~w, n, 1n+n, x, l, r, one, H.Heap.merge.go(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), n, r, one),
      e, N.add_comm(1n, n), sl, Heap.merge_go(~A, ~w, n, r, one, sr, L.Both{{==}, L.Both{Unit{}, Unit{}}},
        Heap.child_right(L.hs(A, l), L.hs(A, r), 1n, n, n, e, N.le_refl(1n+n)))))

def push(~A: Data, ~w: Q.Ticket<A> -> Nat, +t: Q.Ticket<A>, +h: H.Heap<Q.Ticket<A>>, e: L.sized(A, h)) ->
    HeapInv(~A, ~w, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), t, h), Nat.add(w(t), L.mass.heap(~A, ~w, h))):
  match h:
    case H.HLeaf{}:
      L.Both{L.Both{{==}, L.Both{Unit{}, Unit{}}}, {==}}
    case H.HNode{+n, +y, +l, +r}:
      L.Both{+size, L.Both{+sl, +sr}} = e
      +children = Nat.add(L.mass.heap(~A, ~w, l), L.mass.heap(~A, ~w, r))
      Heap.branch(Q.le(A, t, y), +c => HeapInv(~A, ~w, H.Heap.push.node(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), n,
        Bool.pick(Q.Ticket<A>, c, t, y), Bool.pick(Q.Ticket<A>, c, y, t), l, r), Nat.add(w(t), Nat.add(w(y), children))),
        (%add_swap(w(y), w(t), children) : HeapInv(~A, ~w, H.Heap.push.node(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), n, t, y, l, r), _);
          push_node(~A, ~w, n, t, y, l, r, size, sl, sr)),
        push_node(~A, ~w, n, y, t, l, r, size, sl, sr))

def inventory_eq(+p: Nat, +q: Nat, +r: Nat, +s: Nat, e: {p == q : Nat}, f: {r == s : Nat}) -> {L.Inventory{p, r} == L.Inventory{q, s} : L.Inventory}:
  %e : {L.Inventory{p, r} == L.Inventory{_, s} : L.Inventory}
  %f : {L.Inventory{p, r} == L.Inventory{p, _} : L.Inventory}
  {==}

def pack_inventory(~A: Data, ~w: Q.Ticket<A> -> Nat, +h: H.Heap<Q.Ticket<A>>, +target: Nat, +r: Nat, +s: Nat, p: HeapInv(~A, ~w, h, target), e: {r == s : Nat}) ->
    L.Both<L.sized(A, h), {L.Inventory{L.mass.heap(~A, ~w, h), r} == L.Inventory{target, s} : L.Inventory}>:
  match p:
    case L.Both{sized, mass}:
      L.Both{sized, inventory_eq(L.mass.heap(~A, ~w, h), target, r, s, mass, e)}

def push_inventory(~A: Data, ~w: Q.Ticket<A> -> Nat, +h: H.Heap<Q.Ticket<A>>, +i: Nat, +d: Nat, +x: A, +r: List<&2, Q.Ticket<A>>, e: L.sized(A, h)) ->
    L.Both<L.sized(A, Q.pending(A, L.enqueued(A, Q.enqueue(~A, d, x, Q.State{i, h, r})))),
      {L.inventory(~A, ~w, L.enqueued(A, Q.enqueue(~A, d, x, Q.State{i, h, r}))) == L.add_pending(w(Q.Ticket{i, d, x}), L.inventory(~A, ~w, Q.State{i, h, r})) : L.Inventory}>:
  +ran = L.mass.list(~A, ~w, r)
  pack_inventory(~A, ~w, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), Q.Ticket{i, d, x}, h),
    Nat.add(w(Q.Ticket{i, d, x}), L.mass.heap(~A, ~w, h)), ran, ran, push(~A, ~w, Q.Ticket{i, d, x}, h, e), {==})

def L.enqueue_inventory(A, w, d, x, s, e):
  match s:
    case Q.State{i, h, r}:
      push_inventory(~A, ~w, h, i, d, x, r, e)

def select_finish(~A: Data, ~w: Q.Ticket<A> -> Nat, +i: Nat, +n: Nat, +t: Q.Ticket<A>, +l: H.Heap<Q.Ticket<A>>, +r: H.Heap<Q.Ticket<A>>, +run: List<&2, Q.Ticket<A>>,
    e: HeapInv(~A, ~w, H.Heap.merge(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), l, r), Nat.add(L.mass.heap(~A, ~w, l), L.mass.heap(~A, ~w, r)))) ->
    L.selection_inventory(~A, ~w, Q.State{i, H.HNode{n, t, l, r}, run}, Q.select.due(~A, True{}, i, H.HNode{n, t, l, r}, run, t, l, r)):
  match e:
    case L.Both{s, mass}:
      +joined = L.mass.heap(~A, ~w, H.Heap.merge(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), l, r))
      +orig = Nat.add(L.mass.heap(~A, ~w, l), L.mass.heap(~A, ~w, r))
      L.Both{s, L.Both{Equal.cong(Nat, Nat, x => Nat.add(w(t), x), orig, joined, Equal.sym(Nat, joined, orig, mass)), {==}}}

def select_at(~A: Data, ~w: Q.Ticket<A> -> Nat, b: Bool, +i: Nat, +n: Nat, +t: Q.Ticket<A>, +l: H.Heap<Q.Ticket<A>>, +r: H.Heap<Q.Ticket<A>>, +run: List<&2, Q.Ticket<A>>, e: L.sized(A, H.HNode{n, t, l, r})) ->
    L.selection_inventory(~A, ~w, Q.State{i, H.HNode{n, t, l, r}, run}, Q.select.due(~A, b, i, H.HNode{n, t, l, r}, run, t, l, r)):
  match b:
    case False{}:
      L.Both{e, L.Both{{==}, {==}}}
    case True{}:
      L.Both{s, L.Both{el, er}} = e
      select_finish(~A, ~w, i, n, t, l, r, run, forget_size(~A, ~w, H.Heap.merge(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), l, r),
        Nat.add(L.hs(A, l), L.hs(A, r)), Nat.add(L.mass.heap(~A, ~w, l), L.mass.heap(~A, ~w, r)), Heap.merge(~A, ~w, l, r, el, er)))

def L.select_inventory(A, w, now, s, e):
  match s:
    case Q.State{i, H.HLeaf{}, r}:
      L.Both{Unit{}, L.Both{{==}, {==}}}
    case Q.State{i, H.HNode{n, +t, l, r}, run}:
      select_at(~A, ~w, Nat.is_le(Q.deadline(A, t), now), i, n, t, l, r, run, e)

def removed_list_step(~A: Data, ~w: Q.Ticket<A> -> Nat, b: Bool, +t: Q.Ticket<A>, +rest: List<&2, Q.Ticket<A>>, +target: Nat,
    h: {L.mass.list(~A, ~w, rest) == target : Nat}) ->
    {L.mass.list(~A, ~w, Q.remove.list.keep(A, b, t, rest)) == Nat.add(Bool.pick(Nat, b, 0n, w(t)), target) : Nat}:
  match b:
    case True{}:
      h
    case False{}:
      Equal.cong(Nat, Nat, n => Nat.add(w(t), n), L.mass.list(~A, ~w, rest), target, h)

def removed_list(~A: Data, ~w: Q.Ticket<A> -> Nat, xs: List<&2, Q.Ticket<A>>, +i: Nat) ->
    {L.mass.list(~A, ~w, Q.remove.list(A, xs, i)) == L.mass.list(~A, ~L.drop_weight(~A, ~w, i), xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+t, +r}:
      removed_list_step(~A, ~w, Nat.is_eq(Q.id(A, t), i), t, Q.remove.list(A, r, i), L.mass.list(~A, ~L.drop_weight(~A, ~w, i), r), removed_list(~A, ~w, r, i))

def child_sum(~A: Data, ~w: Q.Ticket<A> -> Nat, +l: H.Heap<Q.Ticket<A>>, +r: H.Heap<Q.Ticket<A>>, +a: Nat, +b: Nat,
    el: {L.mass.heap(~A, ~w, l) == a : Nat}, er: {L.mass.heap(~A, ~w, r) == b : Nat}) ->
    {Nat.add(L.mass.heap(~A, ~w, l), L.mass.heap(~A, ~w, r)) == Nat.add(a, b) : Nat}:
  %el : {Nat.add(L.mass.heap(~A, ~w, l), L.mass.heap(~A, ~w, r)) == Nat.add(_, b) : Nat}
  %er : {Nat.add(L.mass.heap(~A, ~w, l), L.mass.heap(~A, ~w, r)) == Nat.add(L.mass.heap(~A, ~w, l), _) : Nat}
  {==}

def remove_node(~A: Data, ~w: Q.Ticket<A> -> Nat, keep_test: Bool, +t: Q.Ticket<A>, +l: H.Heap<Q.Ticket<A>>, +r: H.Heap<Q.Ticket<A>>, +a: Nat, +b: Nat,
    el: HeapInv(~A, ~w, l, a), er: HeapInv(~A, ~w, r, b)) ->
    HeapInv(~A, ~w, Q.remove.heap.keep(~A, keep_test, t, l, r), Nat.add(Bool.pick(Nat, keep_test, 0n, w(t)), Nat.add(a, b))):
  match keep_test el er:
    case False{} L.Both{sl, hl} L.Both{sr, hr}:
      L.Both{L.Both{{==}, L.Both{sl, sr}}, Equal.cong(Nat, Nat, n => Nat.add(w(t), n), Nat.add(L.mass.heap(~A, ~w, l), L.mass.heap(~A, ~w, r)), Nat.add(a, b), child_sum(~A, ~w, l, r, a, b, hl, hr))}
    case True{} L.Both{sl, hl} L.Both{sr, hr}:
      %child_sum(~A, ~w, l, r, a, b, hl, hr) : HeapInv(~A, ~w, H.Heap.merge(~Q.Ticket<A>, ~(x => y => Q.le(A, x, y)), l, r), _)
      forget_size(~A, ~w, H.Heap.merge(~Q.Ticket<A>, ~(x => y => Q.le(A, x, y)), l, r), Nat.add(L.hs(A, l), L.hs(A, r)),
        Nat.add(L.mass.heap(~A, ~w, l), L.mass.heap(~A, ~w, r)), Heap.merge(~A, ~w, l, r, sl, sr))

def removed_heap(~A: Data, ~w: Q.Ticket<A> -> Nat, h: H.Heap<Q.Ticket<A>>, +i: Nat, e: L.sized(A, h)) ->
    HeapInv(~A, ~w, Q.remove.heap(~A, h, i), L.mass.heap(~A, ~L.drop_weight(~A, ~w, i), h)):
  match h:
    case H.HLeaf{}:
      L.Both{Unit{}, {==}}
    case H.HNode{n, +t, +l, +r}:
      L.Both{size, L.Both{el, er}} = e
      remove_node(~A, ~w, Nat.is_eq(Q.id(A, t), i), t, Q.remove.heap(~A, l, i), Q.remove.heap(~A, r, i),
        L.mass.heap(~A, ~L.drop_weight(~A, ~w, i), l), L.mass.heap(~A, ~L.drop_weight(~A, ~w, i), r),
        removed_heap(~A, ~w, l, i, el), removed_heap(~A, ~w, r, i, er))

def cancel_all(~A: Data, ~w: Q.Ticket<A> -> Nat, +i: Nat, +h: H.Heap<Q.Ticket<A>>, +r: List<&2, Q.Ticket<A>>, e: L.sized(A, h)) ->
    L.Both<L.sized(A, Q.pending(A, Q.cancel(~A, i, Q.State{0n, h, r}))),
      {L.inventory(~A, ~w, Q.cancel(~A, i, Q.State{0n, h, r})) == L.inventory(~A, ~L.drop_weight(~A, ~w, i), Q.State{0n, h, r}) : L.Inventory}>:
  pack_inventory(~A, ~w, Q.remove.heap(~A, h, i), L.mass.heap(~A, ~L.drop_weight(~A, ~w, i), h),
    L.mass.list(~A, ~w, Q.remove.list(A, r, i)), L.mass.list(~A, ~L.drop_weight(~A, ~w, i), r), removed_heap(~A, ~w, h, i, e), removed_list(~A, ~w, r, i))

def L.cancel_inventory(A, w, i, s, e):
  match s:
    case Q.State{n, h, r}:
      cancel_all(~A, ~w, i, h, r, e)

def complete_ref(~A: Data, ~w: Q.Ticket<A> -> Nat, +i: Nat, s: Q.State<A>) ->
    {L.inventory(~A, ~w, L.state(A, L.complete.reference(A, i, s))) == L.after_complete(~A, ~w, i, s) : L.Inventory}:
  match s:
    case Q.State{n, +h, +r}:
      +p = L.mass.heap(~A, ~w, h)
      inventory_eq(p, p, L.mass.list(~A, ~w, Q.remove.list(A, r, i)), L.mass.list(~A, ~L.drop_weight(~A, ~w, i), r), {==}, removed_list(~A, ~w, r, i))

def L.complete_inventory(A, w, i, s):
  %Equal.sym(Q.State<A> & Maybe<&2, Q.Ticket<A>>, Q.complete(A, i, s), L.complete.reference(A, i, s), L.complete_equivalent(A, i, s)) :
    {L.inventory(~A, ~w, L.state(A, _)) == L.after_complete(~A, ~w, i, s) : L.Inventory}
  complete_ref(~A, ~w, i, s)

def no_hits_node(~A: Data, ~w: Q.Ticket<A> -> Nat, b: Bool, +t: Q.Ticket<A>, +rest: List<&2, Q.Ticket<A>>, +cut: List<&2, Q.Ticket<A>>, +n: Nat,
    room: N.le(Nat.add(Bool.pick(Nat, b, 1n, 0n), n), 0n),
    next: N.le(n, 0n) -> {L.mass.list(~A, ~w, rest) == L.mass.list(~A, ~w, cut) : Nat}) ->
    {L.mass.list(~A, ~w, Con{t, rest}) == L.mass.list(~A, ~w, Q.remove.list.keep(A, b, t, cut)) : Nat}:
  match b:
    case True{}:
      Empty.absurd({L.mass.list(~A, ~w, Con{t, rest}) == L.mass.list(~A, ~w, cut) : Nat}, B.false_ne_true()(room))
    case False{}:
      Equal.cong(Nat, Nat, k => Nat.add(w(t), k), L.mass.list(~A, ~w, rest), L.mass.list(~A, ~w, cut), next(room))

def no_hits(~A: Data, ~w: Q.Ticket<A> -> Nat, xs: List<&2, Q.Ticket<A>>, +i: Nat, room: N.le(L.mass.list(~A, ~L.occurrence(A, i), xs), 0n)) ->
    {L.mass.list(~A, ~w, xs) == L.mass.list(~A, ~w, Q.remove.list(A, xs, i)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+t, +r}:
      no_hits_node(~A, ~w, Nat.is_eq(Q.id(A, t), i), t, r, Q.remove.list(A, r, i), L.mass.list(~A, ~L.occurrence(A, i), r), room,
        h => no_hits(~A, ~w, r, i, h))

def split_mass_node(~A: Data, ~w: Q.Ticket<A> -> Nat, b: Bool, +t: Q.Ticket<A>, +r: List<&2, Q.Ticket<A>>, +i: Nat,
    room: N.le(Nat.add(Bool.pick(Nat, b, 1n, 0n), L.mass.list(~A, ~L.occurrence(A, i), r)), 1n),
    next: N.le(L.mass.list(~A, ~L.occurrence(A, i), r), 1n) ->
      {L.mass.list(~A, ~w, r) == Nat.add(L.weight_found(~A, ~w, Q.find.list(A, r, i)), L.mass.list(~A, ~w, Q.remove.list(A, r, i))) : Nat}) ->
    {L.mass.list(~A, ~w, Con{t, r}) ==
      Nat.add(L.weight_found(~A, ~w, Q.find.list.choose(A, b, t, Q.find.list(A, r, i))), L.mass.list(~A, ~w, Q.remove.list.keep(A, b, t, Q.remove.list(A, r, i)))) : Nat}:
  match b:
    case True{}:
      Equal.cong(Nat, Nat, k => Nat.add(w(t), k), L.mass.list(~A, ~w, r), L.mass.list(~A, ~w, Q.remove.list(A, r, i)),
        no_hits(~A, ~w, r, i, room))
    case False{}:
      +a = L.mass.list(~A, ~w, r)
      +found = L.weight_found(~A, ~w, Q.find.list(A, r, i))
      +after = L.mass.list(~A, ~w, Q.remove.list(A, r, i))
      %Equal.sym(Nat, a, Nat.add(found, after), next(room)) : {Nat.add(w(t), _) == Nat.add(found, Nat.add(w(t), after)) : Nat}
      add_swap(w(t), found, after)

def split_mass(~A: Data, ~w: Q.Ticket<A> -> Nat, xs: List<&2, Q.Ticket<A>>, +i: Nat, room: N.le(L.mass.list(~A, ~L.occurrence(A, i), xs), 1n)) ->
    {L.mass.list(~A, ~w, xs) == Nat.add(L.weight_found(~A, ~w, Q.find.list(A, xs, i)), L.mass.list(~A, ~w, Q.remove.list(A, xs, i))) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+t, +r}:
      split_mass_node(~A, ~w, Nat.is_eq(Q.id(A, t), i), t, r, i, room, h => split_mass(~A, ~w, r, i, h))

def moved_mass(~A: Data, ~w: Q.Ticket<A> -> Nat, +h: H.Heap<Q.Ticket<A>>, +wanted: Nat, +old: Nat, +tail: Nat, +v: Nat,
    r: HeapInv(~A, ~w, h, Nat.add(v, old)), eq: {wanted == Nat.add(v, tail) : Nat}) ->
    L.Both<L.sized(A, h), {Nat.add(L.mass.heap(~A, ~w, h), tail) == Nat.add(old, wanted) : Nat}>:
  match r:
    case L.Both{s, m}:
      L.Both{s, (
        %Equal.sym(Nat, L.mass.heap(~A, ~w, h), Nat.add(v, old), m) : {Nat.add(_, tail) == Nat.add(old, wanted) : Nat}
        %Equal.sym(Nat, wanted, Nat.add(v, tail), eq) : {Nat.add(Nat.add(v, old), tail) == Nat.add(old, _) : Nat}
        %Equal.sym(Nat, Nat.add(Nat.add(v, old), tail), Nat.add(v, Nat.add(old, tail)), N.add_assoc(v, old, tail)) : {_ == Nat.add(old, Nat.add(v, tail)) : Nat}
        add_swap(v, old, tail))}

def requeue_at(~A: Data, ~w: Nat -> A -> Nat, m: Maybe<&2, Q.Ticket<A>>, +d: Nat, +n: Nat, +h: H.Heap<Q.Ticket<A>>, +r: List<&2, Q.Ticket<A>>, +wanted: Nat, e: L.sized(A, h),
    eq: {wanted == Nat.add(L.weight_found(~A, ~L.stable_weight(~A, ~w), m), L.mass.list(~A, ~L.stable_weight(~A, ~w), r)) : Nat}) ->
    L.Both<L.sized(A, Q.pending(A, L.requeue.state(A, Q.requeue.found(~A, m, d, Q.State{n, h, r})))),
      {L.total(L.inventory(~A, ~L.stable_weight(~A, ~w), L.requeue.state(A, Q.requeue.found(~A, m, d, Q.State{n, h, r})))) ==
        Nat.add(L.mass.heap(~A, ~L.stable_weight(~A, ~w), h), wanted) : Nat}>:
  match m:
    case None{}:
      +p = L.mass.heap(~A, ~L.stable_weight(~A, ~w), h)
      +tail = L.mass.list(~A, ~L.stable_weight(~A, ~w), r)
      L.Both{e, Equal.cong(Nat, Nat, v => Nat.add(p, v), tail, wanted, Equal.sym(Nat, wanted, tail, eq))}
    case Some{Q.Ticket{+i, old, +x}}:
      moved_mass(~A, ~L.stable_weight(~A, ~w), H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), Q.Ticket{i, d, x}, h),
        wanted, L.mass.heap(~A, ~L.stable_weight(~A, ~w), h), L.mass.list(~A, ~L.stable_weight(~A, ~w), r), w(i, x),
        push(~A, ~L.stable_weight(~A, ~w), Q.Ticket{i, d, x}, h, e), eq)

def requeue_ref(~A: Data, ~w: Nat -> A -> Nat, +i: Nat, d: Nat, +s: Q.State<A>, e: L.sized(A, Q.pending(A, s)),
    unique: N.le(L.mass.list(~A, ~L.occurrence(A, i), Q.running(A, s)), 1n)) ->
    L.Both<L.sized(A, Q.pending(A, L.requeue.state(A, L.requeue.reference(~A, i, d, s)))),
      {L.total(L.inventory(~A, ~L.stable_weight(~A, ~w), L.requeue.state(A, L.requeue.reference(~A, i, d, s)))) ==
        L.total(L.inventory(~A, ~L.stable_weight(~A, ~w), s)) : Nat}>:
  match s:
    case Q.State{n, h, +r}:
      requeue_at(~A, ~w, Q.find.list(A, r, i), d, n, h, Q.remove.list(A, r, i), L.mass.list(~A, ~L.stable_weight(~A, ~w), r), e,
        split_mass(~A, ~L.stable_weight(~A, ~w), r, i, unique))

def L.requeue_inventory(A, w, i, d, s, e, unique):
  %Equal.sym(Q.State<A> & Bool, Q.requeue(~A, i, d, s), L.requeue.reference(~A, i, d, s), L.requeue_equivalent(~A, i, d, s)) :
    L.Both<L.sized(A, Q.pending(A, L.requeue.state(A, _))),
      {L.total(L.inventory(~A, ~L.stable_weight(~A, ~w), L.requeue.state(A, _))) == L.total(L.inventory(~A, ~L.stable_weight(~A, ~w), s)) : Nat}>
  requeue_ref(~A, ~w, i, d, s, e, unique)

