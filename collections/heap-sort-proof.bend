import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./heap.bend as H
import ./heap-inventory-proof.bend as I
import ./heap-order-proof.bend as O
import ./LAWS.bend as L

def Build(~A: Data, ~le: A -> A -> Bool, ~w: A -> Nat, +h: H.Heap<A>, n: Nat) -> Data:
  I.Both<I.sized(A, h), I.Both<O.ordered(~A, ~le, h), {I.mass(~A, ~w, h) == n : Nat}>>

def combine_build(~A: Data, ~le: A -> A -> Bool, ~w: A -> Nat, +h: H.Heap<A>, n: Nat, m: Nat, eo: O.ordered(~A, ~le, h), p: I.result(~A, ~w, h, n, m)) -> Build(~A, ~le, ~w, h, m):
  match p:
    case I.Both{es, I.Both{actual, em}}:
      I.Both{es, I.Both{eo, em}}

# The smaller key stays at the root; the other key joins the right subtree.
def push_node(~A: Data, ~le: A -> A -> Bool, ~trans: O.Trans(~A, ~le), ~total: O.Total(~A, ~le), ~w: A -> Nat,
    +n: Nat, +root: A, +other: A, +l: H.Heap<A>, +r: H.Heap<A>, e: {le(root, other) == True{} : Bool},
    sizes: I.sized(A, H.HNode{n, root, l, r}), lo: O.below(~A, ~le, l, root), hi: O.below(~A, ~le, r, root),
    ol: O.ordered(~A, ~le, l), oright: O.ordered(~A, ~le, r)) ->
    Build(~A, ~le, ~w, H.Heap.push.node(~A, ~le, n, root, other, l, r), Nat.add(w(other), I.mass(~A, ~w, H.HNode{n, root, l, r}))):
  I.Both{+size, I.Both{sl, sr}} = sizes
  +single: H.Heap<A> = H.HNode{1n, other, H.HLeaf{}, H.HLeaf{}}
  +base = I.mass(~A, ~w, H.HNode{n, root, l, r})
  +out = H.Heap.push.node(~A, ~le, n, root, other, l, r)
  %N.add_zero(w(other)) : Build(~A, ~le, ~w, out, Nat.add(_, base))
  %N.add_comm(base, Nat.add(w(other), 0n)) : Build(~A, ~le, ~w, out, _)
  combine_build(~A, ~le, ~w, out, Nat.add(n, 1n), Nat.add(base, Nat.add(w(other), 0n)),
    I.Both{I.Both{O.merge_all(~A, ~le, O.bound(~A, ~le, root), n, r, single, hi, I.Both{e, I.Both{Unit{}, Unit{}}}), lo},
      I.Both{O.merge_ordered(~A, ~le, ~trans, ~total, n, r, single, oright, I.Both{I.Both{Unit{}, Unit{}}, I.Both{Unit{}, Unit{}}}), ol}},
    I.winner(~A, ~w, n, 1n+n, root, l, r, single, H.Heap.merge.go(~A, ~le, n, r, single), size, N.add_comm(1n, n), sl,
      I.merge_go(~A, ~le, ~w, n, r, single, sr, I.Both{{==}, I.Both{Unit{}, Unit{}}},
        I.child_right(H.Heap.size(A, l), H.Heap.size(A, r), 1n, n, n, size, N.le_refl(1n+n)))))

def swap_weights(+x: Nat, +y: Nat, +z: Nat) -> {Nat.add(y, Nat.add(x, z)) == Nat.add(x, Nat.add(y, z)) : Nat}:
  %N.add_assoc(y, x, z) : {_ == Nat.add(x, Nat.add(y, z)) : Nat}
  %N.add_comm(x, y) : {Nat.add(_, z) == Nat.add(x, Nat.add(y, z)) : Nat}
  N.add_assoc(x, y, z)

def push(~A: Data, ~le: A -> A -> Bool, ~trans: O.Trans(~A, ~le), ~total: O.Total(~A, ~le), ~w: A -> Nat, +x: A, +h: H.Heap<A>, +m: Nat, p: Build(~A, ~le, ~w, h, m)) ->
    Build(~A, ~le, ~w, H.Heap.push(~A, ~le, x, h), Nat.add(w(x), m)):
  match h:
    case H.HLeaf{}:
      I.Both{es, I.Both{eo, em}} = p
      %em : Build(~A, ~le, ~w, H.HNode{1n, x, H.HLeaf{}, H.HLeaf{}}, Nat.add(w(x), _))
      I.Both{I.Both{{==}, I.Both{Unit{}, Unit{}}}, I.Both{I.Both{I.Both{Unit{}, Unit{}}, I.Both{Unit{}, Unit{}}}, {==}}}
    case H.HNode{+n, +y, +l, +r}:
      I.Both{+es, I.Both{I.Both{I.Both{+lo, +hi}, I.Both{+ol, +oright}}, em}} = p
      +children = Nat.add(I.mass(~A, ~w, l), I.mass(~A, ~w, r))
      %em : Build(~A, ~le, ~w, H.Heap.push(~A, ~le, x, H.HNode{n, y, l, r}), Nat.add(w(x), _))
      O.split(+c => Build(~A, ~le, ~w, H.Heap.push.node(~A, ~le, n, Bool.pick(A, c, x, y), Bool.pick(A, c, y, x), l, r),
        Nat.add(w(x), Nat.add(w(y), children))), le(x, y),
        +e => (%swap_weights(w(x), w(y), children) : Build(~A, ~le, ~w, H.Heap.push.node(~A, ~le, n, x, y, l, r), _)
          push_node(~A, ~le, ~trans, ~total, ~w, n, x, y, l, r, e, es,
            O.below_trans(~A, ~le, ~trans, l, x, y, e, lo), O.below_trans(~A, ~le, ~trans, r, x, y, e, hi), ol, oright)),
        e => push_node(~A, ~le, ~trans, ~total, ~w, n, y, x, l, r, total(x, y, e), es, lo, hi, ol, oright))

def build(~A: Data, ~le: A -> A -> Bool, ~trans: O.Trans(~A, ~le), ~total: O.Total(~A, ~le), ~w: A -> Nat, xs: List<&2, A>) ->
    Build(~A, ~le, ~w, H.Heap.from_list(~A, ~le, xs), L.list_mass(~A, ~w, xs)):
  match xs:
    case Nil{}:
      I.Both{Unit{}, I.Both{Unit{}, {==}}}
    case Con{x, +t}:
      push(~A, ~le, ~trans, ~total, ~w, x, H.Heap.from_list(~A, ~le, t), L.list_mass(~A, ~w, t), build(~A, ~le, ~trans, ~total, ~w, t))

def Extract(~A: Data, ~le: A -> A -> Bool, ~w: A -> Nat, +xs: List<&2, A>, m: Nat) -> Data:
  I.Both<O.sorted(~A, ~le, xs), {L.list_mass(~A, ~w, xs) == m : Nat}>

def lift_head(~A: Data, ~le: A -> A -> Bool, ~w: A -> Nat, +x: A, +xs: List<&2, A>, +m: Nat, +target: Nat,
    lower: O.all_list(A, O.bound(~A, ~le, x), xs), tail: Extract(~A, ~le, ~w, xs, m), e: {m == target : Nat}) ->
    Extract(~A, ~le, ~w, Con{x, xs}, Nat.add(w(x), target)):
  match tail:
    case I.Both{sorted, mass}:
      I.Both{I.Both{lower, sorted}, Equal.cong(Nat, Nat, n => Nat.add(w(x), n), L.list_mass(~A, ~w, xs), target,
        Equal.trans(Nat, L.list_mass(~A, ~w, xs), m, target, mass, e))}

def tail_fits(+n: Nat, +child: Nat, +actual: Nat, +f: Nat, cache: {n == 1n+child : Nat}, size: {actual == child : Nat}, fit: N.le(n, 1n+f)) -> N.le(actual, f):
  %Equal.sym(Nat, actual, child, size) : N.le(_, f)
  %cache : N.le(_, 1n+f)
  fit

def pop_step(~A: Data, ~le: A -> A -> Bool, ~w: A -> Nat, +f: Nat, +n: Nat, +x: A, +l: H.Heap<A>, +r: H.Heap<A>, +m: H.Heap<A>,
    +cache: {n == 1n+Nat.add(H.Heap.size(A, l), H.Heap.size(A, r)) : Nat}, fit: N.le(n, 1n+f), lower: O.below(~A, ~le, m, x),
    res: I.result(~A, ~w, m, Nat.add(H.Heap.size(A, l), H.Heap.size(A, r)), Nat.add(I.mass(~A, ~w, l), I.mass(~A, ~w, r))),
    next: I.sized(A, m) -> N.le(H.Heap.size(A, m), f) -> Extract(~A, ~le, ~w, H.Heap.to_list.go(~A, ~le, f, m), I.mass(~A, ~w, m))) ->
    Extract(~A, ~le, ~w, Con{x, H.Heap.to_list.go(~A, ~le, f, m)}, I.mass(~A, ~w, H.HNode{n, x, l, r})):
  match res:
    case I.Both{sized, I.Both{size, mass}}:
      lift_head(~A, ~le, ~w, x, H.Heap.to_list.go(~A, ~le, f, m), I.mass(~A, ~w, m), Nat.add(I.mass(~A, ~w, l), I.mass(~A, ~w, r)),
        O.all_extract(~A, ~le, O.bound(~A, ~le, x), f, m, lower), next(sized, tail_fits(n, Nat.add(H.Heap.size(A, l), H.Heap.size(A, r)), H.Heap.size(A, m), f, cache, size, fit)), mass)

def extract(~A: Data, ~le: A -> A -> Bool, ~trans: O.Trans(~A, ~le), ~total: O.Total(~A, ~le), ~w: A -> Nat, fuel: Nat, +h: H.Heap<A>,
    size: I.sized(A, h), order: O.ordered(~A, ~le, h), fit: N.le(H.Heap.size(A, h), fuel)) ->
    Extract(~A, ~le, ~w, H.Heap.to_list.go(~A, ~le, fuel, h), I.mass(~A, ~w, h)):
  match fuel h:
    case 0n H.HLeaf{}:
      I.Both{Unit{}, {==}}
    case 0n H.HNode{+n, x, +l, +r}:
      I.Both{cache, children} = size
      Empty.absurd(Extract(~A, ~le, ~w, Nil{}, I.mass(~A, ~w, H.HNode{n, x, l, r})), I.against_zero(0n, n, H.Heap.size(A, l), H.Heap.size(A, r), cache, fit))
    case 1n+f H.HLeaf{}:
      I.Both{Unit{}, {==}}
    case 1n+ +f H.HNode{+n, +x, +l, +r}:
      I.Both{cache, I.Both{sl, sr}} = size
      I.Both{I.Both{xl, xr}, I.Both{ol, oright}} = order
      +m = H.Heap.merge(~A, ~le, l, r)
      pop_step(~A, ~le, ~w, f, n, x, l, r, m, cache, fit,
        O.merge_all.full(~A, ~le, O.bound(~A, ~le, x), l, r, xl, xr), I.merge(~A, ~le, ~w, l, r, sl, sr),
        s => e => extract(~A, ~le, ~trans, ~total, ~w, f, m, s, O.merge_ordered.full(~A, ~le, ~trans, ~total, l, r, ol, oright), e))

def unpack(~A: Data, ~le: A -> A -> Bool, ~trans: O.Trans(~A, ~le), ~total: O.Total(~A, ~le), ~w: A -> Nat, +h: H.Heap<A>, +n: Nat, e: Build(~A, ~le, ~w, h, n)) ->
    Extract(~A, ~le, ~w, H.Heap.to_list(~A, ~le, h), n):
  match e:
    case I.Both{size, I.Both{order, mass}}:
      %mass : Extract(~A, ~le, ~w, H.Heap.to_list(~A, ~le, h), _)
      extract(~A, ~le, ~trans, ~total, ~w, H.Heap.size(A, h), h, size, order, N.le_refl(H.Heap.size(A, h)))

def L.heap_sort(A, le, trans, total, w, xs):
  unpack(~A, ~le, ~trans, ~total, ~w, H.Heap.from_list(~A, ~le, xs), L.list_mass(~A, ~w, xs), build(~A, ~le, ~trans, ~total, ~w, xs))
