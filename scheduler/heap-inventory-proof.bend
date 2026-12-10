import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-kit-collections@0.1.6.0/heap.bend as H
import ./queue.bend as Q
import ./queue_laws.bend as L

def result(~A: Data, ~w: Q.Ticket<A> -> Nat, +h: H.Heap<Q.Ticket<A>>, size: Nat, mass: Nat) -> Data:
  L.Both<L.sized(A, h), L.Both<{L.hs(A, h) == size : Nat}, {L.mass.heap(~A, ~w, h) == mass : Nat}>>

def add_rot(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(Nat.add(b, c), a) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), N.add_assoc(a, b, c)) : {_ == Nat.add(Nat.add(b, c), a) : Nat}
  N.add_comm(a, Nat.add(b, c))

def child_fits(+l: Nat, +r: Nat, +other: Nat, +f: Nat, e: N.le(1n+Nat.add(Nat.add(l, r), other), 1n+f)) -> N.le(Nat.add(r, other), f):
  +sum = Nat.add(r, other)
  +after = Nat.add(sum, l)
  +later : N.le(after, f) = (
    %add_rot(l, r, other) : N.le(_, f)
    e)
  N.le_trans(sum, after, f, N.le_add_right(sum, l), later)

def child_left(+l: Nat, +r: Nat, +o: Nat, +n: Nat, +f: Nat, e: {n == 1n+Nat.add(l, r) : Nat}, room: N.le(Nat.add(n, o), 1n+f)) -> N.le(Nat.add(r, o), f):
  child_fits(l, r, o, f, (%e : N.le(Nat.add(_, o), 1n+f); room))

def child_right(+l: Nat, +r: Nat, +o: Nat, +n: Nat, +f: Nat, e: {n == 1n+Nat.add(l, r) : Nat}, room: N.le(Nat.add(o, n), 1n+f)) -> N.le(Nat.add(r, o), f):
  child_left(l, r, o, n, f, e, (%N.add_comm(o, n) : N.le(_, 1n+f); room))

def against_zero(+a: Nat, +b: Nat, +l: Nat, +r: Nat, e: {b == 1n+Nat.add(l, r) : Nat}, room: N.le(Nat.add(a, b), 0n)) -> Empty:
  +z = N.le_trans(b, Nat.add(a, b), 0n, N.le_add_left(b, a), room)
  B.false_ne_true()((%e : N.le(_, 0n); z))

def only_left(~A: Data, ~w: Q.Ticket<A> -> Nat, +a: H.Heap<Q.Ticket<A>>, sized: L.sized(A, a)) ->
    result(~A, ~w, a, Nat.add(L.hs(A, a), 0n), Nat.add(L.mass.heap(~A, ~w, a), 0n)):
  L.Both{sized, L.Both{Equal.sym(Nat, Nat.add(L.hs(A, a), 0n), L.hs(A, a), N.add_zero(L.hs(A, a))),
    Equal.sym(Nat, Nat.add(L.mass.heap(~A, ~w, a), 0n), L.mass.heap(~A, ~w, a), N.add_zero(L.mass.heap(~A, ~w, a)))}}

def node_size(+n: Nat, +l: Nat, +r: Nat, +other: Nat, +merged: Nat, e: {n == 1n+Nat.add(l, r) : Nat}, m: {merged == Nat.add(r, other) : Nat}) ->
    {Nat.add(n, other) == 1n+Nat.add(merged, l) : Nat}:
  %Equal.sym(Nat, n, 1n+Nat.add(l, r), e) : {Nat.add(_, other) == 1n+Nat.add(merged, l) : Nat}
  %Equal.sym(Nat, merged, Nat.add(r, other), m) : {Nat.add(1n+Nat.add(l, r), other) == 1n+Nat.add(_, l) : Nat}
  Equal.cong(Nat, Nat, v => 1n+v, Nat.add(Nat.add(l, r), other), Nat.add(Nat.add(r, other), l), add_rot(l, r, other))

def node_mass(+w: Nat, +l: Nat, +r: Nat, +other: Nat, +merged: Nat, m: {merged == Nat.add(r, other) : Nat}) ->
    {Nat.add(w, Nat.add(merged, l)) == Nat.add(Nat.add(w, Nat.add(l, r)), other) : Nat}:
  %Equal.sym(Nat, merged, Nat.add(r, other), m) : {Nat.add(w, Nat.add(_, l)) == Nat.add(Nat.add(w, Nat.add(l, r)), other) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(w, Nat.add(l, r)), other), Nat.add(w, Nat.add(Nat.add(l, r), other)), N.add_assoc(w, Nat.add(l, r), other)) : {Nat.add(w, Nat.add(Nat.add(r, other), l)) == _ : Nat}
  Equal.cong(Nat, Nat, v => Nat.add(w, v), Nat.add(Nat.add(r, other), l), Nat.add(Nat.add(l, r), other),
    Equal.sym(Nat, Nat.add(Nat.add(l, r), other), Nat.add(Nat.add(r, other), l), add_rot(l, r, other)))

def winner(~A: Data, ~w: Q.Ticket<A> -> Nat, +n: Nat, +cache: Nat, +t: Q.Ticket<A>, +l: H.Heap<Q.Ticket<A>>, +r: H.Heap<Q.Ticket<A>>,
    +other: H.Heap<Q.Ticket<A>>, +merged: H.Heap<Q.Ticket<A>>, e: {n == 1n+Nat.add(L.hs(A, l), L.hs(A, r)) : Nat},
    +ec: {cache == Nat.add(n, L.hs(A, other)) : Nat}, sl: L.sized(A, l),
    res: result(~A, ~w, merged, Nat.add(L.hs(A, r), L.hs(A, other)), Nat.add(L.mass.heap(~A, ~w, r), L.mass.heap(~A, ~w, other)))) ->
    result(~A, ~w, H.HNode{cache, t, merged, l}, Nat.add(n, L.hs(A, other)), Nat.add(L.mass.heap(~A, ~w, H.HNode{n, t, l, r}), L.mass.heap(~A, ~w, other))):
  match res:
    case L.Both{sm, L.Both{ms, mm}}:
      snew: Nat = 1n+Nat.add(L.hs(A, merged), L.hs(A, l))
      +sadd = Nat.add(n, L.hs(A, other))
      L.Both{L.Both{Equal.trans(Nat, cache, sadd, snew, ec, node_size(n, L.hs(A, l), L.hs(A, r), L.hs(A, other), L.hs(A, merged), e, ms)),
        L.Both{sm, sl}}, L.Both{ec, node_mass(w(t), L.mass.heap(~A, ~w, l), L.mass.heap(~A, ~w, r), L.mass.heap(~A, ~w, other), L.mass.heap(~A, ~w, merged), mm)}}

def result_swap(~A: Data, ~w: Q.Ticket<A> -> Nat, +out: H.Heap<Q.Ticket<A>>, +sa: Nat, +sb: Nat, +ma: Nat, +mb: Nat,
    res: result(~A, ~w, out, Nat.add(sb, sa), Nat.add(mb, ma))) -> result(~A, ~w, out, Nat.add(sa, sb), Nat.add(ma, mb)):
  %N.add_comm(sb, sa) : result(~A, ~w, out, _, Nat.add(ma, mb))
  %N.add_comm(mb, ma) : result(~A, ~w, out, Nat.add(sb, sa), _)
  res

def branch(b: Bool, yes: Bool -> Data, x: yes(True{}), y: yes(False{})) -> yes(b):
  match b:
    case True{}:
      x
    case False{}:
      y

def merge_go(~A: Data, ~w: Q.Ticket<A> -> Nat, fuel: Nat, +a: H.Heap<Q.Ticket<A>>, +b: H.Heap<Q.Ticket<A>>,
    +ea: L.sized(A, a), +eb: L.sized(A, b), +room: N.le(Nat.add(L.hs(A, a), L.hs(A, b)), fuel)) ->
    result(~A, ~w, H.Heap.merge.go(~Q.Ticket<A>, ~(x => y => Q.le(A, x, y)), fuel, a, b),
      Nat.add(L.hs(A, a), L.hs(A, b)), Nat.add(L.mass.heap(~A, ~w, a), L.mass.heap(~A, ~w, b))):
  match fuel a b:
    case 0n _ H.HLeaf{}:
      only_left(~A, ~w, a, ea)
    case 0n _ H.HNode{+m, +y, +bl, +br}:
      L.Both{e, rest} = eb
      Empty.absurd(result(~A, ~w, a, Nat.add(L.hs(A, a), m), Nat.add(L.mass.heap(~A, ~w, a), L.mass.heap(~A, ~w, H.HNode{m, y, bl, br}))),
        against_zero(L.hs(A, a), m, L.hs(A, bl), L.hs(A, br), e, room))
    case 1n+f H.HLeaf{} H.HLeaf{}:
      L.Both{Unit{}, L.Both{{==}, {==}}}
    case 1n+f H.HNode{n, t, l, r} H.HLeaf{}:
      only_left(~A, ~w, H.HNode{n, t, l, r}, ea)
    case 1n+f H.HLeaf{} H.HNode{m, y, bl, br}:
      L.Both{eb, L.Both{{==}, {==}}}
    case 1n+ +f H.HNode{+n, +x, +al, +ar} H.HNode{+m, +y, +bl, +br}:
      L.Both{+es, L.Both{+asl, +asr}} = ea
      L.Both{+ds, L.Both{+bsl, +bsr}} = eb
      +a0: H.Heap<Q.Ticket<A>> = H.HNode{n, x, al, ar}
      +b0: H.Heap<Q.Ticket<A>> = H.HNode{m, y, bl, br}
      +ma = L.mass.heap(~A, ~w, a0)
      +mb = L.mass.heap(~A, ~w, b0)
      branch(Q.le(A, x, y), +c => result(~A, ~w,
        H.HNode{Nat.add(n, m), Bool.pick(Q.Ticket<A>, c, x, y), H.Heap.merge.go(~Q.Ticket<A>, ~(u => v => Q.le(A, u, v)), f,
          Bool.pick(H.Heap<Q.Ticket<A>>, c, ar, br), Bool.pick(H.Heap<Q.Ticket<A>>, c, b0, a0)), Bool.pick(H.Heap<Q.Ticket<A>>, c, al, bl)}, Nat.add(n, m), Nat.add(ma, mb)),
        winner(~A, ~w, n, Nat.add(n, m), x, al, ar, b0, H.Heap.merge.go(~Q.Ticket<A>, ~(u => v => Q.le(A, u, v)), f, ar, b0), es, {==}, asl,
          merge_go(~A, ~w, f, ar, b0, asr, L.Both{ds, L.Both{bsl, bsr}}, child_left(L.hs(A, al), L.hs(A, ar), m, n, f, es, room))),
        result_swap(~A, ~w, H.HNode{Nat.add(n, m), y, H.Heap.merge.go(~Q.Ticket<A>, ~(u => v => Q.le(A, u, v)), f, br, a0), bl}, n, m, ma, mb,
          winner(~A, ~w, m, Nat.add(n, m), y, bl, br, a0, H.Heap.merge.go(~Q.Ticket<A>, ~(u => v => Q.le(A, u, v)), f, br, a0), ds, N.add_comm(n, m), bsl,
            merge_go(~A, ~w, f, br, a0, bsr, L.Both{es, L.Both{asl, asr}}, child_right(L.hs(A, bl), L.hs(A, br), n, m, f, ds, room)))))

def merge(~A: Data, ~w: Q.Ticket<A> -> Nat, +a: H.Heap<Q.Ticket<A>>, +b: H.Heap<Q.Ticket<A>>, ea: L.sized(A, a), eb: L.sized(A, b)) ->
    result(~A, ~w, H.Heap.merge(~Q.Ticket<A>, ~(x => y => Q.le(A, x, y)), a, b), Nat.add(L.hs(A, a), L.hs(A, b)), Nat.add(L.mass.heap(~A, ~w, a), L.mass.heap(~A, ~w, b))):
  +fuel = Nat.add(L.hs(A, a), L.hs(A, b))
  merge_go(~A, ~w, fuel, a, b, ea, eb, N.le_refl(fuel))

def L.heap_merge_inventory(A, w, a, b, ea, eb):
  merge(~A, ~w, a, b, ea, eb)
