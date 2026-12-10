import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B
import ./heap.bend as H

type Both<-A: Data, -B: Data> is Data:
  Both{left: A, right: B}

def sized(-A: Data, h: H.Heap<A>) -> Data:
  match h:
    case H.HLeaf{}:
      Unit
    case H.HNode{n, x, +l, +r}:
      Both<{n == 1n+Nat.add(H.Heap.size(A, l), H.Heap.size(A, r)) : Nat}, Both<sized(A, l), sized(A, r)>>

def mass(~A: Data, ~w: A -> Nat, h: H.Heap<A>) -> Nat:
  match h:
    case H.HLeaf{}:
      0n
    case H.HNode{n, x, l, r}:
      Nat.add(w(x), Nat.add(mass(~A, ~w, l), mass(~A, ~w, r)))

def result(~A: Data, ~w: A -> Nat, +h: H.Heap<A>, size: Nat, weight: Nat) -> Data:
  Both<sized(A, h), Both<{H.Heap.size(A, h) == size : Nat}, {mass(~A, ~w, h) == weight : Nat}>>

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

def only_left(~A: Data, ~w: A -> Nat, +a: H.Heap<A>, ok: sized(A, a)) ->
    result(~A, ~w, a, Nat.add(H.Heap.size(A, a), 0n), Nat.add(mass(~A, ~w, a), 0n)):
  Both{ok, Both{Equal.sym(Nat, Nat.add(H.Heap.size(A, a), 0n), H.Heap.size(A, a), N.add_zero(H.Heap.size(A, a))),
    Equal.sym(Nat, Nat.add(mass(~A, ~w, a), 0n), mass(~A, ~w, a), N.add_zero(mass(~A, ~w, a)))}}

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

def winner(~A: Data, ~w: A -> Nat, +n: Nat, +cache: Nat, +t: A, +l: H.Heap<A>, +r: H.Heap<A>,
    +other: H.Heap<A>, +merged: H.Heap<A>, e: {n == 1n+Nat.add(H.Heap.size(A, l), H.Heap.size(A, r)) : Nat},
    +ec: {cache == Nat.add(n, H.Heap.size(A, other)) : Nat}, sl: sized(A, l),
    res: result(~A, ~w, merged, Nat.add(H.Heap.size(A, r), H.Heap.size(A, other)), Nat.add(mass(~A, ~w, r), mass(~A, ~w, other)))) ->
    result(~A, ~w, H.HNode{cache, t, merged, l}, Nat.add(n, H.Heap.size(A, other)), Nat.add(mass(~A, ~w, H.HNode{n, t, l, r}), mass(~A, ~w, other))):
  match res:
    case Both{sm, Both{ms, mm}}:
      snew: Nat = 1n+Nat.add(H.Heap.size(A, merged), H.Heap.size(A, l))
      +sadd = Nat.add(n, H.Heap.size(A, other))
      Both{Both{Equal.trans(Nat, cache, sadd, snew, ec, node_size(n, H.Heap.size(A, l), H.Heap.size(A, r), H.Heap.size(A, other), H.Heap.size(A, merged), e, ms)),
        Both{sm, sl}}, Both{ec, node_mass(w(t), mass(~A, ~w, l), mass(~A, ~w, r), mass(~A, ~w, other), mass(~A, ~w, merged), mm)}}

def result_swap(~A: Data, ~w: A -> Nat, +out: H.Heap<A>, +sa: Nat, +sb: Nat, +ma: Nat, +mb: Nat,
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

def merge_go(~A: Data, ~le: A -> A -> Bool, ~w: A -> Nat, fuel: Nat, +a: H.Heap<A>, +b: H.Heap<A>,
    +ea: sized(A, a), +eb: sized(A, b), +room: N.le(Nat.add(H.Heap.size(A, a), H.Heap.size(A, b)), fuel)) ->
    result(~A, ~w, H.Heap.merge.go(~A, ~le, fuel, a, b),
      Nat.add(H.Heap.size(A, a), H.Heap.size(A, b)), Nat.add(mass(~A, ~w, a), mass(~A, ~w, b))):
  match fuel a b:
    case 0n _ H.HLeaf{}:
      only_left(~A, ~w, a, ea)
    case 0n _ H.HNode{+m, +y, +bl, +br}:
      Both{e, rest} = eb
      Empty.absurd(result(~A, ~w, a, Nat.add(H.Heap.size(A, a), m), Nat.add(mass(~A, ~w, a), mass(~A, ~w, H.HNode{m, y, bl, br}))),
        against_zero(H.Heap.size(A, a), m, H.Heap.size(A, bl), H.Heap.size(A, br), e, room))
    case 1n+f H.HLeaf{} H.HLeaf{}:
      Both{Unit{}, Both{{==}, {==}}}
    case 1n+f H.HNode{n, t, l, r} H.HLeaf{}:
      only_left(~A, ~w, H.HNode{n, t, l, r}, ea)
    case 1n+f H.HLeaf{} H.HNode{m, y, bl, br}:
      Both{eb, Both{{==}, {==}}}
    case 1n+ +f H.HNode{+n, +x, +al, +ar} H.HNode{+m, +y, +bl, +br}:
      Both{+es, Both{+asl, +asr}} = ea
      Both{+ds, Both{+bsl, +bsr}} = eb
      +a0: H.Heap<A> = H.HNode{n, x, al, ar}
      +b0: H.Heap<A> = H.HNode{m, y, bl, br}
      +ma = mass(~A, ~w, a0)
      +mb = mass(~A, ~w, b0)
      branch(le(x, y), +c => result(~A, ~w,
        H.HNode{Nat.add(n, m), Bool.pick(A, c, x, y), H.Heap.merge.go(~A, ~le, f,
          Bool.pick(H.Heap<A>, c, ar, br), Bool.pick(H.Heap<A>, c, b0, a0)), Bool.pick(H.Heap<A>, c, al, bl)}, Nat.add(n, m), Nat.add(ma, mb)),
        winner(~A, ~w, n, Nat.add(n, m), x, al, ar, b0, H.Heap.merge.go(~A, ~le, f, ar, b0), es, {==}, asl,
          merge_go(~A, ~le, ~w, f, ar, b0, asr, Both{ds, Both{bsl, bsr}}, child_left(H.Heap.size(A, al), H.Heap.size(A, ar), m, n, f, es, room))),
        result_swap(~A, ~w, H.HNode{Nat.add(n, m), y, H.Heap.merge.go(~A, ~le, f, br, a0), bl}, n, m, ma, mb,
          winner(~A, ~w, m, Nat.add(n, m), y, bl, br, a0, H.Heap.merge.go(~A, ~le, f, br, a0), ds, N.add_comm(n, m), bsl,
            merge_go(~A, ~le, ~w, f, br, a0, bsr, Both{es, Both{asl, asr}}, child_right(H.Heap.size(A, bl), H.Heap.size(A, br), n, m, f, ds, room)))))

def merge(~A: Data, ~le: A -> A -> Bool, ~w: A -> Nat, +a: H.Heap<A>, +b: H.Heap<A>, ea: sized(A, a), eb: sized(A, b)) ->
    result(~A, ~w, H.Heap.merge(~A, ~le, a, b), Nat.add(H.Heap.size(A, a), H.Heap.size(A, b)), Nat.add(mass(~A, ~w, a), mass(~A, ~w, b))):
  +fuel = Nat.add(H.Heap.size(A, a), H.Heap.size(A, b))
  merge_go(~A, ~le, ~w, fuel, a, b, ea, eb, N.le_refl(fuel))

