import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-model.bend as Buffer
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/hub-proof.bend as Hub
import ../bytes/PROOF.bend as BytesLaws
import ../bytes/canonical-model.bend as Model
import ../bytes/search-proof.bend as Search

type View is Data:
  View{size: U32, words: Tree.Tree<U32>}

def wire(v: View) -> B.Bytes:
  View{n, t} = v
  B.Bytes{n, Tree.reify(U32, t)}

def local(v: View) -> Local.Bytes:
  View{n, t} = v
  Local.Bytes{n, Tree.reify(U32, t)}

def ship(b: Local.Bytes) -> B.Bytes:
  Local.Bytes{n, t} = b
  B.Bytes{n, t}

def count(v: View) -> Nat:
  View{n, t} = v
  U32.to_nat(n)

def Canonical(+v: View) -> Data:
  {Local.canonical(local(v)) == True{} : Bool}

def observe(+v: View) -> String:
  Local.to_string(local(v))

def append(a: View, b: View) -> View:
  View{+na, ta} = a
  View{+nb, tb} = b
  View{U32.add(na, nb), Packed.append(na, ta, nb, tb)}

def bridge(a: View, b: View) -> {B.append(wire(a), wire(b)) == wire(append(a, b)) : B.Bytes}:
  View{na, ta} = a
  View{nb, tb} = b
  Hub.append_bridge(na, ta, nb, tb)

def room(+n: Nat, +bound: Nat) -> Data:
  N.lt(Nat.add(n, 3n), bound)

def room_le(+n: Nat, +m: Nat, +bound: Nat, le: N.le(n, m), h: room(m, bound)) -> room(n, bound):
  N.lt_of_le_of_lt(Nat.add(n, 3n), Nat.add(m, 3n), bound, N.add_le_add_right(n, m, 3n, le), h)

def Facts(+a: View, +b: View) -> Type:
  {count(append(a, b)) == Nat.add(count(a), count(b)) : Nat} &
  {observe(append(a, b)) == observe(a) ++ observe(b) : String} & Canonical(append(a, b))

def facts(a: View, b: View, +bound: Nat, ca: Canonical(a), cb: Canonical(b), +h: room(Nat.add(count(a), count(b)), bound), +wide: N.le(bound, L.pow2(32n))) -> Facts(a, b):
  View{+na, +ta} = a
  View{+nb, +tb} = b
  +n = Nat.add(U32.to_nat(na), U32.to_nat(nb))
  +n_fit = N.lt_of_le_of_lt(n, Nat.add(n, 3n), bound, N.le_add_right(n, 3n), h)
  (L.u32_add_nat(na, nb, N.lt_of_lt_of_le(n, bound, L.pow2(32n), n_fit, wide)), Buffer.append_tree(na, ta, nb, tb, ca, cb, bound, h, wide))

def ext(a: View, b: View, ca: Canonical(a), cb: Canonical(b), +bound: Nat, ra: room(count(a), bound), rb: room(count(b), bound),
    wide: N.le(bound, L.pow2(32n)), eq: {observe(a) == observe(b) : String}) -> {wire(a) == wire(b) : B.Bytes}:
  View{+la, +ta} = a
  View{+lb, +tb} = b
  -x : Local.Bytes = Local.Bytes{la, Tree.reify(U32, ta)}
  -y : Local.Bytes = Local.Bytes{lb, Tree.reify(U32, tb)}
  Equal.cong(Local.Bytes, B.Bytes, ship, x, y, Reverse.bytes_ext(la, Tree.reify(U32, ta), lb, Tree.reify(U32, tb), ca, cb, bound, ra, rb, wide, eq))

def finish(+a: View, +b: View, +c: View, +bound: Nat, +wide: N.le(bound, L.pow2(32n)),
    +rl: room(Nat.add(count(append(a, b)), count(c)), bound), +rr: room(Nat.add(count(a), count(append(b, c))), bound),
    +as_: {observe(append(a, b)) == observe(a) ++ observe(b) : String}, +bs_: {observe(append(b, c)) == observe(b) ++ observe(c) : String},
    lf: Facts(append(a, b), c), rf: Facts(a, append(b, c))) -> {wire(append(append(a, b), c)) == wire(append(a, append(b, c))) : B.Bytes}:
  (le, (ls, lc)) = lf
  (re, (rs, rc)) = rf
  +l = append(append(a, b), c)
  +r = append(a, append(b, c))
  +p = observe(a)
  +q = observe(b)
  +s = observe(c)
  +eq : {observe(l) == observe(r) : String} =
    %Equal.sym(String, observe(l), observe(append(a, b)) ++ s, ls) : {_ == observe(r) : String}
    %Equal.sym(String, observe(r), p ++ observe(append(b, c)), rs) : {observe(append(a, b)) ++ s == _ : String}
    %Equal.sym(String, observe(append(a, b)), p ++ q, as_) : {_ ++ s == p ++ observe(append(b, c)) : String}
    %Equal.sym(String, observe(append(b, c)), q ++ s, bs_) : {(p ++ q) ++ s == p ++ _ : String}
    Packed.append_assoc(p, q, s)
  ext(l, r, lc, rc, bound,
    (%Equal.sym(Nat, count(l), Nat.add(count(append(a, b)), count(c)), le) : room(_, bound); rl),
    (%Equal.sym(Nat, count(r), Nat.add(count(a), count(append(b, c))), re) : room(_, bound); rr), wide, eq)

def joined(+a: View, +b: View, +c: View, +bound: Nat, +wide: N.le(bound, L.pow2(32n)),
    +ra: room(Nat.add(Nat.add(count(a), count(b)), count(c)), bound), +rb: room(Nat.add(count(a), Nat.add(count(b), count(c))), bound),
    +ha: Canonical(a), +hc: Canonical(c), fa: Facts(a, b), fb: Facts(b, c)) -> {wire(append(append(a, b), c)) == wire(append(a, append(b, c))) : B.Bytes}:
  (al, (+as_, ac)) = fa
  (bl, (+bs_, bc)) = fb
  +rl : room(Nat.add(count(append(a, b)), count(c)), bound) =
    (%Equal.sym(Nat, count(append(a, b)), Nat.add(count(a), count(b)), al) : room(Nat.add(_, count(c)), bound); ra)
  +rr : room(Nat.add(count(a), count(append(b, c))), bound) =
    (%Equal.sym(Nat, count(append(b, c)), Nat.add(count(b), count(c)), bl) : room(Nat.add(count(a), _), bound); rb)
  finish(a, b, c, bound, wide, rl, rr, as_, bs_, facts(append(a, b), c, bound, ac, hc, rl, wide), facts(a, append(b, c), bound, ha, bc, rr, wide))

def assoc(+a: View, +b: View, +c: View, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +ha: Canonical(a), +hb: Canonical(b), +hc: Canonical(c),
    +h: room(Nat.add(count(a), Nat.add(count(b), count(c))), bound)) ->
    {B.append(B.append(wire(a), wire(b)), wire(c)) == B.append(wire(a), B.append(wire(b), wire(c))) : B.Bytes}:
  +x = count(a)
  +y = count(b)
  +z = count(c)
  +l : room(Nat.add(Nat.add(x, y), z), bound) = (%Equal.sym(Nat, Nat.add(Nat.add(x, y), z), Nat.add(x, Nat.add(y, z)), N.add_assoc(x, y, z)) : room(_, bound); h)
  ab : Facts(a, b) = facts(a, b, bound, ha, hb, room_le(Nat.add(x, y), Nat.add(Nat.add(x, y), z), bound, N.le_add_right(Nat.add(x, y), z), l), wide)
  bc : Facts(b, c) = facts(b, c, bound, hb, hc, room_le(Nat.add(y, z), Nat.add(x, Nat.add(y, z)), bound, N.le_add_left(Nat.add(y, z), x), h), wide)
  %Equal.sym(B.Bytes, B.append(wire(a), wire(b)), wire(append(a, b)), bridge(a, b)) :
    {B.append(_, wire(c)) == B.append(wire(a), B.append(wire(b), wire(c))) : B.Bytes}
  %Equal.sym(B.Bytes, B.append(wire(b), wire(c)), wire(append(b, c)), bridge(b, c)) :
    {B.append(wire(append(a, b)), wire(c)) == B.append(wire(a), _) : B.Bytes}
  %Equal.sym(B.Bytes, B.append(wire(append(a, b)), wire(c)), wire(append(append(a, b), c)), bridge(append(a, b), c)) :
    {_ == B.append(wire(a), wire(append(b, c))) : B.Bytes}
  %Equal.sym(B.Bytes, B.append(wire(a), wire(append(b, c))), wire(append(a, append(b, c))), bridge(a, append(b, c))) :
    {wire(append(append(a, b), c)) == _ : B.Bytes}
  joined(a, b, c, bound, wide, l, h, ha, hc, ab, bc)

def visible(+n: U32, +t: Tree.Tree<U32>, +bound: Nat, valid: Canonical(View{n, t}),
    +fit: room(U32.to_nat(n), bound), +wide: N.le(bound, L.pow2(32n))) ->
    {observe(View{n, t}) == Search.visible(n, t) : String}:
  +d = Local.depth(Local.words(n))
  +tree_ok = Model.and_right(U32.is_le(n, 4294967292), Local.canonical.go(d, Tree.reify(U32, t), n), valid)
  %Equal.sym(String, Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}), Packed.to_string(n, t), Packed.to_bridge(n, t)) :
    {_ == Search.visible(n, t) : String}
  Reverse.to_string_take(d, t, n, Reverse.shape_of_canon(d, t, n, tree_ok), Reverse.depth_of(n, bound, fit, wide), Reverse.cap_of(n, bound, fit, wide), L.u32_to_nat_lt(n))

def visible_length(v: View, +bound: Nat, +valid: Canonical(v), +fit: room(count(v), bound),
    +wide: N.le(bound, L.pow2(32n))) -> {String.length(observe(v)) == count(v) : Nat}:
  View{+n, +t} = v
  +d = Local.depth(Local.words(n))
  +tree_ok = Model.and_right(U32.is_le(n, 4294967292), Local.canonical.go(d, Tree.reify(U32, t), n), valid)
  %Equal.sym(String, observe(View{n, t}), Search.visible(n, t), visible(n, t, bound, valid, fit, wide)) :
    {String.length(_) == U32.to_nat(n) : Nat}
  Search.visible_len(n, t, Reverse.shape_of_canon(d, t, n, tree_ok), bound, fit, wide)
