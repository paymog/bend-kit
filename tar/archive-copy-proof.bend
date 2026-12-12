import Base
import ./window-proof.bend as Win
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../bytes/append-proof.bend as Packed
import ../bytes/slice-proof.bend as Slice
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/lane-proof.bend as Lane
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Canonical(+n: U32, +t: Tree.Tree<U32>) -> Type:
  {Local.canonical(Local.Bytes{n, Tree.reify(U32, t)}) == True{} : Bool}

def content(+n: U32, +t: Tree.Tree<U32>) -> String:
  Local.to_string(Local.Bytes{n, Tree.reify(U32, t)})

def min_pick(c: Bool, +a: U32, +b: U32, test: {U32.is_lt(a, b) == c : Bool}, h: N.le(U32.to_nat(a), U32.to_nat(b))) ->
    {Bool.pick(U32, c, a, b) == a : U32}:
  match c:
    case True{}: {==}
    case False{}:
      L.u32_to_nat_inj(b, a, N.le_antisymm(U32.to_nat(b), U32.to_nat(a),
        N.le_of_not_lt(U32.to_nat(a), U32.to_nat(b), (%L.u32_is_lt_nat(a, b) : {_ == False{} : Bool}; test)), h))

def min_left(+a: U32, +b: U32, h: N.le(U32.to_nat(a), U32.to_nat(b))) -> {U32.min(a, b) == a : U32}:
  %Equal.sym(U32, U32.min(a, b), Bool.pick(U32, U32.is_lt(a, b), a, b), Lane.min_pick(a, b)) : {_ == a : U32}
  min_pick(U32.is_lt(a, b), a, b, {==}, h)

def count_exact(+n: U32, +p: U32, +len: U32, +start: N.le(U32.to_nat(p), U32.to_nat(len)),
    width: N.le(U32.to_nat(n), U32.to_nat(U32.sub(len, p)))) -> {Slice.slice_count(p, n, len) == n : U32}:
  %Equal.sym(U32, U32.min(p, len), p, min_left(p, len, start)) : {U32.min(n, U32.sub(len, _)) == n : U32}
  min_left(n, U32.sub(len, p), width)

def compared(+len: U32, +a: Tree.Tree<U32>, +p: U32, +n: U32, +s: Tree.Tree<U32>,
    +ca: {Local.canonical(Local.Bytes{len, Tree.reify(U32, a)}) == True{} : Bool}, cs: Canonical(n, s),
    +limit: Nat, +ha: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hn: N.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: N.le(limit, L.pow2(32n)),
    +count: {Slice.slice_count(p, n, len) == n : U32},
    view: {Win.window(U32.to_nat(p), U32.to_nat(n), content(len, a)) == content(n, s) : String}) ->
    {Local.Bytes{Slice.slice_count(p, n, len), Tree.reify(U32, Slice.slice_tree(p, n, len, a))} == Local.Bytes{n, Tree.reify(U32, s)} : Local.Bytes}:
  +m = Slice.slice_count(p, n, len)
  +t = Slice.slice_tree(p, n, len, a)
  +exact : {content(m, t) == content(n, s) : String} =
    (%Equal.sym(String, content(m, t), String.take(String.drop(content(len, a), U32.to_nat(p)), U32.to_nat(n)), Slice.slice_str.tree(len, a, p, n, ca, limit, ha, hu)) : {_ == content(n, s) : String};
     %Equal.sym(String, String.take(String.drop(content(len, a), U32.to_nat(p)), U32.to_nat(n)), Win.window(U32.to_nat(p), U32.to_nat(n), content(len, a)), Slice.window_bridge(content(len, a), U32.to_nat(p), U32.to_nat(n))) : {_ == content(n, s) : String};
     view)
  Reverse.bytes_ext(m, Tree.reify(U32, t), n, Tree.reify(U32, s), Slice.slice_canonical.tree(len, a, p, n, ca, limit, ha, hu), cs, limit,
    (%Equal.sym(U32, m, n, count) : N.lt(Nat.add(U32.to_nat(_), 3n), limit); hn), hn, hu, exact)

def slice(+len: U32, +a: Tree.Tree<U32>, +p: U32, +n: U32, +s: Tree.Tree<U32>,
    ca: {Local.canonical(Local.Bytes{len, Tree.reify(U32, a)}) == True{} : Bool}, cs: Canonical(n, s),
    +limit: Nat, +ha: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hn: N.lt(Nat.add(U32.to_nat(n), 3n), limit), hu: N.le(limit, L.pow2(32n)),
    count: {Slice.slice_count(p, n, len) == n : U32}, view: {Win.window(U32.to_nat(p), U32.to_nat(n), content(len, a)) == content(n, s) : String}) ->
    {Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, a)}, p, n) == (Bytes.Bytes{len, Tree.reify(U32, a)}, Bytes.Bytes{n, Tree.reify(U32, s)}) : Bytes.Bytes & Bytes.Bytes}:
  +m = Slice.slice_count(p, n, len)
  +t = Slice.slice_tree(p, n, len, a)
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, a)}, p, n), (Bytes.Bytes{len, Tree.reify(U32, a)}, Bytes.Bytes{m, Tree.reify(U32, t)}), Hub.slice_bridge(len, a, p, n)) :
    {_ == (Bytes.Bytes{len, Tree.reify(U32, a)}, Bytes.Bytes{n, Tree.reify(U32, s)}) : Bytes.Bytes & Bytes.Bytes}
  Equal.cong(Local.Bytes, Bytes.Bytes & Bytes.Bytes, b => (Bytes.Bytes{len, Tree.reify(U32, a)}, Hub.to_hub(b)),
    Local.Bytes{m, Tree.reify(U32, t)}, Local.Bytes{n, Tree.reify(U32, s)}, compared(len, a, p, n, s, ca, cs, limit, ha, hn, hu, count, view))

def buf(b: Local.Bytes) -> Array<U32>:
  Local.Bytes{n, a} = b
  a

def unclip(+len: U32, +a: Tree.Tree<U32>, +p: U32, +n: U32, +s: Tree.Tree<U32>,
    start: {Slice.slice_start(p, len) == p : U32}, count: {Slice.slice_count(p, n, len) == n : U32},
    eq: {Tree.reify(U32, Slice.slice_tree(p, n, len, a)) == Tree.reify(U32, s) : Array<U32>}) ->
    {Tree.reify(U32, Packed.copy(n, a, Packed.alloc(n), p, 0)) == Tree.reify(U32, s) : Array<U32>}:
  +m = Slice.slice_count(p, n, len)
  %count : {Tree.reify(U32, Packed.copy(_, a, Packed.alloc(_), p, 0)) == Tree.reify(U32, s) : Array<U32>}
  %start : {Tree.reify(U32, Packed.copy(m, a, Packed.alloc(m), _, 0)) == Tree.reify(U32, s) : Array<U32>}
  eq

def copy(+len: U32, +a: Tree.Tree<U32>, +p: U32, +n: U32, +s: Tree.Tree<U32>,
    ca: Canonical(len, a), cs: Canonical(n, s),
    +limit: Nat, +ha: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hn: N.lt(Nat.add(U32.to_nat(n), 3n), limit), hu: N.le(limit, L.pow2(32n)),
    start: {Slice.slice_start(p, len) == p : U32}, +count: {Slice.slice_count(p, n, len) == n : U32},
    view: {Win.window(U32.to_nat(p), U32.to_nat(n), content(len, a)) == content(n, s) : String}) ->
    {Bytes.copy(n, Tree.reify(U32, a), Bytes.alloc(n), p, 0) == (Tree.reify(U32, a), Tree.reify(U32, s)) : Array<U32> & Array<U32>}:
  +m = Slice.slice_count(p, n, len)
  +t = Slice.slice_tree(p, n, len, a)
  %Hub.alloc.model(n) : {Bytes.copy(n, Tree.reify(U32, a), _, p, 0) == (Tree.reify(U32, a), Tree.reify(U32, s)) : Array<U32> & Array<U32>}
  %Equal.sym(Array<U32> & Array<U32>, Bytes.copy(n, Tree.reify(U32, a), Tree.reify(U32, Packed.alloc(n)), p, 0),
    (Tree.reify(U32, a), Tree.reify(U32, Packed.copy(n, a, Packed.alloc(n), p, 0))), Hub.copy_bridge(n, a, Packed.alloc(n), p, 0)) :
    {_ == (Tree.reify(U32, a), Tree.reify(U32, s)) : Array<U32> & Array<U32>}
  Equal.cong(Array<U32>, Array<U32> & Array<U32>, b => (Tree.reify(U32, a), b), Tree.reify(U32, Packed.copy(n, a, Packed.alloc(n), p, 0)), Tree.reify(U32, s),
    unclip(len, a, p, n, s, start, count,
      Equal.cong(Local.Bytes, Array<U32>, buf, Local.Bytes{m, Tree.reify(U32, t)}, Local.Bytes{n, Tree.reify(U32, s)},
        compared(len, a, p, n, s, ca, cs, limit, ha, hn, hu, count, view))))
