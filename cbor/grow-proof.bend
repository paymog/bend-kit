import Base
import ./cbor.bend as Cbor
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import ../bits/field-proof.bend as Field
import ./model.bend as Model
import ./writer-proof.bend as Writer
import ./bits-proof.bend as Bits
import ../bytes/bytes.bend as LocalBytes
import ../bytes/canonical-model.bend as BM
import ../bytes/copy-model.bend as Copy
import ../bytes/lane-proof.bend as Lane
import ./hubcopy-proof.bend as Hub
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# The writer's buffer of depth d, with m more levels of zeros to its right.
def embed(m: Nat, t: Tree.Tree<U32>, +d: Nat) -> Tree.Tree<U32>:
  match m:
    case 0n:
      t
    case 1n+p:
      embed(p, Tree.Node{t, Packed.fresh(d)}, 1n+d)

def pad.bridge(m: Nat, +t: Tree.Tree<U32>, +d: Nat) -> {Cbor.w.pad(m, Tree.reify(U32, t), d) == Tree.reify(U32, embed(m, t, d)) : Array<U32>}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      %Packed.fresh_bridge(d) : {Cbor.w.pad(p, ANode{Tree.reify(U32, t), _}, 1n+d) == Tree.reify(U32, embed(m, t, d)) : Array<U32>}
      pad.bridge(p, Tree.Node{t, Packed.fresh(d)}, 1n+d)

def Shape(+d: Nat, +t: Tree.Tree<U32>) -> Type:
  Bound.shape(d, Packed.as_bits(t))

def size.shape(+d: Nat, +t: Tree.Tree<U32>, h: Shape(d, t)) -> {Tree.size(U32, t) == Bound.size(Bound.zeros(d)) : U32}:
  Equal.trans(U32, Tree.size(U32, t), Bound.size(Packed.as_bits(t)), Bound.size(Bound.zeros(d)), Packed.as_bits_size(t), Bound.shape_size(d, Packed.as_bits(t), h))

def lt.double(+a: Nat, +p: Nat, +h: MNat.lt(a, p)) -> MNat.lt(a, Nat.double(p)):
  %Equal.sym(Nat, Nat.double(p), Nat.add(p, p), MNat.double_eq_add(p)) : MNat.lt(a, _)
  MNat.lt_of_lt_of_le(a, p, Nat.add(p, p), h, MNat.le_add_right(p, p))

def is_lt.true(+k: U32, +d: Nat, +hd: MNat.lt(d, 32n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d))) -> {True{} == U32.is_lt(k, Bound.size(Bound.zeros(d))) : Bool}:
  %Equal.sym(Bool, U32.is_lt(k, Bound.size(Bound.zeros(d))), Nat.is_lt(U32.to_nat(k), U32.to_nat(Bound.size(Bound.zeros(d)))), Lemmas.u32_is_lt_nat(k, Bound.size(Bound.zeros(d)))) : {True{} == _ : Bool}
  %Equal.sym(Nat, U32.to_nat(Bound.size(Bound.zeros(d))), Lemmas.pow2(d), Bound.zeros_size_nat(d, hd)) : {True{} == Nat.is_lt(U32.to_nat(k), _) : Bool}
  Equal.sym(Bool, Nat.is_lt(U32.to_nat(k), Lemmas.pow2(d)), True{}, hk)

# After rewriting the sizes to the balanced ones, both sides descend left.
def set.left.at(+d: Nat, +G: Tree.Tree<U32>, -u: Tree.Tree<U32>, +k: U32, +v: U32, +hd: MNat.lt(1n+d, 32n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d))) ->
  {Packed.set.go(Tree.Node{G, u}, Bound.size(Bound.zeros(1n+d)), Tree.J(k, Bound.size(Bound.zeros(1n+d))), v, Tree.Z(k, Bound.size(Bound.zeros(1n+d)))) == Tree.Node{Packed.set.go(G, Bound.size(Bound.zeros(d)), Tree.J(k, Bound.size(Bound.zeros(d))), v, Tree.Z(k, Bound.size(Bound.zeros(d)))), u} : Tree.Tree<U32>}:
  +hd0 = Bound.child_depth(d, hd)
  +z1 = Bound.size(Bound.zeros(1n+d))
  +z0 = Bound.size(Bound.zeros(d))
  %Equal.sym(U32, U32.and(k, U32.sub(z1, 1)), k, Bound.in_range_mask(1n+d, k, hd, lt.double(U32.to_nat(k), Lemmas.pow2(d), hk))) :
    {Packed.set.go(Tree.Node{G, u}, z1, _, v, U32.is_lt(_, U32.shr(z1))) == Tree.Node{Packed.set.go(G, z0, Tree.J(k, z0), v, Tree.Z(k, z0)), u} : Tree.Tree<U32>}
  %Equal.sym(U32, U32.and(k, U32.sub(z0, 1)), k, Bound.in_range_mask(d, k, hd0, hk)) :
    {Packed.set.go(Tree.Node{G, u}, z1, k, v, U32.is_lt(k, U32.shr(z1))) == Tree.Node{Packed.set.go(G, z0, _, v, U32.is_lt(_, U32.shr(z0))), u} : Tree.Tree<U32>}
  %Equal.sym(U32, U32.shr(z1), z0, Bound.zeros_half(d, hd)) :
    {Packed.set.go(Tree.Node{G, u}, z1, k, v, U32.is_lt(k, _)) == Tree.Node{Packed.set.go(G, z0, k, v, U32.is_lt(k, U32.shr(z0))), u} : Tree.Tree<U32>}
  %is_lt.true(k, d, hd0, hk) : {Packed.set.go(Tree.Node{G, u}, z1, k, v, _) == Tree.Node{Packed.set.go(G, z0, k, v, U32.is_lt(k, U32.shr(z0))), u} : Tree.Tree<U32>}
  %Equal.sym(U32, U32.shr(z1), z0, Bound.zeros_half(d, hd)) :
    {Tree.Node{Packed.set.go(G, _, k, v, U32.is_lt(k, U32.shr(_))), u} == Tree.Node{Packed.set.go(G, z0, k, v, U32.is_lt(k, U32.shr(z0))), u} : Tree.Tree<U32>}
  {==}

# A write below 2^d lands in the left half, as if the right half were absent.
def set.left(+d: Nat, +G: Tree.Tree<U32>, -u: Tree.Tree<U32>, +k: U32, +v: U32, hG: Shape(d, G), +hd: MNat.lt(1n+d, 32n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d))) ->
  {Packed.set(Tree.Node{G, u}, k, v) == Tree.Node{Packed.set(G, k, v), u} : Tree.Tree<U32>}:
  +es = size.shape(d, G, hG)
  %Equal.sym(U32, Tree.size(U32, G), Bound.size(Bound.zeros(d)), es) :
    {Packed.set.go(Tree.Node{G, u}, U32.shl(_), Tree.J(k, U32.shl(_)), v, Tree.Z(k, U32.shl(_))) == Tree.Node{Packed.set.go(G, _, Tree.J(k, _), v, Tree.Z(k, _)), u} : Tree.Tree<U32>}
  set.left.at(d, G, u, k, v, hd, hk)

def shape.node(+d: Nat, +t: Tree.Tree<U32>, h: Shape(d, t)) -> Shape(1n+d, Tree.Node{t, Packed.fresh(d)}):
  (h, Packed.fresh_shape(d))

def Levels(m: Nat, d: Nat) -> Data:
  MNat.lt(Nat.add(m, d), 31n)

def levels.down(+p: Nat, +d: Nat, h: Levels(1n+p, d)) -> Levels(p, 1n+d):
  %Equal.sym(Nat, Nat.add(p, 1n+d), 1n+Nat.add(p, d), MNat.add_succ(p, d)) : MNat.lt(_, 31n)
  h

def levels.here(+m: Nat, +d: Nat, h: Levels(m, d)) -> MNat.lt(1n+d, 32n):
  MNat.succ_lt_succ(d, 31n, MNat.lt_of_le_of_lt(d, Nat.add(m, d), 31n, Packed.le_add_left(d, m), h))

# The writer's word k stays in the writer's part of the embedded tree.
def set.embed.go(m: Nat, +t: Tree.Tree<U32>, +d: Nat, +k: U32, +v: U32, hs: Shape(d, t) & Shape(d, t), +hl: Levels(m, d), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d))) ->
  {Packed.set(embed(m, t, d), k, v) == embed(m, Packed.set(t, k, v), d) : Tree.Tree<U32>}:
  match m hs:
    case 0n _:
      {==}
    case 1n+ +p Tuple{h1, h2}:
      +node = {Tree.Node{t, Packed.fresh(d)} : Tree.Tree<U32>}
      %set.left(d, t, Packed.fresh(d), k, v, h1, levels.here(1n+p, d, hl), hk) :
        {Packed.set(embed(p, node, 1n+d), k, v) == embed(p, _, 1n+d) : Tree.Tree<U32>}
      set.embed.go(p, node, 1n+d, k, v, Bound.shape_copy(1n+d, Packed.as_bits(node), shape.node(d, t, h2)), levels.down(p, d, hl), lt.double(U32.to_nat(k), Lemmas.pow2(d), hk))

def set.embed(m: Nat, +t: Tree.Tree<U32>, +d: Nat, +k: U32, +v: U32, h: Shape(d, t), +hl: Levels(m, d), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d))) ->
  {Packed.set(embed(m, t, d), k, v) == embed(m, Packed.set(t, k, v), d) : Tree.Tree<U32>}:
  set.embed.go(m, t, d, k, v, Bound.shape_copy(d, Packed.as_bits(t), h), hl, hk)

def embed.fresh(m: Nat, +d: Nat) -> {embed(m, Packed.fresh(d), d) == Packed.fresh(Nat.add(m, d)) : Tree.Tree<U32>}:
  match m:
    case 0n:
      {==}
    case 1n+ +p:
      %MNat.add_succ(p, d) : {embed(p, Packed.fresh(1n+d), 1n+d) == Packed.fresh(_) : Tree.Tree<U32>}
      embed.fresh(p, 1n+d)

# Writer states with the buffer as a copyable tree.
type MW is Data:
  MW{tree: Tree.Tree<U32>, d: Nat, cap: U32, n: U32, w: U32}

def real(o: MW) -> Cbor.W:
  match o:
    case MW{t, d, cap, n, w}:
      Cbor.W{Tree.reify(U32, t), d, cap, n, w}

def mroom(g: Bool, t: Tree.Tree<U32>, +d: Nat, +cap: U32) -> Tree.Tree<U32>:
  match g:
    case True{}:
      Packed.copy(U32.mul(cap, 4), t, Packed.fresh(1n+d), 0, 0)
    case False{}:
      t

def mstore(full: Bool, +t: Tree.Tree<U32>, +d: Nat, +cap: U32, +n: U32, +w: U32) -> MW:
  match full:
    case True{}:
      +k = U32.shrn(n, 2n)
      +g = U32.is_eq(k, cap)
      MW{Packed.set(mroom(g, t, d, cap), k, w), Bool.pick(Nat, g, 1n+d, d), Bool.pick(U32, g, U32.shl(cap), cap), U32.add(n, 1), 0}
    case False{}:
      MW{t, d, cap, U32.add(n, 1), w}

def mput(o: MW, +b: U32) -> MW:
  match o:
    case MW{+t, +d, +cap, +n, +w}:
      mstore(U32.is_eq(U32.and(n, 3), 3), t, d, cap, n, U32.or(U32.shrn(w, 8n), U32.shln(b, 24n)))

def room.bridge(g: Bool, +t: Tree.Tree<U32>, +d: Nat, +cap: U32) -> {Tree.reify(U32, mroom(g, t, d, cap)) == Cbor.w.room(g, Tree.reify(U32, t), d, cap) : Array<U32>}:
  match g:
    case True{}:
      +m = U32.mul(cap, 4)
      +F = Packed.fresh(1n+d)
      %Packed.fresh_bridge(1n+d) : {Tree.reify(U32, Packed.copy(m, t, F, 0, 0)) == Bytes.dst(Bytes.copy(m, Tree.reify(U32, t), _, 0, 0)) : Array<U32>}
      %Equal.sym(Array<U32> & Array<U32>, Bytes.copy(m, Tree.reify(U32, t), Tree.reify(U32, F), 0, 0), (Tree.reify(U32, t), Tree.reify(U32, Packed.copy(m, t, F, 0, 0))), Hub.copy_bridge(m, t, F, 0, 0)) : {Tree.reify(U32, Packed.copy(m, t, F, 0, 0)) == Bytes.dst(_) : Array<U32>}
      {==}
    case False{}:
      {==}

def store.set(+T: Tree.Tree<U32>, -a: Array<U32>, +k: U32, +v: U32, e: {Tree.reify(U32, T) == a : Array<U32>}) -> {Tree.reify(U32, Packed.set(T, k, v)) == Array.set(U32, a, k, v) : Array<U32>}:
  %e : {Tree.reify(U32, Packed.set(T, k, v)) == Array.set(U32, _, k, v) : Array<U32>}
  Packed.set_bridge(T, k, v)

def store.bridge(full: Bool, +t: Tree.Tree<U32>, +d: Nat, +cap: U32, +n: U32, +w: U32) -> {Cbor.w.store(full, Tree.reify(U32, t), d, cap, n, w) == real(mstore(full, t, d, cap, n, w)) : Cbor.W}:
  match full:
    case True{}:
      +k = U32.shrn(n, 2n)
      +g = U32.is_eq(k, cap)
      %store.set(mroom(g, t, d, cap), Cbor.w.room(g, Tree.reify(U32, t), d, cap), k, w, room.bridge(g, t, d, cap)) :
        {Cbor.W{_, Bool.pick(Nat, g, 1n+d, d), Bool.pick(U32, g, U32.shl(cap), cap), U32.add(n, 1), 0} == real(mstore(True{}, t, d, cap, n, w)) : Cbor.W}
      {==}
    case False{}:
      {==}

def put.bridge(+o: MW, +b: U32) -> {Cbor.w.put(real(o), b) == real(mput(o, b)) : Cbor.W}:
  match o:
    case MW{+t, +d, +cap, +n, +w}:
      store.bridge(U32.is_eq(U32.and(n, 3), 3), t, d, cap, n, U32.or(U32.shrn(w, 8n), U32.shln(b, 24n)))

# Arithmetic on the writer's count.
def choose_empty(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def false_true(e: {False{} == True{} : Bool}) -> Empty:
  %e : choose_empty(_)
  Unit{}

def pow2.pos(d: Nat) -> MNat.le(1n, Lemmas.pow2(d)):
  match d:
    case 0n:
      {==}
    case 1n+ +p:
      +x = Lemmas.pow2(p)
      MNat.le_trans(1n, x, Nat.double(x), pow2.pos(p),
        (%Equal.sym(Nat, Nat.double(x), Nat.add(x, x), MNat.double_eq_add(x)) : MNat.le(x, _)
         MNat.le_add_right(x, x)))

def pow2.le(+a: Nat, +b: Nat, h: MNat.le(a, b)) -> MNat.le(Lemmas.pow2(a), Lemmas.pow2(b)):
  match a b:
    case 0n _:
      pow2.pos(b)
    case 1n+x 0n:
      Empty.absurd(MNat.le(Lemmas.pow2(a), 1n), false_true(h))
    case 1n+ +x 1n+ +y:
      MNat.double_le_double(Lemmas.pow2(x), Lemmas.pow2(y), pow2.le(x, y, h))

def lt.pick(b: Bool, +d: Nat, +D: Nat, eb: {Nat.is_lt(d, D) == b : Bool}, h: MNat.lt(Lemmas.pow2(d), Lemmas.pow2(D))) -> MNat.lt(d, D):
  match b:
    case True{}:
      eb
    case False{}:
      +back = pow2.le(D, d, MNat.le_of_not_lt(d, D, eb))
      Empty.absurd(MNat.lt(d, D), MNat.lt_irrefl(Lemmas.pow2(d))(MNat.lt_of_lt_of_le(Lemmas.pow2(d), Lemmas.pow2(D), Lemmas.pow2(d), h, back)))

def pow2.lt.inv(+d: Nat, +D: Nat, h: MNat.lt(Lemmas.pow2(d), Lemmas.pow2(D))) -> MNat.lt(d, D):
  lt.pick(Nat.is_lt(d, D), d, D, {==}, h)

def sub.step(+D: Nat, +d: Nat, h: MNat.lt(d, D)) -> {Nat.sub(D, d) == 1n+Nat.sub(D, 1n+d) : Nat}:
  match D d:
    case 0n _:
      Empty.absurd({Nat.sub(D, d) == 1n+Nat.sub(D, 1n+d) : Nat}, MNat.lt_zero(d)(h))
    case 1n+ +p 0n:
      Equal.cong(Nat, Nat, x => 1n+x, p, Nat.sub(p, 0n), Equal.sym(Nat, Nat.sub(p, 0n), p, MNat.sub_zero(p)))
    case 1n+ +p 1n+ +e:
      sub.step(p, e, h)

def lt.plus4(+x: Nat) -> MNat.lt(x, Nat.add(4n, x)):
  MNat.lt_succ_of_le(x, Nat.add(3n, x), Packed.le_add_left(x, 3n))

def lt.mul4(+a: Nat, +b: Nat, h: MNat.le(a, b)) -> MNat.lt(Nat.mul(a, 4n), Nat.mul(1n+b, 4n)):
  MNat.lt_of_le_of_lt(Nat.mul(a, 4n), Nat.mul(b, 4n), Nat.add(4n, Nat.mul(b, 4n)), MNat.mul_le_mul_right(a, b, 4n, h), lt.plus4(Nat.mul(b, 4n)))

def word.le(+n: U32, +P: Nat, h: MNat.lt(U32.to_nat(n), Nat.mul(1n+P, 4n))) -> MNat.le(U32.to_nat(U32.shrn(n, 2n)), P):
  +k = U32.to_nat(U32.shrn(n, 2n))
  +below = MNat.le_of_add_eq(Nat.mul(k, 4n), U32.to_nat(U32.and(n, 3)), U32.to_nat(n), Packed.index_nat(n))
  MNat.le_of_lt_succ(k, P, MNat.lt_of_mul_lt_mul_right(k, 1n+P, 4n, MNat.lt_of_le_of_lt(Nat.mul(k, 4n), U32.to_nat(n), Nat.mul(1n+P, 4n), below, h)))

def full.nat(+n: U32, ef: {U32.is_eq(U32.and(n, 3), 3) == True{} : Bool}) -> {U32.to_nat(n) == Nat.add(Nat.mul(U32.to_nat(U32.shrn(n, 2n)), 4n), 3n) : Nat}:
  +k = U32.to_nat(U32.shrn(n, 2n))
  %Packed.u32_eq_true(U32.and(n, 3), 3, ef) : {U32.to_nat(n) == Nat.add(Nat.mul(k, 4n), U32.to_nat(_)) : Nat}
  Equal.sym(Nat, Nat.add(Nat.mul(k, 4n), U32.to_nat(U32.and(n, 3))), U32.to_nat(n), Packed.index_nat(n))

def next.nat(+n: U32, +fits: MNat.lt(1n+U32.to_nat(n), Lemmas.pow2(32n))) -> {U32.to_nat(U32.add(n, 1)) == 1n+U32.to_nat(n) : Nat}:
  Packed.add_one_nat(n, fits)

def full.next(+n: U32, ef: {U32.is_eq(U32.and(n, 3), 3) == True{} : Bool}, +fits: MNat.lt(1n+U32.to_nat(n), Lemmas.pow2(32n))) -> {U32.to_nat(U32.add(n, 1)) == Nat.mul(1n+U32.to_nat(U32.shrn(n, 2n)), 4n) : Nat}:
  +k4 = Nat.mul(U32.to_nat(U32.shrn(n, 2n)), 4n)
  Equal.trans(Nat, U32.to_nat(U32.add(n, 1)), 1n+U32.to_nat(n), Nat.add(4n, k4), next.nat(n, fits),
    Equal.trans(Nat, 1n+U32.to_nat(n), 1n+Nat.add(k4, 3n), Nat.add(4n, k4),
      Equal.cong(Nat, Nat, x => 1n+x, U32.to_nat(n), Nat.add(k4, 3n), full.nat(n, ef)),
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(k4, 3n), Nat.add(3n, k4), MNat.add_comm(k4, 3n))))

def u32.ne(+k: U32, +cap: U32, +P: Nat, ep: {U32.to_nat(cap) == P : Nat}, ne: {U32.is_eq(k, cap) == False{} : Bool}) -> {Nat.is_eq(U32.to_nat(k), P) == False{} : Bool}:
  %ep : {Nat.is_eq(U32.to_nat(k), _) == False{} : Bool}
  %Lemmas.u32_is_eq_nat(k, cap) : {_ == False{} : Bool}
  ne

def lt.of.ne(+k: U32, +cap: U32, +P: Nat, ep: {U32.to_nat(cap) == P : Nat}, hle: MNat.le(U32.to_nat(k), P), ne: {U32.is_eq(k, cap) == False{} : Bool}) -> MNat.lt(U32.to_nat(k), P):
  +x = U32.to_nat(k)
  %Equal.sym(Bool, Nat.is_lt(x, P), Bool.and(Nat.is_le(x, P), Bool.not(Nat.is_eq(x, P))), MNat.lt_iff_le_and_ne(x, P)) : {_ == True{} : Bool}
  %Equal.sym(Bool, Nat.is_le(x, P), True{}, hle) : {Bool.and(_, Bool.not(Nat.is_eq(x, P))) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_eq(x, P), False{}, u32.ne(k, cap, P, ep, ne)) : {Bool.and(True{}, Bool.not(_)) == True{} : Bool}
  {==}

def mod.three(+n: U32, +P: Nat, e: {U32.to_nat(n) == Nat.add(3n, Nat.mul(P, 4n)) : Nat}) -> {U32.and(n, 3) == 3 : U32}:
  +r = Equal.trans(Nat, U32.to_nat(U32.and(n, 3)), Nat.mod(U32.to_nat(n), 4n), 3n, Field.mask_mod(n, 2, {==}),
    (%Equal.sym(Nat, U32.to_nat(n), Nat.add(3n, Nat.mul(P, 4n)), e) : {Nat.mod(_, 4n) == 3n : Nat}
     MNat.add_mul_mod_self_right(3n, 4n, P)))
  Lemmas.u32_to_nat_inj(U32.and(n, 3), 3, r)

def notfull.of(b: Bool, +n: U32, +P: Nat, eb: {Nat.is_eq(1n+U32.to_nat(n), Nat.mul(1n+P, 4n)) == b : Bool}, h: MNat.lt(U32.to_nat(n), Nat.mul(1n+P, 4n)), ef: {U32.is_eq(U32.and(n, 3), 3) == False{} : Bool}) -> MNat.lt(1n+U32.to_nat(n), Nat.mul(1n+P, 4n)):
  match b:
    case True{}:
      +x = {1n+U32.to_nat(n) : Nat}
      +M = Nat.mul(1n+P, 4n)
      +same = MNat.succ_inj(U32.to_nat(n), Nat.add(3n, Nat.mul(P, 4n)), MNat.eq_of_is_eq(x, M, eb))
      +three = mod.three(n, P, same)
      Empty.absurd(MNat.lt(x, M), false_true((%three : {False{} == U32.is_eq(_, 3) : Bool}; Equal.sym(Bool, U32.is_eq(U32.and(n, 3), 3), False{}, ef))))
    case False{}:
      +x = {1n+U32.to_nat(n) : Nat}
      +M = Nat.mul(1n+P, 4n)
      %Equal.sym(Bool, Nat.is_lt(x, M), Bool.and(Nat.is_le(x, M), Bool.not(Nat.is_eq(x, M))), MNat.lt_iff_le_and_ne(x, M)) : {_ == True{} : Bool}
      %Equal.sym(Bool, Nat.is_le(x, M), True{}, MNat.succ_le_of_lt(U32.to_nat(n), M, h)) : {Bool.and(_, Bool.not(Nat.is_eq(x, M))) == True{} : Bool}
      %Equal.sym(Bool, Nat.is_eq(x, M), False{}, eb) : {Bool.and(True{}, Bool.not(_)) == True{} : Bool}
      {==}

def notfull.bound(+n: U32, +P: Nat, h: MNat.lt(U32.to_nat(n), Nat.mul(1n+P, 4n)), ef: {U32.is_eq(U32.and(n, 3), 3) == False{} : Bool}, +fits: MNat.lt(1n+U32.to_nat(n), Lemmas.pow2(32n))) -> MNat.lt(U32.to_nat(U32.add(n, 1)), Nat.mul(1n+P, 4n)):
  %Equal.sym(Nat, U32.to_nat(U32.add(n, 1)), 1n+U32.to_nat(n), next.nat(n, fits)) : MNat.lt(_, Nat.mul(1n+P, 4n))
  notfull.of(Nat.is_eq(1n+U32.to_nat(n), Nat.mul(1n+P, 4n)), n, P, {==}, h, ef)

# The writer's tree, after the remaining bytes, gives target.
def Inv(+o: MW, -rest: String, -target: Tree.Tree<U32>, -total: Nat, -D: Nat) -> Type:
  match o:
    case MW{+t, +d, +cap, +n, +w}:
      Shape(d, t) & {cap == Bound.size(Bound.zeros(d)) : U32} & MNat.le(d, D) & {Nat.add(String.length(rest), U32.to_nat(n)) == total : Nat} & MNat.lt(U32.to_nat(n), Nat.mul(1n+Lemmas.pow2(d), 4n)) & {Packed.from.go(rest, embed(Nat.sub(D, d), t, d), n, w) == target : Tree.Tree<U32>}


def inv.make(+T: Tree.Tree<U32>, +d: Nat, +cap: U32, +n: U32, +w: U32, -rest: String, -target: Tree.Tree<U32>, -total: Nat, -D: Nat,
  hs: Shape(d, T), hc: {cap == Bound.size(Bound.zeros(d)) : U32}, hd: MNat.le(d, D), hn: {Nat.add(String.length(rest), U32.to_nat(n)) == total : Nat}, hb: MNat.lt(U32.to_nat(n), Nat.mul(1n+Lemmas.pow2(d), 4n)), he: {Packed.from.go(rest, embed(Nat.sub(D, d), T, d), n, w) == target : Tree.Tree<U32>}) -> Inv(MW{T, d, cap, n, w}, rest, target, total, D):
  (hs, hc, hd, hn, hb, he)

def fits.one(+L: Nat, +n: U32, +total: Nat, hn: {Nat.add(1n+L, U32.to_nat(n)) == total : Nat}, +fits: MNat.lt(total, Lemmas.pow2(32n))) -> MNat.lt(1n+U32.to_nat(n), Lemmas.pow2(32n)):
  +N = U32.to_nat(n)
  MNat.lt_of_le_of_lt(1n+N, total, Lemmas.pow2(32n),
    (%hn : MNat.le(1n+N, _)
     MNat.succ_le_succ(N, Nat.add(L, N), Packed.le_add_left(N, L))),
    fits)

def next.len(+L: Nat, +n: U32, +total: Nat, hn: {Nat.add(1n+L, U32.to_nat(n)) == total : Nat}, +f1: MNat.lt(1n+U32.to_nat(n), Lemmas.pow2(32n))) -> {Nat.add(L, U32.to_nat(U32.add(n, 1))) == total : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.add(n, 1)), 1n+U32.to_nat(n), next.nat(n, f1)) : {Nat.add(L, _) == total : Nat}
  %Equal.sym(Nat, Nat.add(L, 1n+U32.to_nat(n)), 1n+Nat.add(L, U32.to_nat(n)), MNat.add_succ(L, U32.to_nat(n))) : {_ == total : Nat}
  hn

def levels.of(+D: Nat, +d: Nat, +hd: MNat.le(d, D), +dmax: MNat.le(D, 30n)) -> Levels(Nat.sub(D, d), d):
  %Equal.sym(Nat, Nat.add(Nat.sub(D, d), d), D, MNat.sub_add_cancel(D, d, hd)) : MNat.lt(_, 31n)
  MNat.lt_succ_of_le(D, 30n, dmax)

def depth.small(+d: Nat, +D: Nat, +hd: MNat.le(d, D), +dmax: MNat.le(D, 30n)) -> MNat.lt(d, 32n):
  MNat.lt_of_le_of_lt(d, D, 32n, hd, MNat.lt_of_le_of_lt(D, 30n, 32n, dmax, {==}))

def cap.nat(+cap: U32, +d: Nat, hc: {cap == Bound.size(Bound.zeros(d)) : U32}, +hd: MNat.lt(d, 32n)) -> {U32.to_nat(cap) == Lemmas.pow2(d) : Nat}:
  %Equal.sym(U32, cap, Bound.size(Bound.zeros(d)), hc) : {U32.to_nat(_) == Lemmas.pow2(d) : Nat}
  Bound.zeros_size_nat(d, hd)

def w2(+w: U32, +c: U32) -> U32:
  U32.or(U32.shrn(w, 8n), U32.shln(c, 24n))

def step.plain.eq(+t: Tree.Tree<U32>, +d: Nat, +n: U32, +w: U32, +c: U32, +rest: String, -target: Tree.Tree<U32>, +q: Nat, byte: {U32.shln(LocalBytes.b8(c), 24n) == U32.shln(c, 24n) : U32}, ef: {U32.is_eq(U32.and(n, 3), 3) == False{} : Bool}, he: {Packed.from.go(SCon{Chr{c}, rest}, embed(q, t, d), n, w) == target : Tree.Tree<U32>}) ->
  {Packed.from.go(rest, embed(q, t, d), U32.add(n, 1), w2(w, c)) == target : Tree.Tree<U32>}:
  +E = embed(q, t, d)
  %byte : {Packed.from.go(rest, E, U32.add(n, 1), U32.or(U32.shrn(w, 8n), _)) == target : Tree.Tree<U32>}
  %ef : {Packed.from.go(rest, Packed.flush(_, E, U32.shrn(n, 2n), w2(w, LocalBytes.b8(c))), U32.add(n, 1), Bool.pick(U32, _, 0, w2(w, LocalBytes.b8(c)))) == target : Tree.Tree<U32>}
  he

def step.plain(+t: Tree.Tree<U32>, +d: Nat, +cap: U32, +n: U32, +w: U32, +c: U32, +rest: String, -target: Tree.Tree<U32>, +total: Nat, +D: Nat, +fits: MNat.lt(total, Lemmas.pow2(32n)), byte: {U32.shln(LocalBytes.b8(c), 24n) == U32.shln(c, 24n) : U32}, +ef: {U32.is_eq(U32.and(n, 3), 3) == False{} : Bool},
  h: Inv(MW{t, d, cap, n, w}, SCon{Chr{c}, rest}, target, total, D)) -> Inv(MW{t, d, cap, U32.add(n, 1), w2(w, c)}, rest, target, total, D):
  match h:
    case Tuple{hs, Tuple{hc, Tuple{hd, Tuple{+hn, Tuple{hb, he}}}}}:
      +f1 = fits.one(String.length(rest), n, total, hn, fits)
      (hs, hc, hd, next.len(String.length(rest), n, total, hn, f1), notfull.bound(n, Lemmas.pow2(d), hb, ef, f1),
        step.plain.eq(t, d, n, w, c, rest, target, Nat.sub(D, d), byte, ef, he))

def step.set.eq(+t: Tree.Tree<U32>, +d: Nat, +n: U32, +w: U32, +c: U32, +rest: String, -target: Tree.Tree<U32>, +q: Nat, h: Shape(d, t), +hl: Levels(q, d), +hk: MNat.lt(U32.to_nat(U32.shrn(n, 2n)), Lemmas.pow2(d)), byte: {U32.shln(LocalBytes.b8(c), 24n) == U32.shln(c, 24n) : U32}, ef: {U32.is_eq(U32.and(n, 3), 3) == True{} : Bool}, he: {Packed.from.go(SCon{Chr{c}, rest}, embed(q, t, d), n, w) == target : Tree.Tree<U32>}) ->
  {Packed.from.go(rest, embed(q, Packed.set(t, U32.shrn(n, 2n), w2(w, c)), d), U32.add(n, 1), 0) == target : Tree.Tree<U32>}:
  +E = embed(q, t, d)
  +k = U32.shrn(n, 2n)
  %byte : {Packed.from.go(rest, embed(q, Packed.set(t, k, U32.or(U32.shrn(w, 8n), _)), d), U32.add(n, 1), 0) == target : Tree.Tree<U32>}
  %set.embed(q, t, d, k, w2(w, LocalBytes.b8(c)), h, hl, hk) : {Packed.from.go(rest, _, U32.add(n, 1), 0) == target : Tree.Tree<U32>}
  %ef : {Packed.from.go(rest, Packed.flush(_, E, k, w2(w, LocalBytes.b8(c))), U32.add(n, 1), Bool.pick(U32, _, 0, w2(w, LocalBytes.b8(c)))) == target : Tree.Tree<U32>}
  he

def step.word.of(+t: Tree.Tree<U32>, +d: Nat, +cap: U32, +n: U32, +w: U32, +c: U32, +rest: String, -target: Tree.Tree<U32>, +total: Nat, +D: Nat, +dmax: MNat.le(D, 30n), +fits: MNat.lt(total, Lemmas.pow2(32n)), byte: {U32.shln(LocalBytes.b8(c), 24n) == U32.shln(c, 24n) : U32}, +ef: {U32.is_eq(U32.and(n, 3), 3) == True{} : Bool}, +eg: {U32.is_eq(U32.shrn(n, 2n), cap) == False{} : Bool},
  hs: Shape(d, t) & Shape(d, t), +hc: {cap == Bound.size(Bound.zeros(d)) : U32}, +hd: MNat.le(d, D), +hn: {Nat.add(1n+String.length(rest), U32.to_nat(n)) == total : Nat}, +hb: MNat.lt(U32.to_nat(n), Nat.mul(1n+Lemmas.pow2(d), 4n)), he: {Packed.from.go(SCon{Chr{c}, rest}, embed(Nat.sub(D, d), t, d), n, w) == target : Tree.Tree<U32>}) ->
  Inv(MW{Packed.set(t, U32.shrn(n, 2n), w2(w, c)), d, cap, U32.add(n, 1), 0}, rest, target, total, D):
  match hs:
    case Tuple{h1, h2}:
      +f1 : MNat.lt(1n+U32.to_nat(n), Lemmas.pow2(32n)) = fits.one(String.length(rest), n, total, hn, fits)
      +ep : {U32.to_nat(cap) == Lemmas.pow2(d) : Nat} = cap.nat(cap, d, hc, depth.small(d, D, hd, dmax))
      +klt : MNat.lt(U32.to_nat(U32.shrn(n, 2n)), Lemmas.pow2(d)) = lt.of.ne(U32.shrn(n, 2n), cap, Lemmas.pow2(d), ep, word.le(n, Lemmas.pow2(d), hb), eg)
      +bound : MNat.lt(U32.to_nat(U32.add(n, 1)), Nat.mul(1n+Lemmas.pow2(d), 4n)) = (
        %Equal.sym(Nat, U32.to_nat(U32.add(n, 1)), Nat.mul(1n+U32.to_nat(U32.shrn(n, 2n)), 4n), full.next(n, ef, f1)) : MNat.lt(_, Nat.mul(1n+Lemmas.pow2(d), 4n))
        lt.mul4(1n+U32.to_nat(U32.shrn(n, 2n)), Lemmas.pow2(d), MNat.succ_le_of_lt(U32.to_nat(U32.shrn(n, 2n)), Lemmas.pow2(d), klt)))
      c1 : Shape(d, Packed.set(t, U32.shrn(n, 2n), w2(w, c))) = Packed.set_shape(d, t, U32.shrn(n, 2n), w2(w, c), h1)
      +c4 : {Nat.add(String.length(rest), U32.to_nat(U32.add(n, 1))) == total : Nat} = next.len(String.length(rest), n, total, hn, f1)
      c6 : {Packed.from.go(rest, embed(Nat.sub(D, d), Packed.set(t, U32.shrn(n, 2n), w2(w, c)), d), U32.add(n, 1), 0) == target : Tree.Tree<U32>} = step.set.eq(t, d, n, w, c, rest, target, Nat.sub(D, d), h2, levels.of(D, d, hd, dmax), klt, byte, ef, he)
      inv.make(Packed.set(t, U32.shrn(n, 2n), w2(w, c)), d, cap, U32.add(n, 1), 0, rest, target, total, D, c1, hc, hd, c4, bound, c6)

def grow.room(+n: U32, +d: Nat, +D: Nat, +L: Nat, +total: Nat, +ef: {U32.is_eq(U32.and(n, 3), 3) == True{} : Bool}, +keq: {U32.to_nat(U32.shrn(n, 2n)) == Lemmas.pow2(d) : Nat}, +f1: MNat.lt(1n+U32.to_nat(n), Lemmas.pow2(32n)), +len: {Nat.add(L, U32.to_nat(U32.add(n, 1))) == total : Nat}, +room: MNat.le(total, Nat.mul(Lemmas.pow2(D), 4n))) -> MNat.lt(d, D):
  +P = Lemmas.pow2(d)
  +Q = Lemmas.pow2(D)
  +x = U32.to_nat(U32.add(n, 1))
  +below : MNat.le(x, total) = (%len : MNat.le(x, _); Packed.le_add_left(x, L))
  +ex : {x == Nat.mul(1n+P, 4n) : Nat} = (%keq : {x == Nat.mul(1n+_, 4n) : Nat}; full.next(n, ef, f1))
  +big : MNat.le(Nat.mul(1n+P, 4n), Nat.mul(Q, 4n)) = (%ex : MNat.le(_, Nat.mul(Q, 4n)); MNat.le_trans(x, total, Nat.mul(Q, 4n), below, room))
  pow2.lt.inv(d, D, MNat.lt_of_mul_lt_mul_right(P, Q, 4n, MNat.lt_of_lt_of_le(Nat.mul(P, 4n), Nat.mul(1n+P, 4n), Nat.mul(Q, 4n), lt.plus4(Nat.mul(P, 4n)), big)))

def succ.le.double(+d: Nat) -> MNat.le(1n+Lemmas.pow2(d), Lemmas.pow2(1n+d)):
  +P = Lemmas.pow2(d)
  %Equal.sym(Nat, Nat.double(P), Nat.add(P, P), MNat.double_eq_add(P)) : MNat.le(1n+P, _)
  MNat.add_le_add_right(1n, P, P, pow2.pos(d))

def lt.add.pos(+x: Nat, +r: Nat, h: MNat.lt(0n, r)) -> MNat.lt(x, Nat.add(x, r)):
  match r:
    case 0n:
      Empty.absurd(MNat.lt(x, Nat.add(x, 0n)), MNat.lt_irrefl(0n)(h))
    case 1n+ +p:
      %Equal.sym(Nat, Nat.add(x, 1n+p), 1n+Nat.add(x, p), MNat.add_succ(x, p)) : MNat.lt(x, _)
      MNat.lt_succ_of_le(x, Nat.add(x, p), MNat.le_add_right(x, p))

# Keeps 2^32 behind a variable while 0 + a reduces (bendlang/bend#1071).
def zero.lt(+a: Nat, +b: Nat, h: MNat.lt(a, b)) -> MNat.lt(Nat.add(U32.to_nat(0), a), b):
  h

def mul4.fits(+x: Nat, +P: Nat, +big: Nat, ex: {x == P : Nat}, h: MNat.lt(Nat.mul(P, 4n), big)) -> MNat.lt(Nat.mul(x, U32.to_nat(4)), big):
  %Equal.sym(Nat, x, P, ex) : MNat.lt(Nat.mul(_, 4n), big)
  h

# 2^d words of 4 bytes fit a U32 count below depth 30.
def four.fits(+d: Nat, hd: MNat.le(1n+d, 30n)) -> MNat.lt(Nat.mul(Lemmas.pow2(d), 4n), Lemmas.pow2(32n)):
  +P = Lemmas.pow2(2n+d)
  +pos : MNat.lt(0n, P) = MNat.lt_of_succ_le(0n, P, pow2.pos(2n+d))
  +dbl : MNat.lt(P, Lemmas.pow2(3n+d)) = (%Equal.sym(Nat, Nat.double(P), Nat.add(P, P), MNat.double_eq_add(P)) : MNat.lt(P, _); lt.add.pos(P, P, pos))
  %Equal.sym(Nat, Nat.mul(Lemmas.pow2(d), 4n), P, Packed.pow2_four(d)) : MNat.lt(_, Lemmas.pow2(32n))
  MNat.lt_of_lt_of_le(P, Lemmas.pow2(3n+d), Lemmas.pow2(32n), dbl, pow2.le(3n+d, 32n, hd))

# The grown buffer copies the 2^d words of t into 2^(d+1) zero words: t, then zeros.
def grow.copy(+t: Tree.Tree<U32>, +d: Nat, +cap: U32, sh: BM.Shape3(d, t), +hc: {cap == Bound.size(Bound.zeros(d)) : U32}, +hd: MNat.le(1n+d, 30n)) ->
  {Tree.Node{t, Packed.fresh(d)} == Packed.copy(U32.mul(cap, 4), t, Packed.fresh(1n+d), 0, 0) : Tree.Tree<U32>}:
  match sh:
    case Tuple{s1, Tuple{s2, s3}}:
      +m = U32.mul(cap, 4)
      +N = {Tree.Node{t, Packed.fresh(d)} : Tree.Tree<U32>}
      +C = Packed.copy(m, t, Packed.fresh(1n+d), 0, 0)
      +B = BM.bytes_of(t)
      +F = BM.bytes_of(Packed.fresh(d))
      +Q = Nat.mul(Lemmas.pow2(d), 4n)
      +hd1 : MNat.lt(1n+d, 31n) = MNat.lt_succ_of_le(1n+d, 30n, hd)
      +hd0 : MNat.lt(d, 31n) = MNat.lt_of_lt_of_le(d, 1n+d, 31n, MNat.lt_succ_self(d), MNat.le_of_lt(1n+d, 31n, hd1))
      +ep : {U32.to_nat(cap) == Lemmas.pow2(d) : Nat} = cap.nat(cap, d, hc, MNat.lt_of_lt_of_le(d, 31n, 32n, hd0, {==}))
      +hm : MNat.lt(Nat.mul(U32.to_nat(cap), U32.to_nat(4)), Lemmas.pow2(32n)) = mul4.fits(U32.to_nat(cap), Lemmas.pow2(d), Lemmas.pow2(32n), ep, four.fits(d, hd))
      +em : {U32.to_nat(m) == Q : Nat} = Equal.trans(Nat, U32.to_nat(m), Nat.mul(U32.to_nat(cap), U32.to_nat(4)), Q, Lemmas.u32_mul_nat(cap, 4, hm), Equal.cong(Nat, Nat, x => Nat.mul(x, 4n), U32.to_nat(cap), Lemmas.pow2(d), ep))
      +lb : {String.length(B) == Q : Nat} = BM.len_bytes(d, t, s1)
      +lf : {String.length(F) == Q : Nat} = BM.len_bytes(d, Packed.fresh(d), Packed.fresh_shape(d))
      +cs : MNat.le(Nat.add(U32.to_nat(0), U32.to_nat(m)), Q) = (%Equal.sym(Nat, U32.to_nat(m), Q, em) : MNat.le(_, Q); MNat.le_refl(Q))
      +cd : MNat.le(Nat.add(U32.to_nat(0), U32.to_nat(m)), Nat.mul(Lemmas.pow2(1n+d), 4n)) = MNat.le_trans(U32.to_nat(m), Q, Nat.mul(Lemmas.pow2(1n+d), 4n), cs, MNat.mul_le_mul_right(Lemmas.pow2(d), Lemmas.pow2(1n+d), 4n, pow2.le(d, 1n+d, MNat.le_succ(d))))
      +us : MNat.lt(Nat.add(U32.to_nat(0), U32.to_nat(m)), Lemmas.pow2(32n)) = zero.lt(U32.to_nat(m), Lemmas.pow2(32n), Lemmas.u32_to_nat_lt(m))
      +X = BM.take_s(U32.to_nat(m), B)
      +cm : {BM.bytes_of(C) == X ++ Lane.drop_s(String.length(X), F ++ F) : String} = Copy.copy_model(m, d, 1n+d, t, Packed.fresh(1n+d), 0, 0, s2, Packed.fresh_shape(1n+d), hd0, hd1, cs, cd, Lemmas.pow2(32n), MNat.le_refl(Lemmas.pow2(32n)), us, us)
      +tb : {BM.take_s(String.length(B), B) == B : String} = (%Packed.append_nil(B) : {BM.take_s(String.length(B), _) == B : String}; BM.take_append_len(B, SNil{}))
      +ex : {B == X : String} = Equal.sym(String, X, B, (%Equal.trans(Nat, String.length(B), Q, U32.to_nat(m), lb, Equal.sym(Nat, U32.to_nat(m), Q, em)) : {BM.take_s(_, B) == B : String}; tb))
      +elen : {String.length(F) == String.length(B) : Nat} = Equal.trans(Nat, String.length(F), Q, String.length(B), lf, Equal.sym(Nat, String.length(B), Q, lb))
      +rest : {X ++ Lane.drop_s(String.length(X), F ++ F) == B ++ F : String} = (
        %ex : {_ ++ Lane.drop_s(String.length(_), F ++ F) == B ++ F : String}
        %elen : {B ++ Lane.drop_s(_, F ++ F) == B ++ F : String}
        Equal.cong(String, String, y => B ++ y, Lane.drop_s(String.length(F), F ++ F), F, BM.drop_append_len(F, F)))
      +eb : {BM.bytes_of(C) == BM.bytes_of(N) : String} = Equal.trans(String, BM.bytes_of(C), X ++ Lane.drop_s(String.length(X), F ++ F), B ++ F, cm, rest)
      BM.ext(1n+d, N, C, BM.triple(1n+d, N, shape.node(d, t, s3)), BM.triple(1n+d, C, Packed.copy_shape(1n+d, m, t, Packed.fresh(1n+d), 0, 0, Packed.fresh_shape(1n+d))), Equal.sym(String, BM.bytes_of(C), BM.bytes_of(N), eb))

def embed.step(+q: Nat, +t: Tree.Tree<U32>, +d: Nat, +D: Nat, e: {Nat.sub(D, d) == 1n+q : Nat}) -> {embed(Nat.sub(D, d), t, d) == embed(1n+q, t, d) : Tree.Tree<U32>}:
  Equal.cong(Nat, Tree.Tree<U32>, x => embed(x, t, d), Nat.sub(D, d), 1n+q, e)

def step.grow.eq(+t: Tree.Tree<U32>, +d: Nat, +n: U32, +w: U32, +c: U32, +rest: String, -target: Tree.Tree<U32>, +D: Nat, +q: Nat, h: Shape(1n+d, Tree.Node{t, Packed.fresh(d)}), +hl: Levels(q, 1n+d), +hk: MNat.lt(U32.to_nat(U32.shrn(n, 2n)), Lemmas.pow2(1n+d)), es: {Nat.sub(D, d) == 1n+q : Nat}, byte: {U32.shln(LocalBytes.b8(c), 24n) == U32.shln(c, 24n) : U32}, ef: {U32.is_eq(U32.and(n, 3), 3) == True{} : Bool}, he: {Packed.from.go(SCon{Chr{c}, rest}, embed(Nat.sub(D, d), t, d), n, w) == target : Tree.Tree<U32>}) ->
  {Packed.from.go(rest, embed(q, Packed.set(Tree.Node{t, Packed.fresh(d)}, U32.shrn(n, 2n), w2(w, c)), 1n+d), U32.add(n, 1), 0) == target : Tree.Tree<U32>}:
  +N = {Tree.Node{t, Packed.fresh(d)} : Tree.Tree<U32>}
  +E = embed(Nat.sub(D, d), t, d)
  +k = U32.shrn(n, 2n)
  %byte : {Packed.from.go(rest, embed(q, Packed.set(N, k, U32.or(U32.shrn(w, 8n), _)), 1n+d), U32.add(n, 1), 0) == target : Tree.Tree<U32>}
  %set.embed(q, N, 1n+d, k, w2(w, LocalBytes.b8(c)), h, hl, hk) : {Packed.from.go(rest, _, U32.add(n, 1), 0) == target : Tree.Tree<U32>}
  %embed.step(q, t, d, D, es) : {Packed.from.go(rest, Packed.set(_, k, w2(w, LocalBytes.b8(c))), U32.add(n, 1), 0) == target : Tree.Tree<U32>}
  %ef : {Packed.from.go(rest, Packed.flush(_, E, k, w2(w, LocalBytes.b8(c))), U32.add(n, 1), Bool.pick(U32, _, 0, w2(w, LocalBytes.b8(c)))) == target : Tree.Tree<U32>}
  he

def step.grow.of(+t: Tree.Tree<U32>, +d: Nat, +cap: U32, +n: U32, +w: U32, +c: U32, +rest: String, -target: Tree.Tree<U32>, +total: Nat, +D: Nat, +room: MNat.le(total, Nat.mul(Lemmas.pow2(D), 4n)), +dmax: MNat.le(D, 30n), +fits: MNat.lt(total, Lemmas.pow2(32n)), byte: {U32.shln(LocalBytes.b8(c), 24n) == U32.shln(c, 24n) : U32}, +ef: {U32.is_eq(U32.and(n, 3), 3) == True{} : Bool}, +eg: {U32.is_eq(U32.shrn(n, 2n), cap) == True{} : Bool},
  hs: Shape(1n+d, Tree.Node{t, Packed.fresh(d)}) & Shape(1n+d, Tree.Node{t, Packed.fresh(d)}), +hc: {cap == Bound.size(Bound.zeros(d)) : U32}, +hd: MNat.le(d, D), +hn: {Nat.add(1n+String.length(rest), U32.to_nat(n)) == total : Nat}, he: {Packed.from.go(SCon{Chr{c}, rest}, embed(Nat.sub(D, d), t, d), n, w) == target : Tree.Tree<U32>}, sh3: BM.Shape3(d, t)) ->
  Inv(MW{Packed.set(mroom(True{}, t, d, cap), U32.shrn(n, 2n), w2(w, c)), 1n+d, U32.shl(cap), U32.add(n, 1), 0}, rest, target, total, D):
  match hs:
    case Tuple{hs1, hs2}:
    +N = {Tree.Node{t, Packed.fresh(d)} : Tree.Tree<U32>}
    +k = U32.shrn(n, 2n)
    +P = Lemmas.pow2(d)
    +f1 = fits.one(String.length(rest), n, total, hn, fits)
    +len = next.len(String.length(rest), n, total, hn, f1)
    +ep = cap.nat(cap, d, hc, depth.small(d, D, hd, dmax))
    +keq : {U32.to_nat(k) == P : Nat} = (%Equal.sym(U32, k, cap, Packed.u32_eq_true(k, cap, eg)) : {U32.to_nat(_) == P : Nat}; ep)
    +dlt = grow.room(n, d, D, String.length(rest), total, ef, keq, f1, len, room)
    +hd1 = MNat.succ_le_of_lt(d, D, dlt)
    +grow = succ.le.double(d)
    +klt : MNat.lt(U32.to_nat(k), Lemmas.pow2(1n+d)) = (%Equal.sym(Nat, U32.to_nat(k), P, keq) : MNat.lt(_, Lemmas.pow2(1n+d)); MNat.lt_of_lt_of_le(P, 1n+P, Lemmas.pow2(1n+d), MNat.lt_succ_self(P), grow))
    +bound : MNat.lt(U32.to_nat(U32.add(n, 1)), Nat.mul(1n+Lemmas.pow2(1n+d), 4n)) = (
      %Equal.sym(Nat, U32.to_nat(U32.add(n, 1)), Nat.mul(1n+U32.to_nat(k), 4n), full.next(n, ef, f1)) : MNat.lt(_, Nat.mul(1n+Lemmas.pow2(1n+d), 4n))
      %Equal.sym(Nat, U32.to_nat(k), P, keq) : MNat.lt(Nat.mul(1n+_, 4n), Nat.mul(1n+Lemmas.pow2(1n+d), 4n))
      lt.mul4(1n+P, Lemmas.pow2(1n+d), grow))
    %grow.copy(t, d, cap, sh3, hc, MNat.le_trans(1n+d, D, 30n, hd1, dmax)) : Inv(MW{Packed.set(_, k, w2(w, c)), 1n+d, U32.shl(cap), U32.add(n, 1), 0}, rest, target, total, D)
    inv.make(Packed.set(N, k, w2(w, c)), 1n+d, U32.shl(cap), U32.add(n, 1), 0, rest, target, total, D, Packed.set_shape(1n+d, N, k, w2(w, c), hs1), Equal.cong(U32, U32, x => U32.shl(x), cap, Bound.size(Bound.zeros(d)), hc), hd1, len, bound,
      step.grow.eq(t, d, n, w, c, rest, target, D, Nat.sub(D, 1n+d), hs2, levels.of(D, 1n+d, hd1, dmax), klt, sub.step(D, d, dlt), byte, ef, he))

def step.grow.split(+t: Tree.Tree<U32>, +d: Nat, +cap: U32, +n: U32, +w: U32, +c: U32, +rest: String, -target: Tree.Tree<U32>, +total: Nat, +D: Nat, +room: MNat.le(total, Nat.mul(Lemmas.pow2(D), 4n)), +dmax: MNat.le(D, 30n), +fits: MNat.lt(total, Lemmas.pow2(32n)), byte: {U32.shln(LocalBytes.b8(c), 24n) == U32.shln(c, 24n) : U32}, +ef: {U32.is_eq(U32.and(n, 3), 3) == True{} : Bool}, +eg: {U32.is_eq(U32.shrn(n, 2n), cap) == True{} : Bool},
  hp: Shape(d, t) & Shape(d, t), +hc: {cap == Bound.size(Bound.zeros(d)) : U32}, +hd: MNat.le(d, D), +hn: {Nat.add(1n+String.length(rest), U32.to_nat(n)) == total : Nat}, he: {Packed.from.go(SCon{Chr{c}, rest}, embed(Nat.sub(D, d), t, d), n, w) == target : Tree.Tree<U32>}) ->
  Inv(MW{Packed.set(mroom(True{}, t, d, cap), U32.shrn(n, 2n), w2(w, c)), 1n+d, U32.shl(cap), U32.add(n, 1), 0}, rest, target, total, D):
  match hp:
    case Tuple{a, b}:
      step.grow.of(t, d, cap, n, w, c, rest, target, total, D, room, dmax, fits, byte, ef, eg,
        Bound.shape_copy(1n+d, Packed.as_bits(Tree.Node{t, Packed.fresh(d)}), shape.node(d, t, a)), hc, hd, hn, he, BM.triple(d, t, b))

def step.full(g: Bool, +t: Tree.Tree<U32>, +d: Nat, +cap: U32, +n: U32, +w: U32, +c: U32, +rest: String, -target: Tree.Tree<U32>, +total: Nat, +D: Nat, +room: MNat.le(total, Nat.mul(Lemmas.pow2(D), 4n)), +dmax: MNat.le(D, 30n), +fits: MNat.lt(total, Lemmas.pow2(32n)), byte: {U32.shln(LocalBytes.b8(c), 24n) == U32.shln(c, 24n) : U32}, +ef: {U32.is_eq(U32.and(n, 3), 3) == True{} : Bool}, +eg: {U32.is_eq(U32.shrn(n, 2n), cap) == g : Bool},
  h: Inv(MW{t, d, cap, n, w}, SCon{Chr{c}, rest}, target, total, D)) ->
  Inv(MW{Packed.set(mroom(g, t, d, cap), U32.shrn(n, 2n), w2(w, c)), Bool.pick(Nat, g, 1n+d, d), Bool.pick(U32, g, U32.shl(cap), cap), U32.add(n, 1), 0}, rest, target, total, D):
  match g:
    case True{}:
      match h:
        case Tuple{hs, Tuple{+hc, Tuple{+hd, Tuple{+hn, Tuple{hb, he}}}}}:
          step.grow.split(t, d, cap, n, w, c, rest, target, total, D, room, dmax, fits, byte, ef, eg,
            Bound.shape_copy(d, Packed.as_bits(t), hs), hc, hd, hn, he)
    case False{}:
      match h:
        case Tuple{hs, Tuple{+hc, Tuple{+hd, Tuple{+hn, Tuple{+hb, he}}}}}:
          step.word.of(t, d, cap, n, w, c, rest, target, total, D, dmax, fits, byte, ef, eg,
            Bound.shape_copy(d, Packed.as_bits(t), hs), hc, hd, hn, hb, he)

def step.of(full: Bool, +t: Tree.Tree<U32>, +d: Nat, +cap: U32, +n: U32, +w: U32, +c: U32, +rest: String, -target: Tree.Tree<U32>, +total: Nat, +D: Nat, +room: MNat.le(total, Nat.mul(Lemmas.pow2(D), 4n)), +dmax: MNat.le(D, 30n), +fits: MNat.lt(total, Lemmas.pow2(32n)), byte: {U32.shln(LocalBytes.b8(c), 24n) == U32.shln(c, 24n) : U32}, +ef: {U32.is_eq(U32.and(n, 3), 3) == full : Bool},
  h: Inv(MW{t, d, cap, n, w}, SCon{Chr{c}, rest}, target, total, D)) -> Inv(mstore(full, t, d, cap, n, w2(w, c)), rest, target, total, D):
  match full:
    case True{}:
      step.full(U32.is_eq(U32.shrn(n, 2n), cap), t, d, cap, n, w, c, rest, target, total, D, room, dmax, fits, byte, ef, {==}, h)
    case False{}:
      step.plain(t, d, cap, n, w, c, rest, target, total, D, fits, byte, ef, h)

def step(+o: MW, +c: U32, +rest: String, -target: Tree.Tree<U32>, +total: Nat, +D: Nat, +room: MNat.le(total, Nat.mul(Lemmas.pow2(D), 4n)), +dmax: MNat.le(D, 30n), +fits: MNat.lt(total, Lemmas.pow2(32n)), byte: {U32.shln(LocalBytes.b8(c), 24n) == U32.shln(c, 24n) : U32},
  h: Inv(o, SCon{Chr{c}, rest}, target, total, D)) -> Inv(mput(o, c), rest, target, total, D):
  match o:
    case MW{+t, +d, +cap, +n, +w}:
      step.of(U32.is_eq(U32.and(n, 3), 3), t, d, cap, n, w, c, rest, target, total, D, room, dmax, fits, byte, {==}, h)

def not.true(b: Bool, e: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, false_true(e))
    case False{}:
      {==}

def pos.nat(+x: Nat, e: {Nat.is_eq(x, 0n) == False{} : Bool}) -> MNat.lt(0n, x):
  match x:
    case 0n:
      Empty.absurd(MNat.lt(0n, 0n), false_true(Equal.sym(Bool, True{}, False{}, e)))
    case 1n+p:
      {==}

def nz.pos(+r: U32, e: {U32.is_ne(r, 0) == True{} : Bool}) -> MNat.lt(0n, U32.to_nat(r)):
  +z : {U32.is_eq(r, 0) == False{} : Bool} = not.true(U32.is_eq(r, 0), e)
  pos.nat(U32.to_nat(r), (%Lemmas.u32_is_eq_nat(r, 0) : {_ == False{} : Bool}; z))

def done.room(+n: U32, +d: Nat, +D: Nat, +total: Nat, nz: {U32.is_ne(U32.and(n, 3), 0) == True{} : Bool}, +keq: {U32.to_nat(U32.shrn(n, 2n)) == Lemmas.pow2(d) : Nat}, hn: {U32.to_nat(n) == total : Nat}, room: MNat.le(total, Nat.mul(Lemmas.pow2(D), 4n))) -> MNat.lt(d, D):
  +P = Lemmas.pow2(d)
  +Q = Lemmas.pow2(D)
  +k4 = Nat.mul(U32.to_nat(U32.shrn(n, 2n)), 4n)
  +past : MNat.lt(k4, U32.to_nat(n)) = (
    %Equal.sym(Nat, U32.to_nat(n), Nat.add(k4, U32.to_nat(U32.and(n, 3))), Equal.sym(Nat, Nat.add(k4, U32.to_nat(U32.and(n, 3))), U32.to_nat(n), Packed.index_nat(n))) : MNat.lt(k4, _)
    lt.add.pos(k4, U32.to_nat(U32.and(n, 3)), nz.pos(U32.and(n, 3), nz)))
  +fit : MNat.le(U32.to_nat(n), Nat.mul(Q, 4n)) = (%Equal.sym(Nat, U32.to_nat(n), total, hn) : MNat.le(_, Nat.mul(Q, 4n)); room)
  +less : MNat.lt(Nat.mul(P, 4n), Nat.mul(Q, 4n)) = (%keq : MNat.lt(Nat.mul(_, 4n), Nat.mul(Q, 4n)); MNat.lt_of_lt_of_le(k4, U32.to_nat(n), Nat.mul(Q, 4n), past, fit))
  pow2.lt.inv(d, D, MNat.lt_of_mul_lt_mul_right(P, Q, 4n, less))

def bytes.of(-a: Array<U32>, -b: Array<U32>, +n: U32, e: {a == b : Array<U32>}) -> {Bytes.Bytes{n, a} == Bytes.Bytes{n, b} : Bytes.Bytes}:
  Equal.cong(Array<U32>, Bytes.Bytes, x => Bytes.Bytes{n, x}, a, b, e)

def done.form(+nz: Bool, +g: Bool, +t: Tree.Tree<U32>, +d: Nat, +cap: U32, +k: U32, +sh: U32, +D: Nat, +n: U32) -> Bytes.Bytes:
  +top = Bool.pick(Nat, Bool.and(nz, g), 1n+d, d)
  Bytes.Bytes{n, Cbor.w.pad(Nat.sub(D, top), Bytes.flush(nz, Cbor.w.room(Bool.and(nz, g), Tree.reify(U32, t), d, cap), k, sh), top)}

def done.word(+t: Tree.Tree<U32>, +d: Nat, +k: U32, +sh: U32, +q: Nat, +n: U32, h: Shape(d, t), +hl: Levels(q, d), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d))) ->
  {Cbor.w.pad(q, Array.set(U32, Tree.reify(U32, t), k, sh), d) == Tree.reify(U32, Packed.set(embed(q, t, d), k, sh)) : Array<U32>}:
  %Packed.set_bridge(t, k, sh) : {Cbor.w.pad(q, _, d) == Tree.reify(U32, Packed.set(embed(q, t, d), k, sh)) : Array<U32>}
  %Equal.sym(Tree.Tree<U32>, Packed.set(embed(q, t, d), k, sh), embed(q, Packed.set(t, k, sh), d), set.embed(q, t, d, k, sh, h, hl, hk)) : {Cbor.w.pad(q, Tree.reify(U32, Packed.set(t, k, sh)), d) == Tree.reify(U32, _) : Array<U32>}
  pad.bridge(q, Packed.set(t, k, sh), d)

def done.grow(+t: Tree.Tree<U32>, +d: Nat, +cap: U32, +k: U32, +sh: U32, +D: Nat, +q: Nat, +n: U32, h: Shape(1n+d, Tree.Node{t, Packed.fresh(d)}), +hl: Levels(q, 1n+d), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(1n+d)), es: {Nat.sub(D, d) == 1n+q : Nat},
  er: {Tree.Node{t, Packed.fresh(d)} == Packed.copy(U32.mul(cap, 4), t, Packed.fresh(1n+d), 0, 0) : Tree.Tree<U32>}) ->
  {Cbor.w.pad(q, Array.set(U32, Cbor.w.room(True{}, Tree.reify(U32, t), d, cap), k, sh), 1n+d) == Tree.reify(U32, Packed.set(embed(Nat.sub(D, d), t, d), k, sh)) : Array<U32>}:
  +N = {Tree.Node{t, Packed.fresh(d)} : Tree.Tree<U32>}
  -R = Cbor.w.room(True{}, Tree.reify(U32, t), d, cap)
  +eroom : {Tree.reify(U32, N) == R : Array<U32>} = Equal.trans(Array<U32>, Tree.reify(U32, N), Tree.reify(U32, mroom(True{}, t, d, cap)), R,
    Equal.cong(Tree.Tree<U32>, Array<U32>, x => Tree.reify(U32, x), N, mroom(True{}, t, d, cap), er), room.bridge(True{}, t, d, cap))
  %store.set(N, R, k, sh, eroom) : {Cbor.w.pad(q, _, 1n+d) == Tree.reify(U32, Packed.set(embed(Nat.sub(D, d), t, d), k, sh)) : Array<U32>}
  %Equal.sym(Tree.Tree<U32>, embed(Nat.sub(D, d), t, d), embed(1n+q, t, d), embed.step(q, t, d, D, es)) : {Cbor.w.pad(q, Tree.reify(U32, Packed.set(N, k, sh)), 1n+d) == Tree.reify(U32, Packed.set(_, k, sh)) : Array<U32>}
  %Equal.sym(Tree.Tree<U32>, Packed.set(embed(q, N, 1n+d), k, sh), embed(q, Packed.set(N, k, sh), 1n+d), set.embed(q, N, 1n+d, k, sh, h, hl, hk)) : {Cbor.w.pad(q, Tree.reify(U32, Packed.set(N, k, sh)), 1n+d) == Tree.reify(U32, _) : Array<U32>}
  pad.bridge(q, Packed.set(N, k, sh), 1n+d)

def done.grow.split(+t: Tree.Tree<U32>, +d: Nat, +cap: U32, +k: U32, +sh: U32, +D: Nat, +q: Nat, +n: U32, hp: Shape(d, t) & Shape(d, t), +hl: Levels(q, 1n+d), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(1n+d)), es: {Nat.sub(D, d) == 1n+q : Nat},
  +hc: {cap == Bound.size(Bound.zeros(d)) : U32}, +hd: MNat.le(1n+d, 30n)) ->
  {Cbor.w.pad(q, Array.set(U32, Cbor.w.room(True{}, Tree.reify(U32, t), d, cap), k, sh), 1n+d) == Tree.reify(U32, Packed.set(embed(Nat.sub(D, d), t, d), k, sh)) : Array<U32>}:
  match hp:
    case Tuple{a, b}:
      done.grow(t, d, cap, k, sh, D, q, n, shape.node(d, t, a), hl, hk, es, grow.copy(t, d, cap, BM.triple(d, t, b), hc, hd))

def done.of(nz: Bool, g: Bool, +t: Tree.Tree<U32>, +d: Nat, +cap: U32, +n: U32, +sh: U32, -target: Tree.Tree<U32>, +total: Nat, +D: Nat, +room: MNat.le(total, Nat.mul(Lemmas.pow2(D), 4n)), +dmax: MNat.le(D, 30n),
  +enz: {U32.is_ne(U32.and(n, 3), 0) == nz : Bool}, +eg: {U32.is_eq(U32.shrn(n, 2n), cap) == g : Bool},
  hs: Shape(d, t), +hc: {cap == Bound.size(Bound.zeros(d)) : U32}, +hd: MNat.le(d, D), +hn: {U32.to_nat(n) == total : Nat}, +hb: MNat.lt(U32.to_nat(n), Nat.mul(1n+Lemmas.pow2(d), 4n)),
  he: {Packed.flush(nz, embed(Nat.sub(D, d), t, d), U32.shrn(n, 2n), sh) == target : Tree.Tree<U32>}) ->
  {done.form(nz, g, t, d, cap, U32.shrn(n, 2n), sh, D, n) == Bytes.Bytes{n, Tree.reify(U32, target)} : Bytes.Bytes}:
  match nz g:
    case False{} _:
      %he : {done.form(False{}, g, t, d, cap, U32.shrn(n, 2n), sh, D, n) == Bytes.Bytes{n, Tree.reify(U32, _)} : Bytes.Bytes}
      bytes.of(Cbor.w.pad(Nat.sub(D, d), Tree.reify(U32, t), d), Tree.reify(U32, embed(Nat.sub(D, d), t, d)), n, pad.bridge(Nat.sub(D, d), t, d))
    case True{} False{}:
      +k = U32.shrn(n, 2n)
      +ep = cap.nat(cap, d, hc, depth.small(d, D, hd, dmax))
      +klt = lt.of.ne(k, cap, Lemmas.pow2(d), ep, word.le(n, Lemmas.pow2(d), hb), eg)
      %he : {done.form(True{}, False{}, t, d, cap, k, sh, D, n) == Bytes.Bytes{n, Tree.reify(U32, _)} : Bytes.Bytes}
      bytes.of(Cbor.w.pad(Nat.sub(D, d), Array.set(U32, Tree.reify(U32, t), k, sh), d), Tree.reify(U32, Packed.set(embed(Nat.sub(D, d), t, d), k, sh)), n,
        done.word(t, d, k, sh, Nat.sub(D, d), n, hs, levels.of(D, d, hd, dmax), klt))
    case True{} True{}:
      +k = U32.shrn(n, 2n)
      +P = Lemmas.pow2(d)
      +ep = cap.nat(cap, d, hc, depth.small(d, D, hd, dmax))
      +keq : {U32.to_nat(k) == P : Nat} = (%Equal.sym(U32, k, cap, Packed.u32_eq_true(k, cap, eg)) : {U32.to_nat(_) == P : Nat}; ep)
      +dlt = done.room(n, d, D, total, enz, keq, hn, room)
      +hd1 = MNat.succ_le_of_lt(d, D, dlt)
      +klt : MNat.lt(U32.to_nat(k), Lemmas.pow2(1n+d)) = (%Equal.sym(Nat, U32.to_nat(k), P, keq) : MNat.lt(_, Lemmas.pow2(1n+d)); MNat.lt_of_lt_of_le(P, 1n+P, Lemmas.pow2(1n+d), MNat.lt_succ_self(P), succ.le.double(d)))
      %he : {done.form(True{}, True{}, t, d, cap, k, sh, D, n) == Bytes.Bytes{n, Tree.reify(U32, _)} : Bytes.Bytes}
      bytes.of(Cbor.w.pad(Nat.sub(D, 1n+d), Array.set(U32, Cbor.w.room(True{}, Tree.reify(U32, t), d, cap), k, sh), 1n+d), Tree.reify(U32, Packed.set(embed(Nat.sub(D, d), t, d), k, sh)), n,
        done.grow.split(t, d, cap, k, sh, D, Nat.sub(D, 1n+d), n, Bound.shape_copy(d, Packed.as_bits(t), hs), levels.of(D, 1n+d, hd1, dmax), klt, sub.step(D, d, dlt), hc, MNat.le_trans(1n+d, D, 30n, hd1, dmax)))

def mw.done(+t: Tree.Tree<U32>, +d: Nat, +cap: U32, +n: U32, +w: U32) -> {Cbor.w.done(real(MW{t, d, cap, n, w})) == done.form(U32.is_ne(U32.and(n, 3), 0), U32.is_eq(U32.shrn(n, 2n), cap), t, d, cap, U32.shrn(n, 2n), U32.shrn(w, U32.to_nat(U32.mul(U32.and(U32.sub(4, U32.and(n, 3)), 3), 8))), Bytes.depth(Bytes.words(n)), n) : Bytes.Bytes}:
  {==}

def done.at(+t: Tree.Tree<U32>, +d: Nat, +cap: U32, +n: U32, +w: U32, +cnt: U32, -target: Tree.Tree<U32>, +total: Nat, +D: Nat, +room: MNat.le(total, Nat.mul(Lemmas.pow2(D), 4n)), +dmax: MNat.le(D, 30n), +ecnt: {U32.to_nat(cnt) == total : Nat}, +edep: {Bytes.depth(Bytes.words(cnt)) == D : Nat},
  h: Inv(MW{t, d, cap, n, w}, SNil{}, target, total, D)) -> {Cbor.w.done(real(MW{t, d, cap, n, w})) == Bytes.Bytes{cnt, Tree.reify(U32, target)} : Bytes.Bytes}:
  match h:
    case Tuple{hs, Tuple{+hc, Tuple{+hd, Tuple{+hn, Tuple{+hb, he}}}}}:
      +sh = U32.shrn(w, U32.to_nat(U32.mul(U32.and(U32.sub(4, U32.and(n, 3)), 3), 8)))
      +same : {n == cnt : U32} = Lemmas.u32_to_nat_inj(n, cnt, Equal.trans(Nat, U32.to_nat(n), total, U32.to_nat(cnt), hn, Equal.sym(Nat, U32.to_nat(cnt), total, ecnt)))
      +edn : {Bytes.depth(Bytes.words(n)) == D : Nat} = Equal.trans(Nat, Bytes.depth(Bytes.words(n)), Bytes.depth(Bytes.words(cnt)), D, Equal.cong(U32, Nat, x => Bytes.depth(Bytes.words(x)), n, cnt, same), edep)
      %same : {Cbor.w.done(real(MW{t, d, cap, n, w})) == Bytes.Bytes{_, Tree.reify(U32, target)} : Bytes.Bytes}
      %mw.done(t, d, cap, n, w) : {_ == Bytes.Bytes{n, Tree.reify(U32, target)} : Bytes.Bytes}
      %Equal.sym(Nat, Bytes.depth(Bytes.words(n)), D, edn) : {done.form(U32.is_ne(U32.and(n, 3), 0), U32.is_eq(U32.shrn(n, 2n), cap), t, d, cap, U32.shrn(n, 2n), sh, _, n) == Bytes.Bytes{n, Tree.reify(U32, target)} : Bytes.Bytes}
      done.of(U32.is_ne(U32.and(n, 3), 0), U32.is_eq(U32.shrn(n, 2n), cap), t, d, cap, n, sh, target, total, D, room, dmax, {==}, {==}, hs, hc, hd, hn, hb, he)

def done(+o: MW, +cnt: U32, -target: Tree.Tree<U32>, +total: Nat, +D: Nat, +room: MNat.le(total, Nat.mul(Lemmas.pow2(D), 4n)), +dmax: MNat.le(D, 30n), +ecnt: {U32.to_nat(cnt) == total : Nat}, +edep: {Bytes.depth(Bytes.words(cnt)) == D : Nat},
  h: Inv(o, SNil{}, target, total, D)) -> {Cbor.w.done(real(o)) == Bytes.Bytes{cnt, Tree.reify(U32, target)} : Bytes.Bytes}:
  match o:
    case MW{+t, +d, +cap, +n, +w}:
      done.at(t, d, cap, n, w, cnt, target, total, D, room, dmax, ecnt, edep, h)

def mfeed(xs: List<&2, U32>, o: MW) -> MW:
  match xs:
    case Nil{}:
      o
    case +c <> t:
      mfeed(t, mput(o, c))

def feed.bridge(+xs: List<&2, U32>, +o: MW) -> {Writer.feed(xs, real(o)) == real(mfeed(xs, o)) : Cbor.W}:
  match xs:
    case Nil{}:
      {==}
    case +c <> +t:
      %Equal.sym(Cbor.W, Cbor.w.put(real(o), c), real(mput(o, c)), put.bridge(o, c)) : {Writer.feed(t, _) == real(mfeed(t, mput(o, c))) : Cbor.W}
      feed.bridge(t, mput(o, c))

def feed.inv(+xs: List<&2, U32>, +o: MW, -target: Tree.Tree<U32>, +total: Nat, +D: Nat, +room: MNat.le(total, Nat.mul(Lemmas.pow2(D), 4n)), +dmax: MNat.le(D, 30n), +fits: MNat.lt(total, Lemmas.pow2(32n)), h: Inv(o, Model.byte.text(xs), target, total, D)) -> Inv(mfeed(xs, o), SNil{}, target, total, D):
  match xs:
    case Nil{}:
      h
    case +c <> +t:
      feed.inv(t, mput(o, c), target, total, D, room, dmax, fits, step(o, c, Model.byte.text(t), target, total, D, room, dmax, fits, Bits.put.mask(c), h))

def start.eq(+S: String, +D: Nat) -> {Packed.from.go(S, embed(Nat.sub(D, 0n), Packed.fresh(0n), 0n), 0, 0) == Packed.from.go(S, Packed.fresh(D), 0, 0) : Tree.Tree<U32>}:
  %Equal.sym(Nat, Nat.sub(D, 0n), D, MNat.sub_zero(D)) : {Packed.from.go(S, embed(_, Packed.fresh(0n), 0n), 0, 0) == Packed.from.go(S, Packed.fresh(D), 0, 0) : Tree.Tree<U32>}
  %Equal.sym(Tree.Tree<U32>, embed(D, Packed.fresh(0n), 0n), Packed.fresh(Nat.add(D, 0n)), embed.fresh(D, 0n)) : {Packed.from.go(S, _, 0, 0) == Packed.from.go(S, Packed.fresh(D), 0, 0) : Tree.Tree<U32>}
  %Equal.sym(Nat, Nat.add(D, 0n), D, MNat.add_zero(D)) : {Packed.from.go(S, Packed.fresh(_), 0, 0) == Packed.from.go(S, Packed.fresh(D), 0, 0) : Tree.Tree<U32>}
  {==}

def start(+S: String, +D: Nat, +total: Nat, +elen: {String.length(S) == total : Nat}) -> Inv(MW{Packed.fresh(0n), 0n, 1, 0, 0}, S, Packed.from.go(S, Packed.fresh(D), 0, 0), total, D):
  inv.make(Packed.fresh(0n), 0n, 1, 0, 0, S, Packed.from.go(S, Packed.fresh(D), 0, 0), total, D, Packed.fresh_shape(0n), {==}, MNat.zero_le(D),
    Equal.trans(Nat, Nat.add(String.length(S), 0n), String.length(S), total, MNat.add_zero(String.length(S)), elen), {==}, start.eq(S, D))

def new.real() -> {Cbor.w.new() == real(MW{Packed.fresh(0n), 0n, 1, 0, 0}) : Cbor.W}:
  {==}

def capacity(+n: U32, +total: Nat, en: {U32.to_nat(n) == total : Nat}, h: MNat.le(U32.to_nat(n), Nat.mul(Lemmas.pow2(LocalBytes.depth(LocalBytes.words(n))), 4n)) & MNat.le(LocalBytes.depth(LocalBytes.words(n)), 30n)) -> MNat.le(total, Nat.mul(Lemmas.pow2(LocalBytes.depth(LocalBytes.words(n))), 4n)) & MNat.le(LocalBytes.depth(LocalBytes.words(n)), 30n):
  match h:
    case Tuple{room, dmax}:
      ((%en : MNat.le(_, Nat.mul(Lemmas.pow2(LocalBytes.depth(LocalBytes.words(n))), 4n)); room), dmax)

def written.at(+xs: List<&2, U32>, +cnt: U32, +total: Nat, +ecnt: {U32.to_nat(cnt) == total : Nat}, +elen: {String.length(Model.byte.text(xs)) == total : Nat}, +fits: MNat.lt(total, Lemmas.pow2(32n)),
  cap: MNat.le(total, Nat.mul(Lemmas.pow2(LocalBytes.depth(LocalBytes.words(cnt))), 4n)) & MNat.le(LocalBytes.depth(LocalBytes.words(cnt)), 30n)) ->
  {Cbor.w.done(Writer.feed(xs, Cbor.w.new())) == Bytes.Bytes{cnt, Tree.reify(U32, Packed.from.go(Model.byte.text(xs), Packed.fresh(LocalBytes.depth(LocalBytes.words(cnt))), 0, 0))} : Bytes.Bytes}:
  match cap:
    case Tuple{+room, +dmax}:
      +S = Model.byte.text(xs)
      +D = LocalBytes.depth(LocalBytes.words(cnt))
      +o0 = {MW{Packed.fresh(0n), 0n, 1, 0, 0} : MW}
      +edep : {Bytes.depth(Bytes.words(cnt)) == D : Nat} = Equal.sym(Nat, D, Bytes.depth(Bytes.words(cnt)), Writer.depth.same(32n, U32.is_lt(1, LocalBytes.words(cnt)), LocalBytes.words(cnt), 0n, 1))
      %Equal.sym(Cbor.W, Writer.feed(xs, real(o0)), real(mfeed(xs, o0)), feed.bridge(xs, o0)) : {Cbor.w.done(_) == Bytes.Bytes{cnt, Tree.reify(U32, Packed.from.go(S, Packed.fresh(D), 0, 0))} : Bytes.Bytes}
      done(mfeed(xs, o0), cnt, Packed.from.go(S, Packed.fresh(D), 0, 0), total, D, room, dmax, ecnt, edep, feed.inv(xs, o0, Packed.from.go(S, Packed.fresh(D), 0, 0), total, D, room, dmax, fits, start(S, D, total, elen)))

# The writer gives exactly the packed bytes of what it was fed, each kept to its low 8 bits.
def written(+xs: List<&2, U32>, +limit: Nat, +hn: MNat.lt(Nat.add(String.length(Model.byte.text(xs)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) ->
  {Cbor.w.done(Writer.feed(xs, Cbor.w.new())) == Bytes.from_string(Model.byte.text(xs)) : Bytes.Bytes}:
  +S = Model.byte.text(xs)
  +L = String.length(S)
  +cnt = LocalBytes.count(S, 0)
  +ecnt : {U32.to_nat(cnt) == L : Nat} = Packed.canonical_length(S, limit, hn, hu)
  +hn2 : MNat.lt(Nat.add(U32.to_nat(cnt), 3n), limit) = (%Equal.sym(Nat, U32.to_nat(cnt), L, ecnt) : MNat.lt(Nat.add(_, 3n), limit); hn)
  +fits : MNat.lt(L, Lemmas.pow2(32n)) = MNat.lt_of_le_of_lt(L, Nat.add(L, 3n), Lemmas.pow2(32n), MNat.le_add_right(L, 3n), MNat.lt_of_lt_of_le(Nat.add(L, 3n), limit, Lemmas.pow2(32n), hn, hu))
  %Writer.canonical(S) : {Cbor.w.done(Writer.feed(xs, Cbor.w.new())) == _ : Bytes.Bytes}
  written.at(xs, cnt, L, ecnt, {==}, fits, capacity(cnt, L, ecnt, Packed.alloc_capacity(cnt, limit, hn2, hu)))
