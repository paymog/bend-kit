# Canonical packed buffers as a byte string: bytes_of(t) lists every lane of the backing tree in order.
import Base
import ./bytes.bend as Bytes
import ./lane-proof.bend as Lane
import ./append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def bytes_of(t: Tree.Tree<U32>) -> String:
  match t:
    case Tree.Leaf{w}:
      Lane.lanes(4n, w)
    case Tree.Node{xs, ys}:
      bytes_of(xs) ++ bytes_of(ys)

def byte_at(s: String, n: Nat) -> U32:
  match s:
    case SNil{}:
      0
    case SCon{Chr{c}, t}:
      match n:
        case 0n:
          c
        case 1n+p:
          byte_at(t, p)

# Word reads of a balanced tree, normalized to the depth instead of the runtime size.
def norm(+d: Nat, +t: Tree.Tree<U32>, +k: U32, sh: Bound.shape(d, Packed.as_bits(t)), +hd: MNat.lt(d, 32n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d))) -> {Tree.read(U32, t, k) == Tree.read.go(U32, t, Bound.size(Bound.zeros(d)), k, U32.is_lt(k, U32.shr(Bound.size(Bound.zeros(d))))) : U32}:
  +s = Bound.size(Bound.zeros(d))
  +en = Equal.trans(U32, Tree.size(U32, t), Bound.size(Packed.as_bits(t)), s, Packed.as_bits_size(t), Bound.shape_size(d, Packed.as_bits(t), sh))
  %Equal.sym(U32, Tree.size(U32, t), s, en) : {Tree.read.go(U32, t, _, Tree.J(k, _), Tree.Z(k, _)) == Tree.read.go(U32, t, s, k, U32.is_lt(k, U32.shr(s))) : U32}
  %Equal.sym(U32, U32.and(k, U32.sub(s, 1)), k, Bound.in_range_mask(d, k, hd, hk)) : {Tree.read.go(U32, t, s, _, U32.is_lt(_, U32.shr(s))) == Tree.read.go(U32, t, s, k, U32.is_lt(k, U32.shr(s))) : U32}
  {==}

def read_left.root(+p: Nat, +x: Tree.Tree<U32>, +y: Tree.Tree<U32>, +k: U32, +hd: MNat.lt(1n+p, 32n), hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(p))) -> {Tree.read.go(U32, Tree.Node{x, y}, Bound.size(Bound.zeros(1n+p)), k, U32.is_lt(k, U32.shr(Bound.size(Bound.zeros(1n+p))))) == Tree.read.go(U32, x, Bound.size(Bound.zeros(p)), k, U32.is_lt(k, U32.shr(Bound.size(Bound.zeros(p))))) : U32}:
  +s1 = Bound.size(Bound.zeros(1n+p))
  +s0 = Bound.size(Bound.zeros(p))
  +e = Equal.trans(Bool, U32.is_lt(k, U32.shr(s1)), U32.is_lt(k, s0), True{}, Equal.cong(U32, Bool, z => U32.is_lt(k, z), U32.shr(s1), s0, Bound.zeros_half(p, hd)), Bound.below_size(p, k, Bound.child_depth(p, hd), hk))
  %Equal.sym(Bool, U32.is_lt(k, U32.shr(s1)), True{}, e) : {Tree.read.go(U32, Tree.Node{x, y}, s1, k, _) == Tree.read.go(U32, x, s0, k, U32.is_lt(k, U32.shr(s0))) : U32}
  %Equal.sym(U32, U32.shr(s1), s0, Bound.zeros_half(p, hd)) : {Tree.read.go(U32, x, _, k, U32.is_lt(k, U32.shr(_))) == Tree.read.go(U32, x, s0, k, U32.is_lt(k, U32.shr(s0))) : U32}
  {==}

def read_right.root(+p: Nat, +x: Tree.Tree<U32>, +y: Tree.Tree<U32>, +k: U32, +hd: MNat.lt(1n+p, 32n), e: {U32.is_lt(k, U32.shr(Bound.size(Bound.zeros(1n+p)))) == False{} : Bool}) -> {Tree.read.go(U32, Tree.Node{x, y}, Bound.size(Bound.zeros(1n+p)), k, U32.is_lt(k, U32.shr(Bound.size(Bound.zeros(1n+p))))) == Tree.read.go(U32, y, Bound.size(Bound.zeros(p)), U32.sub(k, Bound.size(Bound.zeros(p))), U32.is_lt(U32.sub(k, Bound.size(Bound.zeros(p))), U32.shr(Bound.size(Bound.zeros(p))))) : U32}:
  +s1 = Bound.size(Bound.zeros(1n+p))
  +s0 = Bound.size(Bound.zeros(p))
  %Equal.sym(Bool, U32.is_lt(k, U32.shr(s1)), False{}, e) : {Tree.read.go(U32, Tree.Node{x, y}, s1, k, _) == Tree.read.go(U32, y, s0, U32.sub(k, s0), U32.is_lt(U32.sub(k, s0), U32.shr(s0))) : U32}
  %Equal.sym(U32, U32.shr(s1), s0, Bound.zeros_half(p, hd)) : {Tree.read.go(U32, y, _, U32.sub(k, _), U32.is_lt(U32.sub(k, _), U32.shr(_))) == Tree.read.go(U32, y, s0, U32.sub(k, s0), U32.is_lt(U32.sub(k, s0), U32.shr(s0))) : U32}
  {==}

def read_left.of(+p: Nat, +x: Tree.Tree<U32>, +y: Tree.Tree<U32>, +k: U32, hs: Bound.shape(1n+p, Packed.as_bits(Tree.Node{x, y})) & Bound.shape(1n+p, Packed.as_bits(Tree.Node{x, y})), +hd: MNat.lt(1n+p, 32n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(p))) -> {Tree.read(U32, Tree.Node{x, y}, k) == Tree.read(U32, x, k) : U32}:
  (h1, h2) = hs
  (hx, hy) = h2
  +hk1 = MNat.lt_trans(U32.to_nat(k), Lemmas.pow2(p), Lemmas.pow2(1n+p), hk, Field.pow2_lt(p, 1n+p, MNat.lt_succ_self(p)))
  +s1 = Bound.size(Bound.zeros(1n+p))
  +s0 = Bound.size(Bound.zeros(p))
  +mid = Tree.read.go(U32, Tree.Node{x, y}, s1, k, U32.is_lt(k, U32.shr(s1)))
  +low = Tree.read.go(U32, x, s0, k, U32.is_lt(k, U32.shr(s0)))
  Equal.trans(U32, Tree.read(U32, Tree.Node{x, y}, k), mid, Tree.read(U32, x, k), norm(1n+p, Tree.Node{x, y}, k, h1, hd, hk1),
    Equal.trans(U32, mid, low, Tree.read(U32, x, k), read_left.root(p, x, y, k, hd, hk),
      Equal.sym(U32, Tree.read(U32, x, k), low, norm(p, x, k, hx, Bound.child_depth(p, hd), hk))))

def high_branch(+p: Nat, +k: U32, +hd: MNat.lt(1n+p, 32n), ge: MNat.le(Lemmas.pow2(p), U32.to_nat(k))) -> {U32.is_lt(k, U32.shr(Bound.size(Bound.zeros(1n+p)))) == False{} : Bool}:
  +s0 = Bound.size(Bound.zeros(p))
  %Equal.sym(U32, U32.shr(Bound.size(Bound.zeros(1n+p))), s0, Bound.zeros_half(p, hd)) : {U32.is_lt(k, _) == False{} : Bool}
  %Equal.sym(Bool, U32.is_lt(k, s0), Nat.is_lt(U32.to_nat(k), U32.to_nat(s0)), Lemmas.u32_is_lt_nat(k, s0)) : {_ == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(s0), Lemmas.pow2(p), Bound.zeros_size_nat(p, Bound.child_depth(p, hd))) : {Nat.is_lt(U32.to_nat(k), _) == False{} : Bool}
  MNat.not_lt_of_le(Lemmas.pow2(p), U32.to_nat(k), ge)

def read_right.of(+p: Nat, +x: Tree.Tree<U32>, +y: Tree.Tree<U32>, +k: U32, hs: Bound.shape(1n+p, Packed.as_bits(Tree.Node{x, y})) & Bound.shape(1n+p, Packed.as_bits(Tree.Node{x, y})), +hd: MNat.lt(1n+p, 32n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(1n+p)), +ge: MNat.le(Lemmas.pow2(p), U32.to_nat(k))) -> {Tree.read(U32, Tree.Node{x, y}, k) == Tree.read(U32, y, U32.sub(k, Bound.size(Bound.zeros(p)))) : U32}:
  (h1, h2) = hs
  (hx, hy) = h2
  +s1 = Bound.size(Bound.zeros(1n+p))
  +s0 = Bound.size(Bound.zeros(p))
  +j = U32.sub(k, s0)
  +e = high_branch(p, k, hd, ge)
  +mid = Tree.read.go(U32, Tree.Node{x, y}, s1, k, U32.is_lt(k, U32.shr(s1)))
  +high = Tree.read.go(U32, y, s0, j, U32.is_lt(j, U32.shr(s0)))
  Equal.trans(U32, Tree.read(U32, Tree.Node{x, y}, k), mid, Tree.read(U32, y, j), norm(1n+p, Tree.Node{x, y}, k, h1, hd, hk),
    Equal.trans(U32, mid, high, Tree.read(U32, y, j), read_right.root(p, x, y, k, hd, e),
      Equal.sym(U32, Tree.read(U32, y, j), high, norm(p, y, j, hy, Bound.child_depth(p, hd), Bound.high_bound(p, k, hd, hk, e)))))

def read_left(+p: Nat, +x: Tree.Tree<U32>, +y: Tree.Tree<U32>, +k: U32, h: Bound.shape(1n+p, Packed.as_bits(Tree.Node{x, y})), +hd: MNat.lt(1n+p, 32n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(p))) -> {Tree.read(U32, Tree.Node{x, y}, k) == Tree.read(U32, x, k) : U32}:
  read_left.of(p, x, y, k, Bound.shape_copy(1n+p, Packed.as_bits(Tree.Node{x, y}), h), hd, hk)

def read_right(+p: Nat, +x: Tree.Tree<U32>, +y: Tree.Tree<U32>, +k: U32, h: Bound.shape(1n+p, Packed.as_bits(Tree.Node{x, y})), +hd: MNat.lt(1n+p, 32n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(1n+p)), +ge: MNat.le(Lemmas.pow2(p), U32.to_nat(k))) -> {Tree.read(U32, Tree.Node{x, y}, k) == Tree.read(U32, y, U32.sub(k, Bound.size(Bound.zeros(p)))) : U32}:
  read_right.of(p, x, y, k, Bound.shape_copy(1n+p, Packed.as_bits(Tree.Node{x, y}), h), hd, hk, ge)

def half_nat(+p: Nat, hp: MNat.lt(p, 30n)) -> {U32.to_nat(U32.shln(4, p)) == Nat.mul(Lemmas.pow2(p), 4n) : Nat}:
  +q = Nat.mul(Lemmas.pow2(p), 4n)
  +small = Lemmas.lt_rw(q, Lemmas.pow2(Nat.add(p, 2n)), Lemmas.pow2(32n),
    Equal.sym(Nat, Lemmas.pow2(Nat.add(p, 2n)), q, Field.pow2_add(p, 2n)),
    Field.pow2_lt(Nat.add(p, 2n), 32n, MNat.add_lt_add_right(p, 30n, 2n, hp)))
  +h4 = Lemmas.lt_rw(Nat.mul(4n, Lemmas.pow2(p)), q, Lemmas.pow2(32n), MNat.mul_comm(4n, Lemmas.pow2(p)), small)
  +h = Lemmas.lt_rw(Nat.mul(U32.to_nat(4), Lemmas.pow2(p)), Nat.mul(4n, Lemmas.pow2(p)), Lemmas.pow2(32n), {==}, h4)
  Equal.trans(Nat, U32.to_nat(U32.shln(4, p)), Nat.mul(4n, Lemmas.pow2(p)), q, Field.shln_nat(4, p, h), MNat.mul_comm(4n, Lemmas.pow2(p)))

def peek_left(+p: Nat, +x: Tree.Tree<U32>, +y: Tree.Tree<U32>, +i: U32, h: Bound.shape(1n+p, Packed.as_bits(Tree.Node{x, y})), +hd: MNat.lt(1n+p, 32n), hi: MNat.lt(U32.to_nat(i), Nat.mul(Lemmas.pow2(p), 4n))) -> {Packed.peek(Tree.Node{x, y}, i) == Packed.peek(x, i) : U32}:
  Equal.cong(U32, U32, w => Bytes.b8(U32.shrn(w, Bytes.shift(i))), Tree.read(U32, Tree.Node{x, y}, U32.shrn(i, 2n)), Tree.read(U32, x, U32.shrn(i, 2n)), read_left(p, x, y, U32.shrn(i, 2n), h, hd, Packed.div4_lt(i, Lemmas.pow2(p), hi)))

def div_sub4(+n: Nat, +p: Nat, ge: MNat.le(Nat.mul(p, 4n), n)) -> {Nat.sub(Nat.div(n, 4n), p) == Nat.div(Nat.sub(n, Nat.mul(p, 4n)), 4n) : Nat}:
  +j = Nat.sub(n, Nat.mul(p, 4n))
  +en : {Nat.div(n, 4n) == Nat.add(Nat.div(j, 4n), p) : Nat} = (
    %MNat.sub_add_cancel(n, Nat.mul(p, 4n), ge) : {Nat.div(_, 4n) == Nat.add(Nat.div(j, 4n), p) : Nat}
    MNat.add_mul_div_right(j, p, 3n))
  %Equal.sym(Nat, Nat.div(n, 4n), Nat.add(Nat.div(j, 4n), p), en) : {Nat.sub(_, p) == Nat.div(j, 4n) : Nat}
  MNat.add_sub_cancel(Nat.div(j, 4n), p)

def mod_sub4(+n: Nat, +p: Nat, ge: MNat.le(Nat.mul(p, 4n), n)) -> {Nat.mod(Nat.sub(n, Nat.mul(p, 4n)), 4n) == Nat.mod(n, 4n) : Nat}:
  +j = Nat.sub(n, Nat.mul(p, 4n))
  %MNat.sub_add_cancel(n, Nat.mul(p, 4n), ge) : {Nat.mod(j, 4n) == Nat.mod(_, 4n) : Nat}
  Equal.sym(Nat, Nat.mod(Nat.add(j, Nat.mul(p, 4n)), 4n), Nat.mod(j, 4n), MNat.add_mul_mod_self_right(j, 4n, p))

def peek_right(+p: Nat, +x: Tree.Tree<U32>, +y: Tree.Tree<U32>, +i: U32, h: Bound.shape(1n+p, Packed.as_bits(Tree.Node{x, y})), +hd: MNat.lt(1n+p, 31n), +hi: MNat.lt(U32.to_nat(i), Nat.mul(Lemmas.pow2(1n+p), 4n)), +ge: MNat.le(Nat.mul(Lemmas.pow2(p), 4n), U32.to_nat(i))) -> {Packed.peek(Tree.Node{x, y}, i) == Packed.peek(y, U32.sub(i, U32.shln(4, p))) : U32}:
  +hd32 = MNat.lt_trans(1n+p, 31n, 32n, hd, {==})
  +big = U32.shln(4, p)
  +q = Nat.mul(Lemmas.pow2(p), 4n)
  +ii = U32.to_nat(i)
  +j = U32.sub(i, big)
  +k = U32.shrn(i, 2n)
  +s0 = Bound.size(Bound.zeros(p))
  +eh = half_nat(p, hd)
  +geh : MNat.le(U32.to_nat(big), ii) = (%Equal.sym(Nat, U32.to_nat(big), q, eh) : MNat.le(_, ii); ge)
  +ej : {U32.to_nat(j) == Nat.sub(ii, q) : Nat} = (
    %eh : {U32.to_nat(j) == Nat.sub(ii, _) : Nat}
    Lemmas.u32_sub_nat(i, big, geh))
  +ek = Field.shrn_nat(i, 2n)
  +hk = Packed.div4_lt(i, Lemmas.pow2(1n+p), hi)
  +gek : MNat.le(Lemmas.pow2(p), U32.to_nat(k)) = (
    %Equal.sym(Nat, U32.to_nat(k), Nat.div(ii, 4n), ek) : MNat.le(Lemmas.pow2(p), _)
    %Equal.sym(Bool, Nat.is_le(Lemmas.pow2(p), Nat.div(ii, 4n)), Nat.is_le(q, ii), MNat.le_div_iff_mul_le(Lemmas.pow2(p), ii, 3n)) : {_ == True{} : Bool}
    ge)
  +es0 = Bound.zeros_size_nat(p, Bound.child_depth(p, hd32))
  +ges0 : MNat.le(U32.to_nat(s0), U32.to_nat(k)) = (%Equal.sym(Nat, U32.to_nat(s0), Lemmas.pow2(p), es0) : MNat.le(_, U32.to_nat(k)); gek)
  +wi : {U32.shrn(j, 2n) == U32.sub(k, s0) : U32} = Lemmas.u32_to_nat_inj(U32.shrn(j, 2n), U32.sub(k, s0),
    (%Equal.sym(Nat, U32.to_nat(U32.shrn(j, 2n)), Nat.div(U32.to_nat(j), 4n), Field.shrn_nat(j, 2n)) : {_ == U32.to_nat(U32.sub(k, s0)) : Nat}
     %Equal.sym(Nat, U32.to_nat(j), Nat.sub(ii, q), ej) : {Nat.div(_, 4n) == U32.to_nat(U32.sub(k, s0)) : Nat}
     %Equal.sym(Nat, U32.to_nat(U32.sub(k, s0)), Nat.sub(U32.to_nat(k), U32.to_nat(s0)), Lemmas.u32_sub_nat(k, s0, ges0)) : {Nat.div(Nat.sub(ii, q), 4n) == _ : Nat}
     %Equal.sym(Nat, U32.to_nat(k), Nat.div(ii, 4n), ek) : {Nat.div(Nat.sub(ii, q), 4n) == Nat.sub(_, U32.to_nat(s0)) : Nat}
     %Equal.sym(Nat, U32.to_nat(s0), Lemmas.pow2(p), es0) : {Nat.div(Nat.sub(ii, q), 4n) == Nat.sub(Nat.div(ii, 4n), _) : Nat}
     Equal.sym(Nat, Nat.sub(Nat.div(ii, 4n), Lemmas.pow2(p)), Nat.div(Nat.sub(ii, q), 4n), div_sub4(ii, Lemmas.pow2(p), ge))))
  +ls : {U32.and(j, 3) == U32.and(i, 3) : U32} = Lemmas.u32_to_nat_inj(U32.and(j, 3), U32.and(i, 3),
    (%Equal.sym(Nat, U32.to_nat(U32.and(j, 3)), Nat.mod(U32.to_nat(j), 4n), Field.mask_mod(j, 2, {==})) : {_ == U32.to_nat(U32.and(i, 3)) : Nat}
     %Equal.sym(Nat, U32.to_nat(U32.and(i, 3)), Nat.mod(ii, 4n), Field.mask_mod(i, 2, {==})) : {Nat.mod(U32.to_nat(j), 4n) == _ : Nat}
     %Equal.sym(Nat, U32.to_nat(j), Nat.sub(ii, q), ej) : {Nat.mod(_, 4n) == Nat.mod(ii, 4n) : Nat}
     mod_sub4(ii, Lemmas.pow2(p), ge)))
  +rr = read_right(p, x, y, k, h, hd32, hk, gek)
  %Equal.sym(U32, Tree.read(U32, Tree.Node{x, y}, k), Tree.read(U32, y, U32.sub(k, s0)), rr) : {Bytes.b8(U32.shrn(_, Bytes.shift(i))) == Packed.peek(y, j) : U32}
  %wi : {Bytes.b8(U32.shrn(Tree.read(U32, y, _), Bytes.shift(i))) == Packed.peek(y, j) : U32}
  %ls : {Bytes.b8(U32.shrn(Tree.read(U32, y, U32.shrn(j, 2n)), U32.to_nat(U32.mul(_, 8)))) == Packed.peek(y, j) : U32}
  {==}

def byte_at_left(+a: String, +b: String, +n: Nat, h: MNat.lt(n, String.length(a))) -> {byte_at(a ++ b, n) == byte_at(a, n) : U32}:
  match a:
    case SNil{}:
      Empty.absurd({byte_at(SNil{} ++ b, n) == byte_at(SNil{}, n) : U32}, MNat.lt_zero(n)(h))
    case SCon{Chr{+c}, +t}:
      match n:
        case 0n:
          {==}
        case 1n+q:
          byte_at_left(t, b, q, h)

def byte_at_right(+a: String, +b: String, +n: Nat, h: MNat.le(String.length(a), n)) -> {byte_at(a ++ b, n) == byte_at(b, Nat.sub(n, String.length(a))) : U32}:
  match a:
    case SNil{}:
      %Equal.sym(Nat, Nat.sub(n, 0n), n, MNat.sub_zero(n)) : {byte_at(b, n) == byte_at(b, _) : U32}
      {==}
    case SCon{Chr{+c}, +t}:
      match n:
        case 0n:
          Empty.absurd({byte_at(SCon{Chr{c}, t} ++ b, 0n) == byte_at(b, Nat.sub(0n, String.length(SCon{Chr{c}, t}))) : U32}, MBool.false_ne_true()(h))
        case 1n+q:
          byte_at_right(t, b, q, h)

def len_bytes(d: Nat, +t: Tree.Tree<U32>, sh: Bound.shape(d, Packed.as_bits(t))) -> {String.length(bytes_of(t)) == Nat.mul(Lemmas.pow2(d), 4n) : Nat}:
  match d t:
    case 0n Tree.Leaf{w}:
      {==}
    case 0n Tree.Node{x, y}:
      match sh:
    case 1n+p Tree.Leaf{w}:
      match sh:
    case 1n++p Tree.Node{+x, +y}:
      (hx, hy) = sh
      +q = Nat.mul(Lemmas.pow2(p), 4n)
      Equal.trans(Nat, String.length(bytes_of(x) ++ bytes_of(y)), Nat.add(String.length(bytes_of(x)), String.length(bytes_of(y))), Nat.mul(Lemmas.pow2(1n+p), 4n), Packed.length_append(bytes_of(x), bytes_of(y)),
        (%Equal.sym(Nat, String.length(bytes_of(x)), q, len_bytes(p, x, hx)) : {Nat.add(_, String.length(bytes_of(y))) == Nat.mul(Lemmas.pow2(1n+p), 4n) : Nat}
         %Equal.sym(Nat, String.length(bytes_of(y)), q, len_bytes(p, y, hy)) : {Nat.add(q, _) == Nat.mul(Lemmas.pow2(1n+p), 4n) : Nat}
         %MNat.double_mul(Lemmas.pow2(p), 4n) : {Nat.add(q, q) == _ : Nat}
         Equal.sym(Nat, Nat.double(q), Nat.add(q, q), MNat.double_eq_add(q))))

def peek_leaf(m: Nat, +i: U32, +w: U32, em: {m == U32.to_nat(i) : Nat}, hm: MNat.lt(m, 4n)) -> {Packed.peek(Tree.Leaf{w}, i) == byte_at(Lane.lanes(4n, w), U32.to_nat(i)) : U32}:
  match m:
    case 0n:
      %Lemmas.u32_to_nat_inj(0, i, em) : {Packed.peek(Tree.Leaf{w}, _) == byte_at(Lane.lanes(4n, w), U32.to_nat(_)) : U32}
      {==}
    case 1n:
      %Lemmas.u32_to_nat_inj(1, i, em) : {Packed.peek(Tree.Leaf{w}, _) == byte_at(Lane.lanes(4n, w), U32.to_nat(_)) : U32}
      {==}
    case 2n:
      %Lemmas.u32_to_nat_inj(2, i, em) : {Packed.peek(Tree.Leaf{w}, _) == byte_at(Lane.lanes(4n, w), U32.to_nat(_)) : U32}
      {==}
    case 3n:
      %Lemmas.u32_to_nat_inj(3, i, em) : {Packed.peek(Tree.Leaf{w}, _) == byte_at(Lane.lanes(4n, w), U32.to_nat(_)) : U32}
      {==}
    case 4n+q:
      Empty.absurd({Packed.peek(Tree.Leaf{w}, i) == byte_at(Lane.lanes(4n, w), U32.to_nat(i)) : U32}, MNat.lt_zero(q)(hm))

def Shape3(+d: Nat, +t: Tree.Tree<U32>) -> Type:
  Bound.shape(d, Packed.as_bits(t)) & (Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)))

def triple.of(+d: Nat, +t: Tree.Tree<U32>, h: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t))) -> Shape3(d, t):
  (a, b) = h
  (a, Bound.shape_copy(d, Packed.as_bits(t), b))

def triple(+d: Nat, +t: Tree.Tree<U32>, h: Bound.shape(d, Packed.as_bits(t))) -> Shape3(d, t):
  triple.of(d, t, Bound.shape_copy(d, Packed.as_bits(t), h))

def half_bytes(d: Nat) -> Nat:
  match d:
    case 0n:
      0n
    case 1n+p:
      Nat.mul(Lemmas.pow2(p), 4n)

def peek_bytes(d: Nat, +t: Tree.Tree<U32>, +i: U32, c: Bool, +ec: {Nat.is_lt(U32.to_nat(i), half_bytes(d)) == c : Bool}, hs: Shape3(d, t), +hd: MNat.lt(d, 31n), +hi: MNat.lt(U32.to_nat(i), Nat.mul(Lemmas.pow2(d), 4n))) -> {Packed.peek(t, i) == byte_at(bytes_of(t), U32.to_nat(i)) : U32}:
  match d t c:
    case 0n Tree.Leaf{w} _:
      peek_leaf(U32.to_nat(i), i, w, {==}, hi)
    case 0n Tree.Node{x, y} _:
      (h1, r) = hs
      match h1:
    case 1n+p Tree.Leaf{w} _:
      (h1, r) = hs
      match h1:
    case 1n++p Tree.Node{+x, +y} True{}:
      (h1, r) = hs
      (h2, h3) = r
      (hx, hy) = h2
      (lx, ly) = h3
      +ii = U32.to_nat(i)
      +q = Nat.mul(Lemmas.pow2(p), 4n)
      +hd32 = MNat.lt_trans(1n+p, 31n, 32n, hd, {==})
      +hdp = MNat.lt_trans(p, 1n+p, 31n, MNat.lt_succ_self(p), hd)
      +hl : MNat.lt(ii, q) = ec
      +left = peek_left(p, x, y, i, h1, hd32, hl)
      +ih = peek_bytes(p, x, i, Nat.is_lt(ii, half_bytes(p)), {==}, triple(p, x, hx), hdp, hl)
      +hlen : MNat.lt(ii, String.length(bytes_of(x))) = (%Equal.sym(Nat, String.length(bytes_of(x)), q, len_bytes(p, x, lx)) : MNat.lt(ii, _); hl)
      +bl = byte_at_left(bytes_of(x), bytes_of(y), ii, hlen)
      Equal.trans(U32, Packed.peek(Tree.Node{x, y}, i), Packed.peek(x, i), byte_at(bytes_of(x) ++ bytes_of(y), ii), left,
        Equal.trans(U32, Packed.peek(x, i), byte_at(bytes_of(x), ii), byte_at(bytes_of(x) ++ bytes_of(y), ii), ih,
          Equal.sym(U32, byte_at(bytes_of(x) ++ bytes_of(y), ii), byte_at(bytes_of(x), ii), bl)))
    case 1n++p Tree.Node{+x, +y} False{}:
      (h1, r) = hs
      (h2, h3) = r
      (hx, hy) = h2
      (lx, ly) = h3
      +ii = U32.to_nat(i)
      +q = Nat.mul(Lemmas.pow2(p), 4n)
      +big = U32.shln(4, p)
      +j = U32.sub(i, big)
      +hdp = MNat.lt_trans(p, 1n+p, 31n, MNat.lt_succ_self(p), hd)
      +ge : MNat.le(q, ii) = MNat.le_of_not_lt(ii, q, ec)
      +eh = half_nat(p, hd)
      +geh : MNat.le(U32.to_nat(big), ii) = (%Equal.sym(Nat, U32.to_nat(big), q, eh) : MNat.le(_, ii); ge)
      +ej : {U32.to_nat(j) == Nat.sub(ii, q) : Nat} = (
        %eh : {U32.to_nat(j) == Nat.sub(ii, _) : Nat}
        Lemmas.u32_sub_nat(i, big, geh))
      +upper : MNat.lt(ii, Nat.double(q)) = (
        %Equal.sym(Nat, Nat.double(q), Nat.mul(Nat.double(Lemmas.pow2(p)), 4n), MNat.double_mul(Lemmas.pow2(p), 4n)) : MNat.lt(ii, _)
        hi)
      +hj : MNat.lt(U32.to_nat(j), q) = (
        %Equal.sym(Nat, U32.to_nat(j), Nat.sub(ii, q), ej) : MNat.lt(_, q)
        Bound.high_lt_half(ii, q, ge, upper))
      +right = peek_right(p, x, y, i, h1, hd, hi, ge)
      +ih = peek_bytes(p, y, j, Nat.is_lt(U32.to_nat(j), half_bytes(p)), {==}, triple(p, y, hy), hdp, hj)
      +elen = len_bytes(p, x, lx)
      +hlen : MNat.le(String.length(bytes_of(x)), ii) = (%Equal.sym(Nat, String.length(bytes_of(x)), q, elen) : MNat.le(_, ii); ge)
      +br = byte_at_right(bytes_of(x), bytes_of(y), ii, hlen)
      +idx : {U32.to_nat(j) == Nat.sub(ii, String.length(bytes_of(x))) : Nat} = (
        %Equal.sym(Nat, String.length(bytes_of(x)), q, elen) : {U32.to_nat(j) == Nat.sub(ii, _) : Nat}
        ej)
      Equal.trans(U32, Packed.peek(Tree.Node{x, y}, i), Packed.peek(y, j), byte_at(bytes_of(x) ++ bytes_of(y), ii), right,
        Equal.trans(U32, Packed.peek(y, j), byte_at(bytes_of(y), U32.to_nat(j)), byte_at(bytes_of(x) ++ bytes_of(y), ii), ih,
          (%Equal.sym(Nat, U32.to_nat(j), Nat.sub(ii, String.length(bytes_of(x))), idx) : {byte_at(bytes_of(y), _) == byte_at(bytes_of(x) ++ bytes_of(y), ii) : U32}
           Equal.sym(U32, byte_at(bytes_of(x) ++ bytes_of(y), ii), byte_at(bytes_of(y), Nat.sub(ii, String.length(bytes_of(x)))), br))))

def and_left(+a: Bool, +b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      e

def and_right(+a: Bool, +b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      Empty.absurd({b == True{} : Bool}, MBool.false_ne_true()(e))

def and_true(+a: Bool, +b: Bool, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ea) : {Bool.and(_, b) == True{} : Bool}
  eb

def drop_append(k: Nat, +a: String, +b: String) -> {Lane.drop_s(k, a ++ b) == Lane.drop_s(k, a) ++ Lane.drop_s(Nat.sub(k, String.length(a)), b) : String}:
  match k:
    case 0n:
      {==}
    case 1n+q:
      match a:
        case SNil{}:
          {==}
        case SCon{c, +t}:
          drop_append(q, t, b)

def zero_join(+a: String, +b: String, za: Lane.Zero(a), zb: Lane.Zero(b)) -> Lane.Zero(a ++ b):
  match a:
    case SNil{}:
      zb
    case SCon{Chr{c}, +t}:
      (h, r) = za
      (h, zero_join(t, b, r, zb))

def zero_split.cons(-c: U32, -t: String, -b: String, h: {c == 0 : U32}, r: +Sigma<Lane.Zero(t), _ => Lane.Zero(b)>) -> +Sigma<Lane.Zero(SCon{Chr{c}, t}), _ => Lane.Zero(b)>:
  (za, zb) = r
  ((h, za), zb)

def zero_split(+a: String, +b: String, z: Lane.Zero(a ++ b)) -> +Sigma<Lane.Zero(a), _ => Lane.Zero(b)>:
  match a:
    case SNil{}:
      (Unit{}, z)
    case SCon{Chr{c}, +t}:
      (h, r) = z
      zero_split.cons(c, t, b, h, zero_split(t, b, r))

def zero_right(-a: String, -b: String, +z: +Sigma<Lane.Zero(a), _ => Lane.Zero(b)>) -> Lane.Zero(b):
  (za, zb) = z
  zb

def zero_left(-a: String, -b: String, +z: +Sigma<Lane.Zero(a), _ => Lane.Zero(b)>) -> Lane.Zero(a):
  (za, zb) = z
  za

def half_u(d: Nat) -> U32:
  match d:
    case 0n:
      0
    case 1n+p:
      U32.shln(4, p)

def sub_self(+n: U32) -> {U32.sub(n, n) == 0 : U32}:
  Lemmas.u32_to_nat_inj(U32.sub(n, n), 0,
    Equal.trans(Nat, U32.to_nat(U32.sub(n, n)), Nat.sub(U32.to_nat(n), U32.to_nat(n)), 0n, Lemmas.u32_sub_nat(n, n, MNat.le_refl(U32.to_nat(n))), MNat.sub_self(U32.to_nat(n))))

def min_true(+n: U32, +h: U32, e: {U32.is_lt(n, h) == True{} : Bool}) -> {U32.min(n, h) == n : U32}:
  Equal.trans(U32, U32.min(n, h), Bool.pick(U32, U32.is_lt(n, h), n, h), n, Lane.min_pick(n, h),
    (%Equal.sym(Bool, U32.is_lt(n, h), True{}, e) : {Bool.pick(U32, _, n, h) == n : U32}; {==}))

def min_false(+n: U32, +h: U32, e: {U32.is_lt(n, h) == False{} : Bool}) -> {U32.min(n, h) == h : U32}:
  Equal.trans(U32, U32.min(n, h), Bool.pick(U32, U32.is_lt(n, h), n, h), h, Lane.min_pick(n, h),
    (%Equal.sym(Bool, U32.is_lt(n, h), False{}, e) : {Bool.pick(U32, _, n, h) == h : U32}; {==}))

# The canonical check reads as: every byte at or past n is zero.
def canon_zero(d: Nat, +t: Tree.Tree<U32>, +n: U32, c: Bool, +ec: {U32.is_lt(n, half_u(d)) == c : Bool}, hs: Shape3(d, t), +hd: MNat.lt(d, 31n), h: {Bytes.canonical.go(d, Tree.reify(U32, t), n) == True{} : Bool}) -> Lane.Zero(Lane.drop_s(U32.to_nat(n), bytes_of(t))):
  match d t c:
    case 0n Tree.Leaf{w} _:
      Lane.leaf_zero(n, w, h)
    case 0n Tree.Node{x, y} _:
      (h1, r) = hs
      match h1:
    case 1n+p Tree.Leaf{w} _:
      (h1, r) = hs
      match h1:
    case 1n++p Tree.Node{+x, +y} True{}:
      (h1, r) = hs
      (hx, hy) = h1
      (h2, h3) = r
      (lx, ly) = h2
      +big = U32.shln(4, p)
      +q = Nat.mul(Lemmas.pow2(p), 4n)
      +nn = U32.to_nat(n)
      +hdp = MNat.lt_trans(p, 1n+p, 31n, MNat.lt_succ_self(p), hd)
      +h1c : {Bool.and(Bytes.canonical.go(p, Tree.reify(U32, x), n), Bytes.canonical.go(p, Tree.reify(U32, y), U32.sub(n, n))) == True{} : Bool} = (%min_true(n, big, ec) : {Bool.and(Bytes.canonical.go(p, Tree.reify(U32, x), _), Bytes.canonical.go(p, Tree.reify(U32, y), U32.sub(n, _))) == True{} : Bool}; h)
      +h2c : {Bool.and(Bytes.canonical.go(p, Tree.reify(U32, x), n), Bytes.canonical.go(p, Tree.reify(U32, y), 0)) == True{} : Bool} = (%sub_self(n) : {Bool.and(Bytes.canonical.go(p, Tree.reify(U32, x), n), Bytes.canonical.go(p, Tree.reify(U32, y), _)) == True{} : Bool}; h1c)
      zx = canon_zero(p, x, n, U32.is_lt(n, half_u(p)), {==}, triple(p, x, hx), hdp, and_left(Bytes.canonical.go(p, Tree.reify(U32, x), n), Bytes.canonical.go(p, Tree.reify(U32, y), 0), h2c))
      zy = canon_zero(p, y, 0, U32.is_lt(0, half_u(p)), {==}, triple(p, y, hy), hdp, and_right(Bytes.canonical.go(p, Tree.reify(U32, x), n), Bytes.canonical.go(p, Tree.reify(U32, y), 0), h2c))
      +lt : MNat.lt(nn, q) = (%half_nat(p, hd) : MNat.lt(nn, _); Bound.u32_lt_bound(n, big, ec))
      %Equal.sym(String, Lane.drop_s(nn, bytes_of(x) ++ bytes_of(y)), Lane.drop_s(nn, bytes_of(x)) ++ Lane.drop_s(Nat.sub(nn, String.length(bytes_of(x))), bytes_of(y)), drop_append(nn, bytes_of(x), bytes_of(y))) : Lane.Zero(_)
      %Equal.sym(Nat, String.length(bytes_of(x)), q, len_bytes(p, x, lx)) : Lane.Zero(Lane.drop_s(nn, bytes_of(x)) ++ Lane.drop_s(Nat.sub(nn, _), bytes_of(y)))
      %Equal.sym(Nat, Nat.sub(nn, q), 0n, MNat.sub_eq_zero_of_le(nn, q, MNat.le_of_lt(nn, q, lt))) : Lane.Zero(Lane.drop_s(nn, bytes_of(x)) ++ Lane.drop_s(_, bytes_of(y)))
      zero_join(Lane.drop_s(nn, bytes_of(x)), bytes_of(y), zx, zy)
    case 1n++p Tree.Node{+x, +y} False{}:
      (h1, r) = hs
      (hx, hy) = h1
      (h2, h3) = r
      (lx, ly) = h2
      +big = U32.shln(4, p)
      +q = Nat.mul(Lemmas.pow2(p), 4n)
      +nn = U32.to_nat(n)
      +hdp = MNat.lt_trans(p, 1n+p, 31n, MNat.lt_succ_self(p), hd)
      +eh = half_nat(p, hd)
      +geb = Bound.u32_ge_bound(n, big, ec)
      +ge : MNat.le(q, nn) = (%eh : MNat.le(_, nn); geb)
      +h1c : {Bool.and(Bytes.canonical.go(p, Tree.reify(U32, x), big), Bytes.canonical.go(p, Tree.reify(U32, y), U32.sub(n, big))) == True{} : Bool} = (%min_false(n, big, ec) : {Bool.and(Bytes.canonical.go(p, Tree.reify(U32, x), _), Bytes.canonical.go(p, Tree.reify(U32, y), U32.sub(n, _))) == True{} : Bool}; h)
      zy = canon_zero(p, y, U32.sub(n, big), U32.is_lt(U32.sub(n, big), half_u(p)), {==}, triple(p, y, hy), hdp, and_right(Bytes.canonical.go(p, Tree.reify(U32, x), big), Bytes.canonical.go(p, Tree.reify(U32, y), U32.sub(n, big)), h1c))
      +elen = len_bytes(p, x, lx)
      +es : {U32.to_nat(U32.sub(n, big)) == Nat.sub(nn, String.length(bytes_of(x))) : Nat} = (
        %Equal.sym(Nat, String.length(bytes_of(x)), q, elen) : {U32.to_nat(U32.sub(n, big)) == Nat.sub(nn, _) : Nat}
        %eh : {U32.to_nat(U32.sub(n, big)) == Nat.sub(nn, _) : Nat}
        Lemmas.u32_sub_nat(n, big, geb))
      +past : MNat.le(String.length(bytes_of(x)), nn) = (%Equal.sym(Nat, String.length(bytes_of(x)), q, elen) : MNat.le(_, nn); ge)
      %Equal.sym(String, Lane.drop_s(nn, bytes_of(x) ++ bytes_of(y)), Lane.drop_s(nn, bytes_of(x)) ++ Lane.drop_s(Nat.sub(nn, String.length(bytes_of(x))), bytes_of(y)), drop_append(nn, bytes_of(x), bytes_of(y))) : Lane.Zero(_)
      %Equal.sym(String, Lane.drop_s(nn, bytes_of(x)), SNil{}, Lane.drop_past(nn, bytes_of(x), past)) : Lane.Zero(_ ++ Lane.drop_s(Nat.sub(nn, String.length(bytes_of(x))), bytes_of(y)))
      %es : Lane.Zero(Lane.drop_s(_, bytes_of(y)))
      zy

def zero_canon(d: Nat, +t: Tree.Tree<U32>, +n: U32, c: Bool, +ec: {U32.is_lt(n, half_u(d)) == c : Bool}, hs: Shape3(d, t), +hd: MNat.lt(d, 31n), z: Lane.Zero(Lane.drop_s(U32.to_nat(n), bytes_of(t)))) -> {Bytes.canonical.go(d, Tree.reify(U32, t), n) == True{} : Bool}:
  match d t c:
    case 0n Tree.Leaf{w} _:
      Lane.leaf_canon(n, w, z)
    case 0n Tree.Node{x, y} _:
      (h1, r) = hs
      match h1:
    case 1n+p Tree.Leaf{w} _:
      (h1, r) = hs
      match h1:
    case 1n++p Tree.Node{+x, +y} True{}:
      (h1, r) = hs
      (hx, hy) = h1
      (h2, h3) = r
      (lx, ly) = h2
      +big = U32.shln(4, p)
      +q = Nat.mul(Lemmas.pow2(p), 4n)
      +nn = U32.to_nat(n)
      +hdp = MNat.lt_trans(p, 1n+p, 31n, MNat.lt_succ_self(p), hd)
      +lt : MNat.lt(nn, q) = (%half_nat(p, hd) : MNat.lt(nn, _); Bound.u32_lt_bound(n, big, ec))
      zs : Lane.Zero(Lane.drop_s(nn, bytes_of(x)) ++ bytes_of(y)) = (
        %MNat.sub_eq_zero_of_le(nn, q, MNat.le_of_lt(nn, q, lt)) : Lane.Zero(Lane.drop_s(nn, bytes_of(x)) ++ Lane.drop_s(_, bytes_of(y)))
        %len_bytes(p, x, lx) : Lane.Zero(Lane.drop_s(nn, bytes_of(x)) ++ Lane.drop_s(Nat.sub(nn, _), bytes_of(y)))
        %drop_append(nn, bytes_of(x), bytes_of(y)) : Lane.Zero(_)
        z)
      +parts = zero_split(Lane.drop_s(nn, bytes_of(x)), bytes_of(y), zs)
      +cx = zero_canon(p, x, n, U32.is_lt(n, half_u(p)), {==}, triple(p, x, hx), hdp, zero_left(Lane.drop_s(nn, bytes_of(x)), bytes_of(y), parts))
      +cy = zero_canon(p, y, 0, U32.is_lt(0, half_u(p)), {==}, triple(p, y, hy), hdp, zero_right(Lane.drop_s(nn, bytes_of(x)), bytes_of(y), parts))
      %Equal.sym(U32, U32.min(n, big), n, min_true(n, big, ec)) : {Bool.and(Bytes.canonical.go(p, Tree.reify(U32, x), _), Bytes.canonical.go(p, Tree.reify(U32, y), U32.sub(n, _))) == True{} : Bool}
      %Equal.sym(U32, U32.sub(n, n), 0, sub_self(n)) : {Bool.and(Bytes.canonical.go(p, Tree.reify(U32, x), n), Bytes.canonical.go(p, Tree.reify(U32, y), _)) == True{} : Bool}
      and_true(Bytes.canonical.go(p, Tree.reify(U32, x), n), Bytes.canonical.go(p, Tree.reify(U32, y), 0), cx, cy)
    case 1n++p Tree.Node{+x, +y} False{}:
      (h1, r) = hs
      (hx, hy) = h1
      (h2, h3) = r
      (lx, ly) = h2
      (mx, my) = h3
      +big = U32.shln(4, p)
      +q = Nat.mul(Lemmas.pow2(p), 4n)
      +nn = U32.to_nat(n)
      +hdp = MNat.lt_trans(p, 1n+p, 31n, MNat.lt_succ_self(p), hd)
      +eh = half_nat(p, hd)
      +geb = Bound.u32_ge_bound(n, big, ec)
      +ge : MNat.le(q, nn) = (%eh : MNat.le(_, nn); geb)
      +elen = len_bytes(p, x, lx)
      +es : {U32.to_nat(U32.sub(n, big)) == Nat.sub(nn, String.length(bytes_of(x))) : Nat} = (
        %Equal.sym(Nat, String.length(bytes_of(x)), q, elen) : {U32.to_nat(U32.sub(n, big)) == Nat.sub(nn, _) : Nat}
        %eh : {U32.to_nat(U32.sub(n, big)) == Nat.sub(nn, _) : Nat}
        Lemmas.u32_sub_nat(n, big, geb))
      +past : MNat.le(String.length(bytes_of(x)), nn) = (%Equal.sym(Nat, String.length(bytes_of(x)), q, elen) : MNat.le(_, nn); ge)
      zy : Lane.Zero(Lane.drop_s(U32.to_nat(U32.sub(n, big)), bytes_of(y))) = (
        %Equal.sym(Nat, U32.to_nat(U32.sub(n, big)), Nat.sub(nn, String.length(bytes_of(x))), es) : Lane.Zero(Lane.drop_s(_, bytes_of(y)))
        %Lane.drop_past(nn, bytes_of(x), past) : Lane.Zero(_ ++ Lane.drop_s(Nat.sub(nn, String.length(bytes_of(x))), bytes_of(y)))
        %drop_append(nn, bytes_of(x), bytes_of(y)) : Lane.Zero(_)
        z)
      zx : Lane.Zero(Lane.drop_s(U32.to_nat(big), bytes_of(x))) = (
        %Equal.sym(Nat, U32.to_nat(big), q, eh) : Lane.Zero(Lane.drop_s(_, bytes_of(x)))
        %len_bytes(p, x, mx) : Lane.Zero(Lane.drop_s(_, bytes_of(x)))
        %Equal.sym(String, Lane.drop_s(String.length(bytes_of(x)), bytes_of(x)), SNil{}, Lane.drop_past(String.length(bytes_of(x)), bytes_of(x), MNat.le_refl(String.length(bytes_of(x))))) : Lane.Zero(_)
        Unit{})
      +cx = zero_canon(p, x, big, U32.is_lt(big, half_u(p)), {==}, triple(p, x, hx), hdp, zx)
      +cy = zero_canon(p, y, U32.sub(n, big), U32.is_lt(U32.sub(n, big), half_u(p)), {==}, triple(p, y, hy), hdp, zy)
      %Equal.sym(U32, U32.min(n, big), big, min_false(n, big, ec)) : {Bool.and(Bytes.canonical.go(p, Tree.reify(U32, x), _), Bytes.canonical.go(p, Tree.reify(U32, y), U32.sub(n, _))) == True{} : Bool}
      and_true(Bytes.canonical.go(p, Tree.reify(U32, x), big), Bytes.canonical.go(p, Tree.reify(U32, y), U32.sub(n, big)), cx, cy)

def take_s(k: Nat, s: String) -> String:
  match k:
    case 0n:
      SNil{}
    case 1n+p:
      match s:
        case SNil{}:
          SNil{}
        case SCon{c, t}:
          SCon{c, take_s(p, t)}

def byte_at_take(n: Nat, +s: String, +i: Nat, h: MNat.lt(i, n)) ->
    {byte_at(take_s(n, s), i) == byte_at(s, i) : U32}:
  match n s i:
    case 0n x j:
      Empty.absurd({byte_at(take_s(0n, x), j) == byte_at(x, j) : U32}, MNat.lt_zero(j)(h))
    case 1n+p SNil{} j:
      {==}
    case 1n+p SCon{Chr{c}, t} 0n:
      {==}
    case 1n+p SCon{Chr{c}, t} 1n+j:
      byte_at_take(p, t, j, h)

def take_append_len(+a: String, +b: String) -> {take_s(String.length(a), a ++ b) == a : String}:
  match a:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      Equal.cong(String, String, r => SCon{c, r}, take_s(String.length(t), t ++ b), t, take_append_len(t, b))

def drop_append_len(+a: String, +b: String) -> {Lane.drop_s(String.length(a), a ++ b) == b : String}:
  match a:
    case SNil{}:
      {==}
    case SCon{c, +t}:
      drop_append_len(t, b)

def take_drop(k: Nat, +s: String) -> {take_s(k, s) ++ Lane.drop_s(k, s) == s : String}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      match s:
        case SNil{}:
          {==}
        case SCon{+c, +t}:
          Equal.cong(String, String, r => SCon{c, r}, take_s(p, t) ++ Lane.drop_s(p, t), t, take_drop(p, t))

def length_take(k: Nat, +s: String, h: MNat.le(k, String.length(s))) -> {String.length(take_s(k, s)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      match s:
        case SNil{}:
          Empty.absurd({String.length(take_s(1n+p, SNil{})) == 1n+p : Nat}, MBool.false_ne_true()(h))
        case SCon{c, +t}:
          Equal.cong(Nat, Nat, r => 1n+r, String.length(take_s(p, t)), p, length_take(p, t, h))

def length_drop(k: Nat, +s: String) -> {String.length(Lane.drop_s(k, s)) == Nat.sub(String.length(s), k) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, Nat.sub(String.length(s), 0n), String.length(s), MNat.sub_zero(String.length(s)))
    case 1n+p:
      match s:
        case SNil{}:
          {==}
        case SCon{c, +t}:
          length_drop(p, t)

def zero_unique(+x: String, +y: String, zx: Lane.Zero(x), zy: Lane.Zero(y), +e: {String.length(x) == String.length(y) : Nat}) -> {x == y : String}:
  match x y:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{c, t}:
      Empty.absurd({SNil{} == SCon{c, t} : String}, MNat.zero_ne_succ(String.length(t))(e))
    case SCon{c, t} SNil{}:
      Empty.absurd({SCon{c, t} == SNil{} : String}, MNat.succ_ne_zero(String.length(t))(e))
    case SCon{Chr{+c}, +t} SCon{Chr{+d}, +u}:
      (hc, zt) = zx
      (hd, zu) = zy
      +et = zero_unique(t, u, zt, zu, MNat.succ_inj(String.length(t), String.length(u), e))
      %Equal.sym(U32, c, 0, hc) : {SCon{Chr{_}, t} == SCon{Chr{d}, u} : String}
      %Equal.sym(U32, d, 0, hd) : {SCon{Chr{0}, t} == SCon{Chr{_}, u} : String}
      %et : {SCon{Chr{0}, t} == SCon{Chr{0}, _} : String}
      {==}

def byte_at_drop(k: Nat, +s: String) -> {byte_at(s, k) == byte_at(Lane.drop_s(k, s), 0n) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      match s:
        case SNil{}:
          {==}
        case SCon{Chr{c}, +t}:
          byte_at_drop(p, t)

def drop_succ(k: Nat, +s: String) -> {Lane.drop_s(1n+k, s) == Lane.tail_str(Lane.drop_s(k, s)) : String}:
  match k s:
    case 0n SNil{}:
      {==}
    case 0n SCon{c, t}:
      {==}
    case 1n+p SNil{}:
      {==}
    case 1n+p SCon{c, +t}:
      drop_succ(p, t)

def mask_append(+a: String, +b: String) -> {Packed.mask(a ++ b) == Packed.mask(a) ++ Packed.mask(b) : String}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      Equal.cong(String, String, r => SCon{Chr{Bytes.b8(c)}, r}, Packed.mask(t ++ b), Packed.mask(t) ++ Packed.mask(b), mask_append(t, b))

def mask_take(k: Nat, +s: String) -> {Packed.mask(take_s(k, s)) == take_s(k, Packed.mask(s)) : String}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      match s:
        case SNil{}:
          {==}
        case SCon{Chr{+c}, +t}:
          Equal.cong(String, String, r => SCon{Chr{Bytes.b8(c)}, r}, Packed.mask(take_s(p, t)), take_s(p, Packed.mask(t)), mask_take(p, t))

def mask_bytes(+t: Tree.Tree<U32>) -> {Packed.mask(bytes_of(t)) == bytes_of(t) : String}:
  match t:
    case Tree.Leaf{+w}:
      Lane.mask_lanes(4n, w)
    case Tree.Node{+x, +y}:
      %Equal.sym(String, Packed.mask(bytes_of(x) ++ bytes_of(y)), Packed.mask(bytes_of(x)) ++ Packed.mask(bytes_of(y)), mask_append(bytes_of(x), bytes_of(y))) : {_ == bytes_of(x) ++ bytes_of(y) : String}
      %Equal.sym(String, Packed.mask(bytes_of(x)), bytes_of(x), mask_bytes(x)) : {_ ++ Packed.mask(bytes_of(y)) == bytes_of(x) ++ bytes_of(y) : String}
      %Equal.sym(String, Packed.mask(bytes_of(y)), bytes_of(y), mask_bytes(y)) : {bytes_of(x) ++ _ == bytes_of(x) ++ bytes_of(y) : String}
      {==}

def prefix_eq(+a: String, +b: String, +c: String, +d: String, +el: {String.length(a) == String.length(c) : Nat}, +e: {a ++ b == c ++ d : String}) -> {a == c : String}:
  Equal.trans(String, a, take_s(String.length(a), a ++ b), c, Equal.sym(String, take_s(String.length(a), a ++ b), a, take_append_len(a, b)),
    Equal.trans(String, take_s(String.length(a), a ++ b), take_s(String.length(a), c ++ d), c, Equal.cong(String, String, s => take_s(String.length(a), s), a ++ b, c ++ d, e),
      (%Equal.sym(Nat, String.length(a), String.length(c), el) : {take_s(_, c ++ d) == c : String}
       take_append_len(c, d))))

def suffix_eq(+a: String, +b: String, +c: String, +d: String, +el: {String.length(a) == String.length(c) : Nat}, +e: {a ++ b == c ++ d : String}) -> {b == d : String}:
  Equal.trans(String, b, Lane.drop_s(String.length(a), a ++ b), d, Equal.sym(String, Lane.drop_s(String.length(a), a ++ b), b, drop_append_len(a, b)),
    Equal.trans(String, Lane.drop_s(String.length(a), a ++ b), Lane.drop_s(String.length(a), c ++ d), d, Equal.cong(String, String, s => Lane.drop_s(String.length(a), s), a ++ b, c ++ d, e),
      (%Equal.sym(Nat, String.length(a), String.length(c), el) : {Lane.drop_s(_, c ++ d) == d : String}
       drop_append_len(c, d))))

# Two balanced trees of the same depth with the same lanes are the same tree.
def ext(d: Nat, +ta: Tree.Tree<U32>, +tb: Tree.Tree<U32>, sa: Shape3(d, ta), sb: Shape3(d, tb), +e: {bytes_of(ta) == bytes_of(tb) : String}) -> {ta == tb : Tree.Tree<U32>}:
  match d ta tb:
    case 0n Tree.Leaf{+wa} Tree.Leaf{+wb}:
      Equal.cong(U32, Tree.Tree<U32>, w => Tree.Leaf{w}, wa, wb, Lane.ext(4n, wa, wb, Lane.full(wa), Lane.full(wb), e))
    case 0n Tree.Node{x, y} _:
      (h1, r) = sa
      match h1:
    case 0n Tree.Leaf{w} Tree.Node{x, y}:
      (h1, r) = sb
      match h1:
    case 1n+p Tree.Leaf{w} _:
      (h1, r) = sa
      match h1:
    case 1n+p Tree.Node{x, y} Tree.Leaf{w}:
      (h1, r) = sb
      match h1:
    case 1n++p Tree.Node{+xa, +ya} Tree.Node{+xb, +yb}:
      (a1, ar) = sa
      (hxa, hya) = a1
      (a2, a3) = ar
      (lxa, lya) = a2
      (b1, br) = sb
      (hxb, hyb) = b1
      (b2, b3) = br
      (lxb, lyb) = b2
      +el = Equal.trans(Nat, String.length(bytes_of(xa)), Nat.mul(Lemmas.pow2(p), 4n), String.length(bytes_of(xb)), len_bytes(p, xa, lxa), Equal.sym(Nat, String.length(bytes_of(xb)), Nat.mul(Lemmas.pow2(p), 4n), len_bytes(p, xb, lxb)))
      +rx = ext(p, xa, xb, triple(p, xa, hxa), triple(p, xb, hxb), prefix_eq(bytes_of(xa), bytes_of(ya), bytes_of(xb), bytes_of(yb), el, e))
      +ry = ext(p, ya, yb, triple(p, ya, hya), triple(p, yb, hyb), suffix_eq(bytes_of(xa), bytes_of(ya), bytes_of(xb), bytes_of(yb), el, e))
      %rx : {Tree.Node{xa, ya} == Tree.Node{_, yb} : Tree.Tree<U32>}
      %ry : {Tree.Node{xa, ya} == Tree.Node{xa, _} : Tree.Tree<U32>}
      {==}

def take_append(k: Nat, +a: String, +b: String) -> {take_s(k, a ++ b) == take_s(k, a) ++ take_s(Nat.sub(k, String.length(a)), b) : String}:
  match k:
    case 0n:
      {==}
    case 1n+q:
      match a:
        case SNil{}:
          {==}
        case SCon{+c, +t}:
          Equal.cong(String, String, r => SCon{c, r}, take_s(q, t ++ b), take_s(q, t) ++ take_s(Nat.sub(q, String.length(t)), b), take_append(q, t, b))

def take_past(k: Nat, +a: String, h: MNat.le(String.length(a), k)) -> {take_s(k, a) == a : String}:
  match k a:
    case 0n SNil{}:
      {==}
    case 0n SCon{c, t}:
      Empty.absurd({take_s(0n, SCon{c, t}) == SCon{c, t} : String}, MBool.false_ne_true()(h))
    case 1n+q SNil{}:
      {==}
    case 1n+q SCon{+c, +t}:
      Equal.cong(String, String, r => SCon{c, r}, take_s(q, t), t, take_past(q, t, h))

def splice(+b: String, +a: Nat, +l: String) -> String:
  take_s(a, b) ++ (l ++ Lane.drop_s(Nat.add(a, 4n), b))

def setnorm(+d: Nat, +t: Tree.Tree<U32>, +k: U32, +w: U32, sh: Bound.shape(d, Packed.as_bits(t)), +hd: MNat.lt(d, 32n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d))) -> {Packed.set(t, k, w) == Packed.set.go(t, Bound.size(Bound.zeros(d)), k, w, U32.is_lt(k, U32.shr(Bound.size(Bound.zeros(d))))) : Tree.Tree<U32>}:
  +s = Bound.size(Bound.zeros(d))
  +en = Equal.trans(U32, Tree.size(U32, t), Bound.size(Packed.as_bits(t)), s, Packed.as_bits_size(t), Bound.shape_size(d, Packed.as_bits(t), sh))
  %Equal.sym(U32, Tree.size(U32, t), s, en) : {Packed.set.go(t, _, Tree.J(k, _), w, Tree.Z(k, _)) == Packed.set.go(t, s, k, w, U32.is_lt(k, U32.shr(s))) : Tree.Tree<U32>}
  %Equal.sym(U32, U32.and(k, U32.sub(s, 1)), k, Bound.in_range_mask(d, k, hd, hk)) : {Packed.set.go(t, s, _, w, U32.is_lt(_, U32.shr(s))) == Packed.set.go(t, s, k, w, U32.is_lt(k, U32.shr(s))) : Tree.Tree<U32>}
  {==}

def set_left.root(+p: Nat, +x: Tree.Tree<U32>, +y: Tree.Tree<U32>, +k: U32, +w: U32, +hd: MNat.lt(1n+p, 32n), hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(p))) -> {Packed.set.go(Tree.Node{x, y}, Bound.size(Bound.zeros(1n+p)), k, w, U32.is_lt(k, U32.shr(Bound.size(Bound.zeros(1n+p))))) == Tree.Node{Packed.set.go(x, Bound.size(Bound.zeros(p)), k, w, U32.is_lt(k, U32.shr(Bound.size(Bound.zeros(p))))), y} : Tree.Tree<U32>}:
  +s1 = Bound.size(Bound.zeros(1n+p))
  +s0 = Bound.size(Bound.zeros(p))
  +e = Equal.trans(Bool, U32.is_lt(k, U32.shr(s1)), U32.is_lt(k, s0), True{}, Equal.cong(U32, Bool, z => U32.is_lt(k, z), U32.shr(s1), s0, Bound.zeros_half(p, hd)), Bound.below_size(p, k, Bound.child_depth(p, hd), hk))
  %Equal.sym(Bool, U32.is_lt(k, U32.shr(s1)), True{}, e) : {Packed.set.go(Tree.Node{x, y}, s1, k, w, _) == Tree.Node{Packed.set.go(x, s0, k, w, U32.is_lt(k, U32.shr(s0))), y} : Tree.Tree<U32>}
  %Equal.sym(U32, U32.shr(s1), s0, Bound.zeros_half(p, hd)) : {Tree.Node{Packed.set.go(x, _, k, w, U32.is_lt(k, U32.shr(_))), y} == Tree.Node{Packed.set.go(x, s0, k, w, U32.is_lt(k, U32.shr(s0))), y} : Tree.Tree<U32>}
  {==}

def set_right.root(+p: Nat, +x: Tree.Tree<U32>, +y: Tree.Tree<U32>, +k: U32, +w: U32, +hd: MNat.lt(1n+p, 32n), e: {U32.is_lt(k, U32.shr(Bound.size(Bound.zeros(1n+p)))) == False{} : Bool}) -> {Packed.set.go(Tree.Node{x, y}, Bound.size(Bound.zeros(1n+p)), k, w, U32.is_lt(k, U32.shr(Bound.size(Bound.zeros(1n+p))))) == Tree.Node{x, Packed.set.go(y, Bound.size(Bound.zeros(p)), U32.sub(k, Bound.size(Bound.zeros(p))), w, U32.is_lt(U32.sub(k, Bound.size(Bound.zeros(p))), U32.shr(Bound.size(Bound.zeros(p)))))} : Tree.Tree<U32>}:
  +s1 = Bound.size(Bound.zeros(1n+p))
  +s0 = Bound.size(Bound.zeros(p))
  %Equal.sym(Bool, U32.is_lt(k, U32.shr(s1)), False{}, e) : {Packed.set.go(Tree.Node{x, y}, s1, k, w, _) == Tree.Node{x, Packed.set.go(y, s0, U32.sub(k, s0), w, U32.is_lt(U32.sub(k, s0), U32.shr(s0)))} : Tree.Tree<U32>}
  %Equal.sym(U32, U32.shr(s1), s0, Bound.zeros_half(p, hd)) : {Tree.Node{x, Packed.set.go(y, _, U32.sub(k, _), w, U32.is_lt(U32.sub(k, _), U32.shr(_)))} == Tree.Node{x, Packed.set.go(y, s0, U32.sub(k, s0), w, U32.is_lt(U32.sub(k, s0), U32.shr(s0)))} : Tree.Tree<U32>}
  {==}

def set_left(+p: Nat, +x: Tree.Tree<U32>, +y: Tree.Tree<U32>, +k: U32, +w: U32, hs: Bound.shape(1n+p, Packed.as_bits(Tree.Node{x, y})) & Bound.shape(1n+p, Packed.as_bits(Tree.Node{x, y})), +hd: MNat.lt(1n+p, 32n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(p))) -> {Packed.set(Tree.Node{x, y}, k, w) == Tree.Node{Packed.set(x, k, w), y} : Tree.Tree<U32>}:
  (h1, h2) = hs
  (hx, hy) = h2
  +hk1 = MNat.lt_trans(U32.to_nat(k), Lemmas.pow2(p), Lemmas.pow2(1n+p), hk, Field.pow2_lt(p, 1n+p, MNat.lt_succ_self(p)))
  +s1 = Bound.size(Bound.zeros(1n+p))
  +s0 = Bound.size(Bound.zeros(p))
  +mid = Packed.set.go(Tree.Node{x, y}, s1, k, w, U32.is_lt(k, U32.shr(s1)))
  +low = Packed.set.go(x, s0, k, w, U32.is_lt(k, U32.shr(s0)))
  Equal.trans(Tree.Tree<U32>, Packed.set(Tree.Node{x, y}, k, w), mid, Tree.Node{Packed.set(x, k, w), y}, setnorm(1n+p, Tree.Node{x, y}, k, w, h1, hd, hk1),
    Equal.trans(Tree.Tree<U32>, mid, Tree.Node{low, y}, Tree.Node{Packed.set(x, k, w), y}, set_left.root(p, x, y, k, w, hd, hk),
      Equal.cong(Tree.Tree<U32>, Tree.Tree<U32>, z => Tree.Node{z, y}, low, Packed.set(x, k, w), Equal.sym(Tree.Tree<U32>, Packed.set(x, k, w), low, setnorm(p, x, k, w, hx, Bound.child_depth(p, hd), hk)))))

def set_right(+p: Nat, +x: Tree.Tree<U32>, +y: Tree.Tree<U32>, +k: U32, +w: U32, hs: Bound.shape(1n+p, Packed.as_bits(Tree.Node{x, y})) & Bound.shape(1n+p, Packed.as_bits(Tree.Node{x, y})), +hd: MNat.lt(1n+p, 32n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(1n+p)), +ge: MNat.le(Lemmas.pow2(p), U32.to_nat(k))) -> {Packed.set(Tree.Node{x, y}, k, w) == Tree.Node{x, Packed.set(y, U32.sub(k, Bound.size(Bound.zeros(p))), w)} : Tree.Tree<U32>}:
  (h1, h2) = hs
  (hx, hy) = h2
  +s1 = Bound.size(Bound.zeros(1n+p))
  +s0 = Bound.size(Bound.zeros(p))
  +j = U32.sub(k, s0)
  +e = high_branch(p, k, hd, ge)
  +mid = Packed.set.go(Tree.Node{x, y}, s1, k, w, U32.is_lt(k, U32.shr(s1)))
  +high = Packed.set.go(y, s0, j, w, U32.is_lt(j, U32.shr(s0)))
  Equal.trans(Tree.Tree<U32>, Packed.set(Tree.Node{x, y}, k, w), mid, Tree.Node{x, Packed.set(y, j, w)}, setnorm(1n+p, Tree.Node{x, y}, k, w, h1, hd, hk),
    Equal.trans(Tree.Tree<U32>, mid, Tree.Node{x, high}, Tree.Node{x, Packed.set(y, j, w)}, set_right.root(p, x, y, k, w, hd, e),
      Equal.cong(Tree.Tree<U32>, Tree.Tree<U32>, z => Tree.Node{x, z}, high, Packed.set(y, j, w), Equal.sym(Tree.Tree<U32>, Packed.set(y, j, w), high, setnorm(p, y, j, w, hy, Bound.child_depth(p, hd), Bound.high_bound(p, k, hd, hk, e))))))

def half_w(d: Nat) -> Nat:
  match d:
    case 0n:
      0n
    case 1n+p:
      Lemmas.pow2(p)

# Writing word k replaces lanes 4k..4k+3 and nothing else.
def set_bytes(d: Nat, +t: Tree.Tree<U32>, +k: U32, +w: U32, c: Bool, +ec: {Nat.is_lt(U32.to_nat(k), half_w(d)) == c : Bool}, hs: Shape3(d, t), +hd: MNat.lt(d, 31n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d))) -> {bytes_of(Packed.set(t, k, w)) == splice(bytes_of(t), Nat.mul(U32.to_nat(k), 4n), Lane.lanes(4n, w)) : String}:
  match d t c:
    case 0n Tree.Leaf{+v} _:
      %Equal.sym(Nat, U32.to_nat(k), 0n, Bound.lt_one_zero(U32.to_nat(k), hk)) : {bytes_of(Packed.set(Tree.Leaf{v}, k, w)) == splice(bytes_of(Tree.Leaf{v}), Nat.mul(_, 4n), Lane.lanes(4n, w)) : String}
      {==}
    case 0n Tree.Node{x, y} _:
      (h1, r) = hs
      match h1:
    case 1n+p Tree.Leaf{v} _:
      (h1, r) = hs
      match h1:
    case 1n++p Tree.Node{+x, +y} True{}:
      (h1, r) = hs
      (h2, h3) = r
      (hx, hy) = h2
      (lx, ly) = h3
      +kk = U32.to_nat(k)
      +a = Nat.mul(kk, 4n)
      +q = Nat.mul(Lemmas.pow2(p), 4n)
      +l = Lane.lanes(4n, w)
      +bx = bytes_of(x)
      +by = bytes_of(y)
      +hd32 = MNat.lt_trans(1n+p, 31n, 32n, hd, {==})
      +hdp = MNat.lt_trans(p, 1n+p, 31n, MNat.lt_succ_self(p), hd)
      +hl : MNat.lt(kk, Lemmas.pow2(p)) = ec
      +elen = len_bytes(p, x, lx)
      +fit : MNat.le(Nat.add(a, 4n), String.length(bx)) = (
        %Equal.sym(Nat, String.length(bx), q, elen) : MNat.le(Nat.add(a, 4n), _)
        %MNat.add_comm(4n, a) : MNat.le(_, q)
        MNat.mul_le_mul_right(1n+kk, Lemmas.pow2(p), 4n, MNat.succ_le_of_lt(kk, Lemmas.pow2(p), hl)))
      +fit0 : MNat.le(a, String.length(bx)) = MNat.le_trans(a, Nat.add(a, 4n), String.length(bx), MNat.le_add_right(a, 4n), fit)
      +ih = set_bytes(p, x, k, w, Nat.is_lt(kk, half_w(p)), {==}, triple(p, x, hx), hdp, hl)
      +et : {take_s(a, bx ++ by) == take_s(a, bx) : String} = (
        %Equal.sym(String, take_s(a, bx ++ by), take_s(a, bx) ++ take_s(Nat.sub(a, String.length(bx)), by), take_append(a, bx, by)) : {_ == take_s(a, bx) : String}
        %Equal.sym(Nat, Nat.sub(a, String.length(bx)), 0n, MNat.sub_eq_zero_of_le(a, String.length(bx), fit0)) : {take_s(a, bx) ++ take_s(_, by) == take_s(a, bx) : String}
        Packed.append_nil(take_s(a, bx)))
      +ed : {Lane.drop_s(Nat.add(a, 4n), bx ++ by) == Lane.drop_s(Nat.add(a, 4n), bx) ++ by : String} = (
        %Equal.sym(String, Lane.drop_s(Nat.add(a, 4n), bx ++ by), Lane.drop_s(Nat.add(a, 4n), bx) ++ Lane.drop_s(Nat.sub(Nat.add(a, 4n), String.length(bx)), by), drop_append(Nat.add(a, 4n), bx, by)) : {_ == Lane.drop_s(Nat.add(a, 4n), bx) ++ by : String}
        %Equal.sym(Nat, Nat.sub(Nat.add(a, 4n), String.length(bx)), 0n, MNat.sub_eq_zero_of_le(Nat.add(a, 4n), String.length(bx), fit)) : {Lane.drop_s(Nat.add(a, 4n), bx) ++ Lane.drop_s(_, by) == Lane.drop_s(Nat.add(a, 4n), bx) ++ by : String}
        {==})
      %Equal.sym(Tree.Tree<U32>, Packed.set(Tree.Node{x, y}, k, w), Tree.Node{Packed.set(x, k, w), y}, set_left(p, x, y, k, w, Bound.shape_copy(1n+p, Packed.as_bits(Tree.Node{x, y}), h1), hd32, hl)) : {bytes_of(_) == splice(bx ++ by, a, l) : String}
      %Equal.sym(String, bytes_of(Packed.set(x, k, w)), splice(bx, a, l), ih) : {_ ++ by == splice(bx ++ by, a, l) : String}
      %Equal.sym(String, take_s(a, bx ++ by), take_s(a, bx), et) : {(take_s(a, bx) ++ (l ++ Lane.drop_s(Nat.add(a, 4n), bx))) ++ by == _ ++ (l ++ Lane.drop_s(Nat.add(a, 4n), bx ++ by)) : String}
      %Equal.sym(String, Lane.drop_s(Nat.add(a, 4n), bx ++ by), Lane.drop_s(Nat.add(a, 4n), bx) ++ by, ed) : {(take_s(a, bx) ++ (l ++ Lane.drop_s(Nat.add(a, 4n), bx))) ++ by == take_s(a, bx) ++ (l ++ _) : String}
      %Equal.sym(String, (take_s(a, bx) ++ (l ++ Lane.drop_s(Nat.add(a, 4n), bx))) ++ by, take_s(a, bx) ++ ((l ++ Lane.drop_s(Nat.add(a, 4n), bx)) ++ by), Packed.append_assoc(take_s(a, bx), l ++ Lane.drop_s(Nat.add(a, 4n), bx), by)) : {_ == take_s(a, bx) ++ (l ++ (Lane.drop_s(Nat.add(a, 4n), bx) ++ by)) : String}
      %Equal.sym(String, (l ++ Lane.drop_s(Nat.add(a, 4n), bx)) ++ by, l ++ (Lane.drop_s(Nat.add(a, 4n), bx) ++ by), Packed.append_assoc(l, Lane.drop_s(Nat.add(a, 4n), bx), by)) : {take_s(a, bx) ++ _ == take_s(a, bx) ++ (l ++ (Lane.drop_s(Nat.add(a, 4n), bx) ++ by)) : String}
      {==}
    case 1n++p Tree.Node{+x, +y} False{}:
      (h1, r) = hs
      (h2, h3) = r
      (hx, hy) = h2
      (lx, ly) = h3
      +kk = U32.to_nat(k)
      +a = Nat.mul(kk, 4n)
      +pp = Lemmas.pow2(p)
      +q = Nat.mul(pp, 4n)
      +l = Lane.lanes(4n, w)
      +bx = bytes_of(x)
      +by = bytes_of(y)
      +s0 = Bound.size(Bound.zeros(p))
      +j = U32.sub(k, s0)
      +hd32 = MNat.lt_trans(1n+p, 31n, 32n, hd, {==})
      +hdp = MNat.lt_trans(p, 1n+p, 31n, MNat.lt_succ_self(p), hd)
      +ge : MNat.le(pp, kk) = MNat.le_of_not_lt(kk, pp, ec)
      +es0 = Bound.zeros_size_nat(p, Bound.child_depth(p, hd32))
      +ges0 : MNat.le(U32.to_nat(s0), kk) = (%Equal.sym(Nat, U32.to_nat(s0), pp, es0) : MNat.le(_, kk); ge)
      +ej : {U32.to_nat(j) == Nat.sub(kk, pp) : Nat} = (%es0 : {U32.to_nat(j) == Nat.sub(kk, _) : Nat}; Lemmas.u32_sub_nat(k, s0, ges0))
      +hj : MNat.lt(U32.to_nat(j), pp) = (%Equal.sym(Nat, U32.to_nat(j), Nat.sub(kk, pp), ej) : MNat.lt(_, pp); Bound.high_lt_half(kk, pp, ge, hk))
      +elen = len_bytes(p, x, lx)
      +ga : MNat.le(String.length(bx), a) = (%Equal.sym(Nat, String.length(bx), q, elen) : MNat.le(_, a); MNat.mul_le_mul_right(pp, kk, 4n, ge))
      +ga4 : MNat.le(String.length(bx), Nat.add(a, 4n)) = MNat.le_trans(String.length(bx), a, Nat.add(a, 4n), ga, MNat.le_add_right(a, 4n))
      +aj : {Nat.mul(U32.to_nat(j), 4n) == Nat.sub(a, String.length(bx)) : Nat} = (
        %Equal.sym(Nat, U32.to_nat(j), Nat.sub(kk, pp), ej) : {Nat.mul(_, 4n) == Nat.sub(a, String.length(bx)) : Nat}
        %Equal.sym(Nat, String.length(bx), q, elen) : {Nat.mul(Nat.sub(kk, pp), 4n) == Nat.sub(a, _) : Nat}
        MNat.sub_mul(kk, pp, 4n))
      +aj4 : {Nat.add(Nat.mul(U32.to_nat(j), 4n), 4n) == Nat.sub(Nat.add(a, 4n), String.length(bx)) : Nat} = (
        %Equal.sym(Nat, Nat.mul(U32.to_nat(j), 4n), Nat.sub(a, String.length(bx)), aj) : {Nat.add(_, 4n) == Nat.sub(Nat.add(a, 4n), String.length(bx)) : Nat}
        Equal.sym(Nat, Nat.sub(Nat.add(a, 4n), String.length(bx)), Nat.add(Nat.sub(a, String.length(bx)), 4n), MNat.sub_add_comm(a, 4n, String.length(bx), ga)))
      +ih = set_bytes(p, y, j, w, Nat.is_lt(U32.to_nat(j), half_w(p)), {==}, triple(p, y, hy), hdp, hj)
      +et : {take_s(a, bx ++ by) == bx ++ take_s(Nat.mul(U32.to_nat(j), 4n), by) : String} = (
        %Equal.sym(String, take_s(a, bx ++ by), take_s(a, bx) ++ take_s(Nat.sub(a, String.length(bx)), by), take_append(a, bx, by)) : {_ == bx ++ take_s(Nat.mul(U32.to_nat(j), 4n), by) : String}
        %Equal.sym(String, take_s(a, bx), bx, take_past(a, bx, ga)) : {_ ++ take_s(Nat.sub(a, String.length(bx)), by) == bx ++ take_s(Nat.mul(U32.to_nat(j), 4n), by) : String}
        %Equal.sym(Nat, Nat.mul(U32.to_nat(j), 4n), Nat.sub(a, String.length(bx)), aj) : {bx ++ take_s(Nat.sub(a, String.length(bx)), by) == bx ++ take_s(_, by) : String}
        {==})
      +ed : {Lane.drop_s(Nat.add(a, 4n), bx ++ by) == Lane.drop_s(Nat.add(Nat.mul(U32.to_nat(j), 4n), 4n), by) : String} = (
        %Equal.sym(String, Lane.drop_s(Nat.add(a, 4n), bx ++ by), Lane.drop_s(Nat.add(a, 4n), bx) ++ Lane.drop_s(Nat.sub(Nat.add(a, 4n), String.length(bx)), by), drop_append(Nat.add(a, 4n), bx, by)) : {_ == Lane.drop_s(Nat.add(Nat.mul(U32.to_nat(j), 4n), 4n), by) : String}
        %Equal.sym(String, Lane.drop_s(Nat.add(a, 4n), bx), SNil{}, Lane.drop_past(Nat.add(a, 4n), bx, ga4)) : {_ ++ Lane.drop_s(Nat.sub(Nat.add(a, 4n), String.length(bx)), by) == Lane.drop_s(Nat.add(Nat.mul(U32.to_nat(j), 4n), 4n), by) : String}
        %Equal.sym(Nat, Nat.add(Nat.mul(U32.to_nat(j), 4n), 4n), Nat.sub(Nat.add(a, 4n), String.length(bx)), aj4) : {Lane.drop_s(Nat.sub(Nat.add(a, 4n), String.length(bx)), by) == Lane.drop_s(_, by) : String}
        {==})
      %Equal.sym(Tree.Tree<U32>, Packed.set(Tree.Node{x, y}, k, w), Tree.Node{x, Packed.set(y, j, w)}, set_right(p, x, y, k, w, Bound.shape_copy(1n+p, Packed.as_bits(Tree.Node{x, y}), h1), hd32, hk, ge)) : {bytes_of(_) == splice(bx ++ by, a, l) : String}
      %Equal.sym(String, bytes_of(Packed.set(y, j, w)), splice(by, Nat.mul(U32.to_nat(j), 4n), l), ih) : {bx ++ _ == splice(bx ++ by, a, l) : String}
      %Equal.sym(String, take_s(a, bx ++ by), bx ++ take_s(Nat.mul(U32.to_nat(j), 4n), by), et) : {bx ++ splice(by, Nat.mul(U32.to_nat(j), 4n), l) == _ ++ (l ++ Lane.drop_s(Nat.add(a, 4n), bx ++ by)) : String}
      %Equal.sym(String, Lane.drop_s(Nat.add(a, 4n), bx ++ by), Lane.drop_s(Nat.add(Nat.mul(U32.to_nat(j), 4n), 4n), by), ed) : {bx ++ splice(by, Nat.mul(U32.to_nat(j), 4n), l) == (bx ++ take_s(Nat.mul(U32.to_nat(j), 4n), by)) ++ (l ++ _) : String}
      %Equal.sym(String, (bx ++ take_s(Nat.mul(U32.to_nat(j), 4n), by)) ++ (l ++ Lane.drop_s(Nat.add(Nat.mul(U32.to_nat(j), 4n), 4n), by)), bx ++ (take_s(Nat.mul(U32.to_nat(j), 4n), by) ++ (l ++ Lane.drop_s(Nat.add(Nat.mul(U32.to_nat(j), 4n), 4n), by))), Packed.append_assoc(bx, take_s(Nat.mul(U32.to_nat(j), 4n), by), l ++ Lane.drop_s(Nat.add(Nat.mul(U32.to_nat(j), 4n), 4n), by))) : {bx ++ splice(by, Nat.mul(U32.to_nat(j), 4n), l) == _ : String}
      {==}
