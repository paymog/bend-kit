# Public operations against the lane-string model: what each one leaves in the buffer.
import Base
import ./bytes.bend as Bytes
import ./lane-proof.bend as Lane
import ./append-proof.bend as Packed
import ./canonical-model.bend as Model
import ./from-pad-proof.bend as Pad
import ./word-proof.bend as WordModel
import ./reverse-proof.bend as Reverse
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def clone_tree(+t: Tree.Tree<U32>) -> {Array.clone(U32, Tree.reify(U32, t)) == (Tree.reify(U32, t), Tree.reify(U32, t)) : Array<U32> & Array<U32>}:
  match t:
    case Tree.Leaf{x}:
      {==}
    case Tree.Node{+x, +y}:
      %Equal.sym(Array<U32> & Array<U32>, Array.clone(U32, Tree.reify(U32, x)), (Tree.reify(U32, x), Tree.reify(U32, x)), clone_tree(x)) : {Array.clone.node(U32, _, Array.clone(U32, Tree.reify(U32, y))) == (Tree.reify(U32, t), Tree.reify(U32, t)) : Array<U32> & Array<U32>}
      %Equal.sym(Array<U32> & Array<U32>, Array.clone(U32, Tree.reify(U32, y)), (Tree.reify(U32, y), Tree.reify(U32, y)), clone_tree(y)) : {Array.clone.node(U32, (Tree.reify(U32, x), Tree.reify(U32, x)), _) == (Tree.reify(U32, t), Tree.reify(U32, t)) : Array<U32> & Array<U32>}
      {==}

def clone.snapshot(+len: U32, -a: Array<U32>, snap: Tree.Snapshot(U32, a)) -> {Bytes.clone(Bytes.Bytes{len, a}) == (Bytes.Bytes{len, a}, Bytes.Bytes{len, a}) : Bytes.Bytes & Bytes.Bytes}:
  match snap:
    case Tuple{+t, Tuple{+et, u}}:
      %et : {Bytes.clone(Bytes.Bytes{len, _}) == (Bytes.Bytes{len, _}, Bytes.Bytes{len, _}) : Bytes.Bytes & Bytes.Bytes}
      %Equal.sym(Array<U32> & Array<U32>, Array.clone(U32, Tree.reify(U32, t)), (Tree.reify(U32, t), Tree.reify(U32, t)), clone_tree(t)) : {Bytes.clone.of(len, _) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{len, Tree.reify(U32, t)}) : Bytes.Bytes & Bytes.Bytes}
      {==}

# clone hands back two buffers equal to its input, whatever the input holds.
def clone_copies(+len: U32, a: Array<U32>) -> {Bytes.clone(Bytes.Bytes{len, a}) == (Bytes.Bytes{len, a}, Bytes.Bytes{len, a}) : Bytes.Bytes & Bytes.Bytes}:
  clone.snapshot(len, a, Tree.snapshot(U32, a))

def upd_s(s: String, n: Nat, c: Char) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{h, t}:
      match n:
        case 0n:
          SCon{c, t}
        case 1n+p:
          SCon{h, upd_s(t, p, c)}

def upd_left(n: Nat, +a: String, +b: String, +c: Char, h: MNat.lt(n, String.length(a))) -> {upd_s(a ++ b, n, c) == upd_s(a, n, c) ++ b : String}:
  match n a:
    case 0n SNil{}:
      Empty.absurd({upd_s(SNil{} ++ b, 0n, c) == upd_s(SNil{}, 0n, c) ++ b : String}, MBool.false_ne_true()(h))
    case 0n SCon{x, t}:
      {==}
    case 1n+p SNil{}:
      Empty.absurd({upd_s(SNil{} ++ b, 1n+p, c) == upd_s(SNil{}, 1n+p, c) ++ b : String}, MBool.false_ne_true()(h))
    case 1n+p SCon{+x, +t}:
      Equal.cong(String, String, r => SCon{x, r}, upd_s(t ++ b, p, c), upd_s(t, p, c) ++ b, upd_left(p, t, b, c, h))

def upd_right(n: Nat, +a: String, +b: String, +c: Char, h: MNat.le(String.length(a), n)) -> {upd_s(a ++ b, n, c) == a ++ upd_s(b, Nat.sub(n, String.length(a)), c) : String}:
  match n a:
    case 0n SNil{}:
      {==}
    case 0n SCon{x, t}:
      Empty.absurd({upd_s(SCon{x, t} ++ b, 0n, c) == SCon{x, t} ++ upd_s(b, Nat.sub(0n, String.length(SCon{x, t})), c) : String}, MBool.false_ne_true()(h))
    case 1n+p SNil{}:
      {==}
    case 1n+p SCon{+x, +t}:
      Equal.cong(String, String, r => SCon{x, r}, upd_s(t ++ b, p, c), t ++ upd_s(b, Nat.sub(p, String.length(t)), c), upd_right(p, t, b, c, h))

def drop_upd(n: Nat, +s: String, j: Nat, +c: Char, h: MNat.lt(j, n)) -> {Lane.drop_s(n, upd_s(s, j, c)) == Lane.drop_s(n, s) : String}:
  match n:
    case 0n:
      Empty.absurd({Lane.drop_s(0n, upd_s(s, j, c)) == Lane.drop_s(0n, s) : String}, MNat.lt_zero(j)(h))
    case 1n+p:
      match s:
        case SNil{}:
          {==}
        case SCon{x, +t}:
          match j:
            case 0n:
              {==}
            case 1n+q:
              drop_upd(p, t, q, c, h)

def take_upd(n: Nat, +s: String, j: Nat, +c: Char, h: MNat.lt(j, n)) -> {Model.take_s(n, upd_s(s, j, c)) == upd_s(Model.take_s(n, s), j, c) : String}:
  match n:
    case 0n:
      Empty.absurd({Model.take_s(0n, upd_s(s, j, c)) == upd_s(Model.take_s(0n, s), j, c) : String}, MNat.lt_zero(j)(h))
    case 1n+p:
      match s:
        case SNil{}:
          {==}
        case SCon{+x, +t}:
          match j:
            case 0n:
              {==}
            case 1n+q:
              Equal.cong(String, String, r => SCon{x, r}, Model.take_s(p, upd_s(t, q, c)), upd_s(Model.take_s(p, t), q, c), take_upd(p, t, q, c, h))

def set_current.go(+t: Tree.Tree<U32>, +n: U32, +i: U32, +z: Bool) -> {Packed.set.go(t, n, i, Tree.read.go(U32, t, n, i, z), z) == t : Tree.Tree<U32>}:
  match t z:
    case Tree.Leaf{x} _:
      {==}
    case Tree.Node{+xs, +ys} True{}:
      Equal.cong(Tree.Tree<U32>, Tree.Tree<U32>, r => Tree.Node{r, ys}, Packed.set.go(xs, U32.shr(n), i, Tree.read.go(U32, xs, U32.shr(n), i, U32.is_lt(i, U32.shr(U32.shr(n)))), U32.is_lt(i, U32.shr(U32.shr(n)))), xs, set_current.go(xs, U32.shr(n), i, U32.is_lt(i, U32.shr(U32.shr(n)))))
    case Tree.Node{+xs, +ys} False{}:
      Equal.cong(Tree.Tree<U32>, Tree.Tree<U32>, r => Tree.Node{xs, r}, Packed.set.go(ys, U32.shr(n), U32.sub(i, U32.shr(n)), Tree.read.go(U32, ys, U32.shr(n), U32.sub(i, U32.shr(n)), U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n)))), U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n)))), ys, set_current.go(ys, U32.shr(n), U32.sub(i, U32.shr(n)), U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n)))))

def set_current(+t: Tree.Tree<U32>, +k: U32) -> {Packed.set(t, k, Tree.read(U32, t, k)) == t : Tree.Tree<U32>}:
  set_current.go(t, Tree.size(U32, t), Tree.J(k, Tree.size(U32, t)), Tree.Z(k, Tree.size(U32, t)))

# Word k of a balanced tree is lanes 4k..4k+3 of its lane string.
def word_lanes(+d: Nat, +t: Tree.Tree<U32>, +k: U32, hs: Model.Shape3(d, t), +hd: MNat.lt(d, 31n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d))) -> {Lane.lanes(4n, Tree.read(U32, t, k)) == Model.take_s(4n, Lane.drop_s(Nat.mul(U32.to_nat(k), 4n), Model.bytes_of(t))) : String}:
  (h1, r) = hs
  (h2, h3) = r
  +w = Tree.read(U32, t, k)
  +a = Nat.mul(U32.to_nat(k), 4n)
  +bb = Model.bytes_of(t)
  +l = Lane.lanes(4n, w)
  +sp = Model.splice(bb, a, l)
  +eb : {bb == sp : String} = Equal.trans(String, bb, Model.bytes_of(Packed.set(t, k, w)), sp,
    Equal.cong(Tree.Tree<U32>, String, x => Model.bytes_of(x), t, Packed.set(t, k, w), Equal.sym(Tree.Tree<U32>, Packed.set(t, k, w), t, set_current(t, k))),
    Model.set_bytes(d, t, k, w, Nat.is_lt(U32.to_nat(k), Model.half_w(d)), {==}, Model.triple(d, t, h1), hd, hk))
  +ed : {Lane.drop_s(a, sp) == l ++ Lane.drop_s(Nat.add(a, 4n), bb) : String} = Equal.trans(String, Lane.drop_s(a, sp), Lane.drop_s(Nat.add(a, 0n), sp), l ++ Lane.drop_s(Nat.add(a, 4n), bb),
    Equal.cong(Nat, String, n => Lane.drop_s(n, sp), a, Nat.add(a, 0n), Equal.sym(Nat, Nat.add(a, 0n), a, MNat.add_zero(a))),
    Pad.drop_splice(bb, a, 0n, l, Pad.word_fits(d, t, k, h2, hk)))
  %Equal.sym(String, bb, sp, eb) : {l == Model.take_s(4n, Lane.drop_s(a, _)) : String}
  %Equal.sym(String, Lane.drop_s(a, sp), l ++ Lane.drop_s(Nat.add(a, 4n), bb), ed) : {l == Model.take_s(4n, _) : String}
  {==}

def lanes_write(l: Nat, +w: U32, +v: U32, hl: MNat.lt(l, 4n)) -> {Lane.lanes(4n, WordModel.write(w, v, l)) == upd_s(Lane.lanes(4n, w), l, Chr{Bytes.b8(v)}) : String}:
  match l:
    case 0n:
      %Equal.sym(U32, WordModel.read(WordModel.write(w, v, 0n), 0n), U32.and(v, 255), WordModel.same_0(w, v)) : {SCon{Chr{_}, SCon{Chr{WordModel.read(WordModel.write(w, v, 0n), 1n)}, SCon{Chr{WordModel.read(WordModel.write(w, v, 0n), 2n)}, SCon{Chr{WordModel.read(WordModel.write(w, v, 0n), 3n)}, SNil{}}}}} == upd_s(Lane.lanes(4n, w), 0n, Chr{Bytes.b8(v)}) : String}
      %Equal.sym(U32, WordModel.read(WordModel.write(w, v, 0n), 1n), WordModel.read(w, 1n), WordModel.other_0_1(w, v)) : {SCon{Chr{U32.and(v, 255)}, SCon{Chr{_}, SCon{Chr{WordModel.read(WordModel.write(w, v, 0n), 2n)}, SCon{Chr{WordModel.read(WordModel.write(w, v, 0n), 3n)}, SNil{}}}}} == upd_s(Lane.lanes(4n, w), 0n, Chr{Bytes.b8(v)}) : String}
      %Equal.sym(U32, WordModel.read(WordModel.write(w, v, 0n), 2n), WordModel.read(w, 2n), WordModel.other_0_2(w, v)) : {SCon{Chr{U32.and(v, 255)}, SCon{Chr{WordModel.read(w, 1n)}, SCon{Chr{_}, SCon{Chr{WordModel.read(WordModel.write(w, v, 0n), 3n)}, SNil{}}}}} == upd_s(Lane.lanes(4n, w), 0n, Chr{Bytes.b8(v)}) : String}
      %Equal.sym(U32, WordModel.read(WordModel.write(w, v, 0n), 3n), WordModel.read(w, 3n), WordModel.other_0_3(w, v)) : {SCon{Chr{U32.and(v, 255)}, SCon{Chr{WordModel.read(w, 1n)}, SCon{Chr{WordModel.read(w, 2n)}, SCon{Chr{_}, SNil{}}}}} == upd_s(Lane.lanes(4n, w), 0n, Chr{Bytes.b8(v)}) : String}
      {==}
    case 1n:
      %Equal.sym(U32, WordModel.read(WordModel.write(w, v, 1n), 0n), WordModel.read(w, 0n), WordModel.other_1_0(w, v)) : {SCon{Chr{_}, SCon{Chr{WordModel.read(WordModel.write(w, v, 1n), 1n)}, SCon{Chr{WordModel.read(WordModel.write(w, v, 1n), 2n)}, SCon{Chr{WordModel.read(WordModel.write(w, v, 1n), 3n)}, SNil{}}}}} == upd_s(Lane.lanes(4n, w), 1n, Chr{Bytes.b8(v)}) : String}
      %Equal.sym(U32, WordModel.read(WordModel.write(w, v, 1n), 1n), U32.and(v, 255), WordModel.same_1(w, v)) : {SCon{Chr{WordModel.read(w, 0n)}, SCon{Chr{_}, SCon{Chr{WordModel.read(WordModel.write(w, v, 1n), 2n)}, SCon{Chr{WordModel.read(WordModel.write(w, v, 1n), 3n)}, SNil{}}}}} == upd_s(Lane.lanes(4n, w), 1n, Chr{Bytes.b8(v)}) : String}
      %Equal.sym(U32, WordModel.read(WordModel.write(w, v, 1n), 2n), WordModel.read(w, 2n), WordModel.other_1_2(w, v)) : {SCon{Chr{WordModel.read(w, 0n)}, SCon{Chr{U32.and(v, 255)}, SCon{Chr{_}, SCon{Chr{WordModel.read(WordModel.write(w, v, 1n), 3n)}, SNil{}}}}} == upd_s(Lane.lanes(4n, w), 1n, Chr{Bytes.b8(v)}) : String}
      %Equal.sym(U32, WordModel.read(WordModel.write(w, v, 1n), 3n), WordModel.read(w, 3n), WordModel.other_1_3(w, v)) : {SCon{Chr{WordModel.read(w, 0n)}, SCon{Chr{U32.and(v, 255)}, SCon{Chr{WordModel.read(w, 2n)}, SCon{Chr{_}, SNil{}}}}} == upd_s(Lane.lanes(4n, w), 1n, Chr{Bytes.b8(v)}) : String}
      {==}
    case 2n:
      %Equal.sym(U32, WordModel.read(WordModel.write(w, v, 2n), 0n), WordModel.read(w, 0n), WordModel.other_2_0(w, v)) : {SCon{Chr{_}, SCon{Chr{WordModel.read(WordModel.write(w, v, 2n), 1n)}, SCon{Chr{WordModel.read(WordModel.write(w, v, 2n), 2n)}, SCon{Chr{WordModel.read(WordModel.write(w, v, 2n), 3n)}, SNil{}}}}} == upd_s(Lane.lanes(4n, w), 2n, Chr{Bytes.b8(v)}) : String}
      %Equal.sym(U32, WordModel.read(WordModel.write(w, v, 2n), 1n), WordModel.read(w, 1n), WordModel.other_2_1(w, v)) : {SCon{Chr{WordModel.read(w, 0n)}, SCon{Chr{_}, SCon{Chr{WordModel.read(WordModel.write(w, v, 2n), 2n)}, SCon{Chr{WordModel.read(WordModel.write(w, v, 2n), 3n)}, SNil{}}}}} == upd_s(Lane.lanes(4n, w), 2n, Chr{Bytes.b8(v)}) : String}
      %Equal.sym(U32, WordModel.read(WordModel.write(w, v, 2n), 2n), U32.and(v, 255), WordModel.same_2(w, v)) : {SCon{Chr{WordModel.read(w, 0n)}, SCon{Chr{WordModel.read(w, 1n)}, SCon{Chr{_}, SCon{Chr{WordModel.read(WordModel.write(w, v, 2n), 3n)}, SNil{}}}}} == upd_s(Lane.lanes(4n, w), 2n, Chr{Bytes.b8(v)}) : String}
      %Equal.sym(U32, WordModel.read(WordModel.write(w, v, 2n), 3n), WordModel.read(w, 3n), WordModel.other_2_3(w, v)) : {SCon{Chr{WordModel.read(w, 0n)}, SCon{Chr{WordModel.read(w, 1n)}, SCon{Chr{U32.and(v, 255)}, SCon{Chr{_}, SNil{}}}}} == upd_s(Lane.lanes(4n, w), 2n, Chr{Bytes.b8(v)}) : String}
      {==}
    case 3n:
      %Equal.sym(U32, WordModel.read(WordModel.write(w, v, 3n), 0n), WordModel.read(w, 0n), WordModel.other_3_0(w, v)) : {SCon{Chr{_}, SCon{Chr{WordModel.read(WordModel.write(w, v, 3n), 1n)}, SCon{Chr{WordModel.read(WordModel.write(w, v, 3n), 2n)}, SCon{Chr{WordModel.read(WordModel.write(w, v, 3n), 3n)}, SNil{}}}}} == upd_s(Lane.lanes(4n, w), 3n, Chr{Bytes.b8(v)}) : String}
      %Equal.sym(U32, WordModel.read(WordModel.write(w, v, 3n), 1n), WordModel.read(w, 1n), WordModel.other_3_1(w, v)) : {SCon{Chr{WordModel.read(w, 0n)}, SCon{Chr{_}, SCon{Chr{WordModel.read(WordModel.write(w, v, 3n), 2n)}, SCon{Chr{WordModel.read(WordModel.write(w, v, 3n), 3n)}, SNil{}}}}} == upd_s(Lane.lanes(4n, w), 3n, Chr{Bytes.b8(v)}) : String}
      %Equal.sym(U32, WordModel.read(WordModel.write(w, v, 3n), 2n), WordModel.read(w, 2n), WordModel.other_3_2(w, v)) : {SCon{Chr{WordModel.read(w, 0n)}, SCon{Chr{WordModel.read(w, 1n)}, SCon{Chr{_}, SCon{Chr{WordModel.read(WordModel.write(w, v, 3n), 3n)}, SNil{}}}}} == upd_s(Lane.lanes(4n, w), 3n, Chr{Bytes.b8(v)}) : String}
      %Equal.sym(U32, WordModel.read(WordModel.write(w, v, 3n), 3n), U32.and(v, 255), WordModel.same_3(w, v)) : {SCon{Chr{WordModel.read(w, 0n)}, SCon{Chr{WordModel.read(w, 1n)}, SCon{Chr{WordModel.read(w, 2n)}, SCon{Chr{_}, SNil{}}}}} == upd_s(Lane.lanes(4n, w), 3n, Chr{Bytes.b8(v)}) : String}
      {==}
    case 4n+q:
      Empty.absurd({Lane.lanes(4n, WordModel.write(w, v, 4n+q)) == upd_s(Lane.lanes(4n, w), 4n+q, Chr{Bytes.b8(v)}) : String}, MNat.lt_zero(q)(hl))

def splice_upd(+b: String, +a: Nat, +l: Nat, +c: Char, +w: U32, el: {Model.take_s(4n, Lane.drop_s(a, b)) == Lane.lanes(4n, w) : String}, fit: MNat.le(Nat.add(a, 4n), String.length(b)), +hl: MNat.lt(l, 4n)) -> {Model.splice(b, a, upd_s(Lane.lanes(4n, w), l, c)) == upd_s(b, Nat.add(a, l), c) : String}:
  +tk = Model.take_s(a, b)
  +lw = Lane.lanes(4n, w)
  +dd = Lane.drop_s(Nat.add(a, 4n), b)
  +fa : MNat.le(a, String.length(b)) = MNat.le_trans(a, Nat.add(a, 4n), String.length(b), MNat.le_add_right(a, 4n), fit)
  +et = Model.length_take(a, b, fa)
  +edrop : {Lane.drop_s(a, b) == lw ++ dd : String} = (
    %Model.take_drop(4n, Lane.drop_s(a, b)) : {_ == lw ++ dd : String}
    %Equal.sym(String, Model.take_s(4n, Lane.drop_s(a, b)), lw, el) : {_ ++ Lane.drop_s(4n, Lane.drop_s(a, b)) == lw ++ dd : String}
    %Pad.drop_add(a, 4n, b) : {lw ++ _ == lw ++ dd : String}
    {==})
  +eb : {b == tk ++ (lw ++ dd) : String} = (
    %Model.take_drop(a, b) : {_ == tk ++ (lw ++ dd) : String}
    %Equal.sym(String, Lane.drop_s(a, b), lw ++ dd, edrop) : {tk ++ _ == tk ++ (lw ++ dd) : String}
    {==})
  %Equal.sym(String, b, tk ++ (lw ++ dd), eb) : {Model.splice(b, a, upd_s(lw, l, c)) == upd_s(_, Nat.add(a, l), c) : String}
  %Equal.sym(String, upd_s(tk ++ (lw ++ dd), Nat.add(a, l), c), tk ++ upd_s(lw ++ dd, Nat.sub(Nat.add(a, l), String.length(tk)), c), upd_right(Nat.add(a, l), tk, lw ++ dd, c, (%Equal.sym(Nat, String.length(tk), a, et) : MNat.le(_, Nat.add(a, l)); MNat.le_add_right(a, l)))) : {Model.splice(b, a, upd_s(lw, l, c)) == _ : String}
  %Equal.sym(Nat, String.length(tk), a, et) : {Model.splice(b, a, upd_s(lw, l, c)) == tk ++ upd_s(lw ++ dd, Nat.sub(Nat.add(a, l), _), c) : String}
  %Equal.sym(Nat, Nat.sub(Nat.add(a, l), a), l, MNat.add_sub_cancel_left(a, l)) : {Model.splice(b, a, upd_s(lw, l, c)) == tk ++ upd_s(lw ++ dd, _, c) : String}
  %Equal.sym(String, upd_s(lw ++ dd, l, c), upd_s(lw, l, c) ++ dd, upd_left(l, lw, dd, c, hl)) : {Model.splice(b, a, upd_s(lw, l, c)) == tk ++ _ : String}
  {==}

def poke_bytes.of(+d: Nat, +t: Tree.Tree<U32>, +i: U32, +v: U32, hs: Model.Shape3(d, t), +hd: MNat.lt(d, 31n), +hi: MNat.lt(U32.to_nat(i), Nat.mul(Lemmas.pow2(d), 4n)), facts: Packed.Lane(i)) -> {Model.bytes_of(Packed.poke(t, i, v)) == upd_s(Model.bytes_of(t), U32.to_nat(i), Chr{Bytes.b8(v)}) : String}:
  (h1, r) = hs
  (h2, h3) = r
  (h8, +hl) = facts
  +k = U32.shrn(i, 2n)
  +kk = U32.to_nat(k)
  +a = Nat.mul(kk, 4n)
  +bb = Model.bytes_of(t)
  +w = Tree.read(U32, t, k)
  +l = U32.to_nat(U32.and(i, 3))
  +c : Char = Chr{Bytes.b8(v)}
  +ww = WordModel.write(w, v, l)
  +hk = Packed.div4_lt(i, Lemmas.pow2(d), hi)
  +fit : MNat.le(Nat.add(a, 4n), String.length(bb)) = (
    %Equal.sym(Nat, String.length(bb), Nat.mul(Lemmas.pow2(d), 4n), Model.len_bytes(d, t, h3)) : MNat.le(Nat.add(a, 4n), _)
    %MNat.add_comm(4n, a) : MNat.le(_, Nat.mul(Lemmas.pow2(d), 4n))
    MNat.mul_le_mul_right(1n+kk, Lemmas.pow2(d), 4n, MNat.succ_le_of_lt(kk, Lemmas.pow2(d), hk)))
  +sb = Model.set_bytes(d, t, k, ww, Nat.is_lt(kk, Model.half_w(d)), {==}, Model.triple(d, t, h1), hd, hk)
  +lw = lanes_write(l, w, v, hl)
  +wl = word_lanes(d, t, k, Model.triple(d, t, h2), hd, hk)
  +su = splice_upd(bb, a, l, c, w, Equal.sym(String, Lane.lanes(4n, w), Model.take_s(4n, Lane.drop_s(a, bb)), wl), fit, hl)
  +ix = Packed.index_nat(i)
  %h8 : {Model.bytes_of(Packed.set(t, k, U32.or(U32.and(w, U32.xor(U32.shln(255, _), 4294967295)), U32.shln(Bytes.b8(v), _)))) == upd_s(bb, U32.to_nat(i), c) : String}
  Equal.trans(String, Model.bytes_of(Packed.set(t, k, ww)), Model.splice(bb, a, Lane.lanes(4n, ww)), upd_s(bb, U32.to_nat(i), c), sb,
    Equal.trans(String, Model.splice(bb, a, Lane.lanes(4n, ww)), Model.splice(bb, a, upd_s(Lane.lanes(4n, w), l, c)), upd_s(bb, U32.to_nat(i), c),
      Equal.cong(String, String, x => Model.splice(bb, a, x), Lane.lanes(4n, ww), upd_s(Lane.lanes(4n, w), l, c), lw),
      Equal.trans(String, Model.splice(bb, a, upd_s(Lane.lanes(4n, w), l, c)), upd_s(bb, Nat.add(a, l), c), upd_s(bb, U32.to_nat(i), c), su,
        Equal.cong(Nat, String, n => upd_s(bb, n, c), Nat.add(a, l), U32.to_nat(i), ix))))

# Writing byte i changes lane i of the lane string and nothing else.
def poke_bytes(+d: Nat, +t: Tree.Tree<U32>, +i: U32, +v: U32, hs: Model.Shape3(d, t), +hd: MNat.lt(d, 31n), +hi: MNat.lt(U32.to_nat(i), Nat.mul(Lemmas.pow2(d), 4n))) -> {Model.bytes_of(Packed.poke(t, i, v)) == upd_s(Model.bytes_of(t), U32.to_nat(i), Chr{Bytes.b8(v)}) : String}:
  poke_bytes.of(d, t, i, v, hs, hd, hi, Packed.lane_facts(i))

def upd_past(n: Nat, +s: String, +c: Char, h: MNat.le(String.length(s), n)) -> {upd_s(s, n, c) == s : String}:
  match n s:
    case 0n SNil{}:
      {==}
    case 0n SCon{x, t}:
      Empty.absurd({upd_s(SCon{x, t}, 0n, c) == SCon{x, t} : String}, MBool.false_ne_true()(h))
    case 1n+p SNil{}:
      {==}
    case 1n+p SCon{+x, +t}:
      Equal.cong(String, String, r => SCon{x, r}, upd_s(t, p, c), t, upd_past(p, t, c, h))

def set_t(ok: Bool, +t: Tree.Tree<U32>, +i: U32, +v: U32) -> Tree.Tree<U32>:
  match ok:
    case True{}:
      Packed.poke(t, i, v)
    case False{}:
      t

def set_bridge(ok: Bool, +len: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32) -> {Bytes.set.if(ok, len, Tree.reify(U32, t), i, v) == Bytes.Bytes{len, Tree.reify(U32, set_t(ok, t, i, v))} : Bytes.Bytes}:
  match ok:
    case True{}:
      Equal.cong(Array<U32>, Bytes.Bytes, x => Bytes.Bytes{len, x}, Bytes.poke(Tree.reify(U32, t), i, v), Tree.reify(U32, Packed.poke(t, i, v)), Packed.poke_bridge(t, i, v))
    case False{}:
      {==}

def set_shape(ok: Bool, +d: Nat, +t: Tree.Tree<U32>, +i: U32, +v: U32, sh: Bound.shape(d, Packed.as_bits(t))) -> Bound.shape(d, Packed.as_bits(set_t(ok, t, i, v))):
  match ok:
    case True{}:
      Packed.set_shape(d, t, U32.shrn(i, 2n), U32.or(U32.and(Tree.read(U32, t, U32.shrn(i, 2n)), U32.xor(U32.shln(255, Bytes.shift(i)), 4294967295)), U32.shln(Bytes.b8(v), Bytes.shift(i))), sh)
    case False{}:
      sh

# set's lane string: lane i becomes v & 255 when i < len, and nothing else moves.
def set_bytes(ok: Bool, +len: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +ec: {U32.is_lt(i, len) == ok : Bool}, hs: Model.Shape3(Bytes.depth(Bytes.words(len)), t), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Lane.drop_s(U32.to_nat(len), Model.bytes_of(set_t(ok, t, i, v))) == Lane.drop_s(U32.to_nat(len), Model.bytes_of(t)) : String} & {Model.take_s(U32.to_nat(len), Model.bytes_of(set_t(ok, t, i, v))) == upd_s(Model.take_s(U32.to_nat(len), Model.bytes_of(t)), U32.to_nat(i), Chr{Bytes.b8(v)}) : String}:
  match ok:
    case True{}:
      +d = Bytes.depth(Bytes.words(len))
      +lt = Bound.u32_lt_bound(i, len, ec)
      +hi : MNat.lt(U32.to_nat(i), Nat.mul(Lemmas.pow2(d), 4n)) = MNat.lt_of_lt_of_le(U32.to_nat(i), U32.to_nat(len), Nat.mul(Lemmas.pow2(d), 4n), lt, Reverse.cap_of(len, limit, hn, hu))
      +pb = poke_bytes(d, t, i, v, hs, Reverse.depth_of(len, limit, hn, hu), hi)
      ((%Equal.sym(String, Model.bytes_of(Packed.poke(t, i, v)), upd_s(Model.bytes_of(t), U32.to_nat(i), Chr{Bytes.b8(v)}), pb) : {Lane.drop_s(U32.to_nat(len), _) == Lane.drop_s(U32.to_nat(len), Model.bytes_of(t)) : String}; drop_upd(U32.to_nat(len), Model.bytes_of(t), U32.to_nat(i), Chr{Bytes.b8(v)}, lt)),
       (%Equal.sym(String, Model.bytes_of(Packed.poke(t, i, v)), upd_s(Model.bytes_of(t), U32.to_nat(i), Chr{Bytes.b8(v)}), pb) : {Model.take_s(U32.to_nat(len), _) == upd_s(Model.take_s(U32.to_nat(len), Model.bytes_of(t)), U32.to_nat(i), Chr{Bytes.b8(v)}) : String}; take_upd(U32.to_nat(len), Model.bytes_of(t), U32.to_nat(i), Chr{Bytes.b8(v)}, lt)))
    case False{}:
      (h1, r) = hs
      +d = Bytes.depth(Bytes.words(len))
      ({==}, Equal.sym(String, upd_s(Model.take_s(U32.to_nat(len), Model.bytes_of(t)), U32.to_nat(i), Chr{Bytes.b8(v)}), Model.take_s(U32.to_nat(len), Model.bytes_of(t)),
        upd_past(U32.to_nat(i), Model.take_s(U32.to_nat(len), Model.bytes_of(t)), Chr{Bytes.b8(v)},
          (%Equal.sym(Nat, String.length(Model.take_s(U32.to_nat(len), Model.bytes_of(t))), U32.to_nat(len), Model.length_take(U32.to_nat(len), Model.bytes_of(t), (%Equal.sym(Nat, String.length(Model.bytes_of(t)), Nat.mul(Lemmas.pow2(d), 4n), Model.len_bytes(d, t, h1)) : MNat.le(U32.to_nat(len), _); Reverse.cap_of(len, limit, hn, hu)))) : MNat.le(_, U32.to_nat(i))
           Bound.u32_ge_bound(i, len, ec)))))

def fst(-A: Type, -B: Type, p: A & B) -> A:
  (a, b) = p
  a

def snd(-A: Type, -B: Type, p: A & B) -> B:
  (a, b) = p
  b

def zero_rw(+a: String, +b: String, e: {a == b : String}, z: Lane.Zero(b)) -> Lane.Zero(a):
  %Equal.sym(String, a, b, e) : Lane.Zero(_)
  z

def str_tree(+len: U32, +t: Tree.Tree<U32>, sh: Bound.shape(Bytes.depth(Bytes.words(len)), Packed.as_bits(t)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}) == Model.take_s(U32.to_nat(len), Model.bytes_of(t)) : String}:
  +nn = U32.to_nat(len)
  +hN : MNat.lt(nn, Lemmas.pow2(32n)) = MNat.lt_of_lt_of_le(nn, limit, Lemmas.pow2(32n), MNat.lt_of_le_of_lt(nn, Nat.add(nn, 3n), limit, MNat.le_add_right(nn, 3n), hn), hu)
  Equal.trans(String, Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), Packed.to_string(len, t), Model.take_s(nn, Model.bytes_of(t)), Packed.to_bridge(len, t),
    Reverse.to_string_take(Bytes.depth(Bytes.words(len)), t, len, sh, Reverse.depth_of(len, limit, hn, hu), Reverse.cap_of(len, limit, hn, hu), hN))

def set_result(+len: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32) -> {Bytes.set(Bytes.Bytes{len, Tree.reify(U32, t)}, i, v) == Bytes.Bytes{len, Tree.reify(U32, set_t(U32.is_lt(i, len), t, i, v))} : Bytes.Bytes}:
  set_bridge(U32.is_lt(i, len), len, t, i, v)

def canonical_set.tree(+len: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +h: {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.set(Bytes.Bytes{len, Tree.reify(U32, t)}, i, v)) == True{} : Bool}:
  +d = Bytes.depth(Bytes.words(len))
  +nn = U32.to_nat(len)
  +ok = U32.is_lt(i, len)
  +hc = Model.and_right(U32.is_le(len, 4294967292), Bytes.canonical.go(d, Tree.reify(U32, t), len), h)
  z : Lane.Zero(Lane.drop_s(nn, Model.bytes_of(set_t(ok, t, i, v)))) = (
    zero_rw(Lane.drop_s(nn, Model.bytes_of(set_t(ok, t, i, v))), Lane.drop_s(nn, Model.bytes_of(t)), fst({Lane.drop_s(nn, Model.bytes_of(set_t(ok, t, i, v))) == Lane.drop_s(nn, Model.bytes_of(t)) : String}, {Model.take_s(nn, Model.bytes_of(set_t(ok, t, i, v))) == upd_s(Model.take_s(nn, Model.bytes_of(t)), U32.to_nat(i), Chr{Bytes.b8(v)}) : String}, set_bytes(ok, len, t, i, v, {==}, Model.triple(d, t, Reverse.shape_of_canon(d, t, len, hc)), limit, hn, hu)),
        Model.canon_zero(d, t, len, U32.is_lt(len, Model.half_u(d)), {==}, Model.triple(d, t, Reverse.shape_of_canon(d, t, len, hc)), Reverse.depth_of(len, limit, hn, hu), hc)))
  Equal.trans(Bool, Bytes.canonical(Bytes.set(Bytes.Bytes{len, Tree.reify(U32, t)}, i, v)), Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, set_t(ok, t, i, v))}), True{},
    Equal.cong(Bytes.Bytes, Bool, x => Bytes.canonical(x), Bytes.set(Bytes.Bytes{len, Tree.reify(U32, t)}, i, v), Bytes.Bytes{len, Tree.reify(U32, set_t(ok, t, i, v))}, set_result(len, t, i, v)),
    Reverse.canonical_tree(len, set_t(ok, t, i, v), limit, hn, hu, set_shape(ok, d, t, i, v, Reverse.shape_of_canon(d, t, len, hc)), z))

def set_model.tree(+len: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +h: {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.to_string(Bytes.set(Bytes.Bytes{len, Tree.reify(U32, t)}, i, v)) == upd_s(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), U32.to_nat(i), Chr{Bytes.b8(v)}) : String}:
  +d = Bytes.depth(Bytes.words(len))
  +nn = U32.to_nat(len)
  +ok = U32.is_lt(i, len)
  +hc = Model.and_right(U32.is_le(len, 4294967292), Bytes.canonical.go(d, Tree.reify(U32, t), len), h)
  +et = snd({Lane.drop_s(nn, Model.bytes_of(set_t(ok, t, i, v))) == Lane.drop_s(nn, Model.bytes_of(t)) : String}, {Model.take_s(nn, Model.bytes_of(set_t(ok, t, i, v))) == upd_s(Model.take_s(nn, Model.bytes_of(t)), U32.to_nat(i), Chr{Bytes.b8(v)}) : String}, set_bytes(ok, len, t, i, v, {==}, Model.triple(d, t, Reverse.shape_of_canon(d, t, len, hc)), limit, hn, hu))
  +c : Char = Chr{Bytes.b8(v)}
  +s0 = Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)})
  +s1 = Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, set_t(ok, t, i, v))})
  +m0 = Model.take_s(nn, Model.bytes_of(t))
  +m1 = Model.take_s(nn, Model.bytes_of(set_t(ok, t, i, v)))
  Equal.trans(String, Bytes.to_string(Bytes.set(Bytes.Bytes{len, Tree.reify(U32, t)}, i, v)), s1, upd_s(s0, U32.to_nat(i), c),
    Equal.cong(Bytes.Bytes, String, x => Bytes.to_string(x), Bytes.set(Bytes.Bytes{len, Tree.reify(U32, t)}, i, v), Bytes.Bytes{len, Tree.reify(U32, set_t(ok, t, i, v))}, set_result(len, t, i, v)),
    Equal.trans(String, s1, m1, upd_s(s0, U32.to_nat(i), c), str_tree(len, set_t(ok, t, i, v), set_shape(ok, d, t, i, v, Reverse.shape_of_canon(d, t, len, hc)), limit, hn, hu),
      Equal.trans(String, m1, upd_s(m0, U32.to_nat(i), c), upd_s(s0, U32.to_nat(i), c), et,
        Equal.cong(String, String, x => upd_s(x, U32.to_nat(i), c), m0, s0, Equal.sym(String, s0, m0, str_tree(len, t, Reverse.shape_of_canon(d, t, len, hc), limit, hn, hu))))))

def canonical_set.snapshot(+len: U32, -a: Array<U32>, +i: U32, +v: U32, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: Tree.Snapshot(U32, a)) -> {Bytes.canonical(Bytes.set(Bytes.Bytes{len, a}, i, v)) == True{} : Bool}:
  match snap:
    case Tuple{+t, Tuple{+et, u}}:
      +ht: {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, et) : {Bytes.canonical(Bytes.Bytes{len, _}) == True{} : Bool}; h)
      +proof = canonical_set.tree(len, t, i, v, ht, limit, hn, hu)
      %et : {Bytes.canonical(Bytes.set(Bytes.Bytes{len, _}, i, v)) == True{} : Bool}
      proof

# set keeps a canonical buffer canonical.
def canonical_set(+len: U32, a: Array<U32>, +i: U32, +v: U32, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.set(Bytes.Bytes{len, a}, i, v)) == True{} : Bool}:
  canonical_set.snapshot(len, a, i, v, h, limit, hn, hu, Tree.snapshot(U32, a))

def set_model.snapshot(+len: U32, -a: Array<U32>, +i: U32, +v: U32, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: Tree.Snapshot(U32, a)) -> {Bytes.to_string(Bytes.set(Bytes.Bytes{len, a}, i, v)) == upd_s(Bytes.to_string(Bytes.Bytes{len, a}), U32.to_nat(i), Chr{Bytes.b8(v)}) : String}:
  match snap:
    case Tuple{+t, Tuple{+et, u}}:
      +ht: {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, et) : {Bytes.canonical(Bytes.Bytes{len, _}) == True{} : Bool}; h)
      +proof = set_model.tree(len, t, i, v, ht, limit, hn, hu)
      %et : {Bytes.to_string(Bytes.set(Bytes.Bytes{len, _}, i, v)) == upd_s(Bytes.to_string(Bytes.Bytes{len, _}), U32.to_nat(i), Chr{Bytes.b8(v)}) : String}
      proof

# On canonical buffers, set rewrites byte i of the byte string (no-op past len).
def set_model(+len: U32, a: Array<U32>, +i: U32, +v: U32, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.to_string(Bytes.set(Bytes.Bytes{len, a}, i, v)) == upd_s(Bytes.to_string(Bytes.Bytes{len, a}), U32.to_nat(i), Chr{Bytes.b8(v)}) : String}:
  set_model.snapshot(len, a, i, v, h, limit, hn, hu, Tree.snapshot(U32, a))
