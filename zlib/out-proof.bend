# inflate's output buffer on the byte-string model: puts and match copies append, room keeps it canonical.
import Base
import ./zlib.bend as Z
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as BM
import ../bytes/lane-proof.bend as Lane
import ../bytes/ops-proof.bend as Ops
import ../bytes/bytes.bend as LB
import ../bytes/from-pad-proof.bend as Pad
import ../bytes/reverse-proof.bend as Rev
import ../bits/field-proof.bend as Field
import ../bits/array-proof.bend as Bound
import ../bits/capacity-proof.bend as Cap
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- strings

def snoc(+s: String, +c: U32) -> String:
  s ++ SCon{Chr{c}, SNil{}}

def upd_take(n: Nat, +s: String, +ch: Char, h: MNat.lt(n, String.length(s))) -> {BM.take_s(1n+n, Ops.upd_s(s, n, ch)) == BM.take_s(n, s) ++ SCon{ch, SNil{}} : String}:
  match n s:
    case _ SNil{}:
      Empty.absurd({BM.take_s(1n+n, Ops.upd_s(SNil{}, n, ch)) == BM.take_s(n, SNil{}) ++ SCon{ch, SNil{}} : String}, MNat.internal_false_ne_true(h))
    case 0n SCon{c, t}:
      {==}
    case 1n+p SCon{+c, +t}:
      %upd_take(p, t, ch, h) : {SCon{c, BM.take_s(1n+p, Ops.upd_s(t, p, ch))} == SCon{c, _} : String}
      {==}

def upd_drop(n: Nat, +s: String, +ch: Char) -> {Lane.drop_s(1n+n, Ops.upd_s(s, n, ch)) == Lane.drop_s(1n+n, s) : String}:
  match n s:
    case _ SNil{}:
      {==}
    case 0n SCon{c, t}:
      {==}
    case 1n+p SCon{c, +t}:
      upd_drop(p, t, ch)

def zero_next(n: Nat, +s: String, z: Lane.Zero(Lane.drop_s(n, s))) -> Lane.Zero(Lane.drop_s(1n+n, s)):
  match n s:
    case _ SNil{}:
      Unit{}
    case 0n SCon{Chr{c}, t}:
      (zc, zt) = z
      zt
    case 1n+p SCon{c, +t}:
      zero_next(p, t, z)

def len_snoc(+s: String, +c: U32) -> {String.length(snoc(s, c)) == 1n+String.length(s) : Nat}:
  %Equal.sym(Nat, String.length(snoc(s, c)), Nat.add(String.length(s), 1n), Packed.length_append(s, SCon{Chr{c}, SNil{}})) : {_ == 1n+String.length(s) : Nat}
  MNat.add_comm(String.length(s), 1n)

# The output after a match: k bytes, each copied from d back.
def cpy(k: Nat, +d: Nat, +o: String) -> String:
  match k:
    case 0n:
      o
    case 1n+p:
      cpy(p, d, snoc(o, BM.byte_at(o, Nat.sub(String.length(o), d))))

def len_cpy(k: Nat, +d: Nat, +o: String) -> {String.length(cpy(k, d, o)) == Nat.add(String.length(o), k) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, Nat.add(String.length(o), 0n), String.length(o), MNat.add_zero(String.length(o)))
    case 1n+p:
      +x = snoc(o, BM.byte_at(o, Nat.sub(String.length(o), d)))
      %Equal.sym(Nat, String.length(cpy(p, d, x)), Nat.add(String.length(x), p), len_cpy(p, d, x)) : {_ == Nat.add(String.length(o), 1n+p) : Nat}
      %Equal.sym(Nat, String.length(x), 1n+String.length(o), len_snoc(o, BM.byte_at(o, Nat.sub(String.length(o), d)))) : {Nat.add(_, p) == Nat.add(String.length(o), 1n+p) : Nat}
      Equal.sym(Nat, Nat.add(String.length(o), 1n+p), 1n+Nat.add(String.length(o), p), MNat.add_succ(String.length(o), p))

# ---- the buffer

def D(+want: U32) -> Nat:
  Bytes.depth(Bytes.words(want))

# The tree holds o and zeros past it; the depth is the one Bytes gives want bytes.
type PreF<-t: Tree.Tree<U32>, -dep: U32, -n: U32, -o: String, -want: U32> is Type:
  PreF{sh: Bound.shape(U32.to_nat(dep), Packed.as_bits(t)), ed: {U32.to_nat(dep) == D(want) : Nat}, hd: MNat.le(U32.to_nat(dep), 30n), lo: {BM.take_s(U32.to_nat(n), BM.bytes_of(t)) == o : String}, z: Lane.Zero(Lane.drop_s(U32.to_nat(n), BM.bytes_of(t))), en: {U32.to_nat(n) == String.length(o) : Nat}, hw: MNat.le(U32.to_nat(n), U32.to_nat(want)), cap: MNat.le(U32.to_nat(want), Nat.mul(Lemmas.pow2(U32.to_nat(dep)), 4n))}

def Pre(-x: Z.Out, +o: String, +want: U32) -> Type:
  &t: Tree.Tree<U32> -> &dep: U32 -> &n: U32 -> {x == Z.Out{Tree.reify(U32, t), dep, n} : Z.Out} & PreF<t, dep, n, o, want>

def poke_bridge(+t: Tree.Tree<U32>, +i: U32, +v: U32) -> {Tree.reify(U32, Packed.poke(t, i, v)) == Bytes.poke(Tree.reify(U32, t), i, v) : Array<U32>}:
  %Tree.tree_get(U32, t, U32.shrn(i, 2n)) : {Tree.reify(U32, Packed.poke(t, i, v)) == Bytes.poke.of(i, v, _) : Array<U32>}
  Packed.set_bridge(t, U32.shrn(i, 2n), U32.or(U32.and(Tree.read(U32, t, U32.shrn(i, 2n)), U32.xor(U32.shln(255, Bytes.shift(i)), 4294967295)), U32.shln(Bytes.b8(v), Bytes.shift(i))))

def peek_bridge(+t: Tree.Tree<U32>, +i: U32) -> {Bytes.peek(Tree.reify(U32, t), i) == (Tree.reify(U32, t), Packed.peek(t, i)) : Array<U32> & U32}:
  %Tree.tree_get(U32, t, U32.shrn(i, 2n)) : {Bytes.peek.of(Bytes.shift(i), _) == (Tree.reify(U32, t), Packed.peek(t, i)) : Array<U32> & U32}
  {==}

def inc_nat(+n: U32, +w: U32, h: MNat.lt(U32.to_nat(n), U32.to_nat(w))) -> {U32.to_nat((n + 1 : U32)) == 1n+U32.to_nat(n) : Nat}:
  Cap.successor_nat(n, MNat.lt_of_le_of_lt(1n+U32.to_nat(n), U32.to_nat(w), Lemmas.pow2(32n), MNat.succ_le_of_lt(U32.to_nat(n), U32.to_nat(w), h), Lemmas.u32_to_nat_lt(w)))

def put_h(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +c: U32, q: Bound.shape(U32.to_nat(dep), Packed.as_bits(t)) & Bound.shape(U32.to_nat(dep), Packed.as_bits(t)), s3: BM.Shape3(U32.to_nat(dep), t), +ed: {U32.to_nat(dep) == D(want) : Nat}, +hd: MNat.le(U32.to_nat(dep), 30n), +lo: {BM.take_s(U32.to_nat(n), BM.bytes_of(t)) == o : String}, z: Lane.Zero(Lane.drop_s(U32.to_nat(n), BM.bytes_of(t))), +en: {U32.to_nat(n) == String.length(o) : Nat}, +cap: MNat.le(U32.to_nat(want), Nat.mul(Lemmas.pow2(U32.to_nat(dep)), 4n)), +hl: MNat.lt(String.length(o), U32.to_nat(want))) -> PreF<Packed.poke(t, n, c), dep, (n + 1 : U32), snoc(o, Bytes.b8(c)), want>:
  match q:
    case Tuple{sa, sb}:
      +dd = U32.to_nat(dep)
      +nn = U32.to_nat(n)
      +s = BM.bytes_of(t)
      +ch = {Chr{Bytes.b8(c)} : Char}
      +hlt : MNat.lt(nn, U32.to_nat(want)) = (%Equal.sym(Nat, U32.to_nat(n), String.length(o), en) : MNat.lt(_, U32.to_nat(want)); hl)
      +hcap : MNat.lt(nn, Nat.mul(Lemmas.pow2(dd), 4n)) = MNat.lt_of_lt_of_le(nn, U32.to_nat(want), Nat.mul(Lemmas.pow2(dd), 4n), hlt, cap)
      +hs : {String.length(s) == Nat.mul(Lemmas.pow2(dd), 4n) : Nat} = BM.len_bytes(dd, t, sa)
      +hls : MNat.lt(nn, String.length(s)) = (%Equal.sym(Nat, String.length(s), Nat.mul(Lemmas.pow2(dd), 4n), hs) : MNat.lt(nn, _); hcap)
      +eb : {BM.bytes_of(Packed.poke(t, n, c)) == Ops.upd_s(s, nn, ch) : String} = Ops.poke_bytes(dd, t, n, c, s3, MNat.lt_of_le_of_lt(dd, 30n, 31n, hd, {==}), hcap)
      +e1 : {U32.to_nat((n + 1 : U32)) == 1n+nn : Nat} = inc_nat(n, want, hlt)
      +lo2 : {BM.take_s(U32.to_nat((n + 1 : U32)), BM.bytes_of(Packed.poke(t, n, c))) == snoc(o, Bytes.b8(c)) : String} = (
        %Equal.sym(Nat, U32.to_nat((n + 1 : U32)), 1n+nn, e1) : {BM.take_s(_, BM.bytes_of(Packed.poke(t, n, c))) == snoc(o, Bytes.b8(c)) : String}
        %Equal.sym(String, BM.bytes_of(Packed.poke(t, n, c)), Ops.upd_s(s, nn, ch), eb) : {BM.take_s(1n+nn, _) == snoc(o, Bytes.b8(c)) : String}
        %Equal.sym(String, BM.take_s(1n+nn, Ops.upd_s(s, nn, ch)), BM.take_s(nn, s) ++ SCon{ch, SNil{}}, upd_take(nn, s, ch, hls)) : {_ == snoc(o, Bytes.b8(c)) : String}
        %lo : {BM.take_s(nn, s) ++ SCon{ch, SNil{}} == _ ++ SCon{ch, SNil{}} : String}
        {==})
      +z2 : Lane.Zero(Lane.drop_s(U32.to_nat((n + 1 : U32)), BM.bytes_of(Packed.poke(t, n, c)))) = (
        %Equal.sym(Nat, U32.to_nat((n + 1 : U32)), 1n+nn, e1) : Lane.Zero(Lane.drop_s(_, BM.bytes_of(Packed.poke(t, n, c))))
        %Equal.sym(String, BM.bytes_of(Packed.poke(t, n, c)), Ops.upd_s(s, nn, ch), eb) : Lane.Zero(Lane.drop_s(1n+nn, _))
        %Equal.sym(String, Lane.drop_s(1n+nn, Ops.upd_s(s, nn, ch)), Lane.drop_s(1n+nn, s), upd_drop(nn, s, ch)) : Lane.Zero(_)
        zero_next(nn, s, z))
      +en2 : {U32.to_nat((n + 1 : U32)) == String.length(snoc(o, Bytes.b8(c))) : Nat} = (
        %Equal.sym(Nat, U32.to_nat((n + 1 : U32)), 1n+nn, e1) : {_ == String.length(snoc(o, Bytes.b8(c))) : Nat}
        %Equal.sym(Nat, String.length(snoc(o, Bytes.b8(c))), 1n+String.length(o), len_snoc(o, Bytes.b8(c))) : {1n+nn == _ : Nat}
        %Equal.sym(Nat, U32.to_nat(n), String.length(o), en) : {1n+_ == 1n+String.length(o) : Nat}
        {==})
      +hw2 : MNat.le(U32.to_nat((n + 1 : U32)), U32.to_nat(want)) = (%Equal.sym(Nat, U32.to_nat((n + 1 : U32)), 1n+nn, e1) : MNat.le(_, U32.to_nat(want)); MNat.succ_le_of_lt(nn, U32.to_nat(want), hlt))
      sh4 : Bound.shape(dd, Packed.as_bits(Packed.poke(t, n, c))) = Packed.set_shape(dd, t, U32.shrn(n, 2n), U32.or(U32.and(Tree.read(U32, t, U32.shrn(n, 2n)), U32.xor(U32.shln(255, Bytes.shift(n)), 4294967295)), U32.shln(Bytes.b8(c), Bytes.shift(n))), sb)
      PreF{sh4, ed, hd, lo2, z2, en2, hw2, cap}

def put_g(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +c: U32, p: Bound.shape(U32.to_nat(dep), Packed.as_bits(t)) & Bound.shape(U32.to_nat(dep), Packed.as_bits(t)), +ed: {U32.to_nat(dep) == D(want) : Nat}, +hd: MNat.le(U32.to_nat(dep), 30n), +lo: {BM.take_s(U32.to_nat(n), BM.bytes_of(t)) == o : String}, z: Lane.Zero(Lane.drop_s(U32.to_nat(n), BM.bytes_of(t))), +en: {U32.to_nat(n) == String.length(o) : Nat}, +cap: MNat.le(U32.to_nat(want), Nat.mul(Lemmas.pow2(U32.to_nat(dep)), 4n)), +hl: MNat.lt(String.length(o), U32.to_nat(want))) -> PreF<Packed.poke(t, n, c), dep, (n + 1 : U32), snoc(o, Bytes.b8(c)), want>:
  match p:
    case Tuple{a, b}:
      put_h(t, dep, n, o, want, c, Bound.shape_copy(U32.to_nat(dep), Packed.as_bits(t), a), BM.triple(U32.to_nat(dep), t, b), ed, hd, lo, z, en, cap, hl)

def put_f(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +c: U32, f: PreF<t, dep, n, o, want>, +hl: MNat.lt(String.length(o), U32.to_nat(want))) -> PreF<Packed.poke(t, n, c), dep, (n + 1 : U32), snoc(o, Bytes.b8(c)), want>:
  match f:
    case PreF{sh, +ed, +hd, +lo, z, +en, +hw, +cap}:
      put_g(t, dep, n, o, want, c, Bound.shape_copy(U32.to_nat(dep), Packed.as_bits(t), sh), ed, hd, lo, z, en, cap, hl)

# out.put appends the byte.
def pre_put(-x: Z.Out, +o: String, +want: U32, +c: U32, h: Pre(x, o, want), hl: MNat.lt(String.length(o), U32.to_nat(want))) -> Pre(Z.out.put(x, c), snoc(o, Bytes.b8(c)), want):
  match h:
    case Tuple{+t, Tuple{+dep, Tuple{+n, Tuple{ex, f}}}}:
      %Equal.sym(Z.Out, x, Z.Out{Tree.reify(U32, t), dep, n}, ex) : Pre(Z.out.put(_, c), snoc(o, Bytes.b8(c)), want)
      %poke_bridge(t, n, c) : Pre(Z.Out{_, dep, (n + 1 : U32)}, snoc(o, Bytes.b8(c)), want)
      (Packed.poke(t, n, c), dep, (n + 1 : U32), {==}, put_f(t, dep, n, o, want, c, f, hl))

# ---- match copies, byte by byte

def one_put(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +d: U32) -> {Z.cp.one(d, Z.Out{Tree.reify(U32, t), dep, n}) == Z.out.put(Z.Out{Tree.reify(U32, t), dep, n}, Packed.peek(t, (n - d : U32))) : Z.Out}:
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), (n - d : U32)), (Tree.reify(U32, t), Packed.peek(t, (n - d : U32))), peek_bridge(t, (n - d : U32))) : {Z.cp.of(dep, n, _) == Z.out.put(Z.Out{Tree.reify(U32, t), dep, n}, Packed.peek(t, (n - d : U32))) : Z.Out}
  {==}

def sub_lt_pos(a: Nat, b: Nat, h1: MNat.lt(0n, b), h2: MNat.le(b, a)) -> MNat.lt(Nat.sub(a, b), a):
  match a b:
    case _ 0n:
      Empty.absurd(MNat.lt(Nat.sub(a, 0n), a), MNat.lt_irrefl(0n)(h1))
    case 0n 1n+q:
      Empty.absurd(MNat.lt(Nat.sub(0n, 1n+q), 0n), MNat.internal_false_ne_true(h2))
    case 1n+ +p 1n+ +q:
      MNat.lt_of_le_of_lt(Nat.sub(p, q), p, 1n+p, MNat.sub_le(p, q), MNat.lt_succ_self(p))

def byte_eq.of(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +d: U32, +o: String, s3: BM.Shape3(U32.to_nat(dep), t), +hd: MNat.le(U32.to_nat(dep), 30n), +lo: {BM.take_s(U32.to_nat(n), BM.bytes_of(t)) == o : String}, +en: {U32.to_nat(n) == String.length(o) : Nat}, +hcap: MNat.le(U32.to_nat(n), Nat.mul(Lemmas.pow2(U32.to_nat(dep)), 4n)), +hd1: MNat.lt(0n, U32.to_nat(d)), +hd2: MNat.le(U32.to_nat(d), String.length(o))) -> {Bytes.b8(Packed.peek(t, (n - d : U32))) == BM.byte_at(o, Nat.sub(String.length(o), U32.to_nat(d))) : U32}:
  +dd = U32.to_nat(dep)
  +nn = U32.to_nat(n)
  +dn = U32.to_nat(d)
  +s = BM.bytes_of(t)
  +i = Nat.sub(nn, dn)
  +hdn : MNat.le(dn, nn) = (%Equal.sym(Nat, nn, String.length(o), en) : MNat.le(dn, _); hd2)
  +ei : {U32.to_nat((n - d : U32)) == i : Nat} = Lemmas.u32_sub_nat(n, d, hdn)
  +hin : MNat.lt(i, nn) = sub_lt_pos(nn, dn, hd1, hdn)
  +hic : MNat.lt(U32.to_nat((n - d : U32)), Nat.mul(Lemmas.pow2(dd), 4n)) = (%Equal.sym(Nat, U32.to_nat((n - d : U32)), i, ei) : MNat.lt(_, Nat.mul(Lemmas.pow2(dd), 4n)); MNat.lt_of_lt_of_le(i, nn, Nat.mul(Lemmas.pow2(dd), 4n), hin, hcap))
  +hlt : MNat.lt(i, String.length(BM.take_s(nn, s))) = (%Equal.sym(String, BM.take_s(nn, s), o, lo) : MNat.lt(i, String.length(_)); %en : MNat.lt(i, _); hin)
  %en : {Bytes.b8(Packed.peek(t, (n - d : U32))) == BM.byte_at(o, Nat.sub(_, dn)) : U32}
  %Equal.sym(U32, Bytes.b8(Bytes.b8(U32.shrn(Tree.read(U32, t, U32.shrn((n - d : U32), 2n)), Bytes.shift((n - d : U32))))), Bytes.b8(U32.shrn(Tree.read(U32, t, U32.shrn((n - d : U32), 2n)), Bytes.shift((n - d : U32)))), Lane.b8_idem(U32.shrn(Tree.read(U32, t, U32.shrn((n - d : U32), 2n)), Bytes.shift((n - d : U32))))) : {_ == BM.byte_at(o, i) : U32}
  %Equal.sym(U32, Packed.peek(t, (n - d : U32)), BM.byte_at(s, U32.to_nat((n - d : U32))), BM.peek_bytes(dd, t, (n - d : U32), Nat.is_lt(U32.to_nat((n - d : U32)), BM.half_bytes(dd)), {==}, s3, MNat.lt_of_le_of_lt(dd, 30n, 31n, hd, {==}), hic)) : {_ == BM.byte_at(o, i) : U32}
  %Equal.sym(Nat, U32.to_nat((n - d : U32)), i, ei) : {BM.byte_at(s, _) == BM.byte_at(o, i) : U32}
  %BM.take_drop(nn, s) : {BM.byte_at(_, i) == BM.byte_at(o, i) : U32}
  %Equal.sym(U32, BM.byte_at(BM.take_s(nn, s) ++ Lane.drop_s(nn, s), i), BM.byte_at(BM.take_s(nn, s), i), BM.byte_at_left(BM.take_s(nn, s), Lane.drop_s(nn, s), i, hlt)) : {_ == BM.byte_at(o, i) : U32}
  %Equal.sym(String, BM.take_s(nn, s), o, lo) : {BM.byte_at(_, i) == BM.byte_at(o, i) : U32}
  {==}

def one_g(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +d: U32, +o: String, +want: U32, p: Bound.shape(U32.to_nat(dep), Packed.as_bits(t)) & Bound.shape(U32.to_nat(dep), Packed.as_bits(t)), +ed: {U32.to_nat(dep) == D(want) : Nat}, +hd: MNat.le(U32.to_nat(dep), 30n), +lo: {BM.take_s(U32.to_nat(n), BM.bytes_of(t)) == o : String}, z: Lane.Zero(Lane.drop_s(U32.to_nat(n), BM.bytes_of(t))), +en: {U32.to_nat(n) == String.length(o) : Nat}, +hw: MNat.le(U32.to_nat(n), U32.to_nat(want)), +cap: MNat.le(U32.to_nat(want), Nat.mul(Lemmas.pow2(U32.to_nat(dep)), 4n)), +hl: MNat.lt(String.length(o), U32.to_nat(want)), +hd1: MNat.lt(0n, U32.to_nat(d)), +hd2: MNat.le(U32.to_nat(d), String.length(o))) -> Pre(Z.cp.one(d, Z.Out{Tree.reify(U32, t), dep, n}), snoc(o, BM.byte_at(o, Nat.sub(String.length(o), U32.to_nat(d)))), want):
  match p:
    case Tuple{a, b}:
      +v = Packed.peek(t, (n - d : U32))
      +hcap : MNat.le(U32.to_nat(n), Nat.mul(Lemmas.pow2(U32.to_nat(dep)), 4n)) = MNat.le_trans(U32.to_nat(n), U32.to_nat(want), Nat.mul(Lemmas.pow2(U32.to_nat(dep)), 4n), hw, cap)
      %Equal.sym(Z.Out, Z.cp.one(d, Z.Out{Tree.reify(U32, t), dep, n}), Z.out.put(Z.Out{Tree.reify(U32, t), dep, n}, v), one_put(t, dep, n, d)) : Pre(_, snoc(o, BM.byte_at(o, Nat.sub(String.length(o), U32.to_nat(d)))), want)
      %byte_eq.of(t, dep, n, d, o, BM.triple(U32.to_nat(dep), t, b), hd, lo, en, hcap, hd1, hd2) : Pre(Z.out.put(Z.Out{Tree.reify(U32, t), dep, n}, v), snoc(o, _), want)
      pre_put(Z.Out{Tree.reify(U32, t), dep, n}, o, want, v, (t, dep, n, {==}, PreF{a, ed, hd, lo, z, en, hw, cap}), hl)

# One step of the byte loop appends the byte d back.
def pre_one(-x: Z.Out, +o: String, +want: U32, +d: U32, h: Pre(x, o, want), +hl: MNat.lt(String.length(o), U32.to_nat(want)), +hd1: MNat.lt(0n, U32.to_nat(d)), +hd2: MNat.le(U32.to_nat(d), String.length(o))) -> Pre(Z.cp.one(d, x), snoc(o, BM.byte_at(o, Nat.sub(String.length(o), U32.to_nat(d)))), want):
  match h:
    case Tuple{+t, Tuple{+dep, Tuple{+n, Tuple{ex, f}}}}:
      match f:
        case PreF{sh, +ed, +hd, +lo, z, +en, +hw, +cap}:
          %Equal.sym(Z.Out, x, Z.Out{Tree.reify(U32, t), dep, n}, ex) : Pre(Z.cp.one(d, _), snoc(o, BM.byte_at(o, Nat.sub(String.length(o), U32.to_nat(d)))), want)
          one_g(t, dep, n, d, o, want, Bound.shape_copy(U32.to_nat(dep), Packed.as_bits(t), sh), ed, hd, lo, z, en, hw, cap, hl, hd1, hd2)

# The byte loop appends k bytes, each copied from d back.
def pre_go(k: Nat, -x: Z.Out, +o: String, +want: U32, +d: U32, h: Pre(x, o, want), +hk: MNat.le(Nat.add(String.length(o), k), U32.to_nat(want)), +hd1: MNat.lt(0n, U32.to_nat(d)), +hd2: MNat.le(U32.to_nat(d), String.length(o))) -> Pre(Z.cp.go(k, d, x), cpy(k, U32.to_nat(d), o), want):
  match k:
    case 0n:
      h
    case 1n+ +p:
      +c = BM.byte_at(o, Nat.sub(String.length(o), U32.to_nat(d)))
      +o2 = snoc(o, c)
      +el : {String.length(o2) == 1n+String.length(o) : Nat} = len_snoc(o, c)
      +hl : MNat.lt(String.length(o), U32.to_nat(want)) = MNat.lt_of_lt_of_le(String.length(o), Nat.add(String.length(o), 1n+p), U32.to_nat(want), MNat.lt_add_of_pos_right(String.length(o), p), hk)
      +hk2 : MNat.le(Nat.add(String.length(o2), p), U32.to_nat(want)) = (%Equal.sym(Nat, String.length(o2), 1n+String.length(o), el) : MNat.le(Nat.add(_, p), U32.to_nat(want)); %MNat.add_succ(String.length(o), p) : MNat.le(_, U32.to_nat(want)); hk)
      +hd3 : MNat.le(U32.to_nat(d), String.length(o2)) = (%Equal.sym(Nat, String.length(o2), 1n+String.length(o), el) : MNat.le(U32.to_nat(d), _); MNat.le_trans(U32.to_nat(d), String.length(o), 1n+String.length(o), hd2, MNat.le_of_lt(String.length(o), 1n+String.length(o), MNat.lt_succ_self(String.length(o)))))
      pre_go(p, Z.cp.one(d, x), o2, want, d, pre_one(x, o, want, d, h, hl, hd1, hd2), hk2, hd1, hd3)

# ---- depth facts, after bytes/buffer-proof.bend (importing it pulls in the open bytes laws)

# Depth is the fewest levels that hold w words.
def pow2_lt_inv.pick(c: Bool, +a: Nat, +b: Nat, +e: {Nat.is_lt(a, b) == c : Bool}, h: MNat.lt(Lemmas.pow2(a), Lemmas.pow2(b))) -> MNat.lt(a, b):
  match c:
    case True{}:
      e
    case False{}:
      Empty.absurd(MNat.lt(a, b), MNat.lt_irrefl(Lemmas.pow2(a))(MNat.lt_of_lt_of_le(Lemmas.pow2(a), Lemmas.pow2(b), Lemmas.pow2(a), h, Packed.pow2_le(b, a, MNat.le_of_not_lt(a, b, e)))))

def depth_min(f: Nat, more: Bool, +w: U32, +d: Nat, +cap: U32, +e: Nat, +power: Nat, +h30: MNat.lt(Lemmas.pow2(30n), power), +hpow: MNat.le(power, Lemmas.pow2(32n)), +hcap: {U32.to_nat(cap) == Lemmas.pow2(d) : Nat}, +emore: {U32.is_lt(cap, w) == more : Bool}, +hw: MNat.le(U32.to_nat(w), Lemmas.pow2(e)), +hde: MNat.le(d, e), +he: MNat.le(e, 30n)) -> MNat.le(LB.depth.go(f, more, w, d, cap), e):
  match f more:
    case 0n _:
      hde
    case 1n+p False{}:
      hde
    case 1n+ +p True{}:
      +lt1 : MNat.lt(Lemmas.pow2(d), Lemmas.pow2(e)) = MNat.lt_of_lt_of_le(Lemmas.pow2(d), U32.to_nat(w), Lemmas.pow2(e), (%hcap : MNat.lt(_, U32.to_nat(w)); Bound.u32_lt_bound(cap, w, emore)), hw)
      +hlt = pow2_lt_inv.pick(Nat.is_lt(d, e), d, e, {==}, lt1)
      +hd1 : MNat.le(1n+d, e) = MNat.succ_le_of_lt(d, e, hlt)
      +p32 : MNat.lt(Lemmas.pow2(1n+d), power) = MNat.lt_of_le_of_lt(Lemmas.pow2(1n+d), Lemmas.pow2(30n), power, Packed.pow2_le(1n+d, 30n, MNat.le_trans(1n+d, e, 30n, hd1, he)), h30)
      +hc = Packed.cap_double(cap, 2, Lemmas.pow2(d), power, hcap, {==}, p32, hpow)
      depth_min(p, U32.is_lt(U32.mul(cap, 2), w), w, 1n+d, U32.mul(cap, 2), e, power, h30, hpow, hc, {==}, hw, hd1, he)

# Keep 2^32 opaque: https://github.com/bendlang/bend/issues/1071.
def words_cap.at(+n: U32, +limit: Nat, +power: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hl: MNat.le(limit, power), +ep: {Nat.mul(Lemmas.pow2(30n), 4n) == power : Nat}, +h30: MNat.lt(Lemmas.pow2(30n), power), +hpow: MNat.le(power, Lemmas.pow2(32n))) -> MNat.le(U32.to_nat(LB.words(n)), Lemmas.pow2(LB.depth(LB.words(n)))):
  +ew = Packed.words_nat(n, limit, hn, MNat.le_trans(limit, power, Lemmas.pow2(32n), hl, hpow))
  +h4 : MNat.le(Nat.add(U32.to_nat(n), 3n), Nat.mul(Lemmas.pow2(30n), 4n)) = (%Equal.sym(Nat, Nat.mul(Lemmas.pow2(30n), 4n), power, ep) : MNat.le(Nat.add(U32.to_nat(n), 3n), _); MNat.le_of_lt(Nat.add(U32.to_nat(n), 3n), power, MNat.lt_of_lt_of_le(Nat.add(U32.to_nat(n), 3n), limit, power, hn, hl)))
  +hw : MNat.le(U32.to_nat(LB.words(n)), Lemmas.pow2(30n)) = (%Equal.sym(Nat, U32.to_nat(LB.words(n)), Nat.div(Nat.add(U32.to_nat(n), 3n), 4n), ew) : MNat.le(_, Lemmas.pow2(30n)); Packed.rounded_ceiling(U32.to_nat(n), Lemmas.pow2(30n), h4))
  Ops.fst(MNat.le(U32.to_nat(LB.words(n)), Lemmas.pow2(LB.depth(LB.words(n)))), MNat.le(LB.depth(LB.words(n)), 30n), Packed.depth_actual(LB.words(n), 30n, 2n, power, {==}, hw, h30, hpow))

def words_cap(+n: U32, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> MNat.le(U32.to_nat(LB.words(n)), Lemmas.pow2(LB.depth(LB.words(n)))):
  words_cap.at(n, limit, Lemmas.pow2(32n), hn, hu, Packed.pow2_four(30n), Field.pow2_lt(30n, 32n, {==}), MNat.le_refl(Lemmas.pow2(32n)))

def depth30(+n: U32, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> MNat.le(LB.depth(LB.words(n)), 30n):
  Ops.snd(MNat.le(U32.to_nat(n), Nat.mul(Lemmas.pow2(LB.depth(LB.words(n))), 4n)), MNat.le(LB.depth(LB.words(n)), 30n), Packed.alloc_capacity(n, limit, hn, hu))

# ---- room: the buffer keeps the depth Bytes gives the bytes still to come

def hdepth(f: Nat, more: Bool, +w: U32, +d: Nat, +cap: U32) -> {LB.depth.go(f, more, w, d, cap) == Bytes.depth.go(f, more, w, d, cap) : Nat}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      match more:
        case False{}:
          {==}
        case True{}:
          hdepth(p, U32.is_lt((cap * 2 : U32), w), w, 1n+d, (cap * 2 : U32))

def eD(+w: U32) -> {LB.depth(LB.words(w)) == D(w) : Nat}:
  hdepth(32n, U32.is_lt(1, Bytes.words(w)), Bytes.words(w), 0n, 1)

def d30(+w: U32, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(w), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> MNat.le(D(w), 30n):
  %eD(w) : MNat.le(_, 30n)
  depth30(w, limit, hn, hu)

def cap_D(+w: U32, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(w), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> MNat.le(U32.to_nat(w), Nat.mul(Lemmas.pow2(D(w)), 4n)):
  %eD(w) : MNat.le(U32.to_nat(w), Nat.mul(Lemmas.pow2(_), 4n))
  Rev.cap_of(w, limit, hn, hu)

def words_D(+w: U32, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(w), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> MNat.le(U32.to_nat(Bytes.words(w)), Lemmas.pow2(D(w))):
  %eD(w) : MNat.le(U32.to_nat(Bytes.words(w)), Lemmas.pow2(_))
  words_cap(w, limit, hn, hu)

# Fewer words fit at most as deep.
def D_le(+w: U32, +e: Nat, +hw: MNat.le(U32.to_nat(Bytes.words(w)), Lemmas.pow2(e)), +he: MNat.le(e, 30n)) -> MNat.le(D(w), e):
  %eD(w) : MNat.le(_, e)
  depth_min(32n, U32.is_lt(1, Bytes.words(w)), Bytes.words(w), 0n, 1, e, Lemmas.pow2(32n), Field.pow2_lt(30n, 32n, {==}), MNat.le_refl(Lemmas.pow2(32n)), {==}, {==}, hw, MNat.zero_le(e), he)

def words_mono(+a: U32, +b: U32, +limit: Nat, +ha: MNat.lt(Nat.add(U32.to_nat(a), 3n), limit), +hb: MNat.lt(Nat.add(U32.to_nat(b), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), +hle: MNat.le(U32.to_nat(a), U32.to_nat(b))) -> MNat.le(U32.to_nat(Bytes.words(a)), U32.to_nat(Bytes.words(b))):
  %Equal.sym(Nat, U32.to_nat(Bytes.words(a)), Nat.div(Nat.add(U32.to_nat(a), 3n), 4n), Packed.words_nat(a, limit, ha, hu)) : MNat.le(_, U32.to_nat(Bytes.words(b)))
  %Equal.sym(Nat, U32.to_nat(Bytes.words(b)), Nat.div(Nat.add(U32.to_nat(b), 3n), 4n), Packed.words_nat(b, limit, hb, hu)) : MNat.le(Nat.div(Nat.add(U32.to_nat(a), 3n), 4n), _)
  MNat.div_le_div(Nat.add(U32.to_nat(a), 3n), Nat.add(U32.to_nat(b), 3n), 3n, MNat.add_le_add_right(U32.to_nat(a), U32.to_nat(b), 3n, hle))

def D_mono(+a: U32, +b: U32, +limit: Nat, +ha: MNat.lt(Nat.add(U32.to_nat(a), 3n), limit), +hb: MNat.lt(Nat.add(U32.to_nat(b), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), +hle: MNat.le(U32.to_nat(a), U32.to_nat(b))) -> MNat.le(D(a), D(b)):
  D_le(a, D(b), MNat.le_trans(U32.to_nat(Bytes.words(a)), U32.to_nat(Bytes.words(b)), Lemmas.pow2(D(b)), words_mono(a, b, limit, ha, hb, hu, hle), words_D(b, limit, hb, hu)), d30(b, limit, hb, hu))

def wrapT(k: Nat, +t: Tree.Tree<U32>, +d: Nat) -> Tree.Tree<U32>:
  match k:
    case 0n:
      t
    case 1n+p:
      wrapT(p, Tree.Node{t, Packed.fresh(d)}, 1n+d)

def wrap_bridge(k: Nat, +t: Tree.Tree<U32>, +d: Nat) -> {Z.out.wrap(k, Tree.reify(U32, t), d) == Tree.reify(U32, wrapT(k, t, d)) : Array<U32>}:
  match k:
    case 0n:
      {==}
    case 1n+ +p:
      %Packed.fresh_bridge(d) : {Z.out.wrap(p, ANode{Tree.reify(U32, t), _}, 1n+d) == Tree.reify(U32, wrapT(1n+p, t, d)) : Array<U32>}
      wrap_bridge(p, Tree.Node{t, Packed.fresh(d)}, 1n+d)

def wrap_shape(k: Nat, +t: Tree.Tree<U32>, +d: Nat, sh: Bound.shape(d, Packed.as_bits(t))) -> Bound.shape(Nat.add(k, d), Packed.as_bits(wrapT(k, t, d))):
  match k:
    case 0n:
      sh
    case 1n+ +p:
      %MNat.add_succ(p, d) : Bound.shape(_, Packed.as_bits(wrapT(p, Tree.Node{t, Packed.fresh(d)}, 1n+d)))
      wrap_shape(p, Tree.Node{t, Packed.fresh(d)}, 1n+d, (sh, Packed.fresh_shape(d)))

def zero_fresh(d: Nat) -> Lane.Zero(BM.bytes_of(Packed.fresh(d))):
  match d:
    case 0n:
      Lane.zero_lanes(4n)
    case 1n+ +p:
      BM.zero_join(BM.bytes_of(Packed.fresh(p)), BM.bytes_of(Packed.fresh(p)), zero_fresh(p), zero_fresh(p))

def sub_zero_le(+a: Nat, +b: Nat, h: MNat.le(a, b)) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      Empty.absurd({Nat.sub(1n+p, 0n) == 0n : Nat}, MNat.internal_false_ne_true(h))
    case 1n+ +p 1n+ +q:
      sub_zero_le(p, q, h)

def append_nil(+s: String) -> {s ++ SNil{} == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      %append_nil(t) : {SCon{c, t ++ SNil{}} == SCon{c, _} : String}
      {==}

def len_le_app(+a: String, +b: String, +n: Nat, h: MNat.le(n, String.length(a))) -> MNat.le(n, String.length(a ++ b)):
  %Equal.sym(Nat, String.length(a ++ b), Nat.add(String.length(a), String.length(b)), Packed.length_append(a, b)) : MNat.le(n, _)
  MNat.le_trans(n, String.length(a), Nat.add(String.length(a), String.length(b)), h, MNat.le_add_right(String.length(a), String.length(b)))

def take_app_le(+n: Nat, +a: String, +b: String, h: MNat.le(n, String.length(a))) -> {BM.take_s(n, a ++ b) == BM.take_s(n, a) : String}:
  %Equal.sym(String, BM.take_s(n, a ++ b), BM.take_s(n, a) ++ BM.take_s(Nat.sub(n, String.length(a)), b), BM.take_append(n, a, b)) : {_ == BM.take_s(n, a) : String}
  %Equal.sym(Nat, Nat.sub(n, String.length(a)), 0n, sub_zero_le(n, String.length(a), h)) : {BM.take_s(n, a) ++ BM.take_s(_, b) == BM.take_s(n, a) : String}
  append_nil(BM.take_s(n, a))

def drop_app_le(+n: Nat, +a: String, +b: String, h: MNat.le(n, String.length(a))) -> {Lane.drop_s(n, a ++ b) == Lane.drop_s(n, a) ++ b : String}:
  %Equal.sym(String, Lane.drop_s(n, a ++ b), Lane.drop_s(n, a) ++ Lane.drop_s(Nat.sub(n, String.length(a)), b), BM.drop_append(n, a, b)) : {_ == Lane.drop_s(n, a) ++ b : String}
  %Equal.sym(Nat, Nat.sub(n, String.length(a)), 0n, sub_zero_le(n, String.length(a), h)) : {Lane.drop_s(n, a) ++ Lane.drop_s(_, b) == Lane.drop_s(n, a) ++ b : String}
  {==}

def wrap_take(k: Nat, +t: Tree.Tree<U32>, +d: Nat, +n: Nat, +h: MNat.le(n, String.length(BM.bytes_of(t)))) -> {BM.take_s(n, BM.bytes_of(wrapT(k, t, d))) == BM.take_s(n, BM.bytes_of(t)) : String}:
  match k:
    case 0n:
      {==}
    case 1n+ +p:
      +t2 = {Tree.Node{t, Packed.fresh(d)} : Tree.Tree<U32>}
      %take_app_le(n, BM.bytes_of(t), BM.bytes_of(Packed.fresh(d)), h) : {BM.take_s(n, BM.bytes_of(wrapT(p, t2, 1n+d))) == _ : String}
      wrap_take(p, t2, 1n+d, n, len_le_app(BM.bytes_of(t), BM.bytes_of(Packed.fresh(d)), n, h))

def wrap_zero(k: Nat, +t: Tree.Tree<U32>, +d: Nat, +n: Nat, +h: MNat.le(n, String.length(BM.bytes_of(t))), z: Lane.Zero(Lane.drop_s(n, BM.bytes_of(t)))) -> Lane.Zero(Lane.drop_s(n, BM.bytes_of(wrapT(k, t, d)))):
  match k:
    case 0n:
      z
    case 1n+ +p:
      +t2 = {Tree.Node{t, Packed.fresh(d)} : Tree.Tree<U32>}
      +z2 : Lane.Zero(Lane.drop_s(n, BM.bytes_of(t2))) = (
        %Equal.sym(String, Lane.drop_s(n, BM.bytes_of(t2)), Lane.drop_s(n, BM.bytes_of(t)) ++ BM.bytes_of(Packed.fresh(d)), drop_app_le(n, BM.bytes_of(t), BM.bytes_of(Packed.fresh(d)), h)) : Lane.Zero(_)
        BM.zero_join(Lane.drop_s(n, BM.bytes_of(t)), BM.bytes_of(Packed.fresh(d)), z, zero_fresh(d)))
      wrap_zero(p, t2, 1n+d, n, len_le_app(BM.bytes_of(t), BM.bytes_of(Packed.fresh(d)), n, h), z2)


# ---- room

def fits_words(+dep: U32, +w: U32, +hd: MNat.le(U32.to_nat(dep), 30n), e: {Z.out.fits(dep, w) == True{} : Bool}) -> MNat.le(U32.to_nat(Bytes.words(w)), Lemmas.pow2(U32.to_nat(dep))):
  %Field.shln_one_nat(U32.to_nat(dep), MNat.lt_of_le_of_lt(U32.to_nat(dep), 30n, 32n, hd, {==})) : MNat.le(U32.to_nat(Bytes.words(w)), _)
  %Lemmas.u32_is_le_nat(Bytes.words(w), U32.shln(1, U32.to_nat(dep))) : {_ == True{} : Bool}
  e

def room_keep(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +w0: U32, +w1: U32, f: PreF<t, dep, n, o, w0>, +efits: {Z.out.fits(dep, w1) == True{} : Bool}, +h01: MNat.le(U32.to_nat(w0), U32.to_nat(w1)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(w1), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> PreF<t, dep, n, o, w1>:
  match f:
    case PreF{sh, +ed, +hd, +lo, z, +en, +hw, +cap}:
      +dd = U32.to_nat(dep)
      +h0 : MNat.lt(Nat.add(U32.to_nat(w0), 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(w0), 3n), Nat.add(U32.to_nat(w1), 3n), limit, MNat.add_le_add_right(U32.to_nat(w0), U32.to_nat(w1), 3n, h01), hn)
      +a : MNat.le(D(w1), dd) = D_le(w1, dd, fits_words(dep, w1, hd, efits), hd)
      +b : MNat.le(dd, D(w1)) = (%Equal.sym(Nat, dd, D(w0), ed) : MNat.le(_, D(w1)); D_mono(w0, w1, limit, h0, hn, hu, h01))
      +ed2 : {dd == D(w1) : Nat} = MNat.le_antisymm(dd, D(w1), b, a)
      +cap2 : MNat.le(U32.to_nat(w1), Nat.mul(Lemmas.pow2(dd), 4n)) = (%Equal.sym(Nat, dd, D(w1), ed2) : MNat.le(U32.to_nat(w1), Nat.mul(Lemmas.pow2(_), 4n)); cap_D(w1, limit, hn, hu))
      PreF{sh, ed2, hd, lo, z, en, MNat.le_trans(U32.to_nat(n), U32.to_nat(w0), U32.to_nat(w1), hw, h01), cap2}

def room_g(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +w0: U32, +w1: U32, q: Bound.shape(U32.to_nat(dep), Packed.as_bits(t)) & Bound.shape(U32.to_nat(dep), Packed.as_bits(t)), +ed: {U32.to_nat(dep) == D(w0) : Nat}, +hd: MNat.le(U32.to_nat(dep), 30n), +lo: {BM.take_s(U32.to_nat(n), BM.bytes_of(t)) == o : String}, z: Lane.Zero(Lane.drop_s(U32.to_nat(n), BM.bytes_of(t))), +en: {U32.to_nat(n) == String.length(o) : Nat}, +hw: MNat.le(U32.to_nat(n), U32.to_nat(w0)), +cap: MNat.le(U32.to_nat(w0), Nat.mul(Lemmas.pow2(U32.to_nat(dep)), 4n)), +h01: MNat.le(U32.to_nat(w0), U32.to_nat(w1)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(w1), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> PreF<wrapT(Nat.sub(D(w1), U32.to_nat(dep)), t, U32.to_nat(dep)), U32.from_nat(D(w1)), n, o, w1>:
  match q:
    case Tuple{sa, sh}:
      +dd = U32.to_nat(dep)
      +d1 = D(w1)
      +k = Nat.sub(d1, dd)
      +s = BM.bytes_of(t)
      +h0 : MNat.lt(Nat.add(U32.to_nat(w0), 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(w0), 3n), Nat.add(U32.to_nat(w1), 3n), limit, MNat.add_le_add_right(U32.to_nat(w0), U32.to_nat(w1), 3n, h01), hn)
      +b : MNat.le(dd, d1) = (%Equal.sym(Nat, dd, D(w0), ed) : MNat.le(_, d1); D_mono(w0, w1, limit, h0, hn, hu, h01))
      +h30 : MNat.le(d1, 30n) = d30(w1, limit, hn, hu)
      +e1 : {U32.to_nat(U32.from_nat(d1)) == d1 : Nat} = Lemmas.u32_to_from_nat(d1, MNat.lt_of_le_of_lt(d1, Lemmas.pow2(5n), Lemmas.pow2(32n), MNat.le_trans(d1, 30n, Lemmas.pow2(5n), h30, {==}), Field.pow2_lt(5n, 32n, {==})))
      +ek : {Nat.add(k, dd) == d1 : Nat} = MNat.sub_add_cancel(d1, dd, b)
      +hns : MNat.le(U32.to_nat(n), String.length(s)) = (
        %Equal.sym(Nat, String.length(s), Nat.mul(Lemmas.pow2(dd), 4n), BM.len_bytes(dd, t, sa)) : MNat.le(U32.to_nat(n), _)
        MNat.le_trans(U32.to_nat(n), U32.to_nat(w0), Nat.mul(Lemmas.pow2(dd), 4n), hw, cap))
      sh2 : Bound.shape(U32.to_nat(U32.from_nat(d1)), Packed.as_bits(wrapT(k, t, dd))) = (
        %Equal.sym(Nat, U32.to_nat(U32.from_nat(d1)), d1, e1) : Bound.shape(_, Packed.as_bits(wrapT(k, t, dd)))
        %ek : Bound.shape(_, Packed.as_bits(wrapT(k, t, dd)))
        wrap_shape(k, t, dd, sh))
      +lo2 : {BM.take_s(U32.to_nat(n), BM.bytes_of(wrapT(k, t, dd))) == o : String} = Equal.trans(String, BM.take_s(U32.to_nat(n), BM.bytes_of(wrapT(k, t, dd))), BM.take_s(U32.to_nat(n), s), o, wrap_take(k, t, dd, U32.to_nat(n), hns), lo)
      +hd2 : MNat.le(U32.to_nat(U32.from_nat(d1)), 30n) = (%Equal.sym(Nat, U32.to_nat(U32.from_nat(d1)), d1, e1) : MNat.le(_, 30n); h30)
      +cap2 : MNat.le(U32.to_nat(w1), Nat.mul(Lemmas.pow2(U32.to_nat(U32.from_nat(d1))), 4n)) = (%Equal.sym(Nat, U32.to_nat(U32.from_nat(d1)), d1, e1) : MNat.le(U32.to_nat(w1), Nat.mul(Lemmas.pow2(_), 4n)); cap_D(w1, limit, hn, hu))
      PreF{sh2, e1, hd2, lo2, wrap_zero(k, t, dd, U32.to_nat(n), hns, z), en, MNat.le_trans(U32.to_nat(n), U32.to_nat(w0), U32.to_nat(w1), hw, h01), cap2}

def room_grow(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +w0: U32, +w1: U32, f: PreF<t, dep, n, o, w0>, +h01: MNat.le(U32.to_nat(w0), U32.to_nat(w1)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(w1), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> PreF<wrapT(Nat.sub(D(w1), U32.to_nat(dep)), t, U32.to_nat(dep)), U32.from_nat(D(w1)), n, o, w1>:
  match f:
    case PreF{sh, +ed, +hd, +lo, z, +en, +hw, +cap}:
      room_g(t, dep, n, o, w0, w1, Bound.shape_copy(U32.to_nat(dep), Packed.as_bits(t), sh), ed, hd, lo, z, en, hw, cap, h01, limit, hn, hu)

def room_go(fits: Bool, +t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +w0: U32, +w1: U32, f: PreF<t, dep, n, o, w0>, +efits: {Z.out.fits(dep, w1) == fits : Bool}, +h01: MNat.le(U32.to_nat(w0), U32.to_nat(w1)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(w1), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> Pre(Z.out.grow(fits, Z.Out{Tree.reify(U32, t), dep, n}, w1), o, w1):
  match fits:
    case True{}:
      (t, dep, n, {==}, room_keep(t, dep, n, o, w0, w1, f, efits, h01, limit, hn, hu))
    case False{}:
      +k = Nat.sub(D(w1), U32.to_nat(dep))
      %Equal.sym(Array<U32>, Z.out.wrap(k, Tree.reify(U32, t), U32.to_nat(dep)), Tree.reify(U32, wrapT(k, t, U32.to_nat(dep))), wrap_bridge(k, t, U32.to_nat(dep))) : Pre(Z.Out{_, U32.from_nat(D(w1)), n}, o, w1)
      (wrapT(k, t, U32.to_nat(dep)), U32.from_nat(D(w1)), n, {==}, room_grow(t, dep, n, o, w0, w1, f, h01, limit, hn, hu))

def n_of(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +w0: U32, f: PreF<t, dep, n, o, w0>) -> {U32.to_nat(n) == String.length(o) : Nat} & PreF<t, dep, n, o, w0>:
  match f:
    case PreF{sh, +ed, +hd, +lo, z, +en, +hw, +cap}:
      (en, PreF{sh, ed, hd, lo, z, en, hw, cap})

def room_at(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +w0: U32, +k: U32, +w1: U32, r: {U32.to_nat(n) == String.length(o) : Nat} & PreF<t, dep, n, o, w0>, +ew1: {U32.to_nat(w1) == Nat.add(String.length(o), U32.to_nat(k)) : Nat}, +h01: MNat.le(U32.to_nat(w0), U32.to_nat(w1)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(w1), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> Pre(Z.out.room(Z.Out{Tree.reify(U32, t), dep, n}, k), o, w1):
  match r:
    case Tuple{+en, f}:
      +ne : {String.length(o) == U32.to_nat(n) : Nat} = Equal.sym(Nat, U32.to_nat(n), String.length(o), en)
      +nk : {U32.to_nat((n + k : U32)) == Nat.add(U32.to_nat(n), U32.to_nat(k)) : Nat} = Lemmas.u32_add_nat(n, k, (%ne : MNat.lt(Nat.add(_, U32.to_nat(k)), Lemmas.pow2(32n)); %ew1 : MNat.lt(_, Lemmas.pow2(32n)); Lemmas.u32_to_nat_lt(w1)))
      +ew : {(n + k : U32) == w1 : U32} = Lemmas.u32_to_nat_inj((n + k : U32), w1, Equal.trans(Nat, U32.to_nat((n + k : U32)), Nat.add(U32.to_nat(n), U32.to_nat(k)), U32.to_nat(w1), nk, (%ne : {Nat.add(_, U32.to_nat(k)) == U32.to_nat(w1) : Nat}; Equal.sym(Nat, U32.to_nat(w1), Nat.add(String.length(o), U32.to_nat(k)), ew1))))
      %Equal.sym(U32, (n + k : U32), w1, ew) : Pre(Z.out.grow(Z.out.fits(dep, _), Z.Out{Tree.reify(U32, t), dep, n}, _), o, w1)
      room_go(Z.out.fits(dep, w1), t, dep, n, o, w0, w1, f, {==}, h01, limit, hn, hu)

# out.room makes room for k more bytes: the buffer takes the depth n + k bytes need.
def pre_room(-x: Z.Out, +o: String, +w0: U32, +k: U32, +w1: U32, h: Pre(x, o, w0), +ew1: {U32.to_nat(w1) == Nat.add(String.length(o), U32.to_nat(k)) : Nat}, +h01: MNat.le(U32.to_nat(w0), U32.to_nat(w1)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(w1), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> Pre(Z.out.room(x, k), o, w1):
  match h:
    case Tuple{+t, Tuple{+dep, Tuple{+n, Tuple{ex, f}}}}:
      %Equal.sym(Z.Out, x, Z.Out{Tree.reify(U32, t), dep, n}, ex) : Pre(Z.out.room(_, k), o, w1)
      room_at(t, dep, n, o, w0, k, w1, n_of(t, dep, n, o, w0, f), ew1, h01, limit, hn, hu)

def pre_new() -> Pre(Z.Out{Array.new(U32, 0n, 0), 0, 0}, SNil{}, 0):
  (Tree.Leaf{0}, 0, 0, {==}, PreF{Unit{}, {==}, {==}, {==}, Lane.zero_lanes(4n), {==}, {==}, {==}})
