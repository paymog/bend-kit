# inflate's output buffer on the byte-string model: puts and match copies append, room keeps it canonical.
import Base
import ./zlib.bend as Z
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as BM
import ../bytes/lane-proof.bend as Lane
import ../bytes/ops-proof.bend as Ops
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
  PreF{sh: Bound.shape(U32.to_nat(dep), Packed.as_bits(t)), ed: {U32.to_nat(dep) == D(want) : Nat}, hd: MNat.lt(U32.to_nat(dep), 29n), lo: {BM.take_s(U32.to_nat(n), BM.bytes_of(t)) == o : String}, z: Lane.Zero(Lane.drop_s(U32.to_nat(n), BM.bytes_of(t))), en: {U32.to_nat(n) == String.length(o) : Nat}, hw: MNat.le(U32.to_nat(n), U32.to_nat(want)), cap: MNat.le(U32.to_nat(want), Nat.mul(Lemmas.pow2(U32.to_nat(dep)), 4n))}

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

def put_h(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +c: U32, q: Bound.shape(U32.to_nat(dep), Packed.as_bits(t)) & Bound.shape(U32.to_nat(dep), Packed.as_bits(t)), s3: BM.Shape3(U32.to_nat(dep), t), +ed: {U32.to_nat(dep) == D(want) : Nat}, +hd: MNat.lt(U32.to_nat(dep), 29n), +lo: {BM.take_s(U32.to_nat(n), BM.bytes_of(t)) == o : String}, z: Lane.Zero(Lane.drop_s(U32.to_nat(n), BM.bytes_of(t))), +en: {U32.to_nat(n) == String.length(o) : Nat}, +cap: MNat.le(U32.to_nat(want), Nat.mul(Lemmas.pow2(U32.to_nat(dep)), 4n)), +hl: MNat.lt(String.length(o), U32.to_nat(want))) -> PreF<Packed.poke(t, n, c), dep, (n + 1 : U32), snoc(o, Bytes.b8(c)), want>:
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
      +eb : {BM.bytes_of(Packed.poke(t, n, c)) == Ops.upd_s(s, nn, ch) : String} = Ops.poke_bytes(dd, t, n, c, s3, MNat.lt_trans(dd, 29n, 31n, hd, {==}), hcap)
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

def put_g(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +o: String, +want: U32, +c: U32, p: Bound.shape(U32.to_nat(dep), Packed.as_bits(t)) & Bound.shape(U32.to_nat(dep), Packed.as_bits(t)), +ed: {U32.to_nat(dep) == D(want) : Nat}, +hd: MNat.lt(U32.to_nat(dep), 29n), +lo: {BM.take_s(U32.to_nat(n), BM.bytes_of(t)) == o : String}, z: Lane.Zero(Lane.drop_s(U32.to_nat(n), BM.bytes_of(t))), +en: {U32.to_nat(n) == String.length(o) : Nat}, +cap: MNat.le(U32.to_nat(want), Nat.mul(Lemmas.pow2(U32.to_nat(dep)), 4n)), +hl: MNat.lt(String.length(o), U32.to_nat(want))) -> PreF<Packed.poke(t, n, c), dep, (n + 1 : U32), snoc(o, Bytes.b8(c)), want>:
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

def byte_eq.of(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +d: U32, +o: String, s3: BM.Shape3(U32.to_nat(dep), t), +hd: MNat.lt(U32.to_nat(dep), 29n), +lo: {BM.take_s(U32.to_nat(n), BM.bytes_of(t)) == o : String}, +en: {U32.to_nat(n) == String.length(o) : Nat}, +hcap: MNat.le(U32.to_nat(n), Nat.mul(Lemmas.pow2(U32.to_nat(dep)), 4n)), +hd1: MNat.lt(0n, U32.to_nat(d)), +hd2: MNat.le(U32.to_nat(d), String.length(o))) -> {Bytes.b8(Packed.peek(t, (n - d : U32))) == BM.byte_at(o, Nat.sub(String.length(o), U32.to_nat(d))) : U32}:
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
  %Equal.sym(U32, Packed.peek(t, (n - d : U32)), BM.byte_at(s, U32.to_nat((n - d : U32))), BM.peek_bytes(dd, t, (n - d : U32), Nat.is_lt(U32.to_nat((n - d : U32)), BM.half_bytes(dd)), {==}, s3, MNat.lt_trans(dd, 29n, 31n, hd, {==}), hic)) : {_ == BM.byte_at(o, i) : U32}
  %Equal.sym(Nat, U32.to_nat((n - d : U32)), i, ei) : {BM.byte_at(s, _) == BM.byte_at(o, i) : U32}
  %BM.take_drop(nn, s) : {BM.byte_at(_, i) == BM.byte_at(o, i) : U32}
  %Equal.sym(U32, BM.byte_at(BM.take_s(nn, s) ++ Lane.drop_s(nn, s), i), BM.byte_at(BM.take_s(nn, s), i), BM.byte_at_left(BM.take_s(nn, s), Lane.drop_s(nn, s), i, hlt)) : {_ == BM.byte_at(o, i) : U32}
  %Equal.sym(String, BM.take_s(nn, s), o, lo) : {BM.byte_at(_, i) == BM.byte_at(o, i) : U32}
  {==}

def one_g(+t: Tree.Tree<U32>, +dep: U32, +n: U32, +d: U32, +o: String, +want: U32, p: Bound.shape(U32.to_nat(dep), Packed.as_bits(t)) & Bound.shape(U32.to_nat(dep), Packed.as_bits(t)), +ed: {U32.to_nat(dep) == D(want) : Nat}, +hd: MNat.lt(U32.to_nat(dep), 29n), +lo: {BM.take_s(U32.to_nat(n), BM.bytes_of(t)) == o : String}, z: Lane.Zero(Lane.drop_s(U32.to_nat(n), BM.bytes_of(t))), +en: {U32.to_nat(n) == String.length(o) : Nat}, +hw: MNat.le(U32.to_nat(n), U32.to_nat(want)), +cap: MNat.le(U32.to_nat(want), Nat.mul(Lemmas.pow2(U32.to_nat(dep)), 4n)), +hl: MNat.lt(String.length(o), U32.to_nat(want)), +hd1: MNat.lt(0n, U32.to_nat(d)), +hd2: MNat.le(U32.to_nat(d), String.length(o))) -> Pre(Z.cp.one(d, Z.Out{Tree.reify(U32, t), dep, n}), snoc(o, BM.byte_at(o, Nat.sub(String.length(o), U32.to_nat(d)))), want):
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
