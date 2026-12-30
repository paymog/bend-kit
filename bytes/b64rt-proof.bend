# from_base64(to_base64(b)) == Some{b} for canonical b whose base64 length fits a U32.
import Base
import ./bytes.bend as Bytes
import ./append-proof.bend as Packed
import ./canonical-model.bend as Model
import ./lane-proof.bend as Lane
import ./ops-proof.bend as Ops
import ./reverse-proof.bend as Reverse
import ./put-proof.bend as Put
import ./hex-proof.bend as Hex
import ./b64-proof.bend as B64
import ./b64-bits-proof.bend as Bits64
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

# Each of the 64 chars decodes to its own value, is not '=', and is a data char.
def Ch(+z: U32) -> Type:
  {Bytes.b64.val(Bytes.b64.char(z)) == z : U32} & {U32.is_eq(Bytes.b64.char(z), 61) == False{} : Bool} & {U32.is_lt(Bytes.b64.val(Bytes.b64.char(z)), 64) == True{} : Bool}

# Checked char by char.
def char_table(m: Nat, h: MNat.lt(m, 64n)) -> Ch(U32.from_nat(m)):
  match m:
    case 0n:
      ({==}, ({==}, {==}))
    case 1n:
      ({==}, ({==}, {==}))
    case 2n:
      ({==}, ({==}, {==}))
    case 3n:
      ({==}, ({==}, {==}))
    case 4n:
      ({==}, ({==}, {==}))
    case 5n:
      ({==}, ({==}, {==}))
    case 6n:
      ({==}, ({==}, {==}))
    case 7n:
      ({==}, ({==}, {==}))
    case 8n:
      ({==}, ({==}, {==}))
    case 9n:
      ({==}, ({==}, {==}))
    case 10n:
      ({==}, ({==}, {==}))
    case 11n:
      ({==}, ({==}, {==}))
    case 12n:
      ({==}, ({==}, {==}))
    case 13n:
      ({==}, ({==}, {==}))
    case 14n:
      ({==}, ({==}, {==}))
    case 15n:
      ({==}, ({==}, {==}))
    case 16n:
      ({==}, ({==}, {==}))
    case 17n:
      ({==}, ({==}, {==}))
    case 18n:
      ({==}, ({==}, {==}))
    case 19n:
      ({==}, ({==}, {==}))
    case 20n:
      ({==}, ({==}, {==}))
    case 21n:
      ({==}, ({==}, {==}))
    case 22n:
      ({==}, ({==}, {==}))
    case 23n:
      ({==}, ({==}, {==}))
    case 24n:
      ({==}, ({==}, {==}))
    case 25n:
      ({==}, ({==}, {==}))
    case 26n:
      ({==}, ({==}, {==}))
    case 27n:
      ({==}, ({==}, {==}))
    case 28n:
      ({==}, ({==}, {==}))
    case 29n:
      ({==}, ({==}, {==}))
    case 30n:
      ({==}, ({==}, {==}))
    case 31n:
      ({==}, ({==}, {==}))
    case 32n:
      ({==}, ({==}, {==}))
    case 33n:
      ({==}, ({==}, {==}))
    case 34n:
      ({==}, ({==}, {==}))
    case 35n:
      ({==}, ({==}, {==}))
    case 36n:
      ({==}, ({==}, {==}))
    case 37n:
      ({==}, ({==}, {==}))
    case 38n:
      ({==}, ({==}, {==}))
    case 39n:
      ({==}, ({==}, {==}))
    case 40n:
      ({==}, ({==}, {==}))
    case 41n:
      ({==}, ({==}, {==}))
    case 42n:
      ({==}, ({==}, {==}))
    case 43n:
      ({==}, ({==}, {==}))
    case 44n:
      ({==}, ({==}, {==}))
    case 45n:
      ({==}, ({==}, {==}))
    case 46n:
      ({==}, ({==}, {==}))
    case 47n:
      ({==}, ({==}, {==}))
    case 48n:
      ({==}, ({==}, {==}))
    case 49n:
      ({==}, ({==}, {==}))
    case 50n:
      ({==}, ({==}, {==}))
    case 51n:
      ({==}, ({==}, {==}))
    case 52n:
      ({==}, ({==}, {==}))
    case 53n:
      ({==}, ({==}, {==}))
    case 54n:
      ({==}, ({==}, {==}))
    case 55n:
      ({==}, ({==}, {==}))
    case 56n:
      ({==}, ({==}, {==}))
    case 57n:
      ({==}, ({==}, {==}))
    case 58n:
      ({==}, ({==}, {==}))
    case 59n:
      ({==}, ({==}, {==}))
    case 60n:
      ({==}, ({==}, {==}))
    case 61n:
      ({==}, ({==}, {==}))
    case 62n:
      ({==}, ({==}, {==}))
    case 63n:
      ({==}, ({==}, {==}))
    case 64n+q:
      Empty.absurd(Ch(U32.from_nat(64n+q)), MNat.lt_zero(q)(h))

def char_of(+g: U32, +s: Nat) -> Ch(Bits64.sext(g, s)):
  +z = Bits64.sext(g, s)
  +hm : MNat.lt(U32.to_nat(z), 64n) = (%Equal.sym(Nat, U32.to_nat((U32.shrn(g, s) .&. 63 : U32)), Nat.mod(U32.to_nat(U32.shrn(g, s)), 64n), Field.mask_mod(U32.shrn(g, s), 6, {==})) : MNat.lt(_, 64n); MNat.mod_lt(U32.to_nat(U32.shrn(g, s)), 63n))
  %Lemmas.u32_from_to_nat(z) : Ch(_)
  char_table(U32.to_nat(z), hm)

def ch_val.of(-z: U32, c: Ch(z)) -> {Bytes.b64.val(Bytes.b64.char(z)) == z : U32}:
  (a, r) = c
  a

def ch_ne.of(-z: U32, c: Ch(z)) -> {U32.is_eq(Bytes.b64.char(z), 61) == False{} : Bool}:
  (a, r) = c
  (b, d) = r
  b

def ch_lt.of(-z: U32, c: Ch(z)) -> {U32.is_lt(Bytes.b64.val(Bytes.b64.char(z)), 64) == True{} : Bool}:
  (a, r) = c
  (b, d) = r
  d

def ch_val(+g: U32, +s: Nat) -> {Bytes.b64.val(Bytes.b64.char(Bits64.sext(g, s))) == Bits64.sext(g, s) : U32}:
  ch_val.of(Bits64.sext(g, s), char_of(g, s))

def ch_ne(+g: U32, +s: Nat) -> {U32.is_eq(Bytes.b64.char(Bits64.sext(g, s)), 61) == False{} : Bool}:
  ch_ne.of(Bits64.sext(g, s), char_of(g, s))

def ch_lt(+g: U32, +s: Nat) -> {U32.is_lt(Bytes.b64.val(Bytes.b64.char(Bits64.sext(g, s))), 64) == True{} : Bool}:
  ch_lt.of(Bits64.sext(g, s), char_of(g, s))

# The encoded string, as to_base64 writes it: whole groups, then the padded tail.
def quad(+v: U32, acc: String) -> String:
  SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), SCon{Bytes.b64.at(v, 6n), SCon{Bytes.b64.at(v, 0n), acc}}}}

def tail1(+a: U32) -> String:
  +v = U32.shln(Bits64.grp1(a), 16n)
  SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), "=="}}

def tail2(+a: U32, +b: U32) -> String:
  +v = U32.shln(Bits64.grp2(a, b), 8n)
  SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), SCon{Bytes.b64.at(v, 6n), "="}}}

# k bytes a, b are pending.
def enc(s: String, k: Nat, +a: U32, +b: U32) -> String:
  match s:
    case SNil{}:
      match k:
        case 0n:
          SNil{}
        case 1n:
          tail1(a)
        case 2n+r:
          tail2(a, b)
    case SCon{Chr{+c}, r}:
      match k:
        case 0n:
          enc(r, 1n, c, 0)
        case 1n:
          enc(r, 2n, a, c)
        case 2n+q:
          quad(Bits64.grp3(a, b, c), enc(r, 0n, 0, 0))

# One group: three chars write nothing, the fourth writes the group.
def flags(f0: Bool, f1: Bool, f2: Bool, f3: Bool, +rest: String, +t: Tree.Tree<U32>, +o0: U32, +w0: U32, +u0: U32, +o1: U32, +w1: U32, +u1: U32, +o2: U32, +w2: U32, +u2: U32, +o3: U32, +w3: U32, +u3: U32, +i4: U32, +v4: U32, +len: U32, +rhs: String, e0: {f0 == False{} : Bool}, e1: {f1 == False{} : Bool}, e2: {f2 == False{} : Bool}, e3: {f3 == True{} : Bool}, h: {Model.bytes_of(B64.unb64_t(rest, B64.b64put_t(True{}, t, o3, w3, u3), i4, v4, len)) == rhs : String}) -> {Model.bytes_of(B64.unb64_t(rest, B64.b64put_t(f3, B64.b64put_t(f2, B64.b64put_t(f1, B64.b64put_t(f0, t, o0, w0, u0), o1, w1, u1), o2, w2, u2), o3, w3, u3), i4, v4, len)) == rhs : String}:
  match f0:
    case True{}:
      Empty.absurd({Model.bytes_of(B64.unb64_t(rest, B64.b64put_t(f3, B64.b64put_t(f2, B64.b64put_t(f1, B64.b64put_t(True{}, t, o0, w0, u0), o1, w1, u1), o2, w2, u2), o3, w3, u3), i4, v4, len)) == rhs : String}, MBool.false_ne_true()(Equal.sym(Bool, True{}, False{}, e0)))
    case False{}:
      match f1:
        case True{}:
          Empty.absurd({Model.bytes_of(B64.unb64_t(rest, B64.b64put_t(f3, B64.b64put_t(f2, B64.b64put_t(True{}, B64.b64put_t(False{}, t, o0, w0, u0), o1, w1, u1), o2, w2, u2), o3, w3, u3), i4, v4, len)) == rhs : String}, MBool.false_ne_true()(Equal.sym(Bool, True{}, False{}, e1)))
        case False{}:
          match f2:
            case True{}:
              Empty.absurd({Model.bytes_of(B64.unb64_t(rest, B64.b64put_t(f3, B64.b64put_t(True{}, B64.b64put_t(False{}, B64.b64put_t(False{}, t, o0, w0, u0), o1, w1, u1), o2, w2, u2), o3, w3, u3), i4, v4, len)) == rhs : String}, MBool.false_ne_true()(Equal.sym(Bool, True{}, False{}, e2)))
            case False{}:
              match f3:
                case True{}:
                  h
                case False{}:
                  Empty.absurd({Model.bytes_of(B64.unb64_t(rest, B64.b64put_t(False{}, B64.b64put_t(False{}, B64.b64put_t(False{}, B64.b64put_t(False{}, t, o0, w0, u0), o1, w1, u1), o2, w2, u2), o3, w3, u3), i4, v4, len)) == rhs : String}, MBool.false_ne_true()(e3))

# The low two bits of an index whose value is k + 4g.
def bit3(+i: U32, +k: Nat, +g: Nat, +e: {U32.to_nat(i) == Nat.add(k, Nat.mul(g, 4n)) : Nat}) -> {U32.is_eq((i .&. 3 : U32), 3) == Nat.is_eq(Nat.mod(k, 4n), U32.to_nat(3)) : Bool}:
  Equal.trans(Bool, U32.is_eq((i .&. 3 : U32), 3), Nat.is_eq(U32.to_nat((i .&. 3 : U32)), U32.to_nat(3)), Nat.is_eq(Nat.mod(k, 4n), U32.to_nat(3)), Lemmas.u32_is_eq_nat((i .&. 3 : U32), 3),
    Equal.cong(Nat, Bool, x => Nat.is_eq(x, U32.to_nat(3)), U32.to_nat((i .&. 3 : U32)), Nat.mod(k, 4n),
      Equal.trans(Nat, U32.to_nat((i .&. 3 : U32)), Nat.mod(U32.to_nat(i), 4n), Nat.mod(k, 4n), Field.mask_mod(i, 2, {==}),
        Equal.trans(Nat, Nat.mod(U32.to_nat(i), 4n), Nat.mod(Nat.add(k, Nat.mul(g, 4n)), 4n), Nat.mod(k, 4n), Equal.cong(Nat, Nat, x => Nat.mod(x, 4n), U32.to_nat(i), Nat.add(k, Nat.mul(g, 4n)), e), MNat.add_mul_mod_self_right(k, 4n, g)))))

# (3 + 4g) / 4 == g.
def quarter(+i: U32, +g: Nat, +e: {U32.to_nat(i) == Nat.add(3n, Nat.mul(g, 4n)) : Nat}) -> {U32.to_nat((i >> 2n : U32)) == g : Nat}:
  Equal.trans(Nat, U32.to_nat((i >> 2n : U32)), Nat.div(U32.to_nat(i), 4n), g, Field.shrn_nat(i, 2n),
    Equal.trans(Nat, Nat.div(U32.to_nat(i), 4n), Nat.div(Nat.add(3n, Nat.mul(g, 4n)), 4n), g, Equal.cong(Nat, Nat, x => Nat.div(x, 4n), U32.to_nat(i), Nat.add(3n, Nat.mul(g, 4n)), e), MNat.add_mul_div_right(3n, g, 3n)))

# The next index, k + 1 + base, when it stays below p = 2^32.
def next_idx(+i: U32, +k: Nat, +base: Nat, +p: Nat, +hp: {p == Lemmas.pow2(32n) : Nat}, +e: {U32.to_nat(i) == Nat.add(k, base) : Nat}, +h: MNat.lt(Nat.add(1n+k, base), p)) -> {U32.to_nat((i + 1 : U32)) == Nat.add(1n+k, base) : Nat}:
  Equal.trans(Nat, U32.to_nat((i + 1 : U32)), 1n+U32.to_nat(i), Nat.add(1n+k, base),
    Packed.add_one_nat(i, Hex.to_pow(1n+U32.to_nat(i), p, hp, Hex.lt_rw(Nat.add(1n+k, base), 1n+U32.to_nat(i), p, Equal.cong(Nat, Nat, x => 1n+x, Nat.add(k, base), U32.to_nat(i), Equal.sym(Nat, U32.to_nat(i), Nat.add(k, base), e)), h))),
    Equal.cong(Nat, Nat, x => 1n+x, U32.to_nat(i), Nat.add(k, base), e))

def add_succ3(+m: Nat, +z: Nat) -> {Nat.add(m, 3n+z) == 3n+Nat.add(m, z) : Nat}:
  Equal.trans(Nat, Nat.add(m, 3n+z), 1n+Nat.add(m, 2n+z), 3n+Nat.add(m, z), MNat.add_succ(m, 2n+z),
    Equal.cong(Nat, Nat, x => 1n+x, Nat.add(m, 2n+z), 2n+Nat.add(m, z), Equal.trans(Nat, Nat.add(m, 2n+z), 1n+Nat.add(m, 1n+z), 2n+Nat.add(m, z), MNat.add_succ(m, 1n+z),
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(m, 1n+z), 1n+Nat.add(m, z), MNat.add_succ(m, z)))))

def add_succ4(+m: Nat, +z: Nat) -> {Nat.add(m, 4n+z) == 4n+Nat.add(m, z) : Nat}:
  Equal.trans(Nat, Nat.add(m, 4n+z), 1n+Nat.add(m, 3n+z), 4n+Nat.add(m, z), MNat.add_succ(m, 3n+z),
    Equal.cong(Nat, Nat, x => 1n+x, Nat.add(m, 3n+z), 3n+Nat.add(m, z), add_succ3(m, z)))

def min3.pick(c: Bool, +d: U32, ec: {U32.is_lt(3, d) == c : Bool}, h: MNat.le(3n, U32.to_nat(d))) -> {Bool.pick(U32, c, 3, d) == 3 : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      Lemmas.u32_to_nat_inj(d, 3, MNat.le_antisymm(U32.to_nat(d), 3n, Bound.u32_ge_bound(3, d, ec), h))

# min(3, d) == 3 once d >= 3.
def min3(+d: U32, h: MNat.le(3n, U32.to_nat(d))) -> {U32.min(3, d) == 3 : U32}:
  Equal.trans(U32, U32.min(3, d), Bool.pick(U32, U32.is_lt(3, d), 3, d), 3, Lane.min_pick(3, d), min3.pick(U32.is_lt(3, d), d, {==}, h))

# Writes to distinct lanes commute.
def upd_comm(s: String, i: Nat, +k: Nat, +a: Char, +b: Char) -> {Ops.upd_s(Ops.upd_s(s, Nat.add(1n+k, i), a), i, b) == Ops.upd_s(Ops.upd_s(s, i, b), Nat.add(1n+k, i), a) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{+x, +t}:
      match i:
        case 0n:
          %Equal.sym(Nat, Nat.add(k, 0n), k, MNat.add_zero(k)) : {Ops.upd_s(Ops.upd_s(SCon{x, t}, 1n+_, a), 0n, b) == Ops.upd_s(Ops.upd_s(SCon{x, t}, 0n, b), 1n+_, a) : String}
          {==}
        case 1n+p:
          %Equal.sym(Nat, Nat.add(k, 1n+p), 1n+Nat.add(k, p), MNat.add_succ(k, p)) : {Ops.upd_s(Ops.upd_s(SCon{x, t}, 1n+_, a), 1n+p, b) == Ops.upd_s(Ops.upd_s(SCon{x, t}, 1n+p, b), 1n+_, a) : String}
          Equal.cong(String, String, r => SCon{x, r}, Ops.upd_s(Ops.upd_s(t, Nat.add(1n+k, p), a), p, b), Ops.upd_s(Ops.upd_s(t, p, b), Nat.add(1n+k, p), a), upd_comm(t, p, k, a, b))

def comm3(+s: String, +m: Nat, +a: Char, +b: Char, +c: Char) -> {Ops.upd_s(Ops.upd_s(Ops.upd_s(s, 2n+m, c), 1n+m, b), m, a) == Ops.upd_s(Ops.upd_s(Ops.upd_s(s, m, a), 1n+m, b), 2n+m, c) : String}:
  +y = Ops.upd_s(s, 2n+m, c)
  Equal.trans(String, Ops.upd_s(Ops.upd_s(y, 1n+m, b), m, a), Ops.upd_s(Ops.upd_s(y, m, a), 1n+m, b), Ops.upd_s(Ops.upd_s(Ops.upd_s(s, m, a), 1n+m, b), 2n+m, c),
    upd_comm(y, m, 0n, b, a),
    Equal.trans(String, Ops.upd_s(Ops.upd_s(y, m, a), 1n+m, b), Ops.upd_s(Ops.upd_s(Ops.upd_s(s, m, a), 2n+m, c), 1n+m, b), Ops.upd_s(Ops.upd_s(Ops.upd_s(s, m, a), 1n+m, b), 2n+m, c),
      Equal.cong(String, String, r => Ops.upd_s(r, 1n+m, b), Ops.upd_s(y, m, a), Ops.upd_s(Ops.upd_s(s, m, a), 2n+m, c), upd_comm(s, m, 1n, c, a)),
      upd_comm(Ops.upd_s(s, m, a), 1n+m, 0n, c, b)))

def canon_go(+len: U32, +t: Tree.Tree<U32>, +h: Put.Canon(len, t)) -> {Bytes.canonical.go(Bytes.depth(Bytes.words(len)), Tree.reify(U32, t), len) == True{} : Bool}:
  Model.and_right(U32.is_le(len, 4294967292), Bytes.canonical.go(Bytes.depth(Bytes.words(len)), Tree.reify(U32, t), len), h)

def shape3(+len: U32, +t: Tree.Tree<U32>, +h: Put.Canon(len, t)) -> Model.Shape3(Bytes.depth(Bytes.words(len)), t):
  Model.triple(Bytes.depth(Bytes.words(len)), t, Reverse.shape_of_canon(Bytes.depth(Bytes.words(len)), t, len, canon_go(len, t, h)))

# A poke at n < len on a canonical tree rewrites lane n.
def poke_b0(+len: U32, +t: Tree.Tree<U32>, +j: U32, +x: U32, +h: Put.Canon(len, t), +hi: MNat.lt(U32.to_nat(j), Nat.mul(Lemmas.pow2(Bytes.depth(Bytes.words(len))), 4n)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Model.bytes_of(Packed.poke(t, j, x)) == Ops.upd_s(Model.bytes_of(t), U32.to_nat(j), Chr{Bytes.b8(x)}) : String}:
  Ops.poke_bytes(Bytes.depth(Bytes.words(len)), t, j, x, shape3(len, t, h), Reverse.depth_of(len, limit, hn, hu), hi)

def poke_b(+len: U32, +t: Tree.Tree<U32>, +j: U32, +x: U32, +n: Nat, +h: Put.Canon(len, t), +en: {U32.to_nat(j) == n : Nat}, +hl: MNat.lt(n, U32.to_nat(len)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Model.bytes_of(Packed.poke(t, j, x)) == Ops.upd_s(Model.bytes_of(t), n, Chr{Bytes.b8(x)}) : String}:
  +cap = Nat.mul(Lemmas.pow2(Bytes.depth(Bytes.words(len))), 4n)
  +hi = Hex.lt_rw(n, U32.to_nat(j), cap, Equal.sym(Nat, U32.to_nat(j), n, en), MNat.lt_of_lt_of_le(n, U32.to_nat(len), cap, hl, Reverse.cap_of(len, limit, hn, hu)))
  Equal.trans(String, Model.bytes_of(Packed.poke(t, j, x)), Ops.upd_s(Model.bytes_of(t), U32.to_nat(j), Chr{Bytes.b8(x)}), Ops.upd_s(Model.bytes_of(t), n, Chr{Bytes.b8(x)}), poke_b0(len, t, j, x, h, hi, limit, hn, hu), Equal.cong(Nat, String, k => Ops.upd_s(Model.bytes_of(t), k, Chr{Bytes.b8(x)}), U32.to_nat(j), n, en))

def poke_c(+len: U32, +t: Tree.Tree<U32>, +j: U32, +x: U32, +n: Nat, +h: Put.Canon(len, t), +en: {U32.to_nat(j) == n : Nat}, +hl: MNat.lt(n, U32.to_nat(len)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> Put.Canon(len, Packed.poke(t, j, x)):
  Put.poke_canon(len, t, j, x, h, Put.is_lt_of(j, len, n, en, hl), limit, hn, hu)

# j - 1 for an index whose value is 1 + n.
def dec_idx(+j: U32, +n: Nat, +e: {U32.to_nat(j) == 1n+n : Nat}) -> {U32.to_nat((j - 1 : U32)) == n : Nat}:
  Equal.trans(Nat, U32.to_nat((j - 1 : U32)), Nat.sub(U32.to_nat(j), 1n), n,
    Lemmas.u32_sub_nat(j, 1, (%Equal.sym(Nat, U32.to_nat(j), 1n+n, e) : MNat.le(1n, _); MNat.le_add_right(1n, n))),
    (%Equal.sym(Nat, U32.to_nat(j), 1n+n, e) : {Nat.sub(_, 1n) == n : Nat}; Put.sub_one(n)))

# o + k for a small k, while o + k <= len.
def add_idx(+o: U32, +k: U32, +m: Nat, +len: U32, +eo: {U32.to_nat(o) == m : Nat}, +h: MNat.le(Nat.add(U32.to_nat(k), m), U32.to_nat(len))) -> {U32.to_nat(U32.add(o, k)) == Nat.add(U32.to_nat(k), m) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.add(o, k)), Nat.add(U32.to_nat(o), U32.to_nat(k)), Nat.add(U32.to_nat(k), m),
    Lemmas.u32_add_nat(o, k, Hex.lt_rw(Nat.add(U32.to_nat(k), m), Nat.add(U32.to_nat(o), U32.to_nat(k)), Lemmas.pow2(32n),
      Equal.trans(Nat, Nat.add(U32.to_nat(k), m), Nat.add(m, U32.to_nat(k)), Nat.add(U32.to_nat(o), U32.to_nat(k)), MNat.add_comm(U32.to_nat(k), m), Equal.cong(Nat, Nat, x => Nat.add(x, U32.to_nat(k)), m, U32.to_nat(o), Equal.sym(Nat, U32.to_nat(o), m, eo))),
      MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(k), m), U32.to_nat(len), Lemmas.pow2(32n), h, Lemmas.u32_to_nat_lt(len)))),
    Equal.trans(Nat, Nat.add(U32.to_nat(o), U32.to_nat(k)), Nat.add(m, U32.to_nat(k)), Nat.add(U32.to_nat(k), m), Equal.cong(Nat, Nat, x => Nat.add(x, U32.to_nat(k)), U32.to_nat(o), m, eo), MNat.add_comm(m, U32.to_nat(k))))

# Rewrites the written tree and the accumulator in one step.
def cong_wv(+rest: String, +t: Tree.Tree<U32>, +o3: U32, +w: U32, +w2: U32, +u: U32, +u2: U32, +i4: U32, +len: U32, +ew: {w == w2 : U32}, +eu: {u == u2 : U32}) -> {Model.bytes_of(B64.unb64_t(rest, B64.b64put_t(True{}, t, o3, w, u), i4, u, len)) == Model.bytes_of(B64.unb64_t(rest, B64.b64put_t(True{}, t, o3, w2, u2), i4, u2, len)) : String}:
  %ew : {Model.bytes_of(B64.unb64_t(rest, B64.b64put_t(True{}, t, o3, w, u), i4, u, len)) == Model.bytes_of(B64.unb64_t(rest, B64.b64put_t(True{}, t, o3, _, u2), i4, u2, len)) : String}
  %eu : {Model.bytes_of(B64.unb64_t(rest, B64.b64put_t(True{}, t, o3, w, u), i4, u, len)) == Model.bytes_of(B64.unb64_t(rest, B64.b64put_t(True{}, t, o3, w, _), i4, _, len)) : String}
  {==}

# The decoder's accumulator after a group, with each char's value read back.
def acc_val(+v: U32, +g: U32, +d0: U32, +s0: U32, +d1: U32, +s1: U32, +d2: U32, +s2: U32, +d3: U32, +s3: U32, +e0: {d0 == s0 : U32}, +e1: {d1 == s1 : U32}, +e2: {d2 == s2 : U32}, +e3: {d3 == s3 : U32}) -> {Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, d0), d1), d2), d3) == Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, s0), s1), s2), s3) : U32}:
  %e0 : {Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, d0), d1), d2), d3) == Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, _), s1), s2), s3) : U32}
  %e1 : {Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, d0), d1), d2), d3) == Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, d0), _), s2), s3) : U32}
  %e2 : {Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, d0), d1), d2), d3) == Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, d0), d1), _), s3) : U32}
  %e3 : {Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, d0), d1), d2), d3) == Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, d0), d1), d2), _) : U32}
  {==}

def chr3(+s: String, +m: Nat, +x0: U32, +y0: U32, +x1: U32, +y1: U32, +x2: U32, +y2: U32, +e0: {x0 == y0 : U32}, +e1: {x1 == y1 : U32}, +e2: {x2 == y2 : U32}) -> {Ops.upd_s(Ops.upd_s(Ops.upd_s(s, 2n+m, Chr{x0}), 1n+m, Chr{x1}), m, Chr{x2}) == Ops.upd_s(Ops.upd_s(Ops.upd_s(s, 2n+m, Chr{y0}), 1n+m, Chr{y1}), m, Chr{y2}) : String}:
  %e0 : {Ops.upd_s(Ops.upd_s(Ops.upd_s(s, 2n+m, Chr{x0}), 1n+m, Chr{x1}), m, Chr{x2}) == Ops.upd_s(Ops.upd_s(Ops.upd_s(s, 2n+m, Chr{_}), 1n+m, Chr{y1}), m, Chr{y2}) : String}
  %e1 : {Ops.upd_s(Ops.upd_s(Ops.upd_s(s, 2n+m, Chr{x0}), 1n+m, Chr{x1}), m, Chr{x2}) == Ops.upd_s(Ops.upd_s(Ops.upd_s(s, 2n+m, Chr{x0}), 1n+m, Chr{_}), m, Chr{y2}) : String}
  %e2 : {Ops.upd_s(Ops.upd_s(Ops.upd_s(s, 2n+m, Chr{x0}), 1n+m, Chr{x1}), m, Chr{x2}) == Ops.upd_s(Ops.upd_s(Ops.upd_s(s, 2n+m, Chr{x0}), 1n+m, Chr{x1}), m, Chr{_}) : String}
  {==}

# A whole group: bytes c0, c1, c2 land at m, m + 1, m + 2, and the tree stays canonical.
def grp_tree(+len: U32, +t: Tree.Tree<U32>, +v: U32, +c0: U32, +c1: U32, +c2: U32, +o3: U32) -> Tree.Tree<U32>:
  +j2 = (o3 + 3 - 1 : U32)
  +j1 = Bytes.step(False{}, j2)
  +x0 = U32.shrn(Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n)
  +x1 = U32.shrn(x0, 8n)
  Packed.poke(Packed.poke(Packed.poke(t, j2, x0), j1, x1), Bytes.step(False{}, j1), U32.shrn(x1, 8n))

def grp_idx(+len: U32, +o3: U32, +m: Nat, +eo: {U32.to_nat(o3) == m : Nat}, +hl: MNat.le(3n+m, U32.to_nat(len))) -> {U32.to_nat((o3 + 3 - 1 : U32)) == 2n+m : Nat}:
  dec_idx(U32.add(o3, 3), 2n+m, add_idx(o3, 3, m, len, eo, hl))

def grp_canon(+len: U32, +t: Tree.Tree<U32>, +v: U32, +c0: U32, +c1: U32, +c2: U32, +o3: U32, +m: Nat, +h: Put.Canon(len, t), +eo: {U32.to_nat(o3) == m : Nat}, +hl: MNat.le(3n+m, U32.to_nat(len)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> Put.Canon(len, grp_tree(len, t, v, c0, c1, c2, o3)):
  +ln = U32.to_nat(len)
  +j2 = (o3 + 3 - 1 : U32)
  +j1 = Bytes.step(False{}, j2)
  +x0 = U32.shrn(Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n)
  +x1 = U32.shrn(x0, 8n)
  +n2 = grp_idx(len, o3, m, eo, hl)
  +n1 = dec_idx(j2, 1n+m, n2)
  +n0 = dec_idx(j1, m, n1)
  +l2 : MNat.lt(2n+m, ln) = MNat.lt_of_succ_le(2n+m, ln, hl)
  +l1 : MNat.lt(1n+m, ln) = MNat.lt_trans(1n+m, 2n+m, ln, MNat.lt_succ_self(1n+m), l2)
  +l0 : MNat.lt(m, ln) = MNat.lt_trans(m, 1n+m, ln, MNat.lt_succ_self(m), l1)
  +h1 = poke_c(len, t, j2, x0, 2n+m, h, n2, l2, limit, hn, hu)
  +h2 = poke_c(len, Packed.poke(t, j2, x0), j1, x1, 1n+m, h1, n1, l1, limit, hn, hu)
  poke_c(len, Packed.poke(Packed.poke(t, j2, x0), j1, x1), Bytes.step(False{}, j1), U32.shrn(x1, 8n), m, h2, n0, l0, limit, hn, hu)

def grp_bytes(+len: U32, +t: Tree.Tree<U32>, +v: U32, +c0: U32, +c1: U32, +c2: U32, +o3: U32, +m: Nat, +h: Put.Canon(len, t), +eo: {U32.to_nat(o3) == m : Nat}, +hl: MNat.le(3n+m, U32.to_nat(len)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Model.bytes_of(grp_tree(len, t, v, c0, c1, c2, o3)) == Ops.upd_s(Ops.upd_s(Ops.upd_s(Model.bytes_of(t), m, Chr{Bytes.b8(c0)}), 1n+m, Chr{Bytes.b8(c1)}), 2n+m, Chr{Bytes.b8(c2)}) : String}:
  +ln = U32.to_nat(len)
  +bt = Model.bytes_of(t)
  +j2 = (o3 + 3 - 1 : U32)
  +j1 = Bytes.step(False{}, j2)
  +x0 = U32.shrn(Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n)
  +x1 = U32.shrn(x0, 8n)
  +x2 = U32.shrn(x1, 8n)
  +t1 = Packed.poke(t, j2, x0)
  +t2 = Packed.poke(t1, j1, x1)
  +n2 = grp_idx(len, o3, m, eo, hl)
  +n1 = dec_idx(j2, 1n+m, n2)
  +n0 = dec_idx(j1, m, n1)
  +l2 : MNat.lt(2n+m, ln) = MNat.lt_of_succ_le(2n+m, ln, hl)
  +l1 : MNat.lt(1n+m, ln) = MNat.lt_trans(1n+m, 2n+m, ln, MNat.lt_succ_self(1n+m), l2)
  +l0 : MNat.lt(m, ln) = MNat.lt_trans(m, 1n+m, ln, MNat.lt_succ_self(m), l1)
  +h1 = poke_c(len, t, j2, x0, 2n+m, h, n2, l2, limit, hn, hu)
  +h2 = poke_c(len, t1, j1, x1, 1n+m, h1, n1, l1, limit, hn, hu)
  +pb0 = poke_b(len, t, j2, x0, 2n+m, h, n2, l2, limit, hn, hu)
  +pb1 = poke_b(len, t1, j1, x1, 1n+m, h1, n1, l1, limit, hn, hu)
  +pb2 = poke_b(len, t2, Bytes.step(False{}, j1), x2, m, h2, n0, l0, limit, hn, hu)
  +u0 = Ops.upd_s(bt, 2n+m, Chr{Bytes.b8(x0)})
  +u1 = Ops.upd_s(u0, 1n+m, Chr{Bytes.b8(x1)})
  +u2 = Ops.upd_s(u1, m, Chr{Bytes.b8(x2)})
  +e1 : {Model.bytes_of(t2) == u1 : String} = Equal.trans(String, Model.bytes_of(t2), Ops.upd_s(Model.bytes_of(t1), 1n+m, Chr{Bytes.b8(x1)}), u1, pb1, Equal.cong(String, String, y => Ops.upd_s(y, 1n+m, Chr{Bytes.b8(x1)}), Model.bytes_of(t1), u0, pb0))
  +e2 : {Model.bytes_of(grp_tree(len, t, v, c0, c1, c2, o3)) == u2 : String} = Equal.trans(String, Model.bytes_of(grp_tree(len, t, v, c0, c1, c2, o3)), Ops.upd_s(Model.bytes_of(t2), m, Chr{Bytes.b8(x2)}), u2, pb2, Equal.cong(String, String, y => Ops.upd_s(y, m, Chr{Bytes.b8(x2)}), Model.bytes_of(t2), u1, e1))
  +e3 = chr3(bt, m, Bytes.b8(x0), Bytes.b8(c2), Bytes.b8(x1), Bytes.b8(c1), Bytes.b8(x2), Bytes.b8(c0), Bits64.g3_2(v, c0, c1, c2), Bits64.g3_1(v, c0, c1, c2), Bits64.g3_0(v, c0, c1, c2))
  Equal.trans(String, Model.bytes_of(grp_tree(len, t, v, c0, c1, c2, o3)), u2, Ops.upd_s(Ops.upd_s(Ops.upd_s(bt, m, Chr{Bytes.b8(c0)}), 1n+m, Chr{Bytes.b8(c1)}), 2n+m, Chr{Bytes.b8(c2)}), e2,
    Equal.trans(String, u2, Ops.upd_s(Ops.upd_s(Ops.upd_s(bt, 2n+m, Chr{Bytes.b8(c2)}), 1n+m, Chr{Bytes.b8(c1)}), m, Chr{Bytes.b8(c0)}), Ops.upd_s(Ops.upd_s(Ops.upd_s(bt, m, Chr{Bytes.b8(c0)}), 1n+m, Chr{Bytes.b8(c1)}), 2n+m, Chr{Bytes.b8(c2)}), e3,
      comm3(bt, m, Chr{Bytes.b8(c0)}, Chr{Bytes.b8(c1)}, Chr{Bytes.b8(c2)})))

def t1_tree(+len: U32, +t: Tree.Tree<U32>, +v: U32, +c0: U32, +o3: U32) -> Tree.Tree<U32>:
  Packed.poke(t, (o3 + 1 - 1 : U32), U32.shrn(Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, Bits64.sext(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 18n)), Bits64.sext(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 12n)), 64), 64), 16n))

def t2_tree(+len: U32, +t: Tree.Tree<U32>, +v: U32, +c0: U32, +c1: U32, +o3: U32) -> Tree.Tree<U32>:
  +j1 = (o3 + 2 - 1 : U32)
  +x1 = U32.shrn(Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n)), Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n)), Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n)), 64), 8n)
  Packed.poke(Packed.poke(t, j1, x1), Bytes.step(False{}, j1), U32.shrn(x1, 8n))

def t1_idx(+len: U32, +o3: U32, +m: Nat, +eo: {U32.to_nat(o3) == m : Nat}, +hl: MNat.le(1n+m, U32.to_nat(len))) -> {U32.to_nat((o3 + 1 - 1 : U32)) == m : Nat}:
  dec_idx(U32.add(o3, 1), m, add_idx(o3, 1, m, len, eo, hl))

def t2_idx(+len: U32, +o3: U32, +m: Nat, +eo: {U32.to_nat(o3) == m : Nat}, +hl: MNat.le(2n+m, U32.to_nat(len))) -> {U32.to_nat((o3 + 2 - 1 : U32)) == 1n+m : Nat}:
  dec_idx(U32.add(o3, 2), 1n+m, add_idx(o3, 2, m, len, eo, hl))

def t1_canon(+len: U32, +t: Tree.Tree<U32>, +v: U32, +c0: U32, +o3: U32, +m: Nat, +h: Put.Canon(len, t), +eo: {U32.to_nat(o3) == m : Nat}, +hl: MNat.le(1n+m, U32.to_nat(len)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> Put.Canon(len, t1_tree(len, t, v, c0, o3)):
  poke_c(len, t, (o3 + 1 - 1 : U32), U32.shrn(Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, Bits64.sext(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 18n)), Bits64.sext(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 12n)), 64), 64), 16n), m, h, t1_idx(len, o3, m, eo, hl), MNat.lt_of_succ_le(m, U32.to_nat(len), hl), limit, hn, hu)

def t1_bytes(+len: U32, +t: Tree.Tree<U32>, +v: U32, +c0: U32, +o3: U32, +m: Nat, +h: Put.Canon(len, t), +eo: {U32.to_nat(o3) == m : Nat}, +hl: MNat.le(1n+m, U32.to_nat(len)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Model.bytes_of(t1_tree(len, t, v, c0, o3)) == Ops.upd_s(Model.bytes_of(t), m, Chr{Bytes.b8(c0)}) : String}:
  +x = U32.shrn(Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, Bits64.sext(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 18n)), Bits64.sext(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 12n)), 64), 64), 16n)
  Equal.trans(String, Model.bytes_of(t1_tree(len, t, v, c0, o3)), Ops.upd_s(Model.bytes_of(t), m, Chr{Bytes.b8(x)}), Ops.upd_s(Model.bytes_of(t), m, Chr{Bytes.b8(c0)}),
    poke_b(len, t, (o3 + 1 - 1 : U32), x, m, h, t1_idx(len, o3, m, eo, hl), MNat.lt_of_succ_le(m, U32.to_nat(len), hl), limit, hn, hu),
    Equal.cong(U32, String, y => Ops.upd_s(Model.bytes_of(t), m, Chr{y}), Bytes.b8(x), Bytes.b8(c0), Bits64.t1_0(v, c0)))

def t2_canon(+len: U32, +t: Tree.Tree<U32>, +v: U32, +c0: U32, +c1: U32, +o3: U32, +m: Nat, +h: Put.Canon(len, t), +eo: {U32.to_nat(o3) == m : Nat}, +hl: MNat.le(2n+m, U32.to_nat(len)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> Put.Canon(len, t2_tree(len, t, v, c0, c1, o3)):
  +j1 = (o3 + 2 - 1 : U32)
  +x1 = U32.shrn(Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n)), Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n)), Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n)), 64), 8n)
  +n1 = t2_idx(len, o3, m, eo, hl)
  +l1 : MNat.lt(1n+m, U32.to_nat(len)) = MNat.lt_of_succ_le(1n+m, U32.to_nat(len), hl)
  poke_c(len, Packed.poke(t, j1, x1), Bytes.step(False{}, j1), U32.shrn(x1, 8n), m, poke_c(len, t, j1, x1, 1n+m, h, n1, l1, limit, hn, hu), dec_idx(j1, m, n1), MNat.lt_trans(m, 1n+m, U32.to_nat(len), MNat.lt_succ_self(m), l1), limit, hn, hu)

def t2_bytes(+len: U32, +t: Tree.Tree<U32>, +v: U32, +c0: U32, +c1: U32, +o3: U32, +m: Nat, +h: Put.Canon(len, t), +eo: {U32.to_nat(o3) == m : Nat}, +hl: MNat.le(2n+m, U32.to_nat(len)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Model.bytes_of(t2_tree(len, t, v, c0, c1, o3)) == Ops.upd_s(Ops.upd_s(Model.bytes_of(t), m, Chr{Bytes.b8(c0)}), 1n+m, Chr{Bytes.b8(c1)}) : String}:
  +bt = Model.bytes_of(t)
  +j1 = (o3 + 2 - 1 : U32)
  +x1 = U32.shrn(Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n)), Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n)), Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n)), 64), 8n)
  +x0 = U32.shrn(x1, 8n)
  +t1 = Packed.poke(t, j1, x1)
  +n1 = t2_idx(len, o3, m, eo, hl)
  +l1 : MNat.lt(1n+m, U32.to_nat(len)) = MNat.lt_of_succ_le(1n+m, U32.to_nat(len), hl)
  +l0 : MNat.lt(m, U32.to_nat(len)) = MNat.lt_trans(m, 1n+m, U32.to_nat(len), MNat.lt_succ_self(m), l1)
  +h1 = poke_c(len, t, j1, x1, 1n+m, h, n1, l1, limit, hn, hu)
  +pb1 = poke_b(len, t, j1, x1, 1n+m, h, n1, l1, limit, hn, hu)
  +pb0 = poke_b(len, t1, Bytes.step(False{}, j1), x0, m, h1, dec_idx(j1, m, n1), l0, limit, hn, hu)
  +u1 = Ops.upd_s(bt, 1n+m, Chr{Bytes.b8(x1)})
  +e1 : {Model.bytes_of(t2_tree(len, t, v, c0, c1, o3)) == Ops.upd_s(u1, m, Chr{Bytes.b8(x0)}) : String} = Equal.trans(String, Model.bytes_of(t2_tree(len, t, v, c0, c1, o3)), Ops.upd_s(Model.bytes_of(t1), m, Chr{Bytes.b8(x0)}), Ops.upd_s(u1, m, Chr{Bytes.b8(x0)}), pb0, Equal.cong(String, String, y => Ops.upd_s(y, m, Chr{Bytes.b8(x0)}), Model.bytes_of(t1), u1, pb1))
  +e2 : {Ops.upd_s(u1, m, Chr{Bytes.b8(x0)}) == Ops.upd_s(Ops.upd_s(bt, 1n+m, Chr{Bytes.b8(c1)}), m, Chr{Bytes.b8(c0)}) : String} = (
    %Bits64.t2_1(v, c0, c1) : {Ops.upd_s(u1, m, Chr{Bytes.b8(x0)}) == Ops.upd_s(Ops.upd_s(bt, 1n+m, Chr{_}), m, Chr{Bytes.b8(c0)}) : String}
    %Bits64.t2_0(v, c0, c1) : {Ops.upd_s(u1, m, Chr{Bytes.b8(x0)}) == Ops.upd_s(Ops.upd_s(bt, 1n+m, Chr{Bytes.b8(x1)}), m, Chr{_}) : String}
    {==})
  Equal.trans(String, Model.bytes_of(t2_tree(len, t, v, c0, c1, o3)), Ops.upd_s(u1, m, Chr{Bytes.b8(x0)}), Ops.upd_s(Ops.upd_s(bt, m, Chr{Bytes.b8(c0)}), 1n+m, Chr{Bytes.b8(c1)}), e1,
    Equal.trans(String, Ops.upd_s(u1, m, Chr{Bytes.b8(x0)}), Ops.upd_s(Ops.upd_s(bt, 1n+m, Chr{Bytes.b8(c1)}), m, Chr{Bytes.b8(c0)}), Ops.upd_s(Ops.upd_s(bt, m, Chr{Bytes.b8(c0)}), 1n+m, Chr{Bytes.b8(c1)}), e2,
      upd_comm(bt, m, 0n, Chr{Bytes.b8(c1)}, Chr{Bytes.b8(c0)})))

def hp32(+p: Nat, +k32: Nat, +ek: {k32 == 32n : Nat}, +hp: {p == Lemmas.pow2(k32) : Nat}) -> {p == Lemmas.pow2(32n) : Nat}:
  %ek : {p == Lemmas.pow2(_) : Nat}
  hp

def hu32(+limit: Nat, +k32: Nat, +ek: {k32 == 32n : Nat}, +hu: MNat.le(limit, Lemmas.pow2(k32))) -> MNat.le(limit, Lemmas.pow2(32n)):
  %ek : MNat.le(limit, Lemmas.pow2(_))
  hu

def add_one(+m: Nat) -> {Nat.add(m, 1n) == 1n+m : Nat}:
  Equal.trans(Nat, Nat.add(m, 1n), 1n+Nat.add(m, 0n), 1n+m, MNat.add_succ(m, 0n), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(m, 0n), m, MNat.add_zero(m)))

def add_two(+m: Nat) -> {Nat.add(m, 2n) == 2n+m : Nat}:
  Equal.trans(Nat, Nat.add(m, 2n), 1n+Nat.add(m, 1n), 2n+m, MNat.add_succ(m, 1n), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(m, 1n), 1n+m, add_one(m)))

# Decoding the encoding of mask(z) from group g writes mask(z) from byte 3g. k32 keeps 2^32 folded.
def b64_walk(z: String, +t: Tree.Tree<U32>, +i: U32, +g: Nat, +v: U32, +len: U32, +ei: {U32.to_nat(i) == Nat.mul(g, 4n) : Nat}, +h: Put.Canon(len, t), +el: {Nat.add(Nat.mul(g, 3n), String.length(z)) == U32.to_nat(len) : Nat}, +p: Nat, +k32: Nat, +ek: {k32 == 32n : Nat}, +hp: {p == Lemmas.pow2(k32) : Nat}, +hw: MNat.lt(Nat.add(Nat.mul(g, 4n), String.length(enc(Packed.mask(z), 0n, 0, 0))), p), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(k32))) -> {Model.bytes_of(B64.unb64_t(enc(Packed.mask(z), 0n, 0, 0), t, i, v, len)) == Hex.write_s(Packed.mask(z), Model.bytes_of(t), Nat.mul(g, 3n)) : String}:
  match z:
    case SNil{}:
      {==}
    case SCon{Chr{+c0}, +z1}:
      match z1:
        case SNil{}:
          +k0 = Nat.mul(g, 4n)
          +m = Nat.mul(g, 3n)
          +ln = U32.to_nat(len)
          +bt = Model.bytes_of(t)
          +r4 : Nat = 0n
          +hw4 : MNat.lt(Nat.add(4n+r4, k0), p) = Hex.lt_rw(Nat.add(k0, 4n+r4), Nat.add(4n+r4, k0), p, MNat.add_comm(k0, 4n+r4), hw)
          +i1 = (i + 1 : U32)
          +i2 = (i1 + 1 : U32)
          +i3 = (i2 + 1 : U32)
          +i4 = (i3 + 1 : U32)
          +e1 = next_idx(i, 0n, k0, p, hp32(p, k32, ek, hp), ei, MNat.lt_of_le_of_lt(Nat.add(1n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(1n, 4n+r4, k0, MNat.le_trans(1n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
          +e2 = next_idx(i1, 1n, k0, p, hp32(p, k32, ek, hp), e1, MNat.lt_of_le_of_lt(Nat.add(2n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(2n, 4n+r4, k0, MNat.le_trans(2n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
          +e3 = next_idx(i2, 2n, k0, p, hp32(p, k32, ek, hp), e2, MNat.lt_of_le_of_lt(Nat.add(3n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(3n, 4n+r4, k0, MNat.le_trans(3n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
          +e4 = next_idx(i3, 3n, k0, p, hp32(p, k32, ek, hp), e3, MNat.lt_of_le_of_lt(Nat.add(4n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(4n, 4n+r4, k0, MNat.le_trans(4n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
          +o0 = ((i >> 2n) * 3 : U32)
          +o1 = ((i1 >> 2n) * 3 : U32)
          +o2 = ((i2 >> 2n) * 3 : U32)
          +o3 = ((i3 >> 2n) * 3 : U32)
          +q3 = quarter(i3, g, e3)
          +hml : MNat.le(m, ln) = (%el : MNat.le(m, _); MNat.le_add_right(m, String.length(z)))
          +eo3 : {U32.to_nat(o3) == m : Nat} = Equal.trans(Nat, U32.to_nat(o3), Nat.mul(U32.to_nat((i3 >> 2n : U32)), 3n), m, Lemmas.u32_mul_nat((i3 >> 2n : U32), 3, Hex.lt_rw(m, Nat.mul(U32.to_nat((i3 >> 2n : U32)), U32.to_nat(3)), Lemmas.pow2(32n), Equal.cong(Nat, Nat, x => Nat.mul(x, 3n), g, U32.to_nat((i3 >> 2n : U32)), Equal.sym(Nat, U32.to_nat((i3 >> 2n : U32)), g, q3)), MNat.lt_of_le_of_lt(m, ln, Lemmas.pow2(32n), hml, Lemmas.u32_to_nat_lt(len)))), Equal.cong(Nat, Nat, x => Nat.mul(x, 3n), U32.to_nat((i3 >> 2n : U32)), g, q3))
          +d3 = (len - o3 : U32)
          +ez : {Nat.sub(ln, m) == String.length(z) : Nat} = (%el : {Nat.sub(_, m) == String.length(z) : Nat}; MNat.add_sub_cancel_left(m, String.length(z)))
          +ed3 : {U32.to_nat(d3) == String.length(z) : Nat} = Equal.trans(Nat, U32.to_nat(d3), Nat.sub(ln, m), String.length(z),
            Equal.trans(Nat, U32.to_nat(d3), Nat.sub(ln, U32.to_nat(o3)), Nat.sub(ln, m), Lemmas.u32_sub_nat(len, o3, (%Equal.sym(Nat, U32.to_nat(o3), m, eo3) : MNat.le(_, ln); hml)), Equal.cong(Nat, Nat, x => Nat.sub(ln, x), U32.to_nat(o3), m, eo3)), ez)
          +w0 = U32.min(3, (len - o0 : U32))
          +w1 = U32.min(3, (len - o1 : U32))
          +w2 = U32.min(3, (len - o2 : U32))
          +w3 = U32.min(3, d3)
          +p0 = bit3(i, 0n, g, ei)
          +p1 = bit3(i1, 1n, g, e1)
          +p2 = bit3(i2, 2n, g, e2)
          +p3 = bit3(i3, 3n, g, e3)

          +val0 = Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 18n)))
          +val1 = Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 12n)))
          +v1c = Bits64.acc(v, val0)
          +v2c = Bits64.acc(v1c, val1)
          +v3c = Bits64.acc(v2c, Bytes.b64.val(61))
          +v4c = Bits64.acc(v3c, Bytes.b64.val(61))
          +v4i = Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, Bits64.sext(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 18n)), Bits64.sext(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 12n)), 64), 64)
          +ev4 : {v4c == v4i : U32} = acc_val(v, U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), val0, Bits64.sext(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 18n), val1, Bits64.sext(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 12n), Bytes.b64.val(61), 64, Bytes.b64.val(61), 64, ch_val(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 18n), ch_val(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 12n), {==}, {==})
          +ew3 : {w3 == 1 : U32} = Equal.cong(U32, U32, x => U32.min(3, x), d3, 1, Lemmas.u32_to_nat_inj(d3, 1, ed3))
          +eL : {1n+m == ln : Nat} = Equal.trans(Nat, 1n+m, Nat.add(m, 1n), ln, Equal.sym(Nat, Nat.add(m, 1n), 1n+m, add_one(m)), el)
          +hl : MNat.le(1n+m, ln) = (%eL : MNat.le(1n+m, _); MNat.le_refl(1n+m))
          +rhs = Ops.upd_s(bt, m, Chr{Bytes.b8(c0)})
          +hh : {Model.bytes_of(B64.unb64_t(SNil{}, B64.b64put_t(True{}, t, o3, w3, v4c), i4, v4c, len)) == rhs : String} = Equal.trans(String, Model.bytes_of(B64.unb64_t(SNil{}, B64.b64put_t(True{}, t, o3, w3, v4c), i4, v4c, len)), Model.bytes_of(t1_tree(len, t, v, c0, o3)), rhs,
            cong_wv(SNil{}, t, o3, w3, 1, v4c, v4i, i4, len, ew3, ev4), t1_bytes(len, t, v, c0, o3, m, h, eo3, hl, limit, hn, hu32(limit, k32, ek, hu)))
          flags(U32.is_eq((i .&. 3 : U32), 3), U32.is_eq((i1 .&. 3 : U32), 3), U32.is_eq((i2 .&. 3 : U32), 3), U32.is_eq((i3 .&. 3 : U32), 3), SNil{}, t, o0, w0, v1c, o1, w1, v2c, o2, w2, v3c, o3, w3, v4c, i4, v4c, len, rhs, p0, p1, p2, p3, hh)
        case SCon{Chr{+c1}, +z2}:
          match z2:
            case SNil{}:
              +k0 = Nat.mul(g, 4n)
              +m = Nat.mul(g, 3n)
              +ln = U32.to_nat(len)
              +bt = Model.bytes_of(t)
              +r4 : Nat = 0n
              +hw4 : MNat.lt(Nat.add(4n+r4, k0), p) = Hex.lt_rw(Nat.add(k0, 4n+r4), Nat.add(4n+r4, k0), p, MNat.add_comm(k0, 4n+r4), hw)
              +i1 = (i + 1 : U32)
              +i2 = (i1 + 1 : U32)
              +i3 = (i2 + 1 : U32)
              +i4 = (i3 + 1 : U32)
              +e1 = next_idx(i, 0n, k0, p, hp32(p, k32, ek, hp), ei, MNat.lt_of_le_of_lt(Nat.add(1n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(1n, 4n+r4, k0, MNat.le_trans(1n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
              +e2 = next_idx(i1, 1n, k0, p, hp32(p, k32, ek, hp), e1, MNat.lt_of_le_of_lt(Nat.add(2n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(2n, 4n+r4, k0, MNat.le_trans(2n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
              +e3 = next_idx(i2, 2n, k0, p, hp32(p, k32, ek, hp), e2, MNat.lt_of_le_of_lt(Nat.add(3n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(3n, 4n+r4, k0, MNat.le_trans(3n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
              +e4 = next_idx(i3, 3n, k0, p, hp32(p, k32, ek, hp), e3, MNat.lt_of_le_of_lt(Nat.add(4n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(4n, 4n+r4, k0, MNat.le_trans(4n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
              +o0 = ((i >> 2n) * 3 : U32)
              +o1 = ((i1 >> 2n) * 3 : U32)
              +o2 = ((i2 >> 2n) * 3 : U32)
              +o3 = ((i3 >> 2n) * 3 : U32)
              +q3 = quarter(i3, g, e3)
              +hml : MNat.le(m, ln) = (%el : MNat.le(m, _); MNat.le_add_right(m, String.length(z)))
              +eo3 : {U32.to_nat(o3) == m : Nat} = Equal.trans(Nat, U32.to_nat(o3), Nat.mul(U32.to_nat((i3 >> 2n : U32)), 3n), m, Lemmas.u32_mul_nat((i3 >> 2n : U32), 3, Hex.lt_rw(m, Nat.mul(U32.to_nat((i3 >> 2n : U32)), U32.to_nat(3)), Lemmas.pow2(32n), Equal.cong(Nat, Nat, x => Nat.mul(x, 3n), g, U32.to_nat((i3 >> 2n : U32)), Equal.sym(Nat, U32.to_nat((i3 >> 2n : U32)), g, q3)), MNat.lt_of_le_of_lt(m, ln, Lemmas.pow2(32n), hml, Lemmas.u32_to_nat_lt(len)))), Equal.cong(Nat, Nat, x => Nat.mul(x, 3n), U32.to_nat((i3 >> 2n : U32)), g, q3))
              +d3 = (len - o3 : U32)
              +ez : {Nat.sub(ln, m) == String.length(z) : Nat} = (%el : {Nat.sub(_, m) == String.length(z) : Nat}; MNat.add_sub_cancel_left(m, String.length(z)))
              +ed3 : {U32.to_nat(d3) == String.length(z) : Nat} = Equal.trans(Nat, U32.to_nat(d3), Nat.sub(ln, m), String.length(z),
                Equal.trans(Nat, U32.to_nat(d3), Nat.sub(ln, U32.to_nat(o3)), Nat.sub(ln, m), Lemmas.u32_sub_nat(len, o3, (%Equal.sym(Nat, U32.to_nat(o3), m, eo3) : MNat.le(_, ln); hml)), Equal.cong(Nat, Nat, x => Nat.sub(ln, x), U32.to_nat(o3), m, eo3)), ez)
              +w0 = U32.min(3, (len - o0 : U32))
              +w1 = U32.min(3, (len - o1 : U32))
              +w2 = U32.min(3, (len - o2 : U32))
              +w3 = U32.min(3, d3)
              +p0 = bit3(i, 0n, g, ei)
              +p1 = bit3(i1, 1n, g, e1)
              +p2 = bit3(i2, 2n, g, e2)
              +p3 = bit3(i3, 3n, g, e3)

              +val0 = Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n)))
              +val1 = Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n)))
              +val2 = Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n)))
              +v1c = Bits64.acc(v, val0)
              +v2c = Bits64.acc(v1c, val1)
              +v3c = Bits64.acc(v2c, val2)
              +v4c = Bits64.acc(v3c, Bytes.b64.val(61))
              +v4i = Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n)), Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n)), Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n)), 64)
              +ev4 : {v4c == v4i : U32} = acc_val(v, U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), val0, Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n), val1, Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n), val2, Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n), Bytes.b64.val(61), 64, ch_val(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n), ch_val(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n), ch_val(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n), {==})
              +ew3 : {w3 == 2 : U32} = Equal.cong(U32, U32, x => U32.min(3, x), d3, 2, Lemmas.u32_to_nat_inj(d3, 2, ed3))
              +eL : {2n+m == ln : Nat} = Equal.trans(Nat, 2n+m, Nat.add(m, 2n), ln, Equal.sym(Nat, Nat.add(m, 2n), 2n+m, add_two(m)), el)
              +hl : MNat.le(2n+m, ln) = (%eL : MNat.le(2n+m, _); MNat.le_refl(2n+m))
              +rhs = Ops.upd_s(Ops.upd_s(bt, m, Chr{Bytes.b8(c0)}), 1n+m, Chr{Bytes.b8(c1)})
              +hh : {Model.bytes_of(B64.unb64_t(SNil{}, B64.b64put_t(True{}, t, o3, w3, v4c), i4, v4c, len)) == rhs : String} = Equal.trans(String, Model.bytes_of(B64.unb64_t(SNil{}, B64.b64put_t(True{}, t, o3, w3, v4c), i4, v4c, len)), Model.bytes_of(t2_tree(len, t, v, c0, c1, o3)), rhs,
                cong_wv(SNil{}, t, o3, w3, 2, v4c, v4i, i4, len, ew3, ev4), t2_bytes(len, t, v, c0, c1, o3, m, h, eo3, hl, limit, hn, hu32(limit, k32, ek, hu)))
              flags(U32.is_eq((i .&. 3 : U32), 3), U32.is_eq((i1 .&. 3 : U32), 3), U32.is_eq((i2 .&. 3 : U32), 3), U32.is_eq((i3 .&. 3 : U32), 3), SNil{}, t, o0, w0, v1c, o1, w1, v2c, o2, w2, v3c, o3, w3, v4c, i4, v4c, len, rhs, p0, p1, p2, p3, hh)
            case SCon{Chr{+c2}, +z3}:
              +k0 = Nat.mul(g, 4n)
              +m = Nat.mul(g, 3n)
              +ln = U32.to_nat(len)
              +bt = Model.bytes_of(t)
              +r4 : Nat = String.length(enc(Packed.mask(z3), 0n, 0, 0))
              +hw4 : MNat.lt(Nat.add(4n+r4, k0), p) = Hex.lt_rw(Nat.add(k0, 4n+r4), Nat.add(4n+r4, k0), p, MNat.add_comm(k0, 4n+r4), hw)
              +i1 = (i + 1 : U32)
              +i2 = (i1 + 1 : U32)
              +i3 = (i2 + 1 : U32)
              +i4 = (i3 + 1 : U32)
              +e1 = next_idx(i, 0n, k0, p, hp32(p, k32, ek, hp), ei, MNat.lt_of_le_of_lt(Nat.add(1n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(1n, 4n+r4, k0, MNat.le_trans(1n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
              +e2 = next_idx(i1, 1n, k0, p, hp32(p, k32, ek, hp), e1, MNat.lt_of_le_of_lt(Nat.add(2n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(2n, 4n+r4, k0, MNat.le_trans(2n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
              +e3 = next_idx(i2, 2n, k0, p, hp32(p, k32, ek, hp), e2, MNat.lt_of_le_of_lt(Nat.add(3n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(3n, 4n+r4, k0, MNat.le_trans(3n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
              +e4 = next_idx(i3, 3n, k0, p, hp32(p, k32, ek, hp), e3, MNat.lt_of_le_of_lt(Nat.add(4n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(4n, 4n+r4, k0, MNat.le_trans(4n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
              +o0 = ((i >> 2n) * 3 : U32)
              +o1 = ((i1 >> 2n) * 3 : U32)
              +o2 = ((i2 >> 2n) * 3 : U32)
              +o3 = ((i3 >> 2n) * 3 : U32)
              +q3 = quarter(i3, g, e3)
              +hml : MNat.le(m, ln) = (%el : MNat.le(m, _); MNat.le_add_right(m, String.length(z)))
              +eo3 : {U32.to_nat(o3) == m : Nat} = Equal.trans(Nat, U32.to_nat(o3), Nat.mul(U32.to_nat((i3 >> 2n : U32)), 3n), m, Lemmas.u32_mul_nat((i3 >> 2n : U32), 3, Hex.lt_rw(m, Nat.mul(U32.to_nat((i3 >> 2n : U32)), U32.to_nat(3)), Lemmas.pow2(32n), Equal.cong(Nat, Nat, x => Nat.mul(x, 3n), g, U32.to_nat((i3 >> 2n : U32)), Equal.sym(Nat, U32.to_nat((i3 >> 2n : U32)), g, q3)), MNat.lt_of_le_of_lt(m, ln, Lemmas.pow2(32n), hml, Lemmas.u32_to_nat_lt(len)))), Equal.cong(Nat, Nat, x => Nat.mul(x, 3n), U32.to_nat((i3 >> 2n : U32)), g, q3))
              +d3 = (len - o3 : U32)
              +ez : {Nat.sub(ln, m) == String.length(z) : Nat} = (%el : {Nat.sub(_, m) == String.length(z) : Nat}; MNat.add_sub_cancel_left(m, String.length(z)))
              +ed3 : {U32.to_nat(d3) == String.length(z) : Nat} = Equal.trans(Nat, U32.to_nat(d3), Nat.sub(ln, m), String.length(z),
                Equal.trans(Nat, U32.to_nat(d3), Nat.sub(ln, U32.to_nat(o3)), Nat.sub(ln, m), Lemmas.u32_sub_nat(len, o3, (%Equal.sym(Nat, U32.to_nat(o3), m, eo3) : MNat.le(_, ln); hml)), Equal.cong(Nat, Nat, x => Nat.sub(ln, x), U32.to_nat(o3), m, eo3)), ez)
              +w0 = U32.min(3, (len - o0 : U32))
              +w1 = U32.min(3, (len - o1 : U32))
              +w2 = U32.min(3, (len - o2 : U32))
              +w3 = U32.min(3, d3)
              +p0 = bit3(i, 0n, g, ei)
              +p1 = bit3(i1, 1n, g, e1)
              +p2 = bit3(i2, 2n, g, e2)
              +p3 = bit3(i3, 3n, g, e3)

              +lz3 = String.length(z3)
              +rest = enc(Packed.mask(z3), 0n, 0, 0)
              +val0 = Bytes.b64.val(Bytes.b64.char(Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)))
              +val1 = Bytes.b64.val(Bytes.b64.char(Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)))
              +val2 = Bytes.b64.val(Bytes.b64.char(Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)))
              +val3 = Bytes.b64.val(Bytes.b64.char(Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)))
              +v1c = Bits64.acc(v, val0)
              +v2c = Bits64.acc(v1c, val1)
              +v3c = Bits64.acc(v2c, val2)
              +v4c = Bits64.acc(v3c, val3)
              +v4i = Bits64.acc(Bits64.acc(Bits64.acc(Bits64.acc(v, Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n))
              +ev4 : {v4c == v4i : U32} = acc_val(v, Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), val0, Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n), val1, Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n), val2, Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n), val3, Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n), ch_val(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n), ch_val(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n), ch_val(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n), ch_val(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n))
              +h3 : MNat.le(3n, U32.to_nat(d3)) = (%Equal.sym(Nat, U32.to_nat(d3), String.length(z), ed3) : MNat.le(3n, _); MNat.le_add_right(3n, lz3))
              +ew3 = min3(d3, h3)
              +eL : {3n+Nat.add(m, lz3) == ln : Nat} = Equal.trans(Nat, 3n+Nat.add(m, lz3), Nat.add(m, 3n+lz3), ln, Equal.sym(Nat, Nat.add(m, 3n+lz3), 3n+Nat.add(m, lz3), add_succ3(m, lz3)), el)
              +hl : MNat.le(3n+m, ln) = MNat.le_trans(3n+m, 3n+Nat.add(m, lz3), ln, MNat.add_le_add_left(m, Nat.add(m, lz3), 3n, MNat.le_add_right(m, lz3)), (%eL : MNat.le(3n+Nat.add(m, lz3), _); MNat.le_refl(3n+Nat.add(m, lz3))))
              +tw = grp_tree(len, t, v, c0, c1, c2, o3)
              +wv = Ops.upd_s(Ops.upd_s(Ops.upd_s(bt, m, Chr{Bytes.b8(c0)}), 1n+m, Chr{Bytes.b8(c1)}), 2n+m, Chr{Bytes.b8(c2)})
              +rhs = Hex.write_s(Packed.mask(z3), wv, 3n+m)
              +ih = b64_walk(z3, tw, i4, 1n+g, v4i, len, e4, grp_canon(len, t, v, c0, c1, c2, o3, m, h, eo3, hl, limit, hn, hu32(limit, k32, ek, hu)), eL, p, k32, ek, hp, Hex.lt_rw(Nat.add(k0, 4n+r4), 4n+Nat.add(k0, r4), p, add_succ4(k0, r4), hw), limit, hn, hu)
              +hh : {Model.bytes_of(B64.unb64_t(rest, B64.b64put_t(True{}, t, o3, w3, v4c), i4, v4c, len)) == rhs : String} = Equal.trans(String, Model.bytes_of(B64.unb64_t(rest, B64.b64put_t(True{}, t, o3, w3, v4c), i4, v4c, len)), Model.bytes_of(B64.unb64_t(rest, tw, i4, v4i, len)), rhs,
                cong_wv(rest, t, o3, w3, 3, v4c, v4i, i4, len, ew3, ev4),
                Equal.trans(String, Model.bytes_of(B64.unb64_t(rest, tw, i4, v4i, len)), Hex.write_s(Packed.mask(z3), Model.bytes_of(tw), 3n+m), rhs, ih,
                  Equal.cong(String, String, y => Hex.write_s(Packed.mask(z3), y, 3n+m), Model.bytes_of(tw), wv, grp_bytes(len, t, v, c0, c1, c2, o3, m, h, eo3, hl, limit, hn, hu32(limit, k32, ek, hu)))))
              flags(U32.is_eq((i .&. 3 : U32), 3), U32.is_eq((i1 .&. 3 : U32), 3), U32.is_eq((i2 .&. 3 : U32), 3), U32.is_eq((i3 .&. 3 : U32), 3), rest, t, o0, w0, v1c, o1, w1, v2c, o2, w2, v3c, o3, w3, v4c, i4, v4c, len, rhs, p0, p1, p2, p3, hh)

# Group count, pad count, and data length of the encoding of z.
def ng(z: String) -> Nat:
  match z:
    case SNil{}:
      0n
    case SCon{c0, z1}:
      match z1:
        case SNil{}:
          1n
        case SCon{c1, z2}:
          match z2:
            case SNil{}:
              1n
            case SCon{c2, z3}:
              1n+ng(z3)

def pu(z: String) -> U32:
  match z:
    case SNil{}:
      0
    case SCon{c0, z1}:
      match z1:
        case SNil{}:
          2
        case SCon{c1, z2}:
          match z2:
            case SNil{}:
              1
            case SCon{c2, z3}:
              pu(z3)

def bz(z: String) -> Nat:
  match z:
    case SNil{}:
      0n
    case SCon{c0, z1}:
      match z1:
        case SNil{}:
          2n
        case SCon{c1, z2}:
          match z2:
            case SNil{}:
              3n
            case SCon{c2, z3}:
              4n+bz(z3)

def len_enc(z: String) -> {String.length(enc(Packed.mask(z), 0n, 0, 0)) == Nat.mul(ng(z), 4n) : Nat}:
  match z:
    case SNil{}:
      {==}
    case SCon{Chr{+c0}, +z1}:
      match z1:
        case SNil{}:
          {==}
        case SCon{Chr{+c1}, +z2}:
          match z2:
            case SNil{}:
              {==}
            case SCon{Chr{+c2}, +z3}:
              Equal.cong(Nat, Nat, x => 4n+x, String.length(enc(Packed.mask(z3), 0n, 0, 0)), Nat.mul(ng(z3), 4n), len_enc(z3))

# Three bytes per group, less the pads.
def len_data(z: String) -> {Nat.add(String.length(z), U32.to_nat(pu(z))) == Nat.mul(ng(z), 3n) : Nat}:
  match z:
    case SNil{}:
      {==}
    case SCon{c0, +z1}:
      match z1:
        case SNil{}:
          {==}
        case SCon{c1, +z2}:
          match z2:
            case SNil{}:
              {==}
            case SCon{c2, +z3}:
              Equal.cong(Nat, Nat, x => 3n+x, Nat.add(String.length(z3), U32.to_nat(pu(z3))), Nat.mul(ng(z3), 3n), len_data(z3))

def len_body(z: String) -> {Nat.add(bz(z), U32.to_nat(pu(z))) == Nat.mul(ng(z), 4n) : Nat}:
  match z:
    case SNil{}:
      {==}
    case SCon{c0, +z1}:
      match z1:
        case SNil{}:
          {==}
        case SCon{c1, +z2}:
          match z2:
            case SNil{}:
              {==}
            case SCon{c2, +z3}:
              Equal.cong(Nat, Nat, x => 4n+x, Nat.add(bz(z3), U32.to_nat(pu(z3))), Nat.mul(ng(z3), 4n), len_body(z3))

def pads_enc(z: String) -> {Bytes.b64.pads(enc(Packed.mask(z), 0n, 0, 0), 0) == pu(z) : U32}:
  match z:
    case SNil{}:
      {==}
    case SCon{Chr{+c0}, +z1}:
      match z1:
        case SNil{}:
          +g = U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n)
          %Equal.sym(Bool, U32.is_eq(Bytes.b64.char(Bits64.sext(g, 18n)), 61), False{}, ch_ne(g, 18n)) : {Bytes.b64.pads(SCon{Chr{Bytes.b64.char(Bits64.sext(g, 12n))}, "=="}, Bool.pick(U32, _, (0 + 1 : U32), 0)) == 2 : U32}
          %Equal.sym(Bool, U32.is_eq(Bytes.b64.char(Bits64.sext(g, 12n)), 61), False{}, ch_ne(g, 12n)) : {Bytes.b64.pads("==", Bool.pick(U32, _, (0 + 1 : U32), 0)) == 2 : U32}
          {==}
        case SCon{Chr{+c1}, +z2}:
          match z2:
            case SNil{}:
              +g = U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n)
              %Equal.sym(Bool, U32.is_eq(Bytes.b64.char(Bits64.sext(g, 18n)), 61), False{}, ch_ne(g, 18n)) : {Bytes.b64.pads(SCon{Chr{Bytes.b64.char(Bits64.sext(g, 12n))}, SCon{Chr{Bytes.b64.char(Bits64.sext(g, 6n))}, "="}}, Bool.pick(U32, _, (0 + 1 : U32), 0)) == 1 : U32}
              %Equal.sym(Bool, U32.is_eq(Bytes.b64.char(Bits64.sext(g, 12n)), 61), False{}, ch_ne(g, 12n)) : {Bytes.b64.pads(SCon{Chr{Bytes.b64.char(Bits64.sext(g, 6n))}, "="}, Bool.pick(U32, _, (0 + 1 : U32), 0)) == 1 : U32}
              %Equal.sym(Bool, U32.is_eq(Bytes.b64.char(Bits64.sext(g, 6n)), 61), False{}, ch_ne(g, 6n)) : {Bytes.b64.pads("=", Bool.pick(U32, _, (0 + 1 : U32), 0)) == 1 : U32}
              {==}
            case SCon{Chr{+c2}, +z3}:
              +g = Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2))
              +rest = enc(Packed.mask(z3), 0n, 0, 0)
              %Equal.sym(Bool, U32.is_eq(Bytes.b64.char(Bits64.sext(g, 18n)), 61), False{}, ch_ne(g, 18n)) : {Bytes.b64.pads(SCon{Chr{Bytes.b64.char(Bits64.sext(g, 12n))}, SCon{Chr{Bytes.b64.char(Bits64.sext(g, 6n))}, SCon{Chr{Bytes.b64.char(Bits64.sext(g, 0n))}, rest}}}, Bool.pick(U32, _, (0 + 1 : U32), 0)) == pu(z3) : U32}
              %Equal.sym(Bool, U32.is_eq(Bytes.b64.char(Bits64.sext(g, 12n)), 61), False{}, ch_ne(g, 12n)) : {Bytes.b64.pads(SCon{Chr{Bytes.b64.char(Bits64.sext(g, 6n))}, SCon{Chr{Bytes.b64.char(Bits64.sext(g, 0n))}, rest}}, Bool.pick(U32, _, (0 + 1 : U32), 0)) == pu(z3) : U32}
              %Equal.sym(Bool, U32.is_eq(Bytes.b64.char(Bits64.sext(g, 6n)), 61), False{}, ch_ne(g, 6n)) : {Bytes.b64.pads(SCon{Chr{Bytes.b64.char(Bits64.sext(g, 0n))}, rest}, Bool.pick(U32, _, (0 + 1 : U32), 0)) == pu(z3) : U32}
              %Equal.sym(Bool, U32.is_eq(Bytes.b64.char(Bits64.sext(g, 0n)), 61), False{}, ch_ne(g, 0n)) : {Bytes.b64.pads(rest, Bool.pick(U32, _, (0 + 1 : U32), 0)) == pu(z3) : U32}
              pads_enc(z3)

def ok4(b0: Bool, b1: Bool, b2: Bool, b3: Bool, +rest: String, +i4: U32, +body: U32, e0: {b0 == True{} : Bool}, e1: {b1 == True{} : Bool}, e2: {b2 == True{} : Bool}, e3: {b3 == True{} : Bool}, ih: {B64.unb64_ok(rest, i4, True{}, body) == True{} : Bool}) -> {B64.unb64_ok(rest, i4, Bool.and(Bool.and(Bool.and(Bool.and(True{}, b0), b1), b2), b3), body) == True{} : Bool}:
  match b0:
    case False{}:
      Empty.absurd({B64.unb64_ok(rest, i4, Bool.and(Bool.and(Bool.and(Bool.and(True{}, False{}), b1), b2), b3), body) == True{} : Bool}, MBool.false_ne_true()(e0))
    case True{}:
      match b1:
        case False{}:
          Empty.absurd({B64.unb64_ok(rest, i4, Bool.and(Bool.and(Bool.and(Bool.and(True{}, True{}), False{}), b2), b3), body) == True{} : Bool}, MBool.false_ne_true()(e1))
        case True{}:
          match b2:
            case False{}:
              Empty.absurd({B64.unb64_ok(rest, i4, Bool.and(Bool.and(Bool.and(Bool.and(True{}, True{}), True{}), False{}), b3), body) == True{} : Bool}, MBool.false_ne_true()(e2))
            case True{}:
              match b3:
                case False{}:
                  Empty.absurd({B64.unb64_ok(rest, i4, Bool.and(Bool.and(Bool.and(Bool.and(True{}, True{}), True{}), True{}), False{}), body) == True{} : Bool}, MBool.false_ne_true()(e3))
                case True{}:
                  ih

def gd(+i: U32, +body: U32, +d: U32, +e1: {U32.is_lt(i, body) == True{} : Bool}, +e2: {U32.is_lt(d, 64) == True{} : Bool}) -> {Bool.pick(Bool, U32.is_lt(i, body), U32.is_lt(d, 64), U32.is_eq(d, 64)) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(i, body), True{}, e1) : {Bool.pick(Bool, _, U32.is_lt(d, 64), U32.is_eq(d, 64)) == True{} : Bool}
  e2

def gp(+i: U32, +body: U32, +e1: {U32.is_lt(i, body) == False{} : Bool}) -> {Bool.pick(Bool, U32.is_lt(i, body), U32.is_lt(Bytes.b64.val(61), 64), U32.is_eq(Bytes.b64.val(61), 64)) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(i, body), False{}, e1) : {Bool.pick(Bool, _, U32.is_lt(Bytes.b64.val(61), 64), U32.is_eq(Bytes.b64.val(61), 64)) == True{} : Bool}
  {==}

def lt_rw2(+a: Nat, +b: Nat, +c: Nat, e: {b == c : Nat}, h: MNat.lt(a, b)) -> MNat.lt(a, c):
  %e : MNat.lt(a, _)
  h

def lt_true(+i: U32, +body: U32, +x: Nat, +y: Nat, +ei: {U32.to_nat(i) == x : Nat}, +eb: {U32.to_nat(body) == y : Nat}, +h: MNat.lt(x, y)) -> {U32.is_lt(i, body) == True{} : Bool}:
  Put.is_lt_of(i, body, x, ei, lt_rw2(x, y, U32.to_nat(body), Equal.sym(Nat, U32.to_nat(body), y, eb), h))

def lt_false(+i: U32, +body: U32, +x: Nat, +y: Nat, +ei: {U32.to_nat(i) == x : Nat}, +eb: {U32.to_nat(body) == y : Nat}, +h: MNat.le(y, x)) -> {U32.is_lt(i, body) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(i, body), Nat.is_lt(U32.to_nat(i), U32.to_nat(body)), False{}, Lemmas.u32_is_lt_nat(i, body),
    (%Equal.sym(Nat, U32.to_nat(i), x, ei) : {Nat.is_lt(_, U32.to_nat(body)) == False{} : Bool}; %Equal.sym(Nat, U32.to_nat(body), y, eb) : {Nat.is_lt(x, _) == False{} : Bool}; MNat.not_lt_of_le(y, x, h)))

# k + k0 < k0 + b for literals k < b.
def lt_lit(+k: Nat, +b: Nat, +k0: Nat, h: MNat.lt(k, b)) -> MNat.lt(Nat.add(k, k0), Nat.add(k0, b)):
  %Equal.sym(Nat, Nat.add(k0, b), Nat.add(b, k0), MNat.add_comm(k0, b)) : MNat.lt(Nat.add(k, k0), _)
  MNat.add_lt_add_right(k, b, k0, h)

def le_lit(+k: Nat, +b: Nat, +k0: Nat, h: MNat.le(b, k)) -> MNat.le(Nat.add(k0, b), Nat.add(k, k0)):
  %Equal.sym(Nat, Nat.add(k0, b), Nat.add(b, k0), MNat.add_comm(k0, b)) : MNat.le(_, Nat.add(k, k0))
  MNat.add_le_add_right(b, k, k0, h)

# k + k0 < k0 + (4 + x) for k < 4.
def lt_grp(+k: Nat, +k0: Nat, +x: Nat, h: MNat.lt(k, 4n)) -> MNat.lt(Nat.add(k, k0), Nat.add(k0, 4n+x)):
  %Equal.sym(Nat, Nat.add(k0, 4n+x), 4n+Nat.add(k0, x), add_succ4(k0, x)) : MNat.lt(Nat.add(k, k0), _)
  MNat.lt_of_lt_of_le(Nat.add(k, k0), Nat.add(4n, k0), 4n+Nat.add(k0, x), MNat.add_lt_add_right(k, 4n, k0, h), MNat.add_le_add_left(k0, Nat.add(k0, x), 4n, MNat.le_add_right(k0, x)))

# Every data char of the encoding sits before body and every pad at or after it.
def ok_walk(z: String, +i: U32, +g: Nat, +body: U32, +ei: {U32.to_nat(i) == Nat.mul(g, 4n) : Nat}, +eb: {U32.to_nat(body) == Nat.add(Nat.mul(g, 4n), bz(z)) : Nat}, +p: Nat, +k32: Nat, +ek: {k32 == 32n : Nat}, +hp: {p == Lemmas.pow2(k32) : Nat}, +hw: MNat.lt(Nat.add(Nat.mul(g, 4n), String.length(enc(Packed.mask(z), 0n, 0, 0))), p)) -> {B64.unb64_ok(enc(Packed.mask(z), 0n, 0, 0), i, True{}, body) == True{} : Bool}:
  match z:
    case SNil{}:
      {==}
    case SCon{Chr{+c0}, +z1}:
      match z1:
        case SNil{}:
          +k0 = Nat.mul(g, 4n)
          +r4 : Nat = 0n
          +hw4 : MNat.lt(Nat.add(4n+r4, k0), p) = Hex.lt_rw(Nat.add(k0, 4n+r4), Nat.add(4n+r4, k0), p, MNat.add_comm(k0, 4n+r4), hw)
          +i1 = (i + 1 : U32)
          +i2 = (i1 + 1 : U32)
          +i3 = (i2 + 1 : U32)
          +i4 = (i3 + 1 : U32)
          +e1 = next_idx(i, 0n, k0, p, hp32(p, k32, ek, hp), ei, MNat.lt_of_le_of_lt(Nat.add(1n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(1n, 4n+r4, k0, MNat.le_trans(1n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
          +e2 = next_idx(i1, 1n, k0, p, hp32(p, k32, ek, hp), e1, MNat.lt_of_le_of_lt(Nat.add(2n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(2n, 4n+r4, k0, MNat.le_trans(2n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
          +e3 = next_idx(i2, 2n, k0, p, hp32(p, k32, ek, hp), e2, MNat.lt_of_le_of_lt(Nat.add(3n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(3n, 4n+r4, k0, MNat.le_trans(3n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
          ok4(Bool.pick(Bool, U32.is_lt(i, body), U32.is_lt(Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 18n))), 64), U32.is_eq(Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 18n))), 64)), Bool.pick(Bool, U32.is_lt(i1, body), U32.is_lt(Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 12n))), 64), U32.is_eq(Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 12n))), 64)), Bool.pick(Bool, U32.is_lt(i2, body), U32.is_lt(Bytes.b64.val(61), 64), U32.is_eq(Bytes.b64.val(61), 64)), Bool.pick(Bool, U32.is_lt(i3, body), U32.is_lt(Bytes.b64.val(61), 64), U32.is_eq(Bytes.b64.val(61), 64)), SNil{}, i4, body,
            gd(i, body, Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 18n))), lt_true(i, body, Nat.add(0n, k0), Nat.add(k0, 2n), ei, eb, lt_lit(0n, 2n, k0, {==})), ch_lt(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 18n)),
            gd(i1, body, Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 12n))), lt_true(i1, body, Nat.add(1n, k0), Nat.add(k0, 2n), e1, eb, lt_lit(1n, 2n, k0, {==})), ch_lt(U32.shln(Bits64.grp1(Bytes.b8(c0)), 16n), 12n)),
            gp(i2, body, lt_false(i2, body, Nat.add(2n, k0), Nat.add(k0, 2n), e2, eb, le_lit(2n, 2n, k0, {==}))),
            gp(i3, body, lt_false(i3, body, Nat.add(3n, k0), Nat.add(k0, 2n), e3, eb, le_lit(3n, 2n, k0, {==}))),
            {==})
        case SCon{Chr{+c1}, +z2}:
          match z2:
            case SNil{}:
              +k0 = Nat.mul(g, 4n)
              +r4 : Nat = 0n
              +hw4 : MNat.lt(Nat.add(4n+r4, k0), p) = Hex.lt_rw(Nat.add(k0, 4n+r4), Nat.add(4n+r4, k0), p, MNat.add_comm(k0, 4n+r4), hw)
              +i1 = (i + 1 : U32)
              +i2 = (i1 + 1 : U32)
              +i3 = (i2 + 1 : U32)
              +i4 = (i3 + 1 : U32)
              +e1 = next_idx(i, 0n, k0, p, hp32(p, k32, ek, hp), ei, MNat.lt_of_le_of_lt(Nat.add(1n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(1n, 4n+r4, k0, MNat.le_trans(1n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
              +e2 = next_idx(i1, 1n, k0, p, hp32(p, k32, ek, hp), e1, MNat.lt_of_le_of_lt(Nat.add(2n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(2n, 4n+r4, k0, MNat.le_trans(2n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
              +e3 = next_idx(i2, 2n, k0, p, hp32(p, k32, ek, hp), e2, MNat.lt_of_le_of_lt(Nat.add(3n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(3n, 4n+r4, k0, MNat.le_trans(3n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
              ok4(Bool.pick(Bool, U32.is_lt(i, body), U32.is_lt(Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n))), 64), U32.is_eq(Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n))), 64)), Bool.pick(Bool, U32.is_lt(i1, body), U32.is_lt(Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n))), 64), U32.is_eq(Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n))), 64)), Bool.pick(Bool, U32.is_lt(i2, body), U32.is_lt(Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n))), 64), U32.is_eq(Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n))), 64)), Bool.pick(Bool, U32.is_lt(i3, body), U32.is_lt(Bytes.b64.val(61), 64), U32.is_eq(Bytes.b64.val(61), 64)), SNil{}, i4, body,
                gd(i, body, Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n))), lt_true(i, body, Nat.add(0n, k0), Nat.add(k0, 3n), ei, eb, lt_lit(0n, 3n, k0, {==})), ch_lt(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n)),
                gd(i1, body, Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n))), lt_true(i1, body, Nat.add(1n, k0), Nat.add(k0, 3n), e1, eb, lt_lit(1n, 3n, k0, {==})), ch_lt(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n)),
                gd(i2, body, Bytes.b64.val(Bytes.b64.char(Bits64.sext(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n))), lt_true(i2, body, Nat.add(2n, k0), Nat.add(k0, 3n), e2, eb, lt_lit(2n, 3n, k0, {==})), ch_lt(U32.shln(Bits64.grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n)),
                gp(i3, body, lt_false(i3, body, Nat.add(3n, k0), Nat.add(k0, 3n), e3, eb, le_lit(3n, 3n, k0, {==}))),
                {==})
            case SCon{Chr{+c2}, +z3}:
              +k0 = Nat.mul(g, 4n)
              +r4 : Nat = String.length(enc(Packed.mask(z3), 0n, 0, 0))
              +hw4 : MNat.lt(Nat.add(4n+r4, k0), p) = Hex.lt_rw(Nat.add(k0, 4n+r4), Nat.add(4n+r4, k0), p, MNat.add_comm(k0, 4n+r4), hw)
              +i1 = (i + 1 : U32)
              +i2 = (i1 + 1 : U32)
              +i3 = (i2 + 1 : U32)
              +i4 = (i3 + 1 : U32)
              +e1 = next_idx(i, 0n, k0, p, hp32(p, k32, ek, hp), ei, MNat.lt_of_le_of_lt(Nat.add(1n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(1n, 4n+r4, k0, MNat.le_trans(1n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
              +e2 = next_idx(i1, 1n, k0, p, hp32(p, k32, ek, hp), e1, MNat.lt_of_le_of_lt(Nat.add(2n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(2n, 4n+r4, k0, MNat.le_trans(2n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
              +e3 = next_idx(i2, 2n, k0, p, hp32(p, k32, ek, hp), e2, MNat.lt_of_le_of_lt(Nat.add(3n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(3n, 4n+r4, k0, MNat.le_trans(3n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
              +e4 = next_idx(i3, 3n, k0, p, hp32(p, k32, ek, hp), e3, MNat.lt_of_le_of_lt(Nat.add(4n, k0), Nat.add(4n+r4, k0), p, MNat.add_le_add_right(4n, 4n+r4, k0, MNat.le_trans(4n, 4n, 4n+r4, {==}, MNat.le_add_right(4n, r4))), hw4))
              +rest = enc(Packed.mask(z3), 0n, 0, 0)
              +ih = ok_walk(z3, i4, 1n+g, body, e4, Equal.trans(Nat, U32.to_nat(body), Nat.add(k0, 4n+bz(z3)), 4n+Nat.add(k0, bz(z3)), eb, add_succ4(k0, bz(z3))), p, k32, ek, hp, Hex.lt_rw(Nat.add(k0, 4n+r4), 4n+Nat.add(k0, r4), p, add_succ4(k0, r4), hw))
              ok4(Bool.pick(Bool, U32.is_lt(i, body), U32.is_lt(Bytes.b64.val(Bytes.b64.char(Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n))), 64), U32.is_eq(Bytes.b64.val(Bytes.b64.char(Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n))), 64)), Bool.pick(Bool, U32.is_lt(i1, body), U32.is_lt(Bytes.b64.val(Bytes.b64.char(Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n))), 64), U32.is_eq(Bytes.b64.val(Bytes.b64.char(Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n))), 64)), Bool.pick(Bool, U32.is_lt(i2, body), U32.is_lt(Bytes.b64.val(Bytes.b64.char(Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n))), 64), U32.is_eq(Bytes.b64.val(Bytes.b64.char(Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n))), 64)), Bool.pick(Bool, U32.is_lt(i3, body), U32.is_lt(Bytes.b64.val(Bytes.b64.char(Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n))), 64), U32.is_eq(Bytes.b64.val(Bytes.b64.char(Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n))), 64)), rest, i4, body,
                gd(i, body, Bytes.b64.val(Bytes.b64.char(Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n))), lt_true(i, body, Nat.add(0n, k0), Nat.add(k0, 4n+bz(z3)), ei, eb, lt_grp(0n, k0, bz(z3), {==})), ch_lt(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)),
                gd(i1, body, Bytes.b64.val(Bytes.b64.char(Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n))), lt_true(i1, body, Nat.add(1n, k0), Nat.add(k0, 4n+bz(z3)), e1, eb, lt_grp(1n, k0, bz(z3), {==})), ch_lt(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)),
                gd(i2, body, Bytes.b64.val(Bytes.b64.char(Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n))), lt_true(i2, body, Nat.add(2n, k0), Nat.add(k0, 4n+bz(z3)), e2, eb, lt_grp(2n, k0, bz(z3), {==})), ch_lt(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)),
                gd(i3, body, Bytes.b64.val(Bytes.b64.char(Bits64.sext(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n))), lt_true(i3, body, Nat.add(3n, k0), Nat.add(k0, 4n+bz(z3)), e3, eb, lt_grp(3n, k0, bz(z3), {==})), ch_lt(Bits64.grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)),
                ih)

# uint.go on the tree model.
def ugo(n: Nat, +t: Tree.Tree<U32>, +j: U32, +up: Bool, +acc: U32, +v: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      ugo(p, t, Bytes.step(up, j), up, ((acc << 8n) .|. v : U32), Packed.peek(t, Bytes.step(up, j)))

def ugo_bridge(n: Nat, +t: Tree.Tree<U32>, +j: U32, +up: Bool, +acc: U32, +v: U32) -> {Bytes.uint.go(n, (Tree.reify(U32, t), v), j, up, acc) == (Tree.reify(U32, t), ugo(n, t, j, up, acc, v)) : Array<U32> & U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), Bytes.step(up, j)), (Tree.reify(U32, t), Packed.peek(t, Bytes.step(up, j))), Packed.peek_bridge(t, Bytes.step(up, j))) : {Bytes.uint.go(p, _, Bytes.step(up, j), up, ((acc << 8n) .|. v : U32)) == (Tree.reify(U32, t), ugo(1n+p, t, j, up, acc, v)) : Array<U32> & U32}
      ugo_bridge(p, t, Bytes.step(up, j), up, ((acc << 8n) .|. v : U32), Packed.peek(t, Bytes.step(up, j)))

# The group of three bytes at j.
def gt(+t: Tree.Tree<U32>, +j: U32) -> U32:
  ugo(3n, t, j, True{}, 0, Packed.peek(t, j))

# b64.go on the tree model.
def b64go_t(n: Nat, +t: Tree.Tree<U32>, +i: U32, acc: String, +v: U32) -> String:
  match n:
    case 0n:
      acc
    case 1n+p:
      b64go_t(p, t, (i - 3 : U32), quad(v, acc), gt(t, (i - 3 : U32)))

def b64go_bridge(n: Nat, +t: Tree.Tree<U32>, +i: U32, +acc: String, +v: U32) -> {Bytes.b64.go(n, (Tree.reify(U32, t), v), i, acc) == b64go_t(n, t, i, acc, v) : String}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +j = (i - 3 : U32)
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), Packed.peek(t, j)), Packed.peek_bridge(t, j)) : {Bytes.b64.go(p, Bytes.uint.go(3n, _, j, True{}, 0), j, quad(v, acc)) == b64go_t(1n+p, t, i, acc, v) : String}
      %Equal.sym(Array<U32> & U32, Bytes.uint.go(3n, (Tree.reify(U32, t), Packed.peek(t, j)), j, True{}, 0), (Tree.reify(U32, t), gt(t, j)), ugo_bridge(3n, t, j, True{}, 0, Packed.peek(t, j))) : {Bytes.b64.go(p, _, j, quad(v, acc)) == b64go_t(1n+p, t, i, acc, v) : String}
      b64go_bridge(p, t, j, quad(v, acc), gt(t, j))

# The padded tail b64.tail writes.
def endS(+rem: U32, +v0: U32) -> String:
  +v = U32.shln(v0, U32.to_nat(((3 - rem) * 8 : U32)))
  Bool.pick(String, U32.is_eq(rem, 0), "", Bool.pick(String, U32.is_eq(rem, 1), SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), "=="}}, SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), SCon{Bytes.b64.at(v, 6n), "="}}}))

def tail_bridge(+rem: U32, +tt: U32, +q: U32, +t: Tree.Tree<U32>, +v0: U32) -> {Bytes.b64.tail(rem, tt, q, (Tree.reify(U32, t), v0)) == b64go_t(U32.to_nat(q), t, (tt - 3 : U32), endS(rem, v0), gt(t, (tt - 3 : U32))) : String}:
  +j = (tt - 3 : U32)
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), Packed.peek(t, j)), Packed.peek_bridge(t, j)) : {Bytes.b64.go(U32.to_nat(q), Bytes.uint.go(3n, _, j, True{}, 0), j, endS(rem, v0)) == b64go_t(U32.to_nat(q), t, j, endS(rem, v0), gt(t, j)) : String}
  %Equal.sym(Array<U32> & U32, Bytes.uint.go(3n, (Tree.reify(U32, t), Packed.peek(t, j)), j, True{}, 0), (Tree.reify(U32, t), gt(t, j)), ugo_bridge(3n, t, j, True{}, 0, Packed.peek(t, j))) : {Bytes.b64.go(U32.to_nat(q), _, j, endS(rem, v0)) == b64go_t(U32.to_nat(q), t, j, endS(rem, v0), gt(t, j)) : String}
  b64go_bridge(U32.to_nat(q), t, j, endS(rem, v0), gt(t, j))

def to_b64_tree(+len: U32, +t: Tree.Tree<U32>) -> {Bytes.to_base64(Bytes.Bytes{len, Tree.reify(U32, t)}) == b64go_t(U32.to_nat((len / 3 : U32)), t, (((len / 3 : U32) * 3 : U32) - 3 : U32), endS((len - ((len / 3 : U32) * 3 : U32) : U32), ugo(U32.to_nat((len - ((len / 3 : U32) * 3 : U32) : U32)), t, ((len / 3 : U32) * 3 : U32), True{}, 0, Packed.peek(t, ((len / 3 : U32) * 3 : U32)))), gt(t, (((len / 3 : U32) * 3 : U32) - 3 : U32))) : String}:
  +q = (len / 3 : U32)
  +tt = (q * 3 : U32)
  +rem = (len - tt : U32)
  +v0 = ugo(U32.to_nat(rem), t, tt, True{}, 0, Packed.peek(t, tt))
  +rhs = b64go_t(U32.to_nat(q), t, (tt - 3 : U32), endS(rem, v0), gt(t, (tt - 3 : U32)))
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), tt), (Tree.reify(U32, t), Packed.peek(t, tt)), Packed.peek_bridge(t, tt)) : {Bytes.b64.tail(rem, tt, q, Bytes.uint.go(U32.to_nat(rem), _, tt, True{}, 0)) == rhs : String}
  %Equal.sym(Array<U32> & U32, Bytes.uint.go(U32.to_nat(rem), (Tree.reify(U32, t), Packed.peek(t, tt)), tt, True{}, 0), (Tree.reify(U32, t), v0), ugo_bridge(U32.to_nat(rem), t, tt, True{}, 0, Packed.peek(t, tt))) : {Bytes.b64.tail(rem, tt, q, _) == rhs : String}
  tail_bridge(rem, tt, q, t, v0)

def lt3(+k: Nat, +m: Nat, +ln: Nat, hk: MNat.lt(k, 3n), hm: MNat.le(3n+m, ln)) -> MNat.lt(Nat.add(k, m), ln):
  MNat.lt_of_lt_of_le(Nat.add(k, m), Nat.add(3n, m), ln, MNat.add_lt_add_right(k, 3n, m, hk), hm)

# A peek below len on a canonical tree reads the byte there.
def pk(+len: U32, +t: Tree.Tree<U32>, +h: Put.Canon(len, t), +j: U32, +n: Nat, +en: {U32.to_nat(j) == n : Nat}, +hl: MNat.lt(n, U32.to_nat(len)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Packed.peek(t, j) == Model.byte_at(Model.bytes_of(t), n) : U32}:
  +d = Bytes.depth(Bytes.words(len))
  +cap = Nat.mul(Lemmas.pow2(d), 4n)
  +hi = Hex.lt_rw(n, U32.to_nat(j), cap, Equal.sym(Nat, U32.to_nat(j), n, en), MNat.lt_of_lt_of_le(n, U32.to_nat(len), cap, hl, Reverse.cap_of(len, limit, hn, hu)))
  Equal.trans(U32, Packed.peek(t, j), Model.byte_at(Model.bytes_of(t), U32.to_nat(j)), Model.byte_at(Model.bytes_of(t), n),
    Model.peek_bytes(d, t, j, Nat.is_lt(U32.to_nat(j), Model.half_bytes(d)), {==}, shape3(len, t, h), Reverse.depth_of(len, limit, hn, hu), hi),
    Equal.cong(Nat, U32, k => Model.byte_at(Model.bytes_of(t), k), U32.to_nat(j), n, en))

def grp3_cong(+a0: U32, +a1: U32, +a2: U32, +b0: U32, +b1: U32, +b2: U32, +e0: {a0 == b0 : U32}, +e1: {a1 == b1 : U32}, +e2: {a2 == b2 : U32}) -> {Bits64.grp3(a0, a1, a2) == Bits64.grp3(b0, b1, b2) : U32}:
  %e0 : {Bits64.grp3(a0, a1, a2) == Bits64.grp3(_, b1, b2) : U32}
  %e1 : {Bits64.grp3(a0, a1, a2) == Bits64.grp3(a0, _, b2) : U32}
  %e2 : {Bits64.grp3(a0, a1, a2) == Bits64.grp3(a0, a1, _) : U32}
  {==}

# The group read at m is the three bytes there.
def gt_val(+len: U32, +t: Tree.Tree<U32>, +h: Put.Canon(len, t), +i: U32, +m: Nat, +ei: {U32.to_nat(i) == m : Nat}, +hm: MNat.le(3n+m, U32.to_nat(len)), +p: Nat, +hp: {p == Lemmas.pow2(32n) : Nat}, +hlp: MNat.lt(U32.to_nat(len), p), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {gt(t, i) == Bits64.grp3(Model.byte_at(Model.bytes_of(t), m), Model.byte_at(Model.bytes_of(t), 1n+m), Model.byte_at(Model.bytes_of(t), 2n+m)) : U32}:
  +ln = U32.to_nat(len)
  +hl = MNat.le_of_lt(ln, p, hlp)
  +l1 = lt3(1n, m, ln, {==}, hm)
  +e1 = next_idx(i, 0n, m, p, hp, ei, MNat.lt_of_lt_of_le(1n+m, ln, p, l1, hl))
  +e2 = next_idx((i + 1 : U32), 1n, m, p, hp, e1, MNat.lt_of_lt_of_le(2n+m, ln, p, lt3(2n, m, ln, {==}, hm), hl))
  grp3_cong(Packed.peek(t, i), Packed.peek(t, (i + 1 : U32)), Packed.peek(t, ((i + 1 : U32) + 1 : U32)), Model.byte_at(Model.bytes_of(t), m), Model.byte_at(Model.bytes_of(t), 1n+m), Model.byte_at(Model.bytes_of(t), 2n+m),
    pk(len, t, h, i, m, ei, lt3(0n, m, ln, {==}, hm), limit, hn, hu),
    pk(len, t, h, (i + 1 : U32), 1n+m, e1, l1, limit, hn, hu),
    pk(len, t, h, ((i + 1 : U32) + 1 : U32), 2n+m, e2, lt3(2n, m, ln, {==}, hm), limit, hn, hu))

# Group k of a byte string, and groups 0..k-1 before acc.
def gN(+b: String, +k: Nat) -> U32:
  Bits64.grp3(Model.byte_at(b, Nat.mul(k, 3n)), Model.byte_at(b, 1n+Nat.mul(k, 3n)), Model.byte_at(b, 2n+Nat.mul(k, 3n)))

def ebw(k: Nat, +b: String, acc: String) -> String:
  match k:
    case 0n:
      acc
    case 1n++r:
      ebw(r, b, quad(gN(b, r), acc))

def ebw_shift(r: Nat, +c0: U32, +c1: U32, +c2: U32, +b3: String, +acc: String) -> {ebw(1n+r, SCon{Chr{c0}, SCon{Chr{c1}, SCon{Chr{c2}, b3}}}, acc) == quad(Bits64.grp3(c0, c1, c2), ebw(r, b3, acc)) : String}:
  match r:
    case 0n:
      {==}
    case 1n++q:
      ebw_shift(q, c0, c1, c2, b3, quad(gN(b3, q), acc))

def tailS(r: Nat, +b: String, +m: Nat) -> String:
  match r:
    case 0n:
      SNil{}
    case 1n:
      tail1(Model.byte_at(b, m))
    case 2n+q:
      tail2(Model.byte_at(b, m), Model.byte_at(b, 1n+m))

def tail_shift(r: Nat, +c0: U32, +c1: U32, +c2: U32, +b3: String, +m: Nat) -> {tailS(r, SCon{Chr{c0}, SCon{Chr{c1}, SCon{Chr{c2}, b3}}}, 3n+m) == tailS(r, b3, m) : String}:
  match r:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+q:
      {==}

# enc of the first 3q + r bytes: q groups, then the tail.
def enc_take(qq: Nat, +r: Nat, b: String, hr: MNat.lt(r, 3n), hb: MNat.le(Nat.add(Nat.mul(qq, 3n), r), String.length(b))) -> {enc(Model.take_s(Nat.add(Nat.mul(qq, 3n), r), b), 0n, 0, 0) == ebw(qq, b, tailS(r, b, Nat.mul(qq, 3n))) : String}:
  match qq:
    case 0n:
      match r:
        case 0n:
          {==}
        case 1n:
          match b:
            case SNil{}:
              Empty.absurd({enc(Model.take_s(1n, SNil{}), 0n, 0, 0) == ebw(0n, SNil{}, tailS(1n, SNil{}, 0n)) : String}, MBool.false_ne_true()(hb))
            case SCon{Chr{c0}, b1}:
              {==}
        case 2n:
          match b:
            case SNil{}:
              Empty.absurd({enc(Model.take_s(2n, SNil{}), 0n, 0, 0) == ebw(0n, SNil{}, tailS(2n, SNil{}, 0n)) : String}, MBool.false_ne_true()(hb))
            case SCon{Chr{c0}, b1}:
              match b1:
                case SNil{}:
                  Empty.absurd({enc(Model.take_s(2n, SCon{Chr{c0}, SNil{}}), 0n, 0, 0) == ebw(0n, SCon{Chr{c0}, SNil{}}, tailS(2n, SCon{Chr{c0}, SNil{}}, 0n)) : String}, MBool.false_ne_true()(hb))
                case SCon{Chr{c1}, b2}:
                  {==}
        case 3n+q:
          Empty.absurd({enc(Model.take_s(3n+q, b), 0n, 0, 0) == ebw(0n, b, tailS(3n+q, b, 0n)) : String}, MNat.lt_zero(q)(hr))
    case 1n++p:
      match b:
        case SNil{}:
          Empty.absurd({enc(Model.take_s(Nat.add(Nat.mul(1n+p, 3n), r), SNil{}), 0n, 0, 0) == ebw(1n+p, SNil{}, tailS(r, SNil{}, Nat.mul(1n+p, 3n))) : String}, MBool.false_ne_true()(hb))
        case SCon{Chr{+c0}, +b1}:
          match b1:
            case SNil{}:
              Empty.absurd({enc(Model.take_s(Nat.add(Nat.mul(1n+p, 3n), r), SCon{Chr{c0}, SNil{}}), 0n, 0, 0) == ebw(1n+p, SCon{Chr{c0}, SNil{}}, tailS(r, SCon{Chr{c0}, SNil{}}, Nat.mul(1n+p, 3n))) : String}, MBool.false_ne_true()(hb))
            case SCon{Chr{+c1}, +b2}:
              match b2:
                case SNil{}:
                  Empty.absurd({enc(Model.take_s(Nat.add(Nat.mul(1n+p, 3n), r), SCon{Chr{c0}, SCon{Chr{c1}, SNil{}}}), 0n, 0, 0) == ebw(1n+p, SCon{Chr{c0}, SCon{Chr{c1}, SNil{}}}, tailS(r, SCon{Chr{c0}, SCon{Chr{c1}, SNil{}}}, Nat.mul(1n+p, 3n))) : String}, MBool.false_ne_true()(hb))
                case SCon{Chr{+c2}, +b3}:
                  +g = Bits64.grp3(c0, c1, c2)
                  +m : Nat = Nat.mul(p, 3n)
                  +bb : String = SCon{Chr{c0}, SCon{Chr{c1}, SCon{Chr{c2}, b3}}}
                  +tl = tailS(r, bb, 3n+m)
                  Equal.trans(String, quad(g, enc(Model.take_s(Nat.add(m, r), b3), 0n, 0, 0)), quad(g, ebw(p, b3, tl)), ebw(1n+p, bb, tl),
                    Equal.trans(String, quad(g, enc(Model.take_s(Nat.add(m, r), b3), 0n, 0, 0)), quad(g, ebw(p, b3, tailS(r, b3, m))), quad(g, ebw(p, b3, tl)),
                      Equal.cong(String, String, x => quad(g, x), enc(Model.take_s(Nat.add(m, r), b3), 0n, 0, 0), ebw(p, b3, tailS(r, b3, m)), enc_take(p, r, b3, hr, hb)),
                      Equal.cong(String, String, x => quad(g, ebw(p, b3, x)), tailS(r, b3, m), tl, Equal.sym(String, tl, tailS(r, b3, m), tail_shift(r, c0, c1, c2, b3, m)))),
                    Equal.sym(String, ebw(1n+p, bb, tl), quad(g, ebw(p, b3, tl)), ebw_shift(p, c0, c1, c2, b3, tl)))

# b64.go's groups, read back from group k at i, are ebw's.
def go_model(k: Nat, +len: U32, +t: Tree.Tree<U32>, +h: Put.Canon(len, t), +i: U32, +acc: String, +ei: {U32.to_nat(i) == Nat.mul(k, 3n) : Nat}, +hb: MNat.le(3n+Nat.mul(k, 3n), U32.to_nat(len)), +p: Nat, +k32: Nat, +ek: {k32 == 32n : Nat}, +hp: {p == Lemmas.pow2(k32) : Nat}, +hlp: MNat.lt(U32.to_nat(len), p), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(k32))) -> {b64go_t(1n+k, t, i, acc, gt(t, i)) == ebw(1n+k, Model.bytes_of(t), acc) : String}:
  match k:
    case 0n:
      +ev = gt_val(len, t, h, i, 0n, ei, hb, p, hp32(p, k32, ek, hp), hlp, limit, hn, hu32(limit, k32, ek, hu))
      Equal.cong(U32, String, x => quad(x, acc), gt(t, i), gN(Model.bytes_of(t), 0n), ev)
    case 1n++r:
      +m : Nat = Nat.mul(r, 3n)
      +ev = gt_val(len, t, h, i, 3n+m, ei, hb, p, hp32(p, k32, ek, hp), hlp, limit, hn, hu32(limit, k32, ek, hu))
      +a2 = quad(gt(t, i), acc)
      +ej : {U32.to_nat((i - 3 : U32)) == m : Nat} = Equal.trans(Nat, U32.to_nat((i - 3 : U32)), Nat.sub(U32.to_nat(i), 3n), m,
        Lemmas.u32_sub_nat(i, 3, (%Equal.sym(Nat, U32.to_nat(i), 3n+m, ei) : MNat.le(3n, _); MNat.le_add_right(3n, m))),
        (%Equal.sym(Nat, U32.to_nat(i), 3n+m, ei) : {Nat.sub(_, 3n) == m : Nat}; MNat.sub_zero(m)))
      +ih = go_model(r, len, t, h, (i - 3 : U32), a2, ej, MNat.le_trans(3n+m, 6n+m, U32.to_nat(len), MNat.le_add_left(3n+m, 3n), hb), p, k32, ek, hp, hlp, limit, hn, hu)
      Equal.trans(String, b64go_t(1n+r, t, (i - 3 : U32), a2, gt(t, (i - 3 : U32))), ebw(1n+r, Model.bytes_of(t), a2), ebw(2n+r, Model.bytes_of(t), acc), ih,
        Equal.cong(U32, String, x => ebw(1n+r, Model.bytes_of(t), quad(x, acc)), gt(t, i), gN(Model.bytes_of(t), 1n+r), ev))

def tail2_cong(+a0: U32, +a1: U32, +b0: U32, +b1: U32, +e0: {a0 == b0 : U32}, +e1: {a1 == b1 : U32}) -> {tail2(a0, a1) == tail2(b0, b1) : String}:
  %e0 : {tail2(a0, a1) == tail2(_, b1) : String}
  %e1 : {tail2(a0, a1) == tail2(a0, _) : String}
  {==}

# The padded tail of the rem < 3 bytes from m.
def tail_val(rn: Nat, +rem: U32, +len: U32, +t: Tree.Tree<U32>, +h: Put.Canon(len, t), +tt: U32, +m: Nat, +et: {U32.to_nat(tt) == m : Nat}, +er: {U32.to_nat(rem) == rn : Nat}, +hr: MNat.lt(rn, 3n), +hl: MNat.le(Nat.add(m, rn), U32.to_nat(len)), +p: Nat, +hp: {p == Lemmas.pow2(32n) : Nat}, +hlp: MNat.lt(U32.to_nat(len), p), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {endS(rem, ugo(U32.to_nat(rem), t, tt, True{}, 0, Packed.peek(t, tt))) == tailS(rn, Model.bytes_of(t), m) : String}:
  match rn:
    case 0n:
      %Equal.sym(U32, rem, 0, Lemmas.u32_to_nat_inj(rem, 0, er)) : {endS(_, ugo(U32.to_nat(_), t, tt, True{}, 0, Packed.peek(t, tt))) == tailS(0n, Model.bytes_of(t), m) : String}
      {==}
    case 1n:
      +ln = U32.to_nat(len)
      +hm : MNat.lt(m, ln) = MNat.lt_of_succ_le(m, ln, (%add_one(m) : MNat.le(_, ln); hl))
      %Equal.sym(U32, rem, 1, Lemmas.u32_to_nat_inj(rem, 1, er)) : {endS(_, ugo(U32.to_nat(_), t, tt, True{}, 0, Packed.peek(t, tt))) == tailS(1n, Model.bytes_of(t), m) : String}
      Equal.cong(U32, String, x => tail1(x), Packed.peek(t, tt), Model.byte_at(Model.bytes_of(t), m), pk(len, t, h, tt, m, et, hm, limit, hn, hu))
    case 2n:
      +ln = U32.to_nat(len)
      +h2 : MNat.le(2n+m, ln) = (%add_two(m) : MNat.le(_, ln); hl)
      +l1 : MNat.lt(1n+m, ln) = MNat.lt_of_succ_le(1n+m, ln, h2)
      +l0 : MNat.lt(m, ln) = MNat.lt_trans(m, 1n+m, ln, MNat.lt_succ_self(m), l1)
      +e1 = next_idx(tt, 0n, m, p, hp, et, MNat.lt_of_lt_of_le(1n+m, ln, p, l1, MNat.le_of_lt(ln, p, hlp)))
      %Equal.sym(U32, rem, 2, Lemmas.u32_to_nat_inj(rem, 2, er)) : {endS(_, ugo(U32.to_nat(_), t, tt, True{}, 0, Packed.peek(t, tt))) == tailS(2n, Model.bytes_of(t), m) : String}
      tail2_cong(Packed.peek(t, tt), Packed.peek(t, (tt + 1 : U32)), Model.byte_at(Model.bytes_of(t), m), Model.byte_at(Model.bytes_of(t), 1n+m), pk(len, t, h, tt, m, et, l0, limit, hn, hu), pk(len, t, h, (tt + 1 : U32), 1n+m, e1, l1, limit, hn, hu))
    case 3n+q:
      Empty.absurd({endS(rem, ugo(U32.to_nat(rem), t, tt, True{}, 0, Packed.peek(t, tt))) == tailS(3n+q, Model.bytes_of(t), m) : String}, MNat.lt_zero(q)(hr))

# All q groups before tt, read back as ebw's.
def go_split(qn: Nat, +len: U32, +t: Tree.Tree<U32>, +h: Put.Canon(len, t), +tt: U32, +acc: String, +et: {U32.to_nat(tt) == Nat.mul(qn, 3n) : Nat}, +hb: MNat.le(Nat.mul(qn, 3n), U32.to_nat(len)), +p: Nat, +k32: Nat, +ek: {k32 == 32n : Nat}, +hp: {p == Lemmas.pow2(k32) : Nat}, +hlp: MNat.lt(U32.to_nat(len), p), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(k32))) -> {b64go_t(qn, t, (tt - 3 : U32), acc, gt(t, (tt - 3 : U32))) == ebw(qn, Model.bytes_of(t), acc) : String}:
  match qn:
    case 0n:
      {==}
    case 1n++k:
      +m : Nat = Nat.mul(k, 3n)
      +ej : {U32.to_nat((tt - 3 : U32)) == m : Nat} = Equal.trans(Nat, U32.to_nat((tt - 3 : U32)), Nat.sub(U32.to_nat(tt), 3n), m,
        Lemmas.u32_sub_nat(tt, 3, (%Equal.sym(Nat, U32.to_nat(tt), 3n+m, et) : MNat.le(3n, _); MNat.le_add_right(3n, m))),
        (%Equal.sym(Nat, U32.to_nat(tt), 3n+m, et) : {Nat.sub(_, 3n) == m : Nat}; MNat.sub_zero(m)))
      go_model(k, len, t, h, (tt - 3 : U32), acc, ej, hb, p, k32, ek, hp, hlp, limit, hn, hu)

def dm_eq(+len: U32, d: {Nat.add(Nat.mul(U32.to_nat(U32.div(len, 3)), U32.to_nat(3)), U32.to_nat(U32.mod(len, 3))) == U32.to_nat(len) : Nat} & MNat.lt(U32.to_nat(U32.mod(len, 3)), U32.to_nat(3))) -> {Nat.add(Nat.mul(U32.to_nat(U32.div(len, 3)), 3n), U32.to_nat(U32.mod(len, 3))) == U32.to_nat(len) : Nat}:
  (a, b) = d
  a

def dm_lt(+len: U32, d: {Nat.add(Nat.mul(U32.to_nat(U32.div(len, 3)), U32.to_nat(3)), U32.to_nat(U32.mod(len, 3))) == U32.to_nat(len) : Nat} & MNat.lt(U32.to_nat(U32.mod(len, 3)), U32.to_nat(3))) -> MNat.lt(U32.to_nat(U32.mod(len, 3)), 3n):
  (a, b) = d
  b

# to_base64 on a canonical tree is enc of its first len bytes.
def enc_model(+len: U32, +t: Tree.Tree<U32>, +h: Put.Canon(len, t), +p: Nat, +k32: Nat, +ek: {k32 == 32n : Nat}, +hp: {p == Lemmas.pow2(k32) : Nat}, +hlp: MNat.lt(U32.to_nat(len), p), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(k32))) -> {Bytes.to_base64(Bytes.Bytes{len, Tree.reify(U32, t)}) == enc(Model.take_s(U32.to_nat(len), Model.bytes_of(t)), 0n, 0, 0) : String}:
  +ln = U32.to_nat(len)
  +bt = Model.bytes_of(t)
  +d = Bytes.depth(Bytes.words(len))
  +q = (len / 3 : U32)
  +tt = (q * 3 : U32)
  +rem = (len - tt : U32)
  +qn = U32.to_nat(q)
  +rn = U32.to_nat(U32.mod(len, 3))
  +m : Nat = Nat.mul(qn, 3n)
  +hu2 = hu32(limit, k32, ek, hu)
  +edm : {Nat.add(m, rn) == ln : Nat} = dm_eq(len, Lemmas.u32_divmod_nat(len, 3, {==}))
  +hr : MNat.lt(rn, 3n) = dm_lt(len, Lemmas.u32_divmod_nat(len, 3, {==}))
  +hml : MNat.le(m, ln) = (%edm : MNat.le(m, _); MNat.le_add_right(m, rn))
  +hm3 : MNat.le(Nat.mul(qn, U32.to_nat(3)), ln) = hml
  +et : {U32.to_nat(tt) == m : Nat} = Lemmas.u32_mul_nat(q, 3, MNat.lt_of_le_of_lt(Nat.mul(qn, U32.to_nat(3)), ln, Lemmas.pow2(32n), hm3, Lemmas.u32_to_nat_lt(len)))
  +er : {U32.to_nat(rem) == rn : Nat} = Equal.trans(Nat, U32.to_nat(rem), Nat.sub(ln, U32.to_nat(tt)), rn,
    Lemmas.u32_sub_nat(len, tt, (%Equal.sym(Nat, U32.to_nat(tt), m, et) : MNat.le(_, ln); hml)),
    (%Equal.sym(Nat, U32.to_nat(tt), m, et) : {Nat.sub(ln, _) == rn : Nat}; %edm : {Nat.sub(_, m) == rn : Nat}; MNat.add_sub_cancel_left(m, rn)))
  +hc = Model.and_right(U32.is_le(len, 4294967292), Bytes.canonical.go(d, Tree.reify(U32, t), len), h)
  +hlen : MNat.le(ln, String.length(bt)) = (%Equal.sym(Nat, String.length(bt), Nat.mul(Lemmas.pow2(d), 4n), Model.len_bytes(d, t, Reverse.shape_of_canon(d, t, len, hc))) : MNat.le(ln, _); Reverse.cap_of(len, limit, hn, hu2))
  +hb : MNat.le(Nat.add(m, rn), String.length(bt)) = (%Equal.sym(Nat, Nat.add(m, rn), ln, edm) : MNat.le(_, String.length(bt)); hlen)
  +hl : MNat.le(Nat.add(m, rn), ln) = (%edm : MNat.le(Nat.add(m, rn), _); MNat.le_refl(Nat.add(m, rn)))
  +v0 = ugo(U32.to_nat(rem), t, tt, True{}, 0, Packed.peek(t, tt))
  +e = endS(rem, v0)
  +ts = tailS(rn, bt, m)
  +x1 = b64go_t(qn, t, (tt - 3 : U32), e, gt(t, (tt - 3 : U32)))
  +x2 = ebw(qn, bt, e)
  +x3 = ebw(qn, bt, ts)
  +x4 = enc(Model.take_s(Nat.add(m, rn), bt), 0n, 0, 0)
  Equal.trans(String, Bytes.to_base64(Bytes.Bytes{len, Tree.reify(U32, t)}), x1, enc(Model.take_s(ln, bt), 0n, 0, 0), to_b64_tree(len, t),
    Equal.trans(String, x1, x2, enc(Model.take_s(ln, bt), 0n, 0, 0), go_split(qn, len, t, h, tt, e, et, hml, p, k32, ek, hp, hlp, limit, hn, hu),
      Equal.trans(String, x2, x3, enc(Model.take_s(ln, bt), 0n, 0, 0), Equal.cong(String, String, y => ebw(qn, bt, y), e, ts, tail_val(rn, rem, len, t, h, tt, m, et, er, hr, hl, p, hp32(p, k32, ek, hp), hlp, limit, hn, hu2)),
        Equal.trans(String, x3, x4, enc(Model.take_s(ln, bt), 0n, 0, 0), Equal.sym(String, x4, x3, enc_take(qn, rn, bt, hr, hb)),
          Equal.cong(Nat, String, k => enc(Model.take_s(k, bt), 0n, 0, 0), Nat.add(m, rn), ln, edm)))))

# The group count is ceil(len / 3).
def div_len(z: String) -> {Nat.div(Nat.add(String.length(z), 2n), 3n) == ng(z) : Nat}:
  match z:
    case SNil{}:
      {==}
    case SCon{c0, +z1}:
      match z1:
        case SNil{}:
          {==}
        case SCon{c1, +z2}:
          match z2:
            case SNil{}:
              {==}
            case SCon{c2, +z3}:
              +y = Nat.add(String.length(z3), 2n)
              Equal.trans(Nat, Nat.div(3n+y, 3n), 1n+Nat.div(y, 3n), 1n+ng(z3), MNat.add_div_left(y, 2n),
                Equal.cong(Nat, Nat, x => 1n+x, Nat.div(y, 3n), ng(z3), div_len(z3)))

def len_le4(z: String) -> MNat.le(String.length(z), Nat.mul(ng(z), 4n)):
  match z:
    case SNil{}:
      {==}
    case SCon{c0, +z1}:
      match z1:
        case SNil{}:
          {==}
        case SCon{c1, +z2}:
          match z2:
            case SNil{}:
              {==}
            case SCon{c2, +z3}:
              MNat.le_trans(String.length(z3), Nat.mul(ng(z3), 4n), 1n+Nat.mul(ng(z3), 4n), len_le4(z3), MNat.le_add_left(Nat.mul(ng(z3), 4n), 1n))

def pu_le(z: String) -> MNat.le(U32.to_nat(pu(z)), 2n):
  match z:
    case SNil{}:
      {==}
    case SCon{c0, +z1}:
      match z1:
        case SNil{}:
          {==}
        case SCon{c1, +z2}:
          match z2:
            case SNil{}:
              {==}
            case SCon{c2, +z3}:
              pu_le(z3)

def pu_is_le(z: String) -> {U32.is_le(pu(z), 2) == True{} : Bool}:
  match z:
    case SNil{}:
      {==}
    case SCon{c0, +z1}:
      match z1:
        case SNil{}:
          {==}
        case SCon{c1, +z2}:
          match z2:
            case SNil{}:
              {==}
            case SCon{c2, +z3}:
              pu_is_le(z3)

# n <= 4 * ceil(n / 3).
def le4_div(n: Nat) -> MNat.le(n, Nat.mul(Nat.div(Nat.add(n, 2n), 3n), 4n)):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n++k:
      +y = Nat.add(k, 2n)
      +qk = Nat.mul(Nat.div(y, 3n), 4n)
      %Equal.sym(Nat, Nat.div(3n+y, 3n), 1n+Nat.div(y, 3n), MNat.add_div_left(y, 2n)) : MNat.le(3n+k, Nat.mul(_, 4n))
      MNat.le_trans(k, qk, 1n+qk, le4_div(k), MNat.le_add_left(qk, 1n))

# p and k32 keep 2^32 folded.
def roundtrip.go(+len: U32, +t: Tree.Tree<U32>, +h: Put.Canon(len, t), +limit: Nat, +hn4: MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(U32.to_nat(len), 2n), 3n), 4n), 3n), limit), +p: Nat, +k32: Nat, +ek: {k32 == 32n : Nat}, +hp: {p == Lemmas.pow2(k32) : Nat}, +hu: MNat.le(limit, Lemmas.pow2(k32))) -> {Bytes.from_base64(Bytes.to_base64(Bytes.Bytes{len, Tree.reify(U32, t)})) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}:
  +ln = U32.to_nat(len)
  +d = Bytes.depth(Bytes.words(len))
  +bt = Model.bytes_of(t)
  +hu2 = hu32(limit, k32, ek, hu)
  +hp2 = hp32(p, k32, ek, hp)
  +x = Model.take_s(ln, bt)
  +gx = ng(x)
  +s = enc(Packed.mask(x), 0n, 0, 0)
  +hc = Model.and_right(U32.is_le(len, 4294967292), Bytes.canonical.go(d, Tree.reify(U32, t), len), h)
  +hlp : MNat.lt(ln, p) = lt_rw2(ln, Lemmas.pow2(32n), p, Equal.sym(Nat, p, Lemmas.pow2(32n), hp2), Lemmas.u32_to_nat_lt(len))
  +hn : MNat.lt(Nat.add(ln, 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(ln, 3n), Nat.add(Nat.mul(Nat.div(Nat.add(ln, 2n), 3n), 4n), 3n), limit, MNat.add_le_add_right(ln, Nat.mul(Nat.div(Nat.add(ln, 2n), 3n), 4n), 3n, le4_div(ln)), hn4)
  +hcap = Reverse.cap_of(len, limit, hn, hu2)
  +hlen : MNat.le(ln, String.length(bt)) = (%Equal.sym(Nat, String.length(bt), Nat.mul(Lemmas.pow2(d), 4n), Model.len_bytes(d, t, Reverse.shape_of_canon(d, t, len, hc))) : MNat.le(ln, _); hcap)
  +exl : {String.length(x) == ln : Nat} = Model.length_take(ln, bt, hlen)
  +exm : {Packed.mask(x) == x : String} = Reverse.masked_prefix(ln, t)
  +lm : {String.length(Packed.mask(x)) == ln : Nat} = Equal.trans(Nat, String.length(Packed.mask(x)), String.length(x), ln, Packed.mask_length(x), exl)
  +ex4 : {String.length(s) == Nat.mul(gx, 4n) : Nat} = len_enc(x)
  +ediv : {Nat.div(Nat.add(ln, 2n), 3n) == gx : Nat} = (%exl : {Nat.div(Nat.add(_, 2n), 3n) == gx : Nat}; div_len(x))
  +h4 : MNat.lt(Nat.add(Nat.mul(gx, 4n), 3n), limit) = (%ediv : MNat.lt(Nat.add(Nat.mul(_, 4n), 3n), limit); hn4)
  +hns : MNat.lt(Nat.add(String.length(s), 3n), limit) = (%Equal.sym(Nat, String.length(s), Nat.mul(gx, 4n), ex4) : MNat.lt(Nat.add(_, 3n), limit); h4)
  +hsl : MNat.lt(Nat.mul(gx, 4n), Lemmas.pow2(32n)) = MNat.lt_of_le_of_lt(Nat.mul(gx, 4n), Nat.add(Nat.mul(gx, 4n), 3n), Lemmas.pow2(32n), MNat.le_add_right(Nat.mul(gx, 4n), 3n), MNat.lt_of_lt_of_le(Nat.add(Nat.mul(gx, 4n), 3n), limit, Lemmas.pow2(32n), h4, hu2))
  +hwp : MNat.lt(String.length(s), p) = Hex.lt_rw(Nat.mul(gx, 4n), String.length(s), p, Equal.sym(Nat, String.length(s), Nat.mul(gx, 4n), ex4), lt_rw2(Nat.mul(gx, 4n), Lemmas.pow2(32n), p, Equal.sym(Nat, p, Lemmas.pow2(32n), hp2), hsl))
  +n = Bytes.count(s, 0)
  +pads = Bytes.b64.pads(s, 0)
  +en4 : {U32.to_nat(n) == Nat.mul(gx, 4n) : Nat} = Equal.trans(Nat, U32.to_nat(n), String.length(s), Nat.mul(gx, 4n), Packed.canonical_length(s, limit, hns, hu2), ex4)
  +pe : {U32.is_eq((n .&. 3 : U32), 0) == True{} : Bool} = Equal.trans(Bool, U32.is_eq((n .&. 3 : U32), 0), Nat.is_eq(U32.to_nat((n .&. 3 : U32)), U32.to_nat(0)), True{}, Lemmas.u32_is_eq_nat((n .&. 3 : U32), 0),
    Equal.cong(Nat, Bool, y => Nat.is_eq(y, U32.to_nat(0)), U32.to_nat((n .&. 3 : U32)), 0n,
      Equal.trans(Nat, U32.to_nat((n .&. 3 : U32)), Nat.mod(U32.to_nat(n), 4n), 0n, Field.mask_mod(n, 2, {==}),
        Equal.trans(Nat, Nat.mod(U32.to_nat(n), 4n), Nat.mod(Nat.mul(gx, 4n), 4n), 0n, Equal.cong(Nat, Nat, y => Nat.mod(y, 4n), U32.to_nat(n), Nat.mul(gx, 4n), en4), MNat.mul_mod_left(gx, 4n)))))
  +epu : {pads == pu(x) : U32} = pads_enc(x)
  +pl : {U32.is_le(pads, 2) == True{} : Bool} = (%Equal.sym(U32, pads, pu(x), epu) : {U32.is_le(_, 2) == True{} : Bool}; pu_is_le(x))
  +eok : {Bool.and(U32.is_eq((n .&. 3 : U32), 0), U32.is_le(pads, 2)) == True{} : Bool} = (%Equal.sym(Bool, U32.is_eq((n .&. 3 : U32), 0), True{}, pe) : {Bool.and(_, U32.is_le(pads, 2)) == True{} : Bool}; %Equal.sym(Bool, U32.is_le(pads, 2), True{}, pl) : {Bool.and(True{}, _) == True{} : Bool}; {==})
  +nq = (n >> 2n : U32)
  +enq : {U32.to_nat(nq) == gx : Nat} = Equal.trans(Nat, U32.to_nat(nq), Nat.div(U32.to_nat(n), 4n), gx, Field.shrn_nat(n, 2n),
    Equal.trans(Nat, Nat.div(U32.to_nat(n), 4n), Nat.div(Nat.mul(gx, 4n), 4n), gx, Equal.cong(Nat, Nat, y => Nat.div(y, 4n), U32.to_nat(n), Nat.mul(gx, 4n), en4), MNat.mul_div_cancel(gx, 3n)))
  +n3 = (nq * 3 : U32)
  +hl3 : MNat.le(Nat.mul(gx, 3n), Nat.mul(gx, 4n)) = MNat.mul_le_mul_left(3n, 4n, gx, {==})
  +en3 : {U32.to_nat(n3) == Nat.mul(gx, 3n) : Nat} = Equal.trans(Nat, U32.to_nat(n3), Nat.mul(U32.to_nat(nq), U32.to_nat(3)), Nat.mul(gx, 3n),
    Lemmas.u32_mul_nat(nq, 3, Hex.lt_rw(Nat.mul(gx, 3n), Nat.mul(U32.to_nat(nq), U32.to_nat(3)), Lemmas.pow2(32n), Equal.cong(Nat, Nat, y => Nat.mul(y, 3n), gx, U32.to_nat(nq), Equal.sym(Nat, U32.to_nat(nq), gx, enq)), MNat.lt_of_le_of_lt(Nat.mul(gx, 3n), Nat.mul(gx, 4n), Lemmas.pow2(32n), hl3, hsl))),
    Equal.cong(Nat, Nat, y => Nat.mul(y, 3n), U32.to_nat(nq), gx, enq))
  +edat : {Nat.add(ln, U32.to_nat(pu(x))) == Nat.mul(gx, 3n) : Nat} = (%exl : {Nat.add(_, U32.to_nat(pu(x))) == Nat.mul(gx, 3n) : Nat}; len_data(x))
  +ebod : {Nat.add(bz(x), U32.to_nat(pu(x))) == Nat.mul(gx, 4n) : Nat} = len_body(x)
  +hle : MNat.le(U32.to_nat(pads), U32.to_nat(n3)) = (%Equal.sym(U32, pads, pu(x), epu) : MNat.le(U32.to_nat(_), U32.to_nat(n3)); %Equal.sym(Nat, U32.to_nat(n3), Nat.mul(gx, 3n), en3) : MNat.le(U32.to_nat(pu(x)), _); %edat : MNat.le(U32.to_nat(pu(x)), _); MNat.le_add_left(U32.to_nat(pu(x)), ln))
  +len2 = (nq * 3 - pads : U32)
  +elen : {len2 == len : U32} = Lemmas.u32_to_nat_inj(len2, len, Equal.trans(Nat, U32.to_nat(len2), Nat.sub(U32.to_nat(n3), U32.to_nat(pads)), ln, Lemmas.u32_sub_nat(n3, pads, hle),
    (%Equal.sym(Nat, U32.to_nat(n3), Nat.mul(gx, 3n), en3) : {Nat.sub(_, U32.to_nat(pads)) == ln : Nat}; %edat : {Nat.sub(_, U32.to_nat(pads)) == ln : Nat}; %Equal.sym(U32, pads, pu(x), epu) : {Nat.sub(Nat.add(ln, U32.to_nat(pu(x))), U32.to_nat(_)) == ln : Nat}; MNat.add_sub_cancel(ln, U32.to_nat(pu(x))))))
  +body = (n - pads : U32)
  +hle2 : MNat.le(U32.to_nat(pads), U32.to_nat(n)) = (%Equal.sym(U32, pads, pu(x), epu) : MNat.le(U32.to_nat(_), U32.to_nat(n)); %Equal.sym(Nat, U32.to_nat(n), Nat.mul(gx, 4n), en4) : MNat.le(U32.to_nat(pu(x)), _); %ebod : MNat.le(U32.to_nat(pu(x)), _); MNat.le_add_left(U32.to_nat(pu(x)), bz(x)))
  +ebody : {U32.to_nat(body) == bz(x) : Nat} = Equal.trans(Nat, U32.to_nat(body), Nat.sub(U32.to_nat(n), U32.to_nat(pads)), bz(x), Lemmas.u32_sub_nat(n, pads, hle2),
    (%Equal.sym(Nat, U32.to_nat(n), Nat.mul(gx, 4n), en4) : {Nat.sub(_, U32.to_nat(pads)) == bz(x) : Nat}; %ebod : {Nat.sub(_, U32.to_nat(pads)) == bz(x) : Nat}; %Equal.sym(U32, pads, pu(x), epu) : {Nat.sub(Nat.add(bz(x), U32.to_nat(pu(x))), U32.to_nat(_)) == bz(x) : Nat}; MNat.add_sub_cancel(bz(x), U32.to_nat(pu(x)))))
  +t0 = Packed.alloc(len)
  +h0 = Put.alloc_canon(len, limit, hn, hu2)
  +hk : MNat.le(Nat.add(U32.to_nat(0), String.length(s)), Nat.mul(gx, 4n)) = (%Equal.sym(Nat, String.length(s), Nat.mul(gx, 4n), ex4) : MNat.le(Nat.add(U32.to_nat(0), _), Nat.mul(gx, 4n)); MNat.le_refl(Nat.mul(gx, 4n)))
  +hq : MNat.le(Nat.mul(gx, 3n), Nat.add(ln, 2n)) = (%edat : MNat.le(_, Nat.add(ln, 2n)); MNat.add_le_add_left(U32.to_nat(pu(x)), 2n, ln, pu_le(x)))
  +h2 = B64.unb64_canon(s, len, t0, 0, 0, gx, h0, hk, hq, hsl, limit, hn, hu2)
  +t2 = B64.unb64_t(s, t0, 0, 0, len)
  +walk : {Model.bytes_of(t2) == Hex.write_s(Packed.mask(x), Model.bytes_of(t0), 0n) : String} = b64_walk(x, t0, 0, 0n, 0, len, {==}, h0, exl, p, k32, ek, hp, hwp, limit, hn, hu)
  +okw : {B64.unb64_ok(s, 0, True{}, body) == True{} : Bool} = ok_walk(x, 0, 0n, body, {==}, ebody, p, k32, ek, hp, hwp)
  +ba = Model.bytes_of(t0)
  +hlw : MNat.le(Nat.add(0n, String.length(Packed.mask(x))), String.length(ba)) = (%Equal.sym(Nat, String.length(Packed.mask(x)), ln, lm) : MNat.le(_, String.length(ba)); %Equal.sym(Nat, String.length(ba), Nat.mul(Lemmas.pow2(d), 4n), Model.len_bytes(d, t0, Packed.fresh_shape(d))) : MNat.le(ln, _); hcap)
  +tw = Hex.take_write(Packed.mask(x), ba, 0n, hlw)
  sh2 = Reverse.shape_of_canon(d, t2, len, Model.and_right(U32.is_le(len, 4294967292), Bytes.canonical.go(d, Tree.reify(U32, t2), len), h2))
  +bstr = Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)})
  +wx = Hex.write_s(Packed.mask(x), ba, 0n)
  +estr : {Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t2)}) == bstr : String} = Equal.trans(String, Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t2)}), Model.take_s(ln, Model.bytes_of(t2)), bstr,
    Ops.str_tree(len, t2, sh2, limit, hn, hu2),
    Equal.trans(String, Model.take_s(ln, Model.bytes_of(t2)), Model.take_s(ln, wx), bstr,
      Equal.cong(String, String, z => Model.take_s(ln, z), Model.bytes_of(t2), wx, walk),
      Equal.trans(String, Model.take_s(ln, wx), Model.take_s(String.length(Packed.mask(x)), wx), bstr,
        Equal.cong(Nat, String, z => Model.take_s(z, wx), ln, String.length(Packed.mask(x)), Equal.sym(Nat, String.length(Packed.mask(x)), ln, lm)),
        Equal.trans(String, Model.take_s(String.length(Packed.mask(x)), wx), Packed.mask(x), bstr, tw,
          Equal.trans(String, Packed.mask(x), x, bstr, exm, Equal.sym(String, bstr, x, Ops.str_tree(len, t, Reverse.shape_of_canon(d, t, len, hc), limit, hn, hu2)))))))
  +ext = Reverse.bytes_ext(len, Tree.reify(U32, t2), len, Tree.reify(U32, t), h2, h, limit, hn, hn, hu2, estr)
  %Equal.sym(String, Bytes.to_base64(Bytes.Bytes{len, Tree.reify(U32, t)}), enc(x, 0n, 0, 0), enc_model(len, t, h, p, k32, ek, hp, hlp, limit, hn, hu)) : {Bytes.from_base64(_) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  %exm : {Bytes.from_base64(enc(_, 0n, 0, 0)) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(U32 & U32, Bytes.b64.size(s, 0, 0), (Bytes.count(s, 0), Bytes.b64.pads(s, 0)), B64.size(s, 0, 0)) : {Bytes.b64.sized(s, _) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Bool, Bool.and(U32.is_eq((n .&. 3 : U32), 0), U32.is_le(pads, 2)), True{}, eok) : {Bytes.unb64.if(_, s, n, pads) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(U32, len2, len, elen) : {Bytes.decoded(_, Bytes.unb64.go(s, Bytes.alloc(_), 0, 0, True{}, _, body)) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  %Packed.fresh_bridge(d) : {Bytes.decoded(len, Bytes.unb64.go(s, _, 0, 0, True{}, len, body)) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Array<U32> & Bool, Bytes.unb64.go(s, Tree.reify(U32, t0), 0, 0, True{}, len, body), (Tree.reify(U32, t2), B64.unb64_ok(s, 0, True{}, body)), B64.unb64_bridge(s, t0, 0, 0, True{}, len, body)) : {Bytes.decoded(len, _) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Bool, B64.unb64_ok(s, 0, True{}, body), True{}, okw) : {Bytes.decoded(len, (Tree.reify(U32, t2), _)) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  Equal.cong(Bytes.Bytes, Maybe<&1, Bytes.Bytes>, b => Some{b}, Bytes.Bytes{len, Tree.reify(U32, t2)}, Bytes.Bytes{len, Tree.reify(U32, t)}, ext)

def roundtrip.tree(+len: U32, +t: Tree.Tree<U32>, +h: Put.Canon(len, t), +limit: Nat, +hn4: MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(U32.to_nat(len), 2n), 3n), 4n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.from_base64(Bytes.to_base64(Bytes.Bytes{len, Tree.reify(U32, t)})) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}:
  roundtrip.go(len, t, h, limit, hn4, Lemmas.pow2(32n), 32n, {==}, {==}, hu)

def base64_roundtrip.snapshot(+len: U32, -a: Array<U32>, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn4: MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(U32.to_nat(len), 2n), 3n), 4n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: Tree.Snapshot(U32, a)) -> {Bytes.from_base64(Bytes.to_base64(Bytes.Bytes{len, a})) == Some{Bytes.Bytes{len, a}} : Maybe<&1, Bytes.Bytes>}:
  match snap:
    case Tuple{+t, Tuple{+et, u}}:
      +ht : Put.Canon(len, t) = (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, et) : {Bytes.canonical(Bytes.Bytes{len, _}) == True{} : Bool}; h)
      +proof = roundtrip.tree(len, t, ht, limit, hn4, hu)
      %et : {Bytes.from_base64(Bytes.to_base64(Bytes.Bytes{len, _})) == Some{Bytes.Bytes{len, _}} : Maybe<&1, Bytes.Bytes>}
      proof

# from_base64(to_base64(b)) == Some{b} for every canonical b whose base64 length fits a U32.
def base64_roundtrip(+len: U32, a: Array<U32>, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn4: MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(U32.to_nat(len), 2n), 3n), 4n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.from_base64(Bytes.to_base64(Bytes.Bytes{len, a})) == Some{Bytes.Bytes{len, a}} : Maybe<&1, Bytes.Bytes>}:
  base64_roundtrip.snapshot(len, a, h, limit, hn4, hu, Tree.snapshot(U32, a))
