# from_hex makes canonical buffers, and from_hex(to_hex(b)) == Some{b} for canonical b.
import Base
import ./bytes.bend as Bytes
import ./append-proof.bend as Packed
import ./put-proof.bend as Put
import ./canonical-model.bend as Model
import ./ops-proof.bend as Ops
import ./reverse-proof.bend as Reverse
import ../bits/array-proof.bend as Bound
import ../lemmas/array.bend as Tree
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

# True unless the decoder answered a buffer that is not canonical.
def dc(m: Maybe<&1, Bytes.Bytes>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{b}:
      Bytes.canonical(b)

def poke_when(write: Bool, +t: Tree.Tree<U32>, +i: U32, +v: U32) -> Tree.Tree<U32>:
  match write:
    case True{}:
      Packed.poke(t, i, v)
    case False{}:
      t

def poke_when_bridge(write: Bool, +t: Tree.Tree<U32>, +i: U32, +v: U32) -> {Bytes.poke.when(write, Tree.reify(U32, t), i, v) == Tree.reify(U32, poke_when(write, t, i, v)) : Array<U32>}:
  match write:
    case True{}:
      Packed.poke_bridge(t, i, v)
    case False{}:
      {==}

# unhex.go on the tree model, and its flag apart.
def unhex_t(s: String, +t: Tree.Tree<U32>, +i: U32, +hi: U32) -> Tree.Tree<U32>:
  match s:
    case SNil{}:
      t
    case SCon{Chr{+c}, rest}:
      +d = Bytes.unnibble(c)
      unhex_t(rest, poke_when(U32.is_eq((i .&. 1 : U32), 1), t, (i >> 1n : U32), ((hi << 4n) .|. d : U32)), (i + 1 : U32), d)

def unhex_ok(s: String, +ok: Bool) -> Bool:
  match s:
    case SNil{}:
      ok
    case SCon{Chr{+c}, rest}:
      unhex_ok(rest, Bool.and(ok, U32.is_lt(Bytes.unnibble(c), 16)))

def unhex_bridge(+s: String, +t: Tree.Tree<U32>, +i: U32, +hi: U32, +ok: Bool) -> {Bytes.unhex.go(s, Tree.reify(U32, t), i, hi, ok) == (Tree.reify(U32, unhex_t(s, t, i, hi)), unhex_ok(s, ok)) : Array<U32> & Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +rest}:
      +d = Bytes.unnibble(c)
      +w = U32.is_eq((i .&. 1 : U32), 1)
      +k = (i >> 1n : U32)
      +v = ((hi << 4n) .|. d : U32)
      %Equal.sym(Array<U32>, Bytes.poke.when(w, Tree.reify(U32, t), k, v), Tree.reify(U32, poke_when(w, t, k, v)), poke_when_bridge(w, t, k, v)) : {Bytes.unhex.go(rest, _, (i + 1 : U32), d, Bool.and(ok, U32.is_lt(d, 16))) == (Tree.reify(U32, unhex_t(s, t, i, hi)), unhex_ok(s, ok)) : Array<U32> & Bool}
      unhex_bridge(rest, poke_when(w, t, k, v), (i + 1 : U32), d, Bool.and(ok, U32.is_lt(d, 16)))

def when_canon(w: Bool, +len: U32, +t: Tree.Tree<U32>, +k: U32, +v: U32, +h: Put.Canon(len, t), +ek: {U32.is_lt(k, len) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> Put.Canon(len, poke_when(w, t, k, v)):
  match w:
    case True{}:
      Put.poke_canon(len, t, k, v, h, ek, limit, hn, hu)
    case False{}:
      h

def div2_lt(+i: U32, +cap: Nat, h: MNat.lt(U32.to_nat(i), Nat.mul(cap, 2n))) -> MNat.lt(U32.to_nat(U32.shrn(i, 1n)), cap):
  %Equal.sym(Nat, U32.to_nat(U32.shrn(i, 1n)), Nat.div(U32.to_nat(i), 2n), Field.shrn_nat(i, 1n)) : MNat.lt(_, cap)
  MNat.lt_of_not_le(cap, Nat.div(U32.to_nat(i), 2n),
    Equal.trans(Bool, Nat.is_le(cap, Nat.div(U32.to_nat(i), 2n)), Nat.is_le(Nat.mul(cap, 2n), U32.to_nat(i)), False{}, MNat.le_div_iff_mul_le(cap, U32.to_nat(i), 1n), MNat.not_le_of_lt(U32.to_nat(i), Nat.mul(cap, 2n), h)))

# Every write of unhex.go lands at i/2 < len while i + |s| <= 2 len.
def unhex_canon(s: String, +len: U32, +t: Tree.Tree<U32>, +i: U32, +hi: U32, +h: Put.Canon(len, t), +hb: MNat.le(Nat.add(U32.to_nat(i), String.length(s)), Nat.mul(U32.to_nat(len), 2n)), +hw: MNat.lt(Nat.mul(U32.to_nat(len), 2n), Lemmas.pow2(32n)), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> Put.Canon(len, unhex_t(s, t, i, hi)):
  match s:
    case SNil{}:
      h
    case SCon{Chr{+c}, +rest}:
      +xi = U32.to_nat(i)
      +l2 = Nat.mul(U32.to_nat(len), 2n)
      +hb1 : MNat.le(1n+Nat.add(xi, String.length(rest)), l2) = (%MNat.add_succ(xi, String.length(rest)) : MNat.le(_, l2); hb)
      +h1 : MNat.le(1n+xi, l2) = MNat.le_trans(1n+xi, 1n+Nat.add(xi, String.length(rest)), l2, MNat.succ_le_succ(xi, Nat.add(xi, String.length(rest)), MNat.le_add_right(xi, String.length(rest))), hb1)
      +ek = Put.is_lt_of((i >> 1n : U32), len, U32.to_nat((i >> 1n : U32)), {==}, div2_lt(i, U32.to_nat(len), MNat.lt_of_succ_le(xi, l2, h1)))
      +e1 = Packed.add_one_nat(i, MNat.lt_of_le_of_lt(1n+xi, l2, Lemmas.pow2(32n), h1, hw))
      +hb2 : MNat.le(Nat.add(U32.to_nat((i + 1 : U32)), String.length(rest)), l2) = (%Equal.sym(Nat, U32.to_nat((i + 1 : U32)), 1n+xi, e1) : MNat.le(Nat.add(_, String.length(rest)), l2); hb1)
      +d = Bytes.unnibble(c)
      +w = U32.is_eq((i .&. 1 : U32), 1)
      +k = (i >> 1n : U32)
      +v = ((hi << 4n) .|. d : U32)
      unhex_canon(rest, len, poke_when(w, t, k, v), (i + 1 : U32), d, when_canon(w, len, t, k, v, h, ek, limit, hn, hu), hb2, hw, limit, hn, hu)

def decoded_canon(ok: Bool, +len: U32, +t: Tree.Tree<U32>, +h: Put.Canon(len, t)) -> {dc(Bytes.decoded(len, (Tree.reify(U32, t), ok))) == True{} : Bool}:
  match ok:
    case True{}:
      h
    case False{}:
      {==}

# An even n is twice n >> 1.
def half_even(+n: U32, ee: {U32.is_eq((n .&. 1 : U32), 0) == True{} : Bool}) -> {Nat.mul(U32.to_nat((n >> 1n : U32)), 2n) == U32.to_nat(n) : Nat}:
  +x = U32.to_nat(n)
  +q = Nat.div(x, 2n)
  +e0 : {U32.to_nat((n .&. 1 : U32)) == 0n : Nat} = Equal.cong(U32, Nat, y => U32.to_nat(y), (n .&. 1 : U32), 0, Packed.u32_eq_true((n .&. 1 : U32), 0, ee))
  +em : {Nat.mod(x, 2n) == 0n : Nat} = Equal.trans(Nat, Nat.mod(x, 2n), U32.to_nat((n .&. 1 : U32)), 0n, Equal.sym(Nat, U32.to_nat((n .&. 1 : U32)), Nat.mod(x, 2n), Field.mask_mod(n, 1, {==})), e0)
  %Equal.sym(Nat, U32.to_nat((n >> 1n : U32)), q, Field.shrn_nat(n, 1n)) : {Nat.mul(_, 2n) == x : Nat}
  %MNat.add_zero(Nat.mul(q, 2n)) : {_ == x : Nat}
  %em : {Nat.add(Nat.mul(q, 2n), _) == x : Nat}
  MNat.div_mod_eq(x, 1n)

def hex_canon(even: Bool, +s: String, +limit: Nat, +hn: MNat.lt(Nat.add(String.length(s), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), +ee: {U32.is_eq((Bytes.count(s, 0) .&. 1 : U32), 0) == even : Bool}) -> {dc(Bytes.unhex.if(even, s, Bytes.count(s, 0))) == True{} : Bool}:
  match even:
    case False{}:
      {==}
    case True{}:
      +n = Bytes.count(s, 0)
      +l = (n >> 1n : U32)
      +x = U32.to_nat(n)
      +ln = U32.to_nat(l)
      +en : {x == String.length(s) : Nat} = Packed.canonical_length(s, limit, hn, hu)
      +el : {Nat.mul(ln, 2n) == x : Nat} = half_even(n, ee)
      +els : {Nat.mul(ln, 2n) == String.length(s) : Nat} = Equal.trans(Nat, Nat.mul(ln, 2n), x, String.length(s), el, en)
      +hle : MNat.le(ln, String.length(s)) = (%els : MNat.le(ln, _); %Equal.sym(Nat, Nat.mul(ln, 2n), Nat.add(ln, ln), MNat.mul_two(ln)) : MNat.le(ln, _); MNat.le_add_right(ln, ln))
      +hnl : MNat.lt(Nat.add(ln, 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(ln, 3n), Nat.add(String.length(s), 3n), limit, MNat.add_le_add_right(ln, String.length(s), 3n, hle), hn)
      +hb : MNat.le(Nat.add(U32.to_nat(0), String.length(s)), Nat.mul(ln, 2n)) = (%Equal.sym(Nat, Nat.mul(ln, 2n), String.length(s), els) : MNat.le(String.length(s), _); MNat.le_refl(String.length(s)))
      +hw : MNat.lt(Nat.mul(ln, 2n), Lemmas.pow2(32n)) = (%Equal.sym(Nat, Nat.mul(ln, 2n), x, el) : MNat.lt(_, Lemmas.pow2(32n)); Lemmas.u32_to_nat_lt(n))
      %Packed.fresh_bridge(Bytes.depth(Bytes.words(l))) : {dc(Bytes.decoded(l, Bytes.unhex.go(s, _, 0, 0, True{}))) == True{} : Bool}
      %Equal.sym(Array<U32> & Bool, Bytes.unhex.go(s, Tree.reify(U32, Packed.alloc(l)), 0, 0, True{}), (Tree.reify(U32, unhex_t(s, Packed.alloc(l), 0, 0)), unhex_ok(s, True{})), unhex_bridge(s, Packed.alloc(l), 0, 0, True{})) : {dc(Bytes.decoded(l, _)) == True{} : Bool}
      decoded_canon(unhex_ok(s, True{}), l, unhex_t(s, Packed.alloc(l), 0, 0), unhex_canon(s, l, Packed.alloc(l), 0, 0, Put.alloc_canon(l, limit, hnl, hu), hb, hw, limit, hnl, hu))

# from_hex answers None or a canonical buffer.
def canonical_from_hex(+s: String, +limit: Nat, +hn: MNat.lt(Nat.add(String.length(s), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {dc(Bytes.from_hex(s)) == True{} : Bool}:
  hex_canon(U32.is_eq((Bytes.count(s, 0) .&. 1 : U32), 0), s, limit, hn, hu, {==})

# The hex digits of each byte, two per byte, as to_hex writes them.
def hexs(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{Chr{+c}, tail}:
      SCon{Bytes.nibble(U32.shrn(c, 4n)), SCon{Bytes.nibble((c .&. 15 : U32)), hexs(tail)}}

def len_hexs(+s: String) -> {String.length(hexs(s)) == Nat.double(String.length(s)) : Nat}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +tail}:
      Equal.cong(Nat, Nat, x => 2n+x, String.length(hexs(tail)), Nat.double(String.length(tail)), len_hexs(tail))

def hex_go_model(n: Nat, +t: Tree.Tree<U32>, +i: U32, +acc: String, +v: U32) -> {Bytes.hex.go(n, (Tree.reify(U32, t), v), i, hexs(acc)) == hexs(Packed.to.go(n, t, i, acc, v)) : String}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), (i - 1 : U32)), (Tree.reify(U32, t), Packed.peek(t, (i - 1 : U32))), Packed.peek_bridge(t, (i - 1 : U32))) : {Bytes.hex.go(p, _, (i - 1 : U32), hexs(SCon{Chr{v}, acc})) == hexs(Packed.to.go(n, t, i, acc, v)) : String}
      hex_go_model(p, t, (i - 1 : U32), SCon{Chr{v}, acc}, Packed.peek(t, (i - 1 : U32)))

# to_hex is hexs of the byte string.
def to_hex_model(+len: U32, +t: Tree.Tree<U32>) -> {Bytes.to_hex(Bytes.Bytes{len, Tree.reify(U32, t)}) == hexs(Packed.to_string(len, t)) : String}:
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), (len - 1 : U32)), (Tree.reify(U32, t), Packed.peek(t, (len - 1 : U32))), Packed.peek_bridge(t, (len - 1 : U32))) : {Bytes.hex.go(U32.to_nat(len), _, (len - 1 : U32), SNil{}) == hexs(Packed.to_string(len, t)) : String}
  hex_go_model(U32.to_nat(len), t, (len - 1 : U32), SNil{}, Packed.peek(t, (len - 1 : U32)))

# The two hex digits of a byte decode to valid nibbles that rebuild the byte.
def nib(+n: U32) -> U32:
  Bool.pick(U32, U32.is_lt(n, 10), (48 + n : U32), (87 + n : U32))

def Byte(+v: U32) -> Type:
  {U32.is_lt(Bytes.unnibble(nib(U32.shrn(v, 4n))), 16) == True{} : Bool} & {U32.is_lt(Bytes.unnibble(nib((v .&. 15 : U32))), 16) == True{} : Bool} & {Bytes.b8(((Bytes.unnibble(nib(U32.shrn(v, 4n))) << 4n) .|. Bytes.unnibble(nib((v .&. 15 : U32))) : U32)) == v : U32}

# Checked byte by byte.
def byte_table(m: Nat, h: MNat.lt(m, 256n)) -> Byte(U32.from_nat(m)):
  match m:
    case 0n:
      ({==}, {==}, {==})
    case 1n:
      ({==}, {==}, {==})
    case 2n:
      ({==}, {==}, {==})
    case 3n:
      ({==}, {==}, {==})
    case 4n:
      ({==}, {==}, {==})
    case 5n:
      ({==}, {==}, {==})
    case 6n:
      ({==}, {==}, {==})
    case 7n:
      ({==}, {==}, {==})
    case 8n:
      ({==}, {==}, {==})
    case 9n:
      ({==}, {==}, {==})
    case 10n:
      ({==}, {==}, {==})
    case 11n:
      ({==}, {==}, {==})
    case 12n:
      ({==}, {==}, {==})
    case 13n:
      ({==}, {==}, {==})
    case 14n:
      ({==}, {==}, {==})
    case 15n:
      ({==}, {==}, {==})
    case 16n:
      ({==}, {==}, {==})
    case 17n:
      ({==}, {==}, {==})
    case 18n:
      ({==}, {==}, {==})
    case 19n:
      ({==}, {==}, {==})
    case 20n:
      ({==}, {==}, {==})
    case 21n:
      ({==}, {==}, {==})
    case 22n:
      ({==}, {==}, {==})
    case 23n:
      ({==}, {==}, {==})
    case 24n:
      ({==}, {==}, {==})
    case 25n:
      ({==}, {==}, {==})
    case 26n:
      ({==}, {==}, {==})
    case 27n:
      ({==}, {==}, {==})
    case 28n:
      ({==}, {==}, {==})
    case 29n:
      ({==}, {==}, {==})
    case 30n:
      ({==}, {==}, {==})
    case 31n:
      ({==}, {==}, {==})
    case 32n:
      ({==}, {==}, {==})
    case 33n:
      ({==}, {==}, {==})
    case 34n:
      ({==}, {==}, {==})
    case 35n:
      ({==}, {==}, {==})
    case 36n:
      ({==}, {==}, {==})
    case 37n:
      ({==}, {==}, {==})
    case 38n:
      ({==}, {==}, {==})
    case 39n:
      ({==}, {==}, {==})
    case 40n:
      ({==}, {==}, {==})
    case 41n:
      ({==}, {==}, {==})
    case 42n:
      ({==}, {==}, {==})
    case 43n:
      ({==}, {==}, {==})
    case 44n:
      ({==}, {==}, {==})
    case 45n:
      ({==}, {==}, {==})
    case 46n:
      ({==}, {==}, {==})
    case 47n:
      ({==}, {==}, {==})
    case 48n:
      ({==}, {==}, {==})
    case 49n:
      ({==}, {==}, {==})
    case 50n:
      ({==}, {==}, {==})
    case 51n:
      ({==}, {==}, {==})
    case 52n:
      ({==}, {==}, {==})
    case 53n:
      ({==}, {==}, {==})
    case 54n:
      ({==}, {==}, {==})
    case 55n:
      ({==}, {==}, {==})
    case 56n:
      ({==}, {==}, {==})
    case 57n:
      ({==}, {==}, {==})
    case 58n:
      ({==}, {==}, {==})
    case 59n:
      ({==}, {==}, {==})
    case 60n:
      ({==}, {==}, {==})
    case 61n:
      ({==}, {==}, {==})
    case 62n:
      ({==}, {==}, {==})
    case 63n:
      ({==}, {==}, {==})
    case 64n:
      ({==}, {==}, {==})
    case 65n:
      ({==}, {==}, {==})
    case 66n:
      ({==}, {==}, {==})
    case 67n:
      ({==}, {==}, {==})
    case 68n:
      ({==}, {==}, {==})
    case 69n:
      ({==}, {==}, {==})
    case 70n:
      ({==}, {==}, {==})
    case 71n:
      ({==}, {==}, {==})
    case 72n:
      ({==}, {==}, {==})
    case 73n:
      ({==}, {==}, {==})
    case 74n:
      ({==}, {==}, {==})
    case 75n:
      ({==}, {==}, {==})
    case 76n:
      ({==}, {==}, {==})
    case 77n:
      ({==}, {==}, {==})
    case 78n:
      ({==}, {==}, {==})
    case 79n:
      ({==}, {==}, {==})
    case 80n:
      ({==}, {==}, {==})
    case 81n:
      ({==}, {==}, {==})
    case 82n:
      ({==}, {==}, {==})
    case 83n:
      ({==}, {==}, {==})
    case 84n:
      ({==}, {==}, {==})
    case 85n:
      ({==}, {==}, {==})
    case 86n:
      ({==}, {==}, {==})
    case 87n:
      ({==}, {==}, {==})
    case 88n:
      ({==}, {==}, {==})
    case 89n:
      ({==}, {==}, {==})
    case 90n:
      ({==}, {==}, {==})
    case 91n:
      ({==}, {==}, {==})
    case 92n:
      ({==}, {==}, {==})
    case 93n:
      ({==}, {==}, {==})
    case 94n:
      ({==}, {==}, {==})
    case 95n:
      ({==}, {==}, {==})
    case 96n:
      ({==}, {==}, {==})
    case 97n:
      ({==}, {==}, {==})
    case 98n:
      ({==}, {==}, {==})
    case 99n:
      ({==}, {==}, {==})
    case 100n:
      ({==}, {==}, {==})
    case 101n:
      ({==}, {==}, {==})
    case 102n:
      ({==}, {==}, {==})
    case 103n:
      ({==}, {==}, {==})
    case 104n:
      ({==}, {==}, {==})
    case 105n:
      ({==}, {==}, {==})
    case 106n:
      ({==}, {==}, {==})
    case 107n:
      ({==}, {==}, {==})
    case 108n:
      ({==}, {==}, {==})
    case 109n:
      ({==}, {==}, {==})
    case 110n:
      ({==}, {==}, {==})
    case 111n:
      ({==}, {==}, {==})
    case 112n:
      ({==}, {==}, {==})
    case 113n:
      ({==}, {==}, {==})
    case 114n:
      ({==}, {==}, {==})
    case 115n:
      ({==}, {==}, {==})
    case 116n:
      ({==}, {==}, {==})
    case 117n:
      ({==}, {==}, {==})
    case 118n:
      ({==}, {==}, {==})
    case 119n:
      ({==}, {==}, {==})
    case 120n:
      ({==}, {==}, {==})
    case 121n:
      ({==}, {==}, {==})
    case 122n:
      ({==}, {==}, {==})
    case 123n:
      ({==}, {==}, {==})
    case 124n:
      ({==}, {==}, {==})
    case 125n:
      ({==}, {==}, {==})
    case 126n:
      ({==}, {==}, {==})
    case 127n:
      ({==}, {==}, {==})
    case 128n:
      ({==}, {==}, {==})
    case 129n:
      ({==}, {==}, {==})
    case 130n:
      ({==}, {==}, {==})
    case 131n:
      ({==}, {==}, {==})
    case 132n:
      ({==}, {==}, {==})
    case 133n:
      ({==}, {==}, {==})
    case 134n:
      ({==}, {==}, {==})
    case 135n:
      ({==}, {==}, {==})
    case 136n:
      ({==}, {==}, {==})
    case 137n:
      ({==}, {==}, {==})
    case 138n:
      ({==}, {==}, {==})
    case 139n:
      ({==}, {==}, {==})
    case 140n:
      ({==}, {==}, {==})
    case 141n:
      ({==}, {==}, {==})
    case 142n:
      ({==}, {==}, {==})
    case 143n:
      ({==}, {==}, {==})
    case 144n:
      ({==}, {==}, {==})
    case 145n:
      ({==}, {==}, {==})
    case 146n:
      ({==}, {==}, {==})
    case 147n:
      ({==}, {==}, {==})
    case 148n:
      ({==}, {==}, {==})
    case 149n:
      ({==}, {==}, {==})
    case 150n:
      ({==}, {==}, {==})
    case 151n:
      ({==}, {==}, {==})
    case 152n:
      ({==}, {==}, {==})
    case 153n:
      ({==}, {==}, {==})
    case 154n:
      ({==}, {==}, {==})
    case 155n:
      ({==}, {==}, {==})
    case 156n:
      ({==}, {==}, {==})
    case 157n:
      ({==}, {==}, {==})
    case 158n:
      ({==}, {==}, {==})
    case 159n:
      ({==}, {==}, {==})
    case 160n:
      ({==}, {==}, {==})
    case 161n:
      ({==}, {==}, {==})
    case 162n:
      ({==}, {==}, {==})
    case 163n:
      ({==}, {==}, {==})
    case 164n:
      ({==}, {==}, {==})
    case 165n:
      ({==}, {==}, {==})
    case 166n:
      ({==}, {==}, {==})
    case 167n:
      ({==}, {==}, {==})
    case 168n:
      ({==}, {==}, {==})
    case 169n:
      ({==}, {==}, {==})
    case 170n:
      ({==}, {==}, {==})
    case 171n:
      ({==}, {==}, {==})
    case 172n:
      ({==}, {==}, {==})
    case 173n:
      ({==}, {==}, {==})
    case 174n:
      ({==}, {==}, {==})
    case 175n:
      ({==}, {==}, {==})
    case 176n:
      ({==}, {==}, {==})
    case 177n:
      ({==}, {==}, {==})
    case 178n:
      ({==}, {==}, {==})
    case 179n:
      ({==}, {==}, {==})
    case 180n:
      ({==}, {==}, {==})
    case 181n:
      ({==}, {==}, {==})
    case 182n:
      ({==}, {==}, {==})
    case 183n:
      ({==}, {==}, {==})
    case 184n:
      ({==}, {==}, {==})
    case 185n:
      ({==}, {==}, {==})
    case 186n:
      ({==}, {==}, {==})
    case 187n:
      ({==}, {==}, {==})
    case 188n:
      ({==}, {==}, {==})
    case 189n:
      ({==}, {==}, {==})
    case 190n:
      ({==}, {==}, {==})
    case 191n:
      ({==}, {==}, {==})
    case 192n:
      ({==}, {==}, {==})
    case 193n:
      ({==}, {==}, {==})
    case 194n:
      ({==}, {==}, {==})
    case 195n:
      ({==}, {==}, {==})
    case 196n:
      ({==}, {==}, {==})
    case 197n:
      ({==}, {==}, {==})
    case 198n:
      ({==}, {==}, {==})
    case 199n:
      ({==}, {==}, {==})
    case 200n:
      ({==}, {==}, {==})
    case 201n:
      ({==}, {==}, {==})
    case 202n:
      ({==}, {==}, {==})
    case 203n:
      ({==}, {==}, {==})
    case 204n:
      ({==}, {==}, {==})
    case 205n:
      ({==}, {==}, {==})
    case 206n:
      ({==}, {==}, {==})
    case 207n:
      ({==}, {==}, {==})
    case 208n:
      ({==}, {==}, {==})
    case 209n:
      ({==}, {==}, {==})
    case 210n:
      ({==}, {==}, {==})
    case 211n:
      ({==}, {==}, {==})
    case 212n:
      ({==}, {==}, {==})
    case 213n:
      ({==}, {==}, {==})
    case 214n:
      ({==}, {==}, {==})
    case 215n:
      ({==}, {==}, {==})
    case 216n:
      ({==}, {==}, {==})
    case 217n:
      ({==}, {==}, {==})
    case 218n:
      ({==}, {==}, {==})
    case 219n:
      ({==}, {==}, {==})
    case 220n:
      ({==}, {==}, {==})
    case 221n:
      ({==}, {==}, {==})
    case 222n:
      ({==}, {==}, {==})
    case 223n:
      ({==}, {==}, {==})
    case 224n:
      ({==}, {==}, {==})
    case 225n:
      ({==}, {==}, {==})
    case 226n:
      ({==}, {==}, {==})
    case 227n:
      ({==}, {==}, {==})
    case 228n:
      ({==}, {==}, {==})
    case 229n:
      ({==}, {==}, {==})
    case 230n:
      ({==}, {==}, {==})
    case 231n:
      ({==}, {==}, {==})
    case 232n:
      ({==}, {==}, {==})
    case 233n:
      ({==}, {==}, {==})
    case 234n:
      ({==}, {==}, {==})
    case 235n:
      ({==}, {==}, {==})
    case 236n:
      ({==}, {==}, {==})
    case 237n:
      ({==}, {==}, {==})
    case 238n:
      ({==}, {==}, {==})
    case 239n:
      ({==}, {==}, {==})
    case 240n:
      ({==}, {==}, {==})
    case 241n:
      ({==}, {==}, {==})
    case 242n:
      ({==}, {==}, {==})
    case 243n:
      ({==}, {==}, {==})
    case 244n:
      ({==}, {==}, {==})
    case 245n:
      ({==}, {==}, {==})
    case 246n:
      ({==}, {==}, {==})
    case 247n:
      ({==}, {==}, {==})
    case 248n:
      ({==}, {==}, {==})
    case 249n:
      ({==}, {==}, {==})
    case 250n:
      ({==}, {==}, {==})
    case 251n:
      ({==}, {==}, {==})
    case 252n:
      ({==}, {==}, {==})
    case 253n:
      ({==}, {==}, {==})
    case 254n:
      ({==}, {==}, {==})
    case 255n:
      ({==}, {==}, {==})
    case 256n+q:
      Empty.absurd(Byte(U32.from_nat(256n+q)), MNat.lt_zero(q)(h))

def byte_of(+c: U32) -> Byte(Bytes.b8(c)):
  +v = Bytes.b8(c)
  +hm : MNat.lt(U32.to_nat(v), 256n) = (%Equal.sym(Nat, U32.to_nat((c .&. 255 : U32)), Nat.mod(U32.to_nat(c), 256n), Field.mask_mod(c, 8, {==})) : MNat.lt(_, 256n); MNat.mod_lt(U32.to_nat(c), 255n))
  %Lemmas.u32_from_to_nat(v) : Byte(_)
  byte_table(U32.to_nat(v), hm)

def Facts(s: String) -> Type:
  match s:
    case SNil{}:
      Unit
    case SCon{Chr{c}, tail}:
      Byte(Bytes.b8(c)) & Facts(tail)

def facts(+s: String) -> Facts(s):
  match s:
    case SNil{}:
      Unit{}
    case SCon{Chr{+c}, +tail}:
      (byte_of(c), facts(tail))

# Every digit of hexs(mask(s)) is a hex digit.
def hex_ok(s: String, f: Facts(s)) -> {unhex_ok(hexs(Packed.mask(s)), True{}) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +tail}:
      (bf, ft) = f
      (l1, rest) = bf
      (l2, ev) = rest
      +v = Bytes.b8(c)
      %Equal.sym(Bool, U32.is_lt(Bytes.unnibble(nib(U32.shrn(v, 4n))), 16), True{}, l1) : {unhex_ok(hexs(Packed.mask(tail)), Bool.and(Bool.and(True{}, _), U32.is_lt(Bytes.unnibble(nib((v .&. 15 : U32))), 16))) == True{} : Bool}
      %Equal.sym(Bool, U32.is_lt(Bytes.unnibble(nib((v .&. 15 : U32))), 16), True{}, l2) : {unhex_ok(hexs(Packed.mask(tail)), Bool.and(Bool.and(True{}, True{}), _)) == True{} : Bool}
      hex_ok(tail, ft)

# Moves a bound across an equality; c stays folded.
def lt_rw(+a: Nat, +b: Nat, +c: Nat, e: {a == b : Nat}, h: MNat.lt(a, c)) -> MNat.lt(b, c):
  %e : MNat.lt(_, c)
  h

# A bound p known to be 2^32, kept folded behind a variable.
def to_pow(+x: Nat, +p: Nat, +hp: {p == Lemmas.pow2(32n) : Nat}, h: MNat.lt(x, p)) -> MNat.lt(x, Lemmas.pow2(32n)):
  %hp : MNat.lt(x, _)
  h

# Parity of an index i whose value is known.
def bit_eq(+i: U32, +k: U32, +b: Nat, +e: {Nat.mod(U32.to_nat(i), 2n) == b : Nat}) -> {U32.is_eq((i .&. 1 : U32), k) == Nat.is_eq(b, U32.to_nat(k)) : Bool}:
  Equal.trans(Bool, U32.is_eq((i .&. 1 : U32), k), Nat.is_eq(U32.to_nat((i .&. 1 : U32)), U32.to_nat(k)), Nat.is_eq(b, U32.to_nat(k)), Lemmas.u32_is_eq_nat((i .&. 1 : U32), k),
    Equal.cong(Nat, Bool, x => Nat.is_eq(x, U32.to_nat(k)), U32.to_nat((i .&. 1 : U32)), b, Equal.trans(Nat, U32.to_nat((i .&. 1 : U32)), Nat.mod(U32.to_nat(i), 2n), b, Field.mask_mod(i, 1, {==}), e)))

def mod_double(+j: Nat) -> {Nat.mod(Nat.double(j), 2n) == 0n : Nat}:
  %Equal.sym(Nat, Nat.double(j), Nat.mul(2n, j), MNat.double_eq_two_mul(j)) : {Nat.mod(_, 2n) == 0n : Nat}
  MNat.mul_mod_right(2n, j)

def mod_odd(+j: Nat) -> {Nat.mod(1n+Nat.double(j), 2n) == 1n : Nat}:
  %Equal.sym(Nat, Nat.double(j), Nat.mul(2n, j), MNat.double_eq_two_mul(j)) : {Nat.mod(1n+_, 2n) == 1n : Nat}
  MNat.add_mul_mod_self_left(1n, 2n, j)

def div_odd(+j: Nat) -> {Nat.div(1n+Nat.double(j), 2n) == j : Nat}:
  %Equal.sym(Nat, Nat.double(j), Nat.mul(2n, j), MNat.double_eq_two_mul(j)) : {Nat.div(1n+_, 2n) == j : Nat}
  MNat.add_mul_div_left(1n, j, 1n)

def div_double(+j: Nat) -> {Nat.div(Nat.double(j), 2n) == j : Nat}:
  %Equal.sym(Nat, Nat.double(j), Nat.mul(2n, j), MNat.double_eq_two_mul(j)) : {Nat.div(_, 2n) == j : Nat}
  MNat.mul_div_cancel_left(j, 1n)

# The byte string after writing y from index j.
def write_s(y: String, s: String, +j: Nat) -> String:
  match y:
    case SNil{}:
      s
    case SCon{c, r}:
      write_s(r, Ops.upd_s(s, j, c), 1n+j)

def len_upd(+s: String, +j: Nat, +c: Char) -> {String.length(Ops.upd_s(s, j, c)) == String.length(s) : Nat}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, +t}:
      match j:
        case 0n:
          {==}
        case 1n+p:
          Equal.cong(Nat, Nat, x => 1n+x, String.length(Ops.upd_s(t, p, c)), String.length(t), len_upd(t, p, c))

def take_upd_last(j: Nat, +s: String, +c: Char, h: MNat.lt(j, String.length(s))) -> {Model.take_s(1n+j, Ops.upd_s(s, j, c)) == Model.take_s(j, s) ++ SCon{c, SNil{}} : String}:
  match j:
    case 0n:
      match s:
        case SNil{}:
          Empty.absurd({Model.take_s(1n, Ops.upd_s(SNil{}, 0n, c)) == Model.take_s(0n, SNil{}) ++ SCon{c, SNil{}} : String}, MBool.false_ne_true()(h))
        case SCon{x, t}:
          {==}
    case 1n+p:
      match s:
        case SNil{}:
          Empty.absurd({Model.take_s(2n+p, Ops.upd_s(SNil{}, 1n+p, c)) == Model.take_s(1n+p, SNil{}) ++ SCon{c, SNil{}} : String}, MBool.false_ne_true()(h))
        case SCon{+x, +t}:
          Equal.cong(String, String, r => SCon{x, r}, Model.take_s(1n+p, Ops.upd_s(t, p, c)), Model.take_s(p, t) ++ SCon{c, SNil{}}, take_upd_last(p, t, c, h))

def take_write(y: String, +s: String, +j: Nat, +h: MNat.le(Nat.add(j, String.length(y)), String.length(s))) -> {Model.take_s(Nat.add(j, String.length(y)), write_s(y, s, j)) == Model.take_s(j, s) ++ y : String}:
  match y:
    case SNil{}:
      Equal.trans(String, Model.take_s(Nat.add(j, 0n), s), Model.take_s(j, s), Model.take_s(j, s) ++ SNil{}, Equal.cong(Nat, String, k => Model.take_s(k, s), Nat.add(j, 0n), j, MNat.add_zero(j)), Equal.sym(String, Model.take_s(j, s) ++ SNil{}, Model.take_s(j, s), Packed.append_nil(Model.take_s(j, s))))
    case SCon{+c, +r}:
      +lr = String.length(r)
      +u = Ops.upd_s(s, j, c)
      +h1 : MNat.le(1n+Nat.add(j, lr), String.length(s)) = (%MNat.add_succ(j, lr) : MNat.le(_, String.length(s)); h)
      +hj : MNat.lt(j, String.length(s)) = MNat.lt_of_succ_le(j, String.length(s), MNat.le_trans(1n+j, 1n+Nat.add(j, lr), String.length(s), MNat.succ_le_succ(j, Nat.add(j, lr), MNat.le_add_right(j, lr)), h1))
      +h2 : MNat.le(Nat.add(1n+j, lr), String.length(u)) = (%Equal.sym(Nat, String.length(u), String.length(s), len_upd(s, j, c)) : MNat.le(Nat.add(1n+j, lr), _); h1)
      +ih = take_write(r, u, 1n+j, h2)
      %Equal.sym(Nat, Nat.add(j, 1n+lr), 1n+Nat.add(j, lr), MNat.add_succ(j, lr)) : {Model.take_s(_, write_s(r, u, 1n+j)) == Model.take_s(j, s) ++ SCon{c, r} : String}
      Equal.trans(String, Model.take_s(1n+Nat.add(j, lr), write_s(r, u, 1n+j)), Model.take_s(1n+j, u) ++ r, Model.take_s(j, s) ++ SCon{c, r}, ih,
        Equal.trans(String, Model.take_s(1n+j, u) ++ r, (Model.take_s(j, s) ++ SCon{c, SNil{}}) ++ r, Model.take_s(j, s) ++ SCon{c, r},
          Equal.cong(String, String, x => x ++ r, Model.take_s(1n+j, u), Model.take_s(j, s) ++ SCon{c, SNil{}}, take_upd_last(j, s, c, hj)),
          Packed.append_assoc(Model.take_s(j, s), SCon{c, SNil{}}, r)))

# One byte: the even digit writes nothing, the odd one writes the byte.
def hex_step(w0: Bool, w1: Bool, +rest: String, +t: Tree.Tree<U32>, +k0: U32, +v0: U32, +k: U32, +w: U32, +i2: U32, +d2: U32, +rhs: String, e0: {w0 == False{} : Bool}, e1: {w1 == True{} : Bool}, h: {Model.bytes_of(unhex_t(rest, Packed.poke(t, k, w), i2, d2)) == rhs : String}) -> {Model.bytes_of(unhex_t(rest, poke_when(w1, poke_when(w0, t, k0, v0), k, w), i2, d2)) == rhs : String}:
  match w0:
    case True{}:
      Empty.absurd({Model.bytes_of(unhex_t(rest, poke_when(w1, poke_when(True{}, t, k0, v0), k, w), i2, d2)) == rhs : String}, MBool.false_ne_true()(Equal.sym(Bool, True{}, False{}, e0)))
    case False{}:
      match w1:
        case True{}:
          h
        case False{}:
          Empty.absurd({Model.bytes_of(unhex_t(rest, poke_when(False{}, poke_when(False{}, t, k0, v0), k, w), i2, d2)) == rhs : String}, MBool.false_ne_true()(e1))

# unhex.go over hexs(mask(y)) from i = 2j writes mask(y) from byte j.
def hex_walk(y: String, +d: Nat, +t: Tree.Tree<U32>, +i: U32, +j: Nat, +hi: U32, f: Facts(y), +eij: {U32.to_nat(i) == Nat.double(j) : Nat}, hs: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)), +hd: MNat.lt(d, 31n), +hc: MNat.le(Nat.add(j, String.length(y)), Nat.mul(Lemmas.pow2(d), 4n)), +p: Nat, +hp: {p == Lemmas.pow2(32n) : Nat}, +hw: MNat.lt(Nat.double(Nat.add(j, String.length(y))), p)) -> {Model.bytes_of(unhex_t(hexs(Packed.mask(y)), t, i, hi)) == write_s(Packed.mask(y), Model.bytes_of(t), j) : String}:
  match y:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +r}:
      (bf, fr) = f
      (l1, rest) = bf
      (l2, ev) = rest
      (sa, sb) = hs
      +v = Bytes.b8(c)
      +cap = Nat.mul(Lemmas.pow2(d), 4n)
      +lr = String.length(r)
      +d1 = Bytes.unnibble(nib(U32.shrn(v, 4n)))
      +d2 = Bytes.unnibble(nib((v .&. 15 : U32)))
      +i1 = (i + 1 : U32)
      +i2 = (i1 + 1 : U32)
      +k = (i1 >> 1n : U32)
      +w = ((d1 << 4n) .|. d2 : U32)
      +bt = Model.bytes_of(t)
      +hjr : MNat.le(1n+Nat.add(j, lr), cap) = (%MNat.add_succ(j, lr) : MNat.le(_, cap); hc)
      +hj : MNat.lt(j, cap) = MNat.lt_of_succ_le(j, cap, MNat.le_trans(1n+j, 1n+Nat.add(j, lr), cap, MNat.succ_le_succ(j, Nat.add(j, lr), MNat.le_add_right(j, lr)), hjr))
      +hw2 : MNat.lt(Nat.double(Nat.add(1n+j, lr)), p) = lt_rw(Nat.double(Nat.add(j, 1n+lr)), Nat.double(Nat.add(1n+j, lr)), p, Equal.cong(Nat, Nat, x => Nat.double(x), Nat.add(j, 1n+lr), 1n+Nat.add(j, lr), MNat.add_succ(j, lr)), hw)
      +hw1 : MNat.lt(Nat.double(1n+j), p) = MNat.lt_of_le_of_lt(Nat.double(1n+j), Nat.double(Nat.add(1n+j, lr)), p, MNat.double_le_double(1n+j, Nat.add(1n+j, lr), MNat.le_add_right(1n+j, lr)), hw2)
      +h1 : MNat.lt(1n+U32.to_nat(i), Lemmas.pow2(32n)) = to_pow(1n+U32.to_nat(i), p, hp, lt_rw(1n+Nat.double(j), 1n+U32.to_nat(i), p, Equal.cong(Nat, Nat, x => 1n+x, Nat.double(j), U32.to_nat(i), Equal.sym(Nat, U32.to_nat(i), Nat.double(j), eij)), MNat.lt_trans(1n+Nat.double(j), Nat.double(1n+j), p, MNat.lt_succ_self(1n+Nat.double(j)), hw1)))
      +e1 : {U32.to_nat(i1) == 1n+Nat.double(j) : Nat} = Equal.trans(Nat, U32.to_nat(i1), 1n+U32.to_nat(i), 1n+Nat.double(j), Packed.add_one_nat(i, h1), Equal.cong(Nat, Nat, x => 1n+x, U32.to_nat(i), Nat.double(j), eij))
      +h2 : MNat.lt(1n+U32.to_nat(i1), Lemmas.pow2(32n)) = to_pow(1n+U32.to_nat(i1), p, hp, lt_rw(Nat.double(1n+j), 1n+U32.to_nat(i1), p, Equal.cong(Nat, Nat, x => 1n+x, 1n+Nat.double(j), U32.to_nat(i1), Equal.sym(Nat, U32.to_nat(i1), 1n+Nat.double(j), e1)), hw1))
      +e2 : {U32.to_nat(i2) == Nat.double(1n+j) : Nat} = Equal.trans(Nat, U32.to_nat(i2), 1n+U32.to_nat(i1), Nat.double(1n+j), Packed.add_one_nat(i1, h2), Equal.cong(Nat, Nat, x => 1n+x, U32.to_nat(i1), 1n+Nat.double(j), e1))
      +p0 = bit_eq(i, 1, 0n, Equal.trans(Nat, Nat.mod(U32.to_nat(i), 2n), Nat.mod(Nat.double(j), 2n), 0n, Equal.cong(Nat, Nat, x => Nat.mod(x, 2n), U32.to_nat(i), Nat.double(j), eij), mod_double(j)))
      +p1 = bit_eq(i1, 1, 1n, Equal.trans(Nat, Nat.mod(U32.to_nat(i1), 2n), Nat.mod(1n+Nat.double(j), 2n), 1n, Equal.cong(Nat, Nat, x => Nat.mod(x, 2n), U32.to_nat(i1), 1n+Nat.double(j), e1), mod_odd(j)))
      +ek : {U32.to_nat(k) == j : Nat} = Equal.trans(Nat, U32.to_nat(k), Nat.div(U32.to_nat(i1), 2n), j, Field.shrn_nat(i1, 1n), Equal.trans(Nat, Nat.div(U32.to_nat(i1), 2n), Nat.div(1n+Nat.double(j), 2n), j, Equal.cong(Nat, Nat, x => Nat.div(x, 2n), U32.to_nat(i1), 1n+Nat.double(j), e1), div_odd(j)))
      +hk : MNat.lt(U32.to_nat(k), cap) = (%Equal.sym(Nat, U32.to_nat(k), j, ek) : MNat.lt(_, cap); hj)
      +pb = Ops.poke_bytes(d, t, k, w, Model.triple(d, t, sa), hd, hk)
      +eu : {Ops.upd_s(bt, U32.to_nat(k), Chr{Bytes.b8(w)}) == Ops.upd_s(bt, j, Chr{v}) : String} = (
        %Equal.sym(Nat, U32.to_nat(k), j, ek) : {Ops.upd_s(bt, _, Chr{Bytes.b8(w)}) == Ops.upd_s(bt, j, Chr{v}) : String}
        %Equal.sym(U32, Bytes.b8(w), v, ev) : {Ops.upd_s(bt, j, Chr{_}) == Ops.upd_s(bt, j, Chr{v}) : String}
        {==})
      +ih = hex_walk(r, d, Packed.poke(t, k, w), i2, 1n+j, d2, fr, e2, Bound.shape_copy(d, Packed.as_bits(Packed.poke(t, k, w)), Ops.set_shape(True{}, d, t, k, w, sb)), hd, hjr, p, hp, hw2)
      +tail : {Model.bytes_of(unhex_t(hexs(Packed.mask(r)), Packed.poke(t, k, w), i2, d2)) == write_s(Packed.mask(r), Ops.upd_s(bt, j, Chr{v}), 1n+j) : String} = Equal.trans(String, Model.bytes_of(unhex_t(hexs(Packed.mask(r)), Packed.poke(t, k, w), i2, d2)), write_s(Packed.mask(r), Model.bytes_of(Packed.poke(t, k, w)), 1n+j), write_s(Packed.mask(r), Ops.upd_s(bt, j, Chr{v}), 1n+j), ih,
        Equal.cong(String, String, x => write_s(Packed.mask(r), x, 1n+j), Model.bytes_of(Packed.poke(t, k, w)), Ops.upd_s(bt, j, Chr{v}), Equal.trans(String, Model.bytes_of(Packed.poke(t, k, w)), Ops.upd_s(bt, U32.to_nat(k), Chr{Bytes.b8(w)}), Ops.upd_s(bt, j, Chr{v}), pb, eu)))
      hex_step(U32.is_eq((i .&. 1 : U32), 1), U32.is_eq((i1 .&. 1 : U32), 1), hexs(Packed.mask(r)), t, (i >> 1n : U32), ((hi << 4n) .|. d1 : U32), k, w, i2, d2, write_s(Packed.mask(r), Ops.upd_s(bt, j, Chr{v}), 1n+j), p0, p1, tail)

def roundtrip.tree(+len: U32, +t: Tree.Tree<U32>, +h: Put.Canon(len, t), +limit: Nat, +hn2: MNat.lt(Nat.add(Nat.mul(U32.to_nat(len), 2n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.from_hex(Bytes.to_hex(Bytes.Bytes{len, Tree.reify(U32, t)})) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}:
  +ln = U32.to_nat(len)
  +d = Bytes.depth(Bytes.words(len))
  +cap = Nat.mul(Lemmas.pow2(d), 4n)
  +e2 : {Nat.mul(ln, 2n) == Nat.double(ln) : Nat} = Equal.trans(Nat, Nat.mul(ln, 2n), Nat.add(ln, ln), Nat.double(ln), MNat.mul_two(ln), MNat.double_eq_add_sym(ln))
  +hle : MNat.le(ln, Nat.mul(ln, 2n)) = (%Equal.sym(Nat, Nat.mul(ln, 2n), Nat.add(ln, ln), MNat.mul_two(ln)) : MNat.le(ln, _); MNat.le_add_right(ln, ln))
  +hn : MNat.lt(Nat.add(ln, 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(ln, 3n), Nat.add(Nat.mul(ln, 2n), 3n), limit, MNat.add_le_add_right(ln, Nat.mul(ln, 2n), 3n, hle), hn2)
  +hw : MNat.lt(Nat.mul(ln, 2n), Lemmas.pow2(32n)) = MNat.lt_of_le_of_lt(Nat.mul(ln, 2n), Nat.add(Nat.mul(ln, 2n), 3n), Lemmas.pow2(32n), MNat.le_add_right(Nat.mul(ln, 2n), 3n), MNat.lt_of_lt_of_le(Nat.add(Nat.mul(ln, 2n), 3n), limit, Lemmas.pow2(32n), hn2, hu))
  +hc = Model.and_right(U32.is_le(len, 4294967292), Bytes.canonical.go(d, Tree.reify(U32, t), len), h)
  +hd = Reverse.depth_of(len, limit, hn, hu)
  +hcap = Reverse.cap_of(len, limit, hn, hu)
  +hN : MNat.lt(ln, Lemmas.pow2(32n)) = MNat.lt_of_le_of_lt(ln, Nat.mul(ln, 2n), Lemmas.pow2(32n), hle, hw)
  +x = Packed.to_string(len, t)
  +bt = Model.bytes_of(t)
  +ex : {x == Model.take_s(ln, bt) : String} = Reverse.to_string_take(d, t, len, Reverse.shape_of_canon(d, t, len, hc), hd, hcap, hN)
  +hlen : MNat.le(ln, String.length(bt)) = (%Equal.sym(Nat, String.length(bt), cap, Model.len_bytes(d, t, Reverse.shape_of_canon(d, t, len, hc))) : MNat.le(ln, _); hcap)
  +exl : {String.length(x) == ln : Nat} = Equal.trans(Nat, String.length(x), String.length(Model.take_s(ln, bt)), ln, Equal.cong(String, Nat, z => String.length(z), x, Model.take_s(ln, bt), ex), Model.length_take(ln, bt, hlen))
  +exm : {Packed.mask(x) == x : String} = Equal.trans(String, Packed.mask(x), Packed.mask(Model.take_s(ln, bt)), x, Equal.cong(String, String, z => Packed.mask(z), x, Model.take_s(ln, bt), ex),
    Equal.trans(String, Packed.mask(Model.take_s(ln, bt)), Model.take_s(ln, bt), x, Reverse.masked_prefix(ln, t), Equal.sym(String, x, Model.take_s(ln, bt), ex)))
  +lm : {String.length(Packed.mask(x)) == ln : Nat} = Equal.trans(Nat, String.length(Packed.mask(x)), String.length(x), ln, Packed.mask_length(x), exl)
  +s = hexs(Packed.mask(x))
  +es : {String.length(s) == Nat.double(ln) : Nat} = Equal.trans(Nat, String.length(s), Nat.double(String.length(Packed.mask(x))), Nat.double(ln), len_hexs(Packed.mask(x)), Equal.cong(Nat, Nat, z => Nat.double(z), String.length(Packed.mask(x)), ln, lm))
  +esm : {String.length(s) == Nat.mul(ln, 2n) : Nat} = Equal.trans(Nat, String.length(s), Nat.double(ln), Nat.mul(ln, 2n), es, Equal.sym(Nat, Nat.mul(ln, 2n), Nat.double(ln), e2))
  +hns : MNat.lt(Nat.add(String.length(s), 3n), limit) = (%Equal.sym(Nat, String.length(s), Nat.mul(ln, 2n), esm) : MNat.lt(Nat.add(_, 3n), limit); hn2)
  +n = Bytes.count(s, 0)
  +en : {U32.to_nat(n) == Nat.double(ln) : Nat} = Equal.trans(Nat, U32.to_nat(n), String.length(s), Nat.double(ln), Packed.canonical_length(s, limit, hns, hu), es)
  +pe : {U32.is_eq((n .&. 1 : U32), 0) == True{} : Bool} = bit_eq(n, 0, 0n, Equal.trans(Nat, Nat.mod(U32.to_nat(n), 2n), Nat.mod(Nat.double(ln), 2n), 0n, Equal.cong(Nat, Nat, z => Nat.mod(z, 2n), U32.to_nat(n), Nat.double(ln), en), mod_double(ln)))
  +ehalf : {(n >> 1n : U32) == len : U32} = Lemmas.u32_to_nat_inj((n >> 1n : U32), len, Equal.trans(Nat, U32.to_nat((n >> 1n : U32)), Nat.div(U32.to_nat(n), 2n), ln, Field.shrn_nat(n, 1n),
    Equal.trans(Nat, Nat.div(U32.to_nat(n), 2n), Nat.div(Nat.double(ln), 2n), ln, Equal.cong(Nat, Nat, z => Nat.div(z, 2n), U32.to_nat(n), Nat.double(ln), en), div_double(ln))))
  +t2 = unhex_t(s, Packed.alloc(len), 0, 0)
  +hb : MNat.le(Nat.add(U32.to_nat(0), String.length(s)), Nat.mul(ln, 2n)) = (%esm : MNat.le(String.length(s), _); MNat.le_refl(String.length(s)))
  +h2 : Put.Canon(len, t2) = unhex_canon(s, len, Packed.alloc(len), 0, 0, Put.alloc_canon(len, limit, hn, hu), hb, hw, limit, hn, hu)
  +hc2 = Model.and_right(U32.is_le(len, 4294967292), Bytes.canonical.go(d, Tree.reify(U32, t2), len), h2)
  +hcw : MNat.le(Nat.add(0n, String.length(x)), cap) = (%Equal.sym(Nat, String.length(x), ln, exl) : MNat.le(_, cap); hcap)
  +hww : MNat.lt(Nat.double(Nat.add(0n, String.length(x))), Lemmas.pow2(32n)) = lt_rw(Nat.mul(ln, 2n), Nat.double(Nat.add(0n, String.length(x))), Lemmas.pow2(32n), Equal.trans(Nat, Nat.mul(ln, 2n), Nat.double(ln), Nat.double(Nat.add(0n, String.length(x))), e2, Equal.cong(Nat, Nat, z => Nat.double(z), ln, String.length(x), Equal.sym(Nat, String.length(x), ln, exl))), hw)
  +walk : {Model.bytes_of(t2) == write_s(Packed.mask(x), Model.bytes_of(Packed.alloc(len)), 0n) : String} = hex_walk(x, d, Packed.alloc(len), 0, 0n, 0, facts(x), {==}, Bound.shape_copy(d, Packed.as_bits(Packed.alloc(len)), Packed.fresh_shape(d)), hd, hcw, Lemmas.pow2(32n), {==}, hww)
  +ba = Model.bytes_of(Packed.alloc(len))
  +hlw : MNat.le(Nat.add(0n, String.length(Packed.mask(x))), String.length(ba)) = (%Equal.sym(Nat, String.length(Packed.mask(x)), ln, lm) : MNat.le(_, String.length(ba)); %Equal.sym(Nat, String.length(ba), cap, Model.len_bytes(d, Packed.alloc(len), Packed.fresh_shape(d))) : MNat.le(ln, _); hcap)
  +tw = take_write(Packed.mask(x), ba, 0n, hlw)
  +estr : {Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t2)}) == Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}) : String} = Equal.trans(String, Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t2)}), Model.take_s(ln, Model.bytes_of(t2)), Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}),
    Ops.str_tree(len, t2, Reverse.shape_of_canon(d, t2, len, hc2), limit, hn, hu),
    Equal.trans(String, Model.take_s(ln, Model.bytes_of(t2)), Model.take_s(ln, write_s(Packed.mask(x), ba, 0n)), Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}),
      Equal.cong(String, String, z => Model.take_s(ln, z), Model.bytes_of(t2), write_s(Packed.mask(x), ba, 0n), walk),
      Equal.trans(String, Model.take_s(ln, write_s(Packed.mask(x), ba, 0n)), Model.take_s(String.length(Packed.mask(x)), write_s(Packed.mask(x), ba, 0n)), Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}),
        Equal.cong(Nat, String, z => Model.take_s(z, write_s(Packed.mask(x), ba, 0n)), ln, String.length(Packed.mask(x)), Equal.sym(Nat, String.length(Packed.mask(x)), ln, lm)),
        Equal.trans(String, Model.take_s(String.length(Packed.mask(x)), write_s(Packed.mask(x), ba, 0n)), Packed.mask(x), Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), tw,
          Equal.trans(String, Packed.mask(x), x, Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), exm, Equal.sym(String, Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), x, Packed.to_bridge(len, t)))))))
  +ext = Reverse.bytes_ext(len, Tree.reify(U32, t2), len, Tree.reify(U32, t), h2, h, limit, hn, hn, hu, estr)
  %Equal.sym(String, Bytes.to_hex(Bytes.Bytes{len, Tree.reify(U32, t)}), hexs(x), to_hex_model(len, t)) : {Bytes.from_hex(_) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  %exm : {Bytes.from_hex(hexs(_)) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Bool, U32.is_eq((n .&. 1 : U32), 0), True{}, pe) : {Bytes.unhex.if(_, s, n) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(U32, (n >> 1n : U32), len, ehalf) : {Bytes.decoded(_, Bytes.unhex.go(s, Bytes.alloc(_), 0, 0, True{})) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  %Packed.fresh_bridge(d) : {Bytes.decoded(len, Bytes.unhex.go(s, _, 0, 0, True{})) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Array<U32> & Bool, Bytes.unhex.go(s, Tree.reify(U32, Packed.alloc(len)), 0, 0, True{}), (Tree.reify(U32, t2), unhex_ok(s, True{})), unhex_bridge(s, Packed.alloc(len), 0, 0, True{})) : {Bytes.decoded(len, _) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Bool, unhex_ok(s, True{}), True{}, hex_ok(x, facts(x))) : {Bytes.decoded(len, (Tree.reify(U32, t2), _)) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  Equal.cong(Bytes.Bytes, Maybe<&1, Bytes.Bytes>, b => Some{b}, Bytes.Bytes{len, Tree.reify(U32, t2)}, Bytes.Bytes{len, Tree.reify(U32, t)}, ext)

def hex_roundtrip.snapshot(+len: U32, -a: Array<U32>, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.mul(U32.to_nat(len), 2n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: Tree.Snapshot(U32, a)) -> {Bytes.from_hex(Bytes.to_hex(Bytes.Bytes{len, a})) == Some{Bytes.Bytes{len, a}} : Maybe<&1, Bytes.Bytes>}:
  match snap:
    case Tuple{+t, Tuple{+et, u}}:
      +ht : Put.Canon(len, t) = (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, et) : {Bytes.canonical(Bytes.Bytes{len, _}) == True{} : Bool}; h)
      +proof = roundtrip.tree(len, t, ht, limit, hn, hu)
      %et : {Bytes.from_hex(Bytes.to_hex(Bytes.Bytes{len, _})) == Some{Bytes.Bytes{len, _}} : Maybe<&1, Bytes.Bytes>}
      proof

# from_hex(to_hex(b)) == Some{b} for every canonical b whose hex length fits a U32.
def hex_roundtrip(+len: U32, a: Array<U32>, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.mul(U32.to_nat(len), 2n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.from_hex(Bytes.to_hex(Bytes.Bytes{len, a})) == Some{Bytes.Bytes{len, a}} : Maybe<&1, Bytes.Bytes>}:
  hex_roundtrip.snapshot(len, a, h, limit, hn, hu, Tree.snapshot(U32, a))
