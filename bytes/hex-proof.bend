# from_hex makes canonical buffers, and from_hex(to_hex(b)) == Some{b} for canonical b.
import Base
import ./buffer-model.bend as Buffer
import ./bytes.bend as Bytes
import ./append-proof.bend as Packed
import ./put-proof.bend as Put
import ./canonical-model.bend as Model
import ./ops-proof.bend as Ops
import ./reverse-proof.bend as Reverse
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

def decoded_canon(ok: Bool, +len: U32, +t: Tree.Tree<U32>, +h: Put.Canon(len, t)) -> {dc(Bytes.decoded(len, (Tree.reify(U32, t), ok))) == True{} : Bool}:
  match ok:
    case True{}:
      h
    case False{}:
      {==}

def to_pow(+x: Nat, +p: Nat, +hp: {p == Lemmas.pow2(32n) : Nat}, h: MNat.lt(x, p)) -> MNat.lt(x, Lemmas.pow2(32n)):
  %hp : MNat.lt(x, _)
  h

def lt_rw(+a: Nat, +b: Nat, +c: Nat, e: {a == b : Nat}, h: MNat.lt(a, c)) -> MNat.lt(b, c):
  %e : MNat.lt(_, c)
  h

# Each pair is an append of a singleton. The runtime writes it directly.
def one(+v: U32) -> Tree.Tree<U32>:
  Packed.poke(Packed.alloc(1), 0, v)

def next(+i: U32, +a: Tree.Tree<U32>, +v: U32) -> Tree.Tree<U32>:
  Packed.append(i, a, 1, one(v))

def add_zero.of(+i: U32, +j: U32, +e: {Nat.add(U32.to_nat(i), U32.to_nat(j)) == U32.to_nat(i) : Nat}) -> {(i + j : U32) == i : U32}:
  +x = U32.to_nat(i)
  +y = Nat.add(x, U32.to_nat(j))
  +h = lt_rw(x, y, Lemmas.pow2(32n), Equal.sym(Nat, y, x, e), Lemmas.u32_to_nat_lt(i))
  Lemmas.u32_to_nat_inj((i + j : U32), i, Equal.trans(Nat, U32.to_nat((i + j : U32)), y, x, Lemmas.u32_add_nat(i, j, h), e))

def add_zero(+i: U32) -> {(i + 0 : U32) == i : U32}:
  add_zero.of(i, 0, MNat.add_zero(U32.to_nat(i)))

def copy_one(aligned: Bool, +i: U32, +a: Tree.Tree<U32>, +v: U32) -> {Packed.copy.dst(aligned, 1, one(v), a, 0, i) == Packed.poke(a, i, Bytes.b8(v)) : Tree.Tree<U32>}:
  match aligned:
    case False{}:
      Equal.cong(U32, Tree.Tree<U32>, x => Packed.poke(a, i, x), Packed.peek(one(v), 0), Bytes.b8(v), Packed.poke_same(Packed.alloc(1), 0, v))
    case True{}:
      %add_zero(i) : {Packed.poke(a, (i + 0 : U32), Packed.peek(one(v), 0)) == Packed.poke(a, _, Bytes.b8(v)) : Tree.Tree<U32>}
      Equal.cong(U32, Tree.Tree<U32>, x => Packed.poke(a, (i + 0 : U32), x), Packed.peek(one(v), 0), Bytes.b8(v), Packed.poke_same(Packed.alloc(1), 0, v))

def cap(+i: U32) -> U32:
  U32.shln(1, Bytes.depth(Bytes.words(i)))

def cap_step(fits: Bool, +i: U32, +n: U32, +limit: Nat, +hi: MNat.lt(Nat.add(U32.to_nat(i), 3n), limit), +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), +hle: MNat.le(U32.to_nat(i), U32.to_nat(n)), +e: {Bytes.room(i, n) == fits : Bool}) -> {Bytes.unhex.cap(fits, cap(i), n) == cap(n) : U32}:
  match fits:
    case True{}:
      %Buffer.depth_room(i, n, limit, hi, hn, hu, hle, e) : {U32.shln(1, _) == cap(n) : U32}
      {==}
    case False{}:
      {==}

def run(+s: String, +i: U32, +a: Tree.Tree<U32>, +ok: Bool) -> Maybe<&1, Bytes.Bytes>:
  Bytes.unhex.go(s, Tree.reify(U32, a), i, cap(i), ok)

def val(+c: U32, +d: U32) -> U32:
  ((Bytes.unnibble(c) << 4n) .|. Bytes.unnibble(d) : U32)

def valid(+c: U32, +d: U32, +ok: Bool) -> Bool:
  Bool.and(Bool.and(ok, U32.is_lt(Bytes.unnibble(c), 16)), U32.is_lt(Bytes.unnibble(d), 16))

def room1(+i: U32, +limit: Nat) -> Data:
  MNat.lt(1n+Nat.add(U32.to_nat(i), 3n), limit)

def inc(+i: U32, +limit: Nat, +h: room1(i, limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {U32.to_nat((i + 1 : U32)) == 1n+U32.to_nat(i) : Nat}:
  +x = U32.to_nat(i)
  Packed.add_one_nat(i, MNat.lt_of_lt_of_le(1n+x, limit, Lemmas.pow2(32n), MNat.lt_of_le_of_lt(1n+x, 1n+Nat.add(x, 3n), limit, MNat.succ_le_succ(x, Nat.add(x, 3n), MNat.le_add_right(x, 3n)), h), hu))

def step(+s: String, +c: U32, +d: U32, +i: U32, +a: Tree.Tree<U32>, +ok: Bool, +limit: Nat, +h: room1(i, limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {run(SCon{Chr{c}, SCon{Chr{d}, s}}, i, a, ok) == run(s, (i + 1 : U32), next(i, a, val(c, d)), valid(c, d, ok)) : Maybe<&1, Bytes.Bytes>}:
  +n = (i + 1 : U32)
  +x = U32.to_nat(i)
  +v = val(c, d)
  +o = valid(c, d, ok)
  +en = inc(i, limit, h, hu)
  +le : MNat.le(x, U32.to_nat(n)) = (%Equal.sym(Nat, U32.to_nat(n), 1n+x, en) : MNat.le(x, _); MNat.le_of_lt(x, 1n+x, MNat.lt_succ_self(x)))
  +hn : MNat.lt(Nat.add(U32.to_nat(n), 3n), limit) = (%Equal.sym(Nat, U32.to_nat(n), 1n+x, en) : MNat.lt(Nat.add(_, 3n), limit); h)
  +hi = MNat.lt_of_le_of_lt(Nat.add(x, 3n), Nat.add(U32.to_nat(n), 3n), limit, MNat.add_le_add_right(x, U32.to_nat(n), 3n, le), hn)
  +g = Packed.grow(i, a, n)
  %cap_step(Bytes.room(i, n), i, n, limit, hi, hn, hu, le, {==}) : {Bytes.unhex.go(s, Bytes.poke(Bytes.grow(i, Tree.reify(U32, a), n), i, Bytes.b8(v)), n, Bytes.unhex.cap(Bytes.room(i, n), cap(i), n), o) == Bytes.unhex.go(s, Tree.reify(U32, next(i, a, v)), n, _, o) : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Tree.Tree<U32>, next(i, a, v), Packed.poke(g, i, Bytes.b8(v)), copy_one(U32.is_eq((i .&. 3 : U32), 0), i, g, v)) : {Bytes.unhex.go(s, Bytes.poke(Bytes.grow(i, Tree.reify(U32, a), n), i, Bytes.b8(v)), n, Bytes.unhex.cap(Bytes.room(i, n), cap(i), n), o) == Bytes.unhex.go(s, Tree.reify(U32, _), n, Bytes.unhex.cap(Bytes.room(i, n), cap(i), n), o) : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Array<U32>, Bytes.grow(i, Tree.reify(U32, a), n), Tree.reify(U32, g), Packed.grow_bridge(i, a, n)) : {Bytes.unhex.go(s, Bytes.poke(_, i, Bytes.b8(v)), n, Bytes.unhex.cap(Bytes.room(i, n), cap(i), n), o) == Bytes.unhex.go(s, Tree.reify(U32, Packed.poke(g, i, Bytes.b8(v))), n, Bytes.unhex.cap(Bytes.room(i, n), cap(i), n), o) : Maybe<&1, Bytes.Bytes>}
  Equal.cong(Array<U32>, Maybe<&1, Bytes.Bytes>, buf => Bytes.unhex.go(s, buf, n, Bytes.unhex.cap(Bytes.room(i, n), cap(i), n), o), Bytes.poke(Tree.reify(U32, g), i, Bytes.b8(v)), Tree.reify(U32, Packed.poke(g, i, Bytes.b8(v))), Packed.poke_bridge(g, i, Bytes.b8(v)))

def text(+i: U32, +a: Tree.Tree<U32>) -> String:
  Bytes.to_string(Bytes.Bytes{i, Tree.reify(U32, a)})

def append_one(+i: U32, +a: Tree.Tree<U32>, +v: U32, +ha: Put.Canon(i, a), +limit: Nat, +h: room1(i, limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {text((i + 1 : U32), next(i, a, v)) == text(i, a) ++ text(1, one(v)) : String} & Put.Canon((i + 1 : U32), next(i, a, v)):
  +x = U32.to_nat(i)
  +h4 = MNat.lt_of_le_of_lt(4n, 1n+Nat.add(x, 3n), limit, MNat.succ_le_succ(3n, Nat.add(x, 3n), MNat.le_add_left(3n, x)), h)
  +hb = Put.poke_canon(1, Packed.alloc(1), 0, v, Put.alloc_canon(1, limit, h4, hu), {==}, limit, h4, hu)
  +hn : MNat.lt(Nat.add(Nat.add(x, 1n), 3n), limit) = (%MNat.add_comm(1n, x) : MNat.lt(Nat.add(_, 3n), limit); h)
  Buffer.append_tree(i, a, 1, one(v), ha, hb, limit, hn, hu)

def next_canon(+i: U32, +a: Tree.Tree<U32>, +v: U32, +ha: Put.Canon(i, a), +limit: Nat, +h: room1(i, limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> Put.Canon((i + 1 : U32), next(i, a, v)):
  Ops.snd({text((i + 1 : U32), next(i, a, v)) == text(i, a) ++ text(1, one(v)) : String}, Put.Canon((i + 1 : U32), next(i, a, v)), append_one(i, a, v, ha, limit, h, hu))

def tail_bound(+m: Nat, +i: U32, +limit: Nat, +h: room1(i, limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), +end: MNat.lt(1n+Nat.add(m, Nat.add(U32.to_nat(i), 3n)), limit)) -> MNat.lt(Nat.add(m, Nat.add(U32.to_nat((i + 1 : U32)), 3n)), limit):
  +x = U32.to_nat(i)
  %Equal.sym(Nat, U32.to_nat((i + 1 : U32)), 1n+x, inc(i, limit, h, hu)) : MNat.lt(Nat.add(m, Nat.add(_, 3n)), limit)
  %Equal.sym(Nat, Nat.add(m, 1n+Nat.add(x, 3n)), 1n+Nat.add(m, Nat.add(x, 3n)), MNat.add_succ(m, Nat.add(x, 3n))) : MNat.lt(_, limit)
  end

def room_at(+m: Nat, +i: U32, +limit: Nat, +end: MNat.lt(1n+Nat.add(m, Nat.add(U32.to_nat(i), 3n)), limit)) -> room1(i, limit):
  +x = Nat.add(U32.to_nat(i), 3n)
  MNat.lt_of_le_of_lt(1n+x, 1n+Nat.add(m, x), limit, MNat.succ_le_succ(x, Nat.add(m, x), MNat.le_add_left(x, m)), end)

def unhex_canon(+s: String, +i: U32, +a: Tree.Tree<U32>, +ok: Bool, +ha: Put.Canon(i, a), +limit: Nat, +hn: MNat.lt(Nat.add(String.length(s), Nat.add(U32.to_nat(i), 3n)), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {dc(run(s, i, a, ok)) == True{} : Bool}:
  match s:
    case SNil{}:
      decoded_canon(ok, i, a, ha)
    case SCon{Chr{c}, SNil{}}:
      {==}
    case SCon{Chr{+c}, SCon{Chr{+d}, +t}}:
      +m = String.length(t)
      +x = Nat.add(m, Nat.add(U32.to_nat(i), 3n))
      +end = MNat.lt_of_le_of_lt(1n+x, 2n+x, limit, MNat.le_of_lt(1n+x, 2n+x, MNat.lt_succ_self(1n+x)), hn)
      +h = room_at(m, i, limit, end)
      %Equal.sym(Maybe<&1, Bytes.Bytes>, run(s, i, a, ok), run(t, (i + 1 : U32), next(i, a, val(c, d)), valid(c, d, ok)), step(t, c, d, i, a, ok, limit, h, hu)) : {dc(_) == True{} : Bool}
      unhex_canon(t, (i + 1 : U32), next(i, a, val(c, d)), valid(c, d, ok), next_canon(i, a, val(c, d), ha, limit, h, hu), limit, tail_bound(m, i, limit, h, hu, end), hu)

# from_hex answers None or a canonical buffer.
def canonical_from_hex(+s: String, +limit: Nat, +hn: MNat.lt(Nat.add(String.length(s), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {dc(Bytes.from_hex(s)) == True{} : Bool}:
  +h = MNat.lt_of_le_of_lt(3n, Nat.add(String.length(s), 3n), limit, MNat.le_add_left(3n, String.length(s)), hn)
  unhex_canon(s, 0, Packed.alloc(0), True{}, Put.alloc_canon(0, limit, h, hu), limit, hn, hu)

# The hex digits of each byte, two per byte, as to_hex writes them.
def hexs(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{Chr{+c}, tail}:
      SCon{Bytes.nibble(U32.shrn(c, 4n)), SCon{Bytes.nibble((c .&. 15 : U32)), hexs(tail)}}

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

# Writing the recovered byte extends the decoded prefix by exactly that byte.
def one_text(+v: U32) -> {text(1, one(v)) == SCon{Chr{Bytes.b8(v)}, SNil{}} : String}:
  %Equal.sym(String, text(1, one(v)), Packed.to_string(1, one(v)), Packed.to_bridge(1, one(v))) : {_ == SCon{Chr{Bytes.b8(v)}, SNil{}} : String}
  Equal.cong(U32, String, x => SCon{Chr{x}, SNil{}}, Packed.peek(one(v), 0), Bytes.b8(v), Packed.poke_same(Packed.alloc(1), 0, v))

def extend(+i: U32, +a: Tree.Tree<U32>, +v: U32, +ha: Put.Canon(i, a), +limit: Nat, +h: room1(i, limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), +b: U32, +e: {Bytes.b8(v) == b : U32}, +s: String) -> {text((i + 1 : U32), next(i, a, v)) ++ s == text(i, a) ++ SCon{Chr{b}, s} : String}:
  +x = text(i, a)
  +y = text(1, one(v))
  +z = text((i + 1 : U32), next(i, a, v))
  +ez = Ops.fst({z == x ++ y : String}, Put.Canon((i + 1 : U32), next(i, a, v)), append_one(i, a, v, ha, limit, h, hu))
  %Equal.sym(String, z, x ++ y, ez) : {_ ++ s == x ++ SCon{Chr{b}, s} : String}
  %Equal.sym(String, y, SCon{Chr{Bytes.b8(v)}, SNil{}}, one_text(v)) : {(x ++ _) ++ s == x ++ SCon{Chr{b}, s} : String}
  %e : {(x ++ SCon{Chr{Bytes.b8(v)}, SNil{}}) ++ s == x ++ SCon{Chr{_}, s} : String}
  Packed.append_assoc(x, SCon{Chr{Bytes.b8(v)}, SNil{}}, s)

def hex_walk(+s: String, f: Facts(s), +i: U32, +a: Tree.Tree<U32>, +ha: Put.Canon(i, a), +len: U32, +t: Tree.Tree<U32>, +ht: Put.Canon(len, t), +limit: Nat, +hn: MNat.lt(Nat.add(String.length(s), Nat.add(U32.to_nat(i), 3n)), limit), +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), +eq: {text(i, a) ++ Packed.mask(s) == text(len, t) : String}) -> {run(hexs(Packed.mask(s)), i, a, True{}) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}:
  match s:
    case SNil{}:
      +et = Equal.trans(String, text(i, a), text(i, a) ++ SNil{}, text(len, t), Equal.sym(String, text(i, a) ++ SNil{}, text(i, a), Packed.append_nil(text(i, a))), eq)
      +ext = Reverse.bytes_ext(i, Tree.reify(U32, a), len, Tree.reify(U32, t), ha, ht, limit, hn, hl, hu, et)
      Equal.cong(Bytes.Bytes, Maybe<&1, Bytes.Bytes>, b => Some{b}, Bytes.Bytes{i, Tree.reify(U32, a)}, Bytes.Bytes{len, Tree.reify(U32, t)}, ext)
    case SCon{Chr{+c}, +tail}:
      (bf, ft) = f
      (l1, rest) = bf
      (l2, ev) = rest
      +b = Bytes.b8(c)
      +u = nib(U32.shrn(b, 4n))
      +w = nib((b .&. 15 : U32))
      +v = val(u, w)
      +h = room_at(String.length(tail), i, limit, hn)
      +a2 = next(i, a, v)
      +j = (i + 1 : U32)
      +xs = Packed.mask(tail)
      +eh = Equal.trans(String, text(j, a2) ++ xs, text(i, a) ++ SCon{Chr{b}, xs}, text(len, t), extend(i, a, v, ha, limit, h, hu, b, ev, xs), eq)
      %Equal.sym(Maybe<&1, Bytes.Bytes>, run(hexs(Packed.mask(s)), i, a, True{}), run(hexs(xs), j, a2, valid(u, w, True{})), step(hexs(xs), u, w, i, a, True{}, limit, h, hu)) : {_ == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
      %Equal.sym(Bool, U32.is_lt(Bytes.unnibble(u), 16), True{}, l1) : {run(hexs(xs), j, a2, Bool.and(Bool.and(True{}, _), U32.is_lt(Bytes.unnibble(w), 16))) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
      %Equal.sym(Bool, U32.is_lt(Bytes.unnibble(w), 16), True{}, l2) : {run(hexs(xs), j, a2, Bool.and(True{}, _)) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
      hex_walk(tail, ft, j, a2, next_canon(i, a, v, ha, limit, h, hu), len, t, ht, limit, tail_bound(String.length(tail), i, limit, h, hu, hn), hl, hu, eh)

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
  +h0 = MNat.lt_of_le_of_lt(3n, Nat.add(ln, 3n), limit, MNat.le_add_left(3n, ln), hn)
  +hx : MNat.lt(Nat.add(String.length(x), 3n), limit) = (%Equal.sym(Nat, String.length(x), ln, exl) : MNat.lt(Nat.add(_, 3n), limit); hn)
  +eq = Equal.trans(String, Packed.mask(x), x, text(len, t), exm, Equal.sym(String, text(len, t), x, Packed.to_bridge(len, t)))
  %Equal.sym(String, Bytes.to_hex(Bytes.Bytes{len, Tree.reify(U32, t)}), hexs(x), to_hex_model(len, t)) : {Bytes.from_hex(_) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  %exm : {Bytes.from_hex(hexs(_)) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  hex_walk(x, facts(x), 0, Packed.alloc(0), Put.alloc_canon(0, limit, h0, hu), len, t, h, limit, hx, hn, hu, eq)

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
