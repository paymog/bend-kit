# put and put64 keep canonical buffers canonical: every poke they make lands below len.
import Base
import ./bytes.bend as Bytes
import ./append-proof.bend as Packed
import ./ops-proof.bend as Ops
import ./canonical-proof.bend as Canonical
import ./reverse-proof.bend as Reverse
import ./roundtrip-proof.bend as Roundtrip
import ../lemmas/array.bend as Tree
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def Canon(+len: U32, +t: Tree.Tree<U32>) -> Data:
  {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}

# put.go on the tree model.
def put.go(n: Nat, +t: Tree.Tree<U32>, +j: U32, +up: Bool, +v: U32) -> Tree.Tree<U32>:
  match n:
    case 0n:
      t
    case 1n++p:
      put.go(p, Packed.poke(t, j, v), Bytes.step(up, j), up, U32.shrn(v, 8n))

def put.go_bridge(n: Nat, +t: Tree.Tree<U32>, +j: U32, +up: Bool, +v: U32) -> {Bytes.put.go(n, Tree.reify(U32, t), j, up, v) == Tree.reify(U32, put.go(n, t, j, up, v)) : Array<U32>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Array<U32>, Bytes.poke(Tree.reify(U32, t), j, v), Tree.reify(U32, Packed.poke(t, j, v)), Packed.poke_bridge(t, j, v)) : {Bytes.put.go(p, _, Bytes.step(up, j), up, U32.shrn(v, 8n)) == Tree.reify(U32, put.go(p, Packed.poke(t, j, v), Bytes.step(up, j), up, U32.shrn(v, 8n))) : Array<U32>}
      put.go_bridge(p, Packed.poke(t, j, v), Bytes.step(up, j), up, U32.shrn(v, 8n))

def put_t(ok: Bool, +t: Tree.Tree<U32>, +i: U32, +n: U32, +be: Bool, +v: U32) -> Tree.Tree<U32>:
  match ok:
    case True{}:
      put.go(U32.to_nat(n), t, Bool.pick(U32, be, U32.sub(U32.add(i, n), 1), i), Bool.not(be), v)
    case False{}:
      t

def put_bridge(ok: Bool, +len: U32, +t: Tree.Tree<U32>, +i: U32, +n: U32, +be: Bool, +v: U32) -> {Bytes.put.if(ok, len, Tree.reify(U32, t), i, n, be, v) == Bytes.Bytes{len, Tree.reify(U32, put_t(ok, t, i, n, be, v))} : Bytes.Bytes}:
  match ok:
    case True{}:
      +j = Bool.pick(U32, be, U32.sub(U32.add(i, n), 1), i)
      Equal.cong(Array<U32>, Bytes.Bytes, x => Bytes.Bytes{len, x}, Bytes.put.go(U32.to_nat(n), Tree.reify(U32, t), j, Bool.not(be), v), Tree.reify(U32, put.go(U32.to_nat(n), t, j, Bool.not(be), v)), put.go_bridge(U32.to_nat(n), t, j, Bool.not(be), v))
    case False{}:
      {==}

def put_result(+len: U32, +t: Tree.Tree<U32>, +i: U32, +n: U32, +be: Bool, +v: U32) -> {Bytes.put(Bytes.Bytes{len, Tree.reify(U32, t)}, i, n, be, v) == Bytes.Bytes{len, Tree.reify(U32, put_t(Bytes.fits(len, i, n), t, i, n, be, v))} : Bytes.Bytes}:
  put_bridge(Bytes.fits(len, i, n), len, t, i, n, be, v)

# Each of the n pokes from j, stepping by up, lands below len.
def Fits(n: Nat, +len: U32, +j: U32, +up: Bool) -> Type:
  match n:
    case 0n:
      Unit
    case 1n++p:
      {U32.is_lt(j, len) == True{} : Bool} & Fits(p, len, Bytes.step(up, j), up)

def is_lt_of(+j: U32, +len: U32, k: Nat, ek: {U32.to_nat(j) == k : Nat}, hk: MNat.lt(k, U32.to_nat(len))) -> {U32.is_lt(j, len) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(j, len), Nat.is_lt(U32.to_nat(j), U32.to_nat(len)), Lemmas.u32_is_lt_nat(j, len)) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(j), k, ek) : {Nat.is_lt(_, U32.to_nat(len)) == True{} : Bool}
  hk

# Forward from j: n bytes fit when j + n <= len.
def fits_up(m: Nat, +len: U32, +j: U32, +h: MNat.le(Nat.add(U32.to_nat(j), m), U32.to_nat(len))) -> Fits(m, len, j, True{}):
  match m:
    case 0n:
      Unit{}
    case 1n++p:
      +jn = U32.to_nat(j)
      +ln = U32.to_nat(len)
      +h1 : MNat.le(1n+Nat.add(jn, p), ln) = (%MNat.add_succ(jn, p) : MNat.le(_, ln); h)
      +h2 : MNat.le(1n+jn, ln) = MNat.le_trans(1n+jn, 1n+Nat.add(jn, p), ln, MNat.succ_le_succ(jn, Nat.add(jn, p), MNat.le_add_right(jn, p)), h1)
      +e1 = Packed.add_one_nat(j, MNat.lt_of_le_of_lt(1n+jn, ln, Lemmas.pow2(32n), h2, Lemmas.u32_to_nat_lt(len)))
      +h3 : MNat.le(Nat.add(U32.to_nat(U32.add(j, 1)), p), ln) = (%Equal.sym(Nat, U32.to_nat(U32.add(j, 1)), 1n+jn, e1) : MNat.le(Nat.add(_, p), ln); h1)
      (is_lt_of(j, len, jn, {==}, MNat.lt_of_succ_le(jn, ln, h2)), fits_up(p, len, U32.add(j, 1), h3))

def sub_one(+r: Nat) -> {Nat.sub(1n+r, 1n) == r : Nat}:
  Equal.trans(Nat, Nat.sub(1n+r, 1n), Nat.sub(r, 0n), r, MNat.succ_sub_succ(r, 0n), MNat.sub_zero(r))

# Backward from j, where k = j: m bytes fit when m <= j + 1 and j < len.
def fits_down(k: Nat, m: Nat, +len: U32, +j: U32, +ek: {U32.to_nat(j) == k : Nat}, h: MNat.le(m, 1n+k), +hj: MNat.lt(k, U32.to_nat(len))) -> Fits(m, len, j, False{}):
  match k:
    case 0n:
      match m:
        case 0n:
          Unit{}
        case 1n++p:
          match p:
            case 0n:
              (is_lt_of(j, len, 0n, ek, hj), Unit{})
            case 1n++q:
              Empty.absurd(Fits(2n+q, len, j, False{}), MBool.false_ne_true()(h))
    case 1n++r:
      match m:
        case 0n:
          Unit{}
        case 1n++p:
          match p:
            case 0n:
              (is_lt_of(j, len, 1n+r, ek, hj), Unit{})
            case 1n++q:
              +hle : MNat.le(1n, U32.to_nat(j)) = (%Equal.sym(Nat, U32.to_nat(j), 1n+r, ek) : MNat.le(1n, _); MNat.le_add_right(1n, r))
              +er : {U32.to_nat(U32.sub(j, 1)) == r : Nat} = Equal.trans(Nat, U32.to_nat(U32.sub(j, 1)), Nat.sub(U32.to_nat(j), 1n), r, Lemmas.u32_sub_nat(j, 1, hle),
                (%Equal.sym(Nat, U32.to_nat(j), 1n+r, ek) : {Nat.sub(_, 1n) == r : Nat}; sub_one(r)))
              +hr : MNat.lt(r, U32.to_nat(len)) = MNat.lt_of_le_of_lt(r, 1n+r, U32.to_nat(len), MNat.le_of_lt(r, 1n+r, MNat.lt_succ_self(r)), hj)
              (is_lt_of(j, len, 1n+r, ek, hj), fits_down(r, 1n+q, len, U32.sub(j, 1), er, MNat.le_of_succ_le_succ(1n+q, 1n+r, h), hr))

# m bytes back from s - 1, where s = x + m and s <= len.
def fits_end(m: Nat, +len: U32, +s: U32, +x: Nat, +es: {U32.to_nat(s) == Nat.add(x, m) : Nat}, +hs: MNat.le(U32.to_nat(s), U32.to_nat(len))) -> Fits(m, len, U32.sub(s, 1), False{}):
  match m:
    case 0n:
      Unit{}
    case 1n++p:
      +ln = U32.to_nat(len)
      +es1 : {U32.to_nat(s) == 1n+Nat.add(x, p) : Nat} = Equal.trans(Nat, U32.to_nat(s), Nat.add(x, 1n+p), 1n+Nat.add(x, p), es, MNat.add_succ(x, p))
      +hle : MNat.le(1n, U32.to_nat(s)) = (%Equal.sym(Nat, U32.to_nat(s), 1n+Nat.add(x, p), es1) : MNat.le(1n, _); MNat.le_add_right(1n, Nat.add(x, p)))
      +ek : {U32.to_nat(U32.sub(s, 1)) == Nat.add(x, p) : Nat} = Equal.trans(Nat, U32.to_nat(U32.sub(s, 1)), Nat.sub(U32.to_nat(s), 1n), Nat.add(x, p), Lemmas.u32_sub_nat(s, 1, hle),
        (%Equal.sym(Nat, U32.to_nat(s), 1n+Nat.add(x, p), es1) : {Nat.sub(_, 1n) == Nat.add(x, p) : Nat}; sub_one(Nat.add(x, p))))
      +hb2 : MNat.le(1n+Nat.add(x, p), ln) = (%es1 : MNat.le(_, ln); hs)
      fits_down(Nat.add(x, p), 1n+p, len, U32.sub(s, 1), ek, MNat.succ_le_succ(p, Nat.add(x, p), MNat.le_add_left(p, x)), MNat.lt_of_succ_le(Nat.add(x, p), ln, hb2))

# Big-endian: n bytes back from i + n - 1.
def fits_be(+len: U32, +i: U32, +n: U32, +hb: MNat.le(Nat.add(U32.to_nat(i), U32.to_nat(n)), U32.to_nat(len))) -> Fits(U32.to_nat(n), len, U32.sub(U32.add(i, n), 1), False{}):
  +ea = Lemmas.u32_add_nat(i, n, MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(i), U32.to_nat(n)), U32.to_nat(len), Lemmas.pow2(32n), hb, Lemmas.u32_to_nat_lt(len)))
  fits_end(U32.to_nat(n), len, U32.add(i, n), U32.to_nat(i), ea, (%Equal.sym(Nat, U32.to_nat(U32.add(i, n)), Nat.add(U32.to_nat(i), U32.to_nat(n)), ea) : MNat.le(_, U32.to_nat(len)); hb))

def put_fits(be: Bool, +len: U32, +i: U32, +n: U32, eo: {Bytes.fits(len, i, n) == True{} : Bool}) -> Fits(U32.to_nat(n), len, Bool.pick(U32, be, U32.sub(U32.add(i, n), 1), i), Bool.not(be)):
  match be:
    case True{}:
      fits_be(len, i, n, (%Lemmas.u32_fits_nat(len, i, n) : {_ == True{} : Bool}; eo))
    case False{}:
      fits_up(U32.to_nat(n), len, i, (%Lemmas.u32_fits_nat(len, i, n) : {_ == True{} : Bool}; eo))

# One poke below len keeps the buffer canonical: it is set's in-range case.
def poke_canon(+len: U32, +t: Tree.Tree<U32>, +j: U32, +v: U32, +h: Canon(len, t), ej: {U32.is_lt(j, len) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> Canon(len, Packed.poke(t, j, v)):
  %Packed.poke_bridge(t, j, v) : {Bytes.canonical(Bytes.Bytes{len, _}) == True{} : Bool}
  %ej : {Bytes.canonical(Bytes.set.if(_, len, Tree.reify(U32, t), j, v)) == True{} : Bool}
  Ops.canonical_set.tree(len, t, j, v, h, limit, hn, hu)

def put.go_canon(n: Nat, +len: U32, +t: Tree.Tree<U32>, +j: U32, +up: Bool, +v: U32, +h: Canon(len, t), f: Fits(n, len, j, up), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> Canon(len, put.go(n, t, j, up, v)):
  match n:
    case 0n:
      h
    case 1n++p:
      (ej, rest) = f
      put.go_canon(p, len, Packed.poke(t, j, v), Bytes.step(up, j), up, U32.shrn(v, 8n), poke_canon(len, t, j, v, h, ej, limit, hn, hu), rest, limit, hn, hu)

def put_canon(ok: Bool, +len: U32, +t: Tree.Tree<U32>, +i: U32, +n: U32, +be: Bool, +v: U32, +h: Canon(len, t), eo: {Bytes.fits(len, i, n) == ok : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> Canon(len, put_t(ok, t, i, n, be, v)):
  match ok:
    case True{}:
      put.go_canon(U32.to_nat(n), len, t, Bool.pick(U32, be, U32.sub(U32.add(i, n), 1), i), Bool.not(be), v, h, put_fits(be, len, i, n, eo), limit, hn, hu)
    case False{}:
      h

def canonical_put.tree(+len: U32, +t: Tree.Tree<U32>, +i: U32, +n: U32, +be: Bool, +v: U32, +h: Canon(len, t), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.put(Bytes.Bytes{len, Tree.reify(U32, t)}, i, n, be, v)) == True{} : Bool}:
  %Equal.sym(Bytes.Bytes, Bytes.put(Bytes.Bytes{len, Tree.reify(U32, t)}, i, n, be, v), Bytes.Bytes{len, Tree.reify(U32, put_t(Bytes.fits(len, i, n), t, i, n, be, v))}, put_result(len, t, i, n, be, v)) : {Bytes.canonical(_) == True{} : Bool}
  put_canon(Bytes.fits(len, i, n), len, t, i, n, be, v, h, {==}, limit, hn, hu)

def put64_canon(ok: Bool, +len: U32, +t: Tree.Tree<U32>, +i: U32, +be: Bool, +x: U32, +y: U32, +h: Canon(len, t), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.put64.if(ok, len, Tree.reify(U32, t), i, be, x, y)) == True{} : Bool}:
  match ok:
    case True{}:
      +t1 = put_t(Bytes.fits(len, i, 4), t, i, 4, be, x)
      %Equal.sym(Bytes.Bytes, Bytes.put(Bytes.Bytes{len, Tree.reify(U32, t)}, i, 4, be, x), Bytes.Bytes{len, Tree.reify(U32, t1)}, put_result(len, t, i, 4, be, x)) : {Bytes.canonical(Bytes.put(_, U32.add(i, 4), 4, be, y)) == True{} : Bool}
      canonical_put.tree(len, t1, U32.add(i, 4), 4, be, y, put_canon(Bytes.fits(len, i, 4), len, t, i, 4, be, x, h, {==}, limit, hn, hu), limit, hn, hu)
    case False{}:
      h

def canonical_put64.tree(+len: U32, +t: Tree.Tree<U32>, +i: U32, +be: Bool, +v: Int.U64, +h: Canon(len, t), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.put64(Bytes.Bytes{len, Tree.reify(U32, t)}, i, be, v)) == True{} : Bool}:
  +hi = Int.U64.to_u32(Int.U64.shr(v, 32n))
  +lo = Int.U64.to_u32(v)
  put64_canon(Bytes.fits(len, i, 8), len, t, i, be, Bool.pick(U32, be, hi, lo), Bool.pick(U32, be, lo, hi), h, limit, hn, hu)

def canonical_put.snapshot(+len: U32, -a: Array<U32>, +i: U32, +n: U32, +be: Bool, +v: U32, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: Tree.Snapshot(U32, a)) -> {Bytes.canonical(Bytes.put(Bytes.Bytes{len, a}, i, n, be, v)) == True{} : Bool}:
  match snap:
    case Tuple{+t, Tuple{+et, u}}:
      +ht : Canon(len, t) = (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, et) : {Bytes.canonical(Bytes.Bytes{len, _}) == True{} : Bool}; h)
      +proof = canonical_put.tree(len, t, i, n, be, v, ht, limit, hn, hu)
      %et : {Bytes.canonical(Bytes.put(Bytes.Bytes{len, _}, i, n, be, v)) == True{} : Bool}
      proof

# put keeps a canonical buffer canonical, whatever the index, width, order and value.
def canonical_put(+len: U32, a: Array<U32>, +i: U32, +n: U32, +be: Bool, +v: U32, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.put(Bytes.Bytes{len, a}, i, n, be, v)) == True{} : Bool}:
  canonical_put.snapshot(len, a, i, n, be, v, h, limit, hn, hu, Tree.snapshot(U32, a))

def canonical_put64.snapshot(+len: U32, -a: Array<U32>, +i: U32, +be: Bool, +v: Int.U64, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: Tree.Snapshot(U32, a)) -> {Bytes.canonical(Bytes.put64(Bytes.Bytes{len, a}, i, be, v)) == True{} : Bool}:
  match snap:
    case Tuple{+t, Tuple{+et, u}}:
      +ht : Canon(len, t) = (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, et) : {Bytes.canonical(Bytes.Bytes{len, _}) == True{} : Bool}; h)
      +proof = canonical_put64.tree(len, t, i, be, v, ht, limit, hn, hu)
      %et : {Bytes.canonical(Bytes.put64(Bytes.Bytes{len, _}, i, be, v)) == True{} : Bool}
      proof

# put64 keeps a canonical buffer canonical.
def canonical_put64(+len: U32, a: Array<U32>, +i: U32, +be: Bool, +v: Int.U64, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.put64(Bytes.Bytes{len, a}, i, be, v)) == True{} : Bool}:
  canonical_put64.snapshot(len, a, i, be, v, h, limit, hn, hu, Tree.snapshot(U32, a))

# A fresh buffer is canonical.
def alloc_canon(+n: U32, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> Canon(n, Packed.alloc(n)):
  %Equal.sym(Array<U32>, Tree.reify(U32, Packed.fresh(Bytes.depth(Bytes.words(n)))), Array.new(U32, Bytes.depth(Bytes.words(n)), 0), Packed.fresh_bridge(Bytes.depth(Bytes.words(n)))) : {Bytes.canonical(Bytes.Bytes{n, _}) == True{} : Bool}
  Canonical.canonical_new(n, Reverse.le_cap(n, limit, hn, hu))

# u32.digits on the tree model.
def digits_t(f: Nat, +t: Tree.Tree<U32>, +i: U32, +n: U32) -> Tree.Tree<U32>:
  match f:
    case 0n:
      t
    case 1n+p:
      digits_t(p, Packed.poke(t, i, (48 + n % 10 : U32)), (i - 1 : U32), (n / 10 : U32))

def digits_bridge(f: Nat, +t: Tree.Tree<U32>, +i: U32, +n: U32) -> {Bytes.u32.digits(f, Tree.reify(U32, t), i, n) == Tree.reify(U32, digits_t(f, t, i, n)) : Array<U32>}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Array<U32>, Bytes.poke(Tree.reify(U32, t), i, (48 + n % 10 : U32)), Tree.reify(U32, Packed.poke(t, i, (48 + n % 10 : U32))), Packed.poke_bridge(t, i, (48 + n % 10 : U32))) : {Bytes.u32.digits(p, _, (i - 1 : U32), (n / 10 : U32)) == Tree.reify(U32, digits_t(p, Packed.poke(t, i, (48 + n % 10 : U32)), (i - 1 : U32), (n / 10 : U32))) : Array<U32>}
      digits_bridge(p, Packed.poke(t, i, (48 + n % 10 : U32)), (i - 1 : U32), (n / 10 : U32))

def digits_canon(f: Nat, +len: U32, +t: Tree.Tree<U32>, +i: U32, +n: U32, +h: Canon(len, t), fi: Fits(f, len, i, False{}), +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> Canon(len, digits_t(f, t, i, n)):
  match f:
    case 0n:
      h
    case 1n+p:
      (ej, rest) = fi
      digits_canon(p, len, Packed.poke(t, i, (48 + n % 10 : U32)), (i - 1 : U32), (n / 10 : U32), poke_canon(len, t, i, (48 + n % 10 : U32), h, ej, limit, hn, hu), rest, limit, hn, hu)

# u32.show writes its k <= 11 digits back from k - 1 into a fresh buffer of k bytes.
def canonical_u32_show(+n: U32) -> {Bytes.canonical(Bytes.u32.show(n)) == True{} : Bool}:
  +k = Bytes.u32.width(10n, U32.is_lt(n, 10), n, 1)
  +tk = U32.to_nat(k)
  +d = Bytes.depth(Bytes.words(k))
  +hn : MNat.lt(Nat.add(tk, 3n), U32.to_nat(15)) = (%Equal.sym(Nat, Nat.add(tk, 3n), Nat.add(3n, tk), MNat.add_comm(tk, 3n)) : MNat.lt(_, 15n); MNat.lt_of_le_of_lt(Nat.add(3n, tk), 14n, 15n, MNat.add_le_add_left(tk, 11n, 3n, Roundtrip.width_bound(n)), {==}))
  +hu : MNat.le(U32.to_nat(15), Lemmas.pow2(32n)) = MNat.le_of_lt(U32.to_nat(15), Lemmas.pow2(32n), Lemmas.u32_to_nat_lt(15))
  %Packed.fresh_bridge(d) : {Bytes.canonical(Bytes.Bytes{k, Bytes.u32.digits(tk, _, (k - 1 : U32), n)}) == True{} : Bool}
  %Equal.sym(Array<U32>, Bytes.u32.digits(tk, Tree.reify(U32, Packed.alloc(k)), (k - 1 : U32), n), Tree.reify(U32, digits_t(tk, Packed.alloc(k), (k - 1 : U32), n)), digits_bridge(tk, Packed.alloc(k), (k - 1 : U32), n)) : {Bytes.canonical(Bytes.Bytes{k, _}) == True{} : Bool}
  digits_canon(tk, k, Packed.alloc(k), (k - 1 : U32), n, alloc_canon(k, U32.to_nat(15), hn, hu), fits_end(tk, k, k, 0n, {==}, MNat.le_refl(tk)), U32.to_nat(15), hn, hu)
