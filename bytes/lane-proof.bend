# A packed word as its four byte lanes, low lane first.
import Base
import ./bytes.bend as Bytes
import ../bits/field-proof.bend as Field
import ../bits/array-proof.bend as Bound
import ./append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

# The low k lanes of w, one Char per lane.
def lanes(k: Nat, +w: U32) -> String:
  match k:
    case 0n:
      SNil{}
    case 1n+p:
      SCon{Chr{Bytes.b8(w)}, lanes(p, U32.shrn(w, 8n))}

# Every lane at or past k is zero.
def top(k: Nat, +w: U32) -> Type:
  match k:
    case 0n:
      {w == 0 : U32}
    case 1n+p:
      top(p, U32.shrn(w, 8n))

def Zero(s: String) -> Data:
  match s:
    case SNil{}:
      Unit
    case SCon{Chr{c}, t}:
      +Sigma<{c == 0 : U32}, _ => Zero(t)>

def head_byte(s: String) -> U32:
  match s:
    case SNil{}:
      0
    case SCon{Chr{c}, t}:
      c

def tail_str(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{c, t}:
      t

def peel(+v: U32) -> {U32.or(Bytes.b8(v), U32.shln(U32.shrn(v, 8n), 8n)) == v : U32}:
  %Field.high_field(8, v, {==}) : {U32.or(_, U32.shln(U32.shrn(v, 8n), 8n)) == v : U32}
  Field.u32_recombine_left(24n, 8n, v, {==})

def full(+w: U32) -> top(4n, w):
  Field.shrn_shrn_zero(0n, 32n, w, {==})

def ext(k: Nat, +a: U32, +b: U32, za: top(k, a), zb: top(k, b), +e: {lanes(k, a) == lanes(k, b) : String}) -> {a == b : U32}:
  match k:
    case 0n:
      Equal.trans(U32, a, 0, b, za, Equal.sym(U32, b, 0, zb))
    case 1n+p:
      +hh = Equal.cong(String, U32, head_byte, lanes(1n+p, a), lanes(1n+p, b), e)
      +ht = Equal.cong(String, String, tail_str, lanes(1n+p, a), lanes(1n+p, b), e)
      +hi = ext(p, U32.shrn(a, 8n), U32.shrn(b, 8n), za, zb, ht)
      Equal.trans(U32, a, U32.or(Bytes.b8(a), U32.shln(U32.shrn(a, 8n), 8n)), b,
        Equal.sym(U32, U32.or(Bytes.b8(a), U32.shln(U32.shrn(a, 8n), 8n)), a, peel(a)),
        (%Equal.sym(U32, Bytes.b8(a), Bytes.b8(b), hh) : {U32.or(_, U32.shln(U32.shrn(a, 8n), 8n)) == b : U32}
         %Equal.sym(U32, U32.shrn(a, 8n), U32.shrn(b, 8n), hi) : {U32.or(Bytes.b8(b), U32.shln(_, 8n)) == b : U32}
         peel(b)))

def zero_lanes(k: Nat) -> Zero(lanes(k, 0)):
  match k:
    case 0n:
      Unit{}
    case 1n+p:
      ({==}, zero_lanes(p))

def zero_word(k: Nat, +v: U32, z: top(k, v), h: Zero(lanes(k, v))) -> {v == 0 : U32}:
  match k:
    case 0n:
      z
    case 1n+p:
      (hb, ht) = h
      +hi = zero_word(p, U32.shrn(v, 8n), z, ht)
      Equal.trans(U32, v, U32.or(Bytes.b8(v), U32.shln(U32.shrn(v, 8n), 8n)), 0,
        Equal.sym(U32, U32.or(Bytes.b8(v), U32.shln(U32.shrn(v, 8n), 8n)), v, peel(v)),
        (%Equal.sym(U32, Bytes.b8(v), 0, hb) : {U32.or(_, U32.shln(U32.shrn(v, 8n), 8n)) == 0 : U32}
         %Equal.sym(U32, U32.shrn(v, 8n), 0, hi) : {U32.or(0, U32.shln(_, 8n)) == 0 : U32}
         {==}))

def drop_s(k: Nat, s: String) -> String:
  match k:
    case 0n:
      s
    case 1n+p:
      match s:
        case SNil{}:
          SNil{}
        case SCon{c, t}:
          drop_s(p, t)

def drop_past(k: Nat, +s: String, h: MNat.le(String.length(s), k)) -> {drop_s(k, s) == SNil{} : String}:
  match k s:
    case 0n SNil{}:
      {==}
    case 0n SCon{c, t}:
      Empty.absurd({drop_s(0n, SCon{c, t}) == SNil{} : String}, MBool.false_ne_true()(h))
    case 1n+p SNil{}:
      {==}
    case 1n+p SCon{c, +t}:
      drop_past(p, t, h)

def min_pick(+a: U32, +b: U32) -> {U32.min(a, b) == Bool.pick(U32, U32.is_lt(a, b), a, b) : U32}:
  match a b:
    case U32{x} U32{y}:
      {==}

def eq_true(+v: U32, e: {v == 0 : U32}) -> {U32.is_eq(v, 0) == True{} : Bool}:
  %Equal.sym(U32, v, 0, e) : {U32.is_eq(_, 0) == True{} : Bool}
  {==}

def is_eq_true(+i: U32, +j: U32, h: {U32.is_eq(i, j) == True{} : Bool}) -> {i == j : U32}:
  Lemmas.u32_to_nat_inj(i, j, MNat.eq_of_is_eq(U32.to_nat(i), U32.to_nat(j), Equal.trans(Bool, Nat.is_eq(U32.to_nat(i), U32.to_nat(j)), U32.is_eq(i, j), True{}, Equal.sym(Bool, U32.is_eq(i, j), Nat.is_eq(U32.to_nat(i), U32.to_nat(j)), Lemmas.u32_is_eq_nat(i, j)), h)))

def leaf_zero.small(m: Nat, +n: U32, +w: U32, em: {m == U32.to_nat(n) : Nat}, hm: MNat.lt(m, 4n), h: {Bytes.canonical.go(0n, ALeaf{w}, n) == True{} : Bool}) -> Zero(drop_s(U32.to_nat(n), lanes(4n, w))):
  match m:
    case 0n:
      +e = Lemmas.u32_to_nat_inj(0, n, em)
      +h0 : {Bytes.canonical.go(0n, ALeaf{w}, 0) == True{} : Bool} = (%Equal.sym(U32, 0, n, e) : {Bytes.canonical.go(0n, ALeaf{w}, _) == True{} : Bool}; h)
      %e : Zero(drop_s(U32.to_nat(_), lanes(4n, w)))
      %Equal.sym(U32, w, 0, is_eq_true(w, 0, h0)) : Zero(lanes(4n, _))
      zero_lanes(4n)
    case 1n:
      +e = Lemmas.u32_to_nat_inj(1, n, em)
      +h0 : {Bytes.canonical.go(0n, ALeaf{w}, 1) == True{} : Bool} = (%Equal.sym(U32, 1, n, e) : {Bytes.canonical.go(0n, ALeaf{w}, _) == True{} : Bool}; h)
      %e : Zero(drop_s(U32.to_nat(_), lanes(4n, w)))
      %Equal.sym(U32, U32.shrn(w, 8n), 0, is_eq_true(U32.shrn(w, 8n), 0, h0)) : Zero(lanes(3n, _))
      zero_lanes(3n)
    case 2n:
      +e = Lemmas.u32_to_nat_inj(2, n, em)
      +h0 : {Bytes.canonical.go(0n, ALeaf{w}, 2) == True{} : Bool} = (%Equal.sym(U32, 2, n, e) : {Bytes.canonical.go(0n, ALeaf{w}, _) == True{} : Bool}; h)
      %e : Zero(drop_s(U32.to_nat(_), lanes(4n, w)))
      %Equal.sym(U32, U32.shrn(w, 16n), 0, is_eq_true(U32.shrn(w, 16n), 0, h0)) : Zero(lanes(2n, _))
      zero_lanes(2n)
    case 3n:
      +e = Lemmas.u32_to_nat_inj(3, n, em)
      +h0 : {Bytes.canonical.go(0n, ALeaf{w}, 3) == True{} : Bool} = (%Equal.sym(U32, 3, n, e) : {Bytes.canonical.go(0n, ALeaf{w}, _) == True{} : Bool}; h)
      %e : Zero(drop_s(U32.to_nat(_), lanes(4n, w)))
      %Equal.sym(U32, U32.shrn(w, 24n), 0, is_eq_true(U32.shrn(w, 24n), 0, h0)) : Zero(lanes(1n, _))
      zero_lanes(1n)
    case 4n+q:
      Empty.absurd(Zero(drop_s(U32.to_nat(n), lanes(4n, w))), MNat.lt_zero(q)(hm))

def leaf_zero.pick(c: Bool, +n: U32, +w: U32, ec: {U32.is_lt(n, 4) == c : Bool}, h: {Bytes.canonical.go(0n, ALeaf{w}, n) == True{} : Bool}) -> Zero(drop_s(U32.to_nat(n), lanes(4n, w))):
  match c:
    case True{}:
      leaf_zero.small(U32.to_nat(n), n, w, {==}, Bound.u32_lt_bound(n, 4, ec), h)
    case False{}:
      %Equal.sym(String, drop_s(U32.to_nat(n), lanes(4n, w)), SNil{}, drop_past(U32.to_nat(n), lanes(4n, w), Bound.u32_ge_bound(n, 4, ec))) : Zero(_)
      Unit{}

def leaf_zero(+n: U32, +w: U32, h: {Bytes.canonical.go(0n, ALeaf{w}, n) == True{} : Bool}) -> Zero(drop_s(U32.to_nat(n), lanes(4n, w))):
  leaf_zero.pick(U32.is_lt(n, 4), n, w, {==}, h)

def leaf_canon.small(m: Nat, +n: U32, +w: U32, em: {m == U32.to_nat(n) : Nat}, hm: MNat.lt(m, 4n), z: Zero(drop_s(U32.to_nat(n), lanes(4n, w)))) -> {Bytes.canonical.go(0n, ALeaf{w}, n) == True{} : Bool}:
  match m:
    case 0n:
      +e = Lemmas.u32_to_nat_inj(0, n, em)
      z0 : Zero(lanes(4n, w)) = (%Equal.sym(U32, 0, n, e) : Zero(drop_s(U32.to_nat(_), lanes(4n, w))); z)
      %e : {Bytes.canonical.go(0n, ALeaf{w}, _) == True{} : Bool}
      eq_true(w, zero_word(4n, w, full(w), z0))
    case 1n:
      +e = Lemmas.u32_to_nat_inj(1, n, em)
      z0 : Zero(lanes(3n, U32.shrn(w, 8n))) = (%Equal.sym(U32, 1, n, e) : Zero(drop_s(U32.to_nat(_), lanes(4n, w))); z)
      %e : {Bytes.canonical.go(0n, ALeaf{w}, _) == True{} : Bool}
      eq_true(U32.shrn(w, 8n), zero_word(3n, U32.shrn(w, 8n), full(w), z0))
    case 2n:
      +e = Lemmas.u32_to_nat_inj(2, n, em)
      z0 : Zero(lanes(2n, U32.shrn(w, 16n))) = (%Equal.sym(U32, 2, n, e) : Zero(drop_s(U32.to_nat(_), lanes(4n, w))); z)
      %e : {Bytes.canonical.go(0n, ALeaf{w}, _) == True{} : Bool}
      eq_true(U32.shrn(w, 16n), zero_word(2n, U32.shrn(w, 16n), full(w), z0))
    case 3n:
      +e = Lemmas.u32_to_nat_inj(3, n, em)
      z0 : Zero(lanes(1n, U32.shrn(w, 24n))) = (%Equal.sym(U32, 3, n, e) : Zero(drop_s(U32.to_nat(_), lanes(4n, w))); z)
      %e : {Bytes.canonical.go(0n, ALeaf{w}, _) == True{} : Bool}
      eq_true(U32.shrn(w, 24n), zero_word(1n, U32.shrn(w, 24n), full(w), z0))
    case 4n+q:
      Empty.absurd({Bytes.canonical.go(0n, ALeaf{w}, n) == True{} : Bool}, MNat.lt_zero(q)(hm))

def leaf_canon.pick(c: Bool, +n: U32, +w: U32, ec: {U32.is_lt(n, 4) == c : Bool}, z: Zero(drop_s(U32.to_nat(n), lanes(4n, w)))) -> {Bytes.canonical.go(0n, ALeaf{w}, n) == True{} : Bool}:
  match c:
    case True{}:
      leaf_canon.small(U32.to_nat(n), n, w, {==}, Bound.u32_lt_bound(n, 4, ec), z)
    case False{}:
      %Equal.sym(U32, U32.min(n, 4), Bool.pick(U32, U32.is_lt(n, 4), n, 4), min_pick(n, 4)) : {U32.is_eq(U32.shrn(w, U32.to_nat(U32.mul(_, 8))), 0) == True{} : Bool}
      %Equal.sym(Bool, U32.is_lt(n, 4), False{}, ec) : {U32.is_eq(U32.shrn(w, U32.to_nat(U32.mul(Bool.pick(U32, _, n, 4), 8))), 0) == True{} : Bool}
      eq_true(U32.shrn(w, 32n), full(w))

def leaf_canon(+n: U32, +w: U32, z: Zero(drop_s(U32.to_nat(n), lanes(4n, w)))) -> {Bytes.canonical.go(0n, ALeaf{w}, n) == True{} : Bool}:
  leaf_canon.pick(U32.is_lt(n, 4), n, w, {==}, z)

def b8_idem(+x: U32) -> {Bytes.b8(Bytes.b8(x)) == Bytes.b8(x) : U32}:
  +lw = Field.low(32n, 8n, Field.word(x))
  +ew : {Field.word(Bytes.b8(x)) == lw : Word(32n)} = Equal.cong(U32, Word(32n), Field.word, Bytes.b8(x), U32{lw}, Field.and_mask_word(x, 8))
  Equal.trans(U32, Bytes.b8(Bytes.b8(x)), U32{Field.low(32n, 8n, Field.word(Bytes.b8(x)))}, Bytes.b8(x), Field.and_mask_word(Bytes.b8(x), 8),
    (%Equal.sym(Word(32n), Field.word(Bytes.b8(x)), lw, ew) : {U32{Field.low(32n, 8n, _)} == Bytes.b8(x) : U32}
     %Equal.sym(Word(32n), Field.low(32n, 8n, lw), lw, Field.low_idem(32n, 8n, Field.word(x))) : {U32{_} == Bytes.b8(x) : U32}
     Equal.sym(U32, Bytes.b8(x), U32{lw}, Field.and_mask_word(x, 8))))

def mask_lanes(k: Nat, +w: U32) -> {Packed.mask(lanes(k, w)) == lanes(k, w) : String}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(U32, Bytes.b8(Bytes.b8(w)), Bytes.b8(w), b8_idem(w)) : {SCon{Chr{_}, Packed.mask(lanes(p, U32.shrn(w, 8n)))} == lanes(1n+p, w) : String}
      %Equal.sym(String, Packed.mask(lanes(p, U32.shrn(w, 8n))), lanes(p, U32.shrn(w, 8n)), mask_lanes(p, U32.shrn(w, 8n))) : {SCon{Chr{Bytes.b8(w)}, _} == lanes(1n+p, w) : String}
      {==}
