# Verify the DEFLATE distance ranges independently of the length table.
import Base
import ./zlib.bend as Z
import ./bit-proof.bend as B
import ./huff-proof.bend as H
import ./tok-proof.bend as T
import ./loop-proof.bend as L
import ./out-proof.bend as O
import ../regex/capture-capacity-proof.bend as Cap
import ../encoding/utf8-arithmetic-proof.bend as W
import ../bytes/canonical-model.bend as BM
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def ci(c: Z.Cx) -> U32:
  match c:
    case Z.Cx{+i, b, e}:
      i

def cb(c: Z.Cx) -> U32:
  match c:
    case Z.Cx{i, +b, e}:
      b

def ce(c: Z.Cx) -> U32:
  match c:
    case Z.Cx{i, b, +e}:
      e

def cx_eta(+c: Z.Cx) -> {Z.Cx{ci(c), cb(c), ce(c)} == c : Z.Cx}:
  match c:
    case Z.Cx{+i, +b, +e}:
      {==}

# ---- conjunctions checked by computation

def andl(xs: List<&2, Bool>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+b, t}:
      Bool.and(b, andl(t))

def AllT(xs: List<&2, Bool>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+b, t}:
      L.And({b == True{} : Bool}, AllT(t))

def all_of(xs: List<&2, Bool>, +e: {andl(xs) == True{} : Bool}) -> AllT(xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+b, +t}:
      (BM.and_left(b, andl(t), e), all_of(t, BM.and_right(b, andl(t), e)))

# ---- distances 1 to 32768

def te(+ds: U32) -> U32:
  Bool.pick(U32, U32.is_lt(ds, 4), 0, (U32.shrn(ds, 1n) - 1 : U32))

def tb(+ds: U32) -> U32:
  Bool.pick(U32, U32.is_lt(ds, 4), (ds + 1 : U32), (1 + U32.shln((2 + (ds .&. 1) : U32), U32.to_nat(te(ds))) : U32))

def checks(+ds: U32, +db: U32, +de: U32, field: Bool, sum: Bool) -> List<&2, Bool>:
  [U32.is_lt(ds, 30), Nat.is_lt(U32.to_nat(ds), 30n), U32.is_eq(db, tb(ds)), U32.is_eq(de, te(ds)), Nat.is_le(U32.to_nat(de), 32n), field, sum]

def distance(+d: U32, +c: Z.Cx) -> List<&2, Bool>:
  +db = cb(c)
  +dv = (d - db : U32)
  checks(ci(c), db, ce(c), U32.is_eq(B.u32of(T.field(ce(c), dv)), dv), U32.is_eq((db + dv : U32), d))

def dlist(+d: U32) -> List<&2, Bool>:
  distance(d, Z.cx.distance(d))

def dchk(+d: U32) -> Bool:
  andl(dlist(d))

# Each extra-bit count has two possible leading pairs: 10 and 11.
def row(+e: Nat, +t: U32) -> Bool:
  andl(checks((2 * U32.from_nat(e) + t : U32), (1 + U32.shln(t, e) : U32), U32.from_nat(e), True{}, True{}))

def rows(k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++p:
      Bool.and(Bool.and(row(p, 2), row(p, 3)), rows(p))

def rows_at(k: Nat, last: Bool, +e: Nat, test: {Nat.is_eq(1n+e, k) == last : Bool},
    bound: MNat.lt(e, k), ok: {rows(k) == True{} : Bool}) -> {Bool.and(row(e, 2), row(e, 3)) == True{} : Bool}:
  match k last:
    case 0n _:
      Empty.absurd({Bool.and(row(e, 2), row(e, 3)) == True{} : Bool}, H.none_below(0n, e, MNat.zero_le(e), bound))
    case 1n++p True{}:
      +eq = MNat.eq_of_is_eq(e, p, test)
      %Equal.sym(Nat, e, p, eq) : {Bool.and(row(_, 2), row(_, 3)) == True{} : Bool}
      BM.and_left(Bool.and(row(p, 2), row(p, 3)), rows(p), ok)
    case 1n++p False{}:
      rows_at(p, Nat.is_eq(1n+e, p), e, {==}, H.lt_of_le_ne(e, p, MNat.le_of_lt_succ(e, p, bound), test),
        BM.and_right(Bool.and(row(p, 2), row(p, 3)), rows(p), ok))

def select_row(two: Bool, +t: U32, +e: Nat, test: {Nat.is_eq(2n, U32.to_nat(t)) == two : Bool},
    lo: MNat.le(2n, U32.to_nat(t)), hi: MNat.lt(U32.to_nat(t), 4n), both: {Bool.and(row(e, 2), row(e, 3)) == True{} : Bool}) -> {row(e, t) == True{} : Bool}:
  match two:
    case True{}:
      %Lemmas.u32_to_nat_inj(2, t, MNat.eq_of_is_eq(2n, U32.to_nat(t), test)) : {row(e, _) == True{} : Bool}
      BM.and_left(row(e, 2), row(e, 3), both)
    case False{}:
      +n = U32.to_nat(t)
      +ge = MNat.succ_le_of_lt(2n, n, H.lt_of_le_ne(2n, n, lo, test))
      %Lemmas.u32_to_nat_inj(3, t, MNat.le_antisymm(3n, n, ge, MNat.le_of_lt_succ(n, 3n, hi))) : {row(e, _) == True{} : Bool}
      BM.and_right(row(e, 2), row(e, 3), both)

def s15(+u: Unit) -> {U32.shln(1, 15n) == 32768 : U32}:
  {==}

def p15(+u: Unit) -> {U32.to_nat(32768) == Lemmas.pow2(15n) : Nat}:
  %s15(Unit{}) : {U32.to_nat(_) == Lemmas.pow2(15n) : Nat}
  Field.shln_one_nat(15n, {==})

def same(+x: U32, +y: U32, eq: {x == y : U32}) -> {U32.is_eq(x, y) == True{} : Bool}:
  %eq : {U32.is_eq(x, _) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(x, x), Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), Lemmas.u32_is_eq_nat(x, x)) : {_ == True{} : Bool}
  MNat.is_eq_refl(U32.to_nat(x))

def offset(+d: U32, +b: U32, +e: U32, +r: Nat, +split: {Nat.add(U32.to_nat(b), r) == U32.to_nat(d) : Nat},
    fit: MNat.lt(r, Lemmas.pow2(U32.to_nat(e))), width: MNat.le(U32.to_nat(e), 32n)) ->
    L.And({U32.is_eq(B.u32of(T.field(e, (d - b : U32))), (d - b : U32)) == True{} : Bool}, {U32.is_eq((b + (d - b) : U32), d) == True{} : Bool}):
  +v = (d - b : U32)
  +a = U32.to_nat(b)
  +n = U32.to_nat(d)
  +le : MNat.le(a, n) = (%split : MNat.le(a, _); MNat.le_add_right(a, r))
  +sub : {U32.to_nat(v) == r : Nat} = (
    %Equal.sym(Nat, U32.to_nat(v), Nat.sub(n, a), Lemmas.u32_sub_nat(d, b, le)) : {_ == r : Nat}
    %split : {Nat.sub(_, a) == r : Nat}
    MNat.add_sub_cancel_left(a, r))
  +small : MNat.lt(U32.to_nat(v), Lemmas.pow2(U32.to_nat(e))) = (%Equal.sym(Nat, U32.to_nat(v), r, sub) : MNat.lt(_, Lemmas.pow2(U32.to_nat(e))); fit)
  +field : {B.u32of(T.field(e, v)) == v : U32} = (
    %B.field(e, v) : {_ == v : U32}
    Field.and_mask_small(v, e, width, small))
  +sum : {Nat.add(a, U32.to_nat(v)) == n : Nat} = (%Equal.sym(Nat, U32.to_nat(v), r, sub) : {Nat.add(a, _) == n : Nat}; split)
  +add = Lemmas.u32_add_nat(b, v, (%Equal.sym(Nat, Nat.add(a, U32.to_nat(v)), n, sum) : MNat.lt(_, Lemmas.pow2(32n)); Lemmas.u32_to_nat_lt(d)))
  (same(B.u32of(T.field(e, v)), v, field), same((b + v : U32), d, Lemmas.u32_to_nat_inj((b + v : U32), d, Equal.trans(Nat, U32.to_nat((b + v : U32)), Nat.add(a, U32.to_nat(v)), n, add, sum))))

def combine(+d: U32, +ds: U32, +b: U32, +u: U32, ok: {andl(checks(ds, b, u, True{}, True{})) == True{} : Bool},
    facts: L.And({U32.is_eq(B.u32of(T.field(u, (d - b : U32))), (d - b : U32)) == True{} : Bool}, {U32.is_eq((b + (d - b) : U32), d) == True{} : Bool})) ->
    {andl(distance(d, Z.Cx{ds, b, u})) == True{} : Bool}:
  (ef, es) = facts
  +v = (d - b : U32)
  %Equal.sym(Bool, U32.is_eq(B.u32of(T.field(u, v)), v), True{}, ef) : {andl(checks(ds, b, u, _, U32.is_eq((b + v : U32), d))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq((b + v : U32), d), True{}, es) : {andl(checks(ds, b, u, True{}, _)) == True{} : Bool}
  ok

def base_nat(+s: U32, +q: Nat, +shift: {U32.to_nat(s) == q : Nat}, +bits: Nat, eq: {bits == 32n : Nat},
    lim: MNat.lt(1n+q, Lemmas.pow2(bits))) -> {U32.to_nat((1 + s : U32)) == 1n+q : Nat}:
  +fit : MNat.lt(Nat.add(U32.to_nat(1), U32.to_nat(s)), Lemmas.pow2(bits)) = (
    %Equal.sym(Nat, U32.to_nat(s), q, shift) : MNat.lt(1n+_, Lemmas.pow2(bits))
    lim)
  %shift : {U32.to_nat((1 + s : U32)) == 1n+_ : Nat}
  Lemmas.u32_add_nat(1, s, (%eq : MNat.lt(Nat.add(U32.to_nat(1), U32.to_nat(s)), Lemmas.pow2(_)); fit))

def group(+d: U32, +e: Nat, +x: U32, prev: {1n+U32.to_nat(x) == U32.to_nat(d) : Nat},
    +bound: MNat.lt(e, 14n), span: Cap.Floor(x, 1n+e), ex: {(d - 1 : U32) == x : U32}) ->
    {andl(distance(d, Z.cx.distance.group(d, e))) == True{} : Bool}:
  (nz, zero) = span
  +t = U32.shrn(x, e)
  +ok = select_row(Nat.is_eq(2n, U32.to_nat(t)), t, e, {==}, Cap.nonzero.bound(t, 1n, nz), Cap.zero.bound(t, 2n, zero),
    rows_at(14n, Nat.is_eq(1n+e, 14n), e, {==}, bound, {==}))
  +q = Nat.mul(U32.to_nat(t), Lemmas.pow2(e))
  +r = Cap.remainder(x, e)
  +s = U32.shln(t, e)
  +b = (1 + s : U32)
  +part = Cap.quotient(x, e)
  +split : {Nat.add(1n+q, r) == U32.to_nat(d) : Nat} = (%Equal.sym(Nat, Nat.add(q, r), U32.to_nat(x), part) : {1n+_ == U32.to_nat(d) : Nat}; prev)
  +le : MNat.le(1n+q, U32.to_nat(d)) = (%split : MNat.le(1n+q, _); MNat.le_add_right(1n+q, r))
  +lim = MNat.lt_of_le_of_lt(1n+q, U32.to_nat(d), Lemmas.pow2(32n), le, Lemmas.u32_to_nat_lt(d))
  +shift = Field.shln_nat(t, e, MNat.lt_trans(q, 1n+q, Lemmas.pow2(32n), MNat.lt_succ_self(q), lim))
  +base = base_nat(s, q, shift, 32n, {==}, lim)
  +width = MNat.le_of_lt(e, 32n, MNat.lt_trans(e, 14n, 32n, bound, {==}))
  +ee = Lemmas.u32_to_from_nat(e, MNat.lt_trans(e, 14n, Lemmas.pow2(32n), bound, MNat.lt_trans(14n, 32n, Lemmas.pow2(32n), {==}, Lemmas.u32_to_nat_lt(32))))
  +u = U32.from_nat(e)
  +facts = offset(d, b, u, r, (%Equal.sym(Nat, U32.to_nat(b), 1n+q, base) : {Nat.add(_, r) == U32.to_nat(d) : Nat}; split),
    (%Equal.sym(Nat, U32.to_nat(u), e, ee) : MNat.lt(r, Lemmas.pow2(_)); Field.low_lt(32n, e, Field.word(x))),
    (%Equal.sym(Nat, U32.to_nat(u), e, ee) : MNat.le(_, 32n); width))
  %Equal.sym(U32, (d - 1 : U32), x, ex) : {andl(distance(d, Z.Cx{(2 * u + U32.shrn(_, e) : U32), (1 + U32.shln(U32.shrn(_, e), e) : U32), u})) == True{} : Bool}
  combine(d, (2 * u + t : U32), b, u, ok, facts)

def large(i: Nat, +d: U32, +x: U32, prev: {1n+U32.to_nat(x) == U32.to_nat(d) : Nat}, lo: MNat.le(4n, U32.to_nat(x)),
    +limit: Nat, size: {limit == 15n : Nat}, hi: MNat.lt(U32.to_nat(x), Lemmas.pow2(limit)), span: Cap.Floor(x, i), ex: {(d - 1 : U32) == x : U32}) ->
    {andl(distance(d, Z.cx.distance.group(d, Nat.sub(i, 1n)))) == True{} : Bool}:
  match i:
    case 0n:
      (_, zero) = span
      Empty.absurd({andl(distance(d, Z.cx.distance.group(d, 0n))) == True{} : Bool},
        MNat.lt_irrefl(4n)(MNat.lt_of_le_of_lt(4n, U32.to_nat(x), 4n, lo, MNat.lt_trans(U32.to_nat(x), 2n, 4n, Cap.zero.bound(x, 1n, zero), {==}))))
    case 1n++e:
      (+nz, +zero) = span
      +lower = Cap.nonzero.bound(x, 1n+e, nz)
      +depth : MNat.lt(1n+e, 15n) = (
        %size : MNat.lt(1n+e, _)
        O.pow2_lt_inv.pick(Nat.is_lt(1n+e, limit), 1n+e, limit, {==}, MNat.lt_of_le_of_lt(Lemmas.pow2(1n+e), U32.to_nat(x), Lemmas.pow2(limit), lower, hi)))
      %Equal.sym(Nat, Nat.sub(e, 0n), e, MNat.sub_zero(e)) : {andl(distance(d, Z.cx.distance.group(d, _))) == True{} : Bool}
      group(d, e, x, prev, MNat.lt_of_succ_le(e, 14n, MNat.le_of_lt_succ(1n+e, 14n, depth)), (nz, zero), ex)

def small(n: Nat, +d: U32, eq: {U32.to_nat(d) == 1n+n : Nat}, hi: MNat.le(n, 3n)) -> {dchk(d) == True{} : Bool}:
  match n:
    case 0n:
      %Lemmas.u32_to_nat_inj(1, d, Equal.sym(Nat, U32.to_nat(d), 1n, eq)) : {dchk(_) == True{} : Bool}
      {==}
    case 1n+p:
      match p:
        case 0n:
          %Lemmas.u32_to_nat_inj(2, d, Equal.sym(Nat, U32.to_nat(d), 2n, eq)) : {dchk(_) == True{} : Bool}
          {==}
        case 1n+q:
          match q:
            case 0n:
              %Lemmas.u32_to_nat_inj(3, d, Equal.sym(Nat, U32.to_nat(d), 3n, eq)) : {dchk(_) == True{} : Bool}
              {==}
            case 1n++r:
              +z = MNat.le_zero_eq(r, MNat.le_of_succ_le_succ(r, 0n, MNat.le_of_succ_le_succ(1n+r, 1n, MNat.le_of_succ_le_succ(2n+r, 2n, hi))))
              %Lemmas.u32_to_nat_inj(4, d, (%z : {4n+_ == U32.to_nat(d) : Nat}; Equal.sym(Nat, U32.to_nat(d), 4n+r, eq))) : {dchk(_) == True{} : Bool}
              {==}

def choose(s: Bool, +d: U32, +test: {U32.is_le(d, 4) == s : Bool}, +prev: {1n+U32.to_nat((d - 1 : U32)) == U32.to_nat(d) : Nat},
    +limit: Nat, size: {limit == 15n : Nat}, +cap: Nat, power: {cap == Lemmas.pow2(limit) : Nat}, h32: MNat.le(U32.to_nat(d), cap)) -> {dchk(d) == True{} : Bool}:
  match s:
    case True{}:
      +n = U32.to_nat((d - 1 : U32))
      +eq = Equal.sym(Nat, 1n+n, U32.to_nat(d), prev)
      small(n, d, eq, MNat.le_of_succ_le_succ(n, 3n, (%eq : MNat.le(_, 4n); W.le.nat(d, 4, test))))
    case False{}:
      +x = (d - 1 : U32)
      +n = U32.to_nat(x)
      +gt = MNat.lt_of_not_le(U32.to_nat(d), 4n, (%Lemmas.u32_is_le_nat(d, 4) : {_ == False{} : Bool}; test))
      +eq = Equal.sym(Nat, 1n+n, U32.to_nat(d), prev)
      +lo = MNat.le_of_lt_succ(4n, n, (%eq : MNat.lt(4n, _); gt))
      +hi = MNat.lt_of_succ_le(n, Lemmas.pow2(limit), (%eq : MNat.le(_, Lemmas.pow2(limit)); %power : MNat.le(U32.to_nat(d), _); h32))
      +nz = W.ne.gt(x, 0, W.u32.lt(0, x, MNat.lt_of_lt_of_le(0n, 4n, n, {==}, lo)))
      %Equal.sym(Bool, U32.is_le(d, 4), False{}, test) : {andl(distance(d, Z.cx.distance.small(_, d))) == True{} : Bool}
      large(U32.log2(x), d, x, prev, lo, limit, size, hi, Cap.floor(x, (%Equal.sym(Bool, U32.is_eq(x, 0), False{}, nz) : {Bool.not(_) == True{} : Bool}; {==})), {==})

def d_ok(+d: U32, hd0: MNat.lt(0n, U32.to_nat(d)), hd32: MNat.le(U32.to_nat(d), U32.to_nat(32768))) -> {dchk(d) == True{} : Bool}:
  +prev = W.prev.nat(d, (d - 1 : U32), {==}, W.u32.le(1, d, MNat.succ_le_of_lt(0n, U32.to_nat(d), hd0)))
  choose(U32.is_le(d, 4), d, {==}, prev, 15n, {==}, U32.to_nat(32768), p15(Unit{}), hd32)

# ---- the distance table

def tlist(+ds: U32) -> List<&2, Bool>:
  [U32.is_eq(Z.nth(Z.dist.base(), ds), tb(ds)), U32.is_eq(Z.nth(Z.dist.extra(), ds), te(ds))]

def tchk(+ds: U32) -> Bool:
  andl(tlist(ds))

def tall(k: Nat, +v: U32) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(tchk(v), tall(p, (v + 1 : U32)))

def tall_ok(+u: Unit) -> {tall(30n, 0) == True{} : Bool}:
  {==}

def t_at.go(k: Nat, eq: Bool, +v0: U32, +v: U32, +ee: {Nat.is_eq(U32.to_nat(v0), U32.to_nat(v)) == eq : Bool}, +hlo: MNat.le(U32.to_nat(v0), U32.to_nat(v)), +hhi: MNat.lt(U32.to_nat(v), Nat.add(U32.to_nat(v0), k)), +e: {tall(k, v0) == True{} : Bool}) -> {tchk(v) == True{} : Bool}:
  match k eq:
    case 0n _:
      Empty.absurd({tchk(v) == True{} : Bool}, H.none_below(U32.to_nat(v0), U32.to_nat(v), hlo, hhi))
    case 1n+ +p True{}:
      %H.u32_eq(v0, v, ee) : {tchk(_) == True{} : Bool}
      BM.and_left(tchk(v0), tall(p, (v0 + 1 : U32)), e)
    case 1n+ +p False{}:
      +v1 = (v0 + 1 : U32)
      +hlt : MNat.lt(U32.to_nat(v0), U32.to_nat(v)) = H.lt_of_le_ne(U32.to_nat(v0), U32.to_nat(v), hlo, ee)
      +e1 : {U32.to_nat(v1) == 1n+U32.to_nat(v0) : Nat} = H.succ_u32(v0, v, hlt)
      +hlo1 : MNat.le(U32.to_nat(v1), U32.to_nat(v)) = (%Equal.sym(Nat, U32.to_nat(v1), 1n+U32.to_nat(v0), e1) : MNat.le(_, U32.to_nat(v)); MNat.succ_le_of_lt(U32.to_nat(v0), U32.to_nat(v), hlt))
      +hhi1 : MNat.lt(U32.to_nat(v), Nat.add(U32.to_nat(v1), p)) = (
        %Equal.sym(Nat, U32.to_nat(v1), 1n+U32.to_nat(v0), e1) : MNat.lt(U32.to_nat(v), Nat.add(_, p))
        %MNat.add_succ(U32.to_nat(v0), p) : MNat.lt(U32.to_nat(v), _)
        hhi)
      t_at.go(p, Nat.is_eq(U32.to_nat(v1), U32.to_nat(v)), v1, v, {==}, hlo1, hhi1, BM.and_right(tchk(v0), tall(p, v1), e))

def t_at(+ds: U32, +h: MNat.lt(U32.to_nat(ds), 30n)) -> {tchk(ds) == True{} : Bool}:
  t_at.go(30n, Nat.is_eq(U32.to_nat(0), U32.to_nat(ds)), 0, ds, {==}, MNat.zero_le(U32.to_nat(ds)), h, tall_ok(Unit{}))
