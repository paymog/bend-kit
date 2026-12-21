# Deflate copy tokens decode to the original length and distance.
import Base
import ./zlib.bend as Z
import ./bit-proof.bend as B
import ./huff-proof.bend as H
import ./tok-proof.bend as T
import ./loop-proof.bend as L
import ./distance-proof.bend as D
import ./length-proof.bend as Length
import ./out-proof.bend as O
import ../regex/capture-capacity-proof.bend as Cap
import ../encoding/utf8-arithmetic-proof.bend as W
import ../bits/field-proof.bend as Field
import ../bytes/canonical-model.bend as BM
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- lengths 3 to 258

def checks(+ls: U32, +le: U32, field: Bool, sum: Bool) -> List<&2, Bool>:
  [Bool.not(U32.is_lt(ls, 256)), Bool.not(U32.is_eq(ls, 256)), U32.is_le(ls, 285), Nat.is_lt(U32.to_nat(ls), 286n), U32.is_eq(Z.nth(Z.len.extra(), (ls - 257 : U32)), le), Nat.is_le(U32.to_nat(le), 32n), field, sum]

def length(+v: U32, +c: Z.Cx) -> List<&2, Bool>:
  +ls = (D.ci(c) + 257 : U32)
  +le = D.ce(c)
  +lv = (v - D.cb(c) : U32)
  checks(ls, le, U32.is_eq(B.u32of(T.field(le, lv)), lv), U32.is_eq(L.LEN(ls, lv), v))

def llist(+v: U32) -> List<&2, Bool>:
  length(v, Z.cx.length(v))

def lchk(+v: U32) -> Bool:
  D.andl(llist(v))

# Check the two tables once per code, independently of the low bits.
def row(+e: Nat, +t: U32) -> Bool:
  +u = U32.from_nat(e)
  +ls = (4 * u + t + 257 : U32)
  +b = (3 + U32.shln(t, e) : U32)
  Bool.and(U32.is_eq(Z.nth(Z.len.base(), (ls - 257 : U32)), b), D.andl(checks(ls, u, True{}, True{})))

def range(~f: @+e: Nat -> @+v: U32 -> Bool, k: Nat, +e: Nat, +v: U32) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(f(e, v), range(~f, p, e, (v + 1 : U32)))

def at(~f: @+e: Nat -> @+v: U32 -> Bool, k: Nat, eq: Bool, +e: Nat, +v0: U32, +v: U32,
    ee: {Nat.is_eq(U32.to_nat(v0), U32.to_nat(v)) == eq : Bool}, hlo: MNat.le(U32.to_nat(v0), U32.to_nat(v)),
    hhi: MNat.lt(U32.to_nat(v), Nat.add(U32.to_nat(v0), k)), ok: {range(~f, k, e, v0) == True{} : Bool}) -> {f(e, v) == True{} : Bool}:
  match k eq:
    case 0n _:
      Empty.absurd({f(e, v) == True{} : Bool}, H.none_below(U32.to_nat(v0), U32.to_nat(v), hlo, hhi))
    case 1n+ +p True{}:
      %H.u32_eq(v0, v, ee) : {f(e, _) == True{} : Bool}
      BM.and_left(f(e, v0), range(~f, p, e, (v0 + 1 : U32)), ok)
    case 1n+ +p False{}:
      +v1 = (v0 + 1 : U32)
      +hlt = H.lt_of_le_ne(U32.to_nat(v0), U32.to_nat(v), hlo, ee)
      +e1 = H.succ_u32(v0, v, hlt)
      +hlo1 : MNat.le(U32.to_nat(v1), U32.to_nat(v)) = (%Equal.sym(Nat, U32.to_nat(v1), 1n+U32.to_nat(v0), e1) : MNat.le(_, U32.to_nat(v)); MNat.succ_le_of_lt(U32.to_nat(v0), U32.to_nat(v), hlt))
      +hhi1 : MNat.lt(U32.to_nat(v), Nat.add(U32.to_nat(v1), p)) = (
        %Equal.sym(Nat, U32.to_nat(v1), 1n+U32.to_nat(v0), e1) : MNat.lt(U32.to_nat(v), Nat.add(_, p))
        %MNat.add_succ(U32.to_nat(v0), p) : MNat.lt(U32.to_nat(v), _)
        hhi)
      at(~f, p, Nat.is_eq(U32.to_nat(v1), U32.to_nat(v)), e, v1, v, {==}, hlo1, hhi1, BM.and_right(f(e, v0), range(~f, p, e, v1), ok))

def rows(k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++p:
      Bool.and(range(~row, 4n, p, 4), rows(p))

def rows_at(k: Nat, last: Bool, +e: Nat, test: {Nat.is_eq(1n+e, k) == last : Bool},
    bound: MNat.lt(e, k), ok: {rows(k) == True{} : Bool}) -> {range(~row, 4n, e, 4) == True{} : Bool}:
  match k last:
    case 0n _:
      Empty.absurd({range(~row, 4n, e, 4) == True{} : Bool}, H.none_below(0n, e, MNat.zero_le(e), bound))
    case 1n++p True{}:
      %Equal.sym(Nat, e, p, MNat.eq_of_is_eq(e, p, test)) : {range(~row, 4n, _, 4) == True{} : Bool}
      BM.and_left(range(~row, 4n, p, 4), rows(p), ok)
    case 1n++p False{}:
      rows_at(p, Nat.is_eq(1n+e, p), e, {==}, H.lt_of_le_ne(e, p, MNat.le_of_lt_succ(e, p, bound), test),
        BM.and_right(range(~row, 4n, p, 4), rows(p), ok))

def rows_ok(+u: Unit) -> {rows(6n) == True{} : Bool}:
  {==}

def small(+e: Nat, +v: U32) -> Bool:
  lchk(v)

def small_ok(+u: Unit) -> {range(~small, 8n, 0n, 3) == True{} : Bool}:
  {==}

def max_ok(+u: Unit) -> {lchk(258) == True{} : Bool}:
  {==}

def u32eq(+x: U32, +y: U32, +e: {U32.is_eq(x, y) == True{} : Bool}) -> {x == y : U32}:
  +e2 : {Nat.is_eq(U32.to_nat(x), U32.to_nat(y)) == True{} : Bool} = (%Lemmas.u32_is_eq_nat(x, y) : {_ == True{} : Bool}; e)
  Lemmas.u32_to_nat_inj(x, y, MNat.eq_of_is_eq(U32.to_nat(x), U32.to_nat(y), e2))

def combine(+v: U32, +i: U32, +b: U32, +u: U32,
    +ok: {Bool.and(U32.is_eq(Z.nth(Z.len.base(), ((i + 257) - 257 : U32)), b), D.andl(checks((i + 257 : U32), u, True{}, True{}))) == True{} : Bool},
    facts: L.And({U32.is_eq(B.u32of(T.field(u, (v - b : U32))), (v - b : U32)) == True{} : Bool}, {U32.is_eq((b + (v - b) : U32), v) == True{} : Bool})) ->
    {D.andl(length(v, Z.Cx{i, b, u})) == True{} : Bool}:
  (ef, es) = facts
  +ls = (i + 257 : U32)
  +lv = (v - b : U32)
  +base = Z.nth(Z.len.base(), (ls - 257 : U32))
  +rest = D.andl(checks(ls, u, True{}, True{}))
  +eq = u32eq(base, b, BM.and_left(U32.is_eq(base, b), rest, ok))
  +sum : {U32.is_eq(L.LEN(ls, lv), v) == True{} : Bool} = (%Equal.sym(U32, base, b, eq) : {U32.is_eq((_ + lv : U32), v) == True{} : Bool}; es)
  %Equal.sym(Bool, U32.is_eq(B.u32of(T.field(u, lv)), lv), True{}, ef) : {D.andl(checks(ls, u, _, U32.is_eq(L.LEN(ls, lv), v))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(L.LEN(ls, lv), v), True{}, sum) : {D.andl(checks(ls, u, True{}, _)) == True{} : Bool}
  BM.and_right(U32.is_eq(base, b), rest, ok)

def base_nat(+s: U32, +q: Nat, +shift: {U32.to_nat(s) == q : Nat}, +bits: Nat, eq: {bits == 32n : Nat},
    lim: MNat.lt(3n+q, Lemmas.pow2(bits))) -> {U32.to_nat((3 + s : U32)) == 3n+q : Nat}:
  +fit : MNat.lt(Nat.add(U32.to_nat(3), U32.to_nat(s)), Lemmas.pow2(bits)) = (
    %Equal.sym(Nat, U32.to_nat(s), q, shift) : MNat.lt(3n+_, Lemmas.pow2(bits))
    lim)
  %shift : {U32.to_nat((3 + s : U32)) == 3n+_ : Nat}
  Lemmas.u32_add_nat(3, s, (%eq : MNat.lt(Nat.add(U32.to_nat(3), U32.to_nat(s)), Lemmas.pow2(_)); fit))

def group(+v: U32, +e: Nat, +x: U32, prev: {3n+U32.to_nat(x) == U32.to_nat(v) : Nat},
    +bound: MNat.lt(e, 6n), span: Cap.Floor(x, 2n+e), ex: {(v - 3 : U32) == x : U32}) ->
    {D.andl(length(v, Z.cx.length.group(v, e))) == True{} : Bool}:
  (nz, zero) = span
  +t = U32.shrn(x, e)
  +ok = at(~row, 4n, Nat.is_eq(4n, U32.to_nat(t)), e, 4, t, {==}, Cap.nonzero.bound(t, 2n, nz), Cap.zero.bound(t, 3n, zero),
    rows_at(6n, Nat.is_eq(1n+e, 6n), e, {==}, bound, rows_ok(Unit{})))
  +q = Nat.mul(U32.to_nat(t), Lemmas.pow2(e))
  +r = Cap.remainder(x, e)
  +s = U32.shln(t, e)
  +b = (3 + s : U32)
  +part = Cap.quotient(x, e)
  +split : {Nat.add(3n+q, r) == U32.to_nat(v) : Nat} = (%Equal.sym(Nat, Nat.add(q, r), U32.to_nat(x), part) : {3n+_ == U32.to_nat(v) : Nat}; prev)
  +le : MNat.le(3n+q, U32.to_nat(v)) = (%split : MNat.le(3n+q, _); MNat.le_add_right(3n+q, r))
  +lim = MNat.lt_of_le_of_lt(3n+q, U32.to_nat(v), Lemmas.pow2(32n), le, Lemmas.u32_to_nat_lt(v))
  +shift = Field.shln_nat(t, e, MNat.lt_of_le_of_lt(q, 3n+q, Lemmas.pow2(32n), MNat.le_add_left(q, 3n), lim))
  +base = base_nat(s, q, shift, 32n, {==}, lim)
  +width = MNat.le_of_lt(e, 32n, MNat.lt_trans(e, 6n, 32n, bound, {==}))
  +ee = Lemmas.u32_to_from_nat(e, MNat.lt_trans(e, 6n, Lemmas.pow2(32n), bound, MNat.lt_trans(6n, 32n, Lemmas.pow2(32n), {==}, Lemmas.u32_to_nat_lt(32))))
  +u = U32.from_nat(e)
  +facts = D.offset(v, b, u, r, (%Equal.sym(Nat, U32.to_nat(b), 3n+q, base) : {Nat.add(_, r) == U32.to_nat(v) : Nat}; split),
    (%Equal.sym(Nat, U32.to_nat(u), e, ee) : MNat.lt(r, Lemmas.pow2(_)); Field.low_lt(32n, e, Field.word(x))),
    (%Equal.sym(Nat, U32.to_nat(u), e, ee) : MNat.le(_, 32n); width))
  %Equal.sym(U32, (v - 3 : U32), x, ex) : {D.andl(length(v, Z.Cx{(4 * u + U32.shrn(_, e) : U32), (3 + U32.shln(U32.shrn(_, e), e) : U32), u})) == True{} : Bool}
  combine(v, (4 * u + t : U32), b, u, ok, facts)

def large(i: Nat, +v: U32, +x: U32, prev: {3n+U32.to_nat(x) == U32.to_nat(v) : Nat}, lo: MNat.le(8n, U32.to_nat(x)),
    hi: MNat.lt(U32.to_nat(x), 256n), span: Cap.Floor(x, i), ex: {(v - 3 : U32) == x : U32}) ->
    {D.andl(length(v, Z.cx.length.group(v, Nat.sub(i, 2n)))) == True{} : Bool}:
  match i:
    case 0n:
      (_, zero) = span
      Empty.absurd({D.andl(length(v, Z.cx.length.group(v, 0n))) == True{} : Bool},
        MNat.lt_irrefl(8n)(MNat.lt_of_le_of_lt(8n, U32.to_nat(x), 8n, lo, MNat.lt_trans(U32.to_nat(x), 2n, 8n, Cap.zero.bound(x, 1n, zero), {==}))))
    case 1n:
      (_, zero) = span
      Empty.absurd({D.andl(length(v, Z.cx.length.group(v, 0n))) == True{} : Bool},
        MNat.lt_irrefl(8n)(MNat.lt_of_le_of_lt(8n, U32.to_nat(x), 8n, lo, MNat.lt_trans(U32.to_nat(x), 4n, 8n, Cap.zero.bound(x, 2n, zero), {==}))))
    case 2n++e:
      (+nz, zero) = span
      +lower = Cap.nonzero.bound(x, 2n+e, nz)
      +depth = O.pow2_lt_inv.pick(Nat.is_lt(2n+e, 8n), 2n+e, 8n, {==}, MNat.lt_of_le_of_lt(Lemmas.pow2(2n+e), U32.to_nat(x), Lemmas.pow2(8n), lower, hi))
      +bound = MNat.lt_of_succ_le(e, 6n, MNat.le_of_succ_le_succ(1n+e, 6n, MNat.le_of_lt_succ(2n+e, 7n, depth)))
      %Equal.sym(Nat, Nat.sub(e, 0n), e, MNat.sub_zero(e)) : {D.andl(length(v, Z.cx.length.group(v, _))) == True{} : Bool}
      group(v, e, x, prev, bound, (nz, zero), ex)

def choose(s: Bool, +v: U32, +test: {U32.is_le(v, 10) == s : Bool}, +lo: MNat.le(3n, U32.to_nat(v)), +hi: MNat.lt(U32.to_nat(v), 258n)) -> {lchk(v) == True{} : Bool}:
  match s:
    case True{}:
      at(~small, 8n, Nat.is_eq(3n, U32.to_nat(v)), 0n, 3, v, {==}, lo, MNat.lt_succ_of_le(U32.to_nat(v), 10n, W.le.nat(v, 10, test)), small_ok(Unit{}))
    case False{}:
      +x = (v - 3 : U32)
      +n = U32.to_nat(x)
      +m = U32.to_nat(v)
      +prev : {3n+n == m : Nat} = (
        %Equal.sym(Nat, n, Nat.sub(m, 3n), Lemmas.u32_sub_nat(v, 3, lo)) : {3n+_ == m : Nat}
        %MNat.add_comm(Nat.sub(m, 3n), 3n) : {_ == m : Nat}
        MNat.sub_add_cancel(m, 3n, lo))
      +eq = Equal.sym(Nat, 3n+n, m, prev)
      +gt = MNat.lt_of_not_le(m, 10n, (%Lemmas.u32_is_le_nat(v, 10) : {_ == False{} : Bool}; test))
      +lower = MNat.le_of_succ_le_succ(8n, n, MNat.le_of_succ_le_succ(9n, 1n+n, MNat.le_of_succ_le_succ(10n, 2n+n, (%eq : MNat.le(11n, _); MNat.succ_le_of_lt(10n, m, gt)))))
      +upper = MNat.lt_of_succ_le(n, 256n, MNat.le_of_succ_le_succ(1n+n, 256n, MNat.le_of_succ_le_succ(2n+n, 257n, (%eq : MNat.le(_, 258n); MNat.le_of_lt(m, 258n, hi)))))
      +nz = W.ne.gt(x, 0, W.u32.lt(0, x, MNat.lt_of_lt_of_le(0n, 8n, n, {==}, lower)))
      %Equal.sym(Z.Cx, Z.cx.length(v), Z.cx.length.small(U32.is_le(v, 10), v), Length.dispatch(v, lo, hi)) : {D.andl(length(v, _)) == True{} : Bool}
      %Equal.sym(Bool, U32.is_le(v, 10), False{}, test) : {D.andl(length(v, Z.cx.length.small(_, v))) == True{} : Bool}
      large(U32.log2(x), v, x, prev, lower, upper, Cap.floor(x, (%Equal.sym(Bool, U32.is_eq(x, 0), False{}, nz) : {Bool.not(_) == True{} : Bool}; {==})), {==})

def last(eq: Bool, +v: U32, test: {Nat.is_eq(U32.to_nat(v), 258n) == eq : Bool}, lo: MNat.le(3n, U32.to_nat(v)), hi: MNat.le(U32.to_nat(v), 258n)) -> {lchk(v) == True{} : Bool}:
  match eq:
    case True{}:
      %Equal.sym(U32, v, 258, H.u32_eq(v, 258, test)) : {lchk(_) == True{} : Bool}
      max_ok(Unit{})
    case False{}:
      choose(U32.is_le(v, 10), v, {==}, lo, H.lt_of_le_ne(U32.to_nat(v), 258n, hi, test))

def l_at(+v: U32, +h3: MNat.le(U32.to_nat(3), U32.to_nat(v)), +h258: MNat.le(U32.to_nat(v), U32.to_nat(258))) -> {lchk(v) == True{} : Bool}:
  last(Nat.is_eq(U32.to_nat(v), 258n), v, {==}, h3, h258)

# ---- a copy token's fields

def not_true(b: Bool, +e: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, H.false_true(e))
    case False{}:
      {==}

# What inflate needs of a copy token's fields, whatever the code tables.
def CopyS(+ls: U32, +le: U32, +lv: U32, +ds: U32, +de: U32, +dv: U32) -> Data:
  L.And(L.And({U32.is_lt(ls, 256) == False{} : Bool}, L.And({U32.is_eq(ls, 256) == False{} : Bool}, L.And({U32.is_le(ls, 285) == True{} : Bool}, MNat.lt(U32.to_nat(ls), 286n)))), L.And(L.And({Z.nth(Z.len.extra(), (ls - 257 : U32)) == le : U32}, L.And(MNat.le(U32.to_nat(le), 32n), {B.u32of(T.field(le, lv)) == lv : U32})), L.And(L.And({U32.is_lt(ds, 30) == True{} : Bool}, MNat.lt(U32.to_nat(ds), 30n)), L.And({Z.nth(Z.dist.extra(), ds) == de : U32}, L.And(MNat.le(U32.to_nat(de), 32n), {B.u32of(T.field(de, dv)) == dv : U32})))))

def lsym(+v: U32) -> U32:
  (D.ci(Z.cx.length(v)) + 257 : U32)

def lext(+v: U32) -> U32:
  D.ce(Z.cx.length(v))

def lval(+v: U32) -> U32:
  (v - D.cb(Z.cx.length(v)) : U32)

def dsym(+d: U32) -> U32:
  D.ci(Z.cx.distance(d))

def dext(+d: U32) -> U32:
  D.ce(Z.cx.distance(d))

def dval(+d: U32) -> U32:
  (d - D.cb(Z.cx.distance(d)) : U32)

def copy_go(+len: U32, +d: U32, +la: D.AllT(llist(len)), +da: D.AllT(D.dlist(d)), +ta: D.AllT(D.tlist(dsym(d)))) -> L.And(CopyS(lsym(len), lext(len), lval(len), dsym(d), dext(d), dval(d)), L.And({L.LEN(lsym(len), lval(len)) == len : U32}, {L.DIST(dsym(d), dval(d)) == d : U32})):
  match la da ta:
    case Tuple{+c1, Tuple{+c2, Tuple{+c3, Tuple{+c4, Tuple{+c5, Tuple{+c6, Tuple{+c7, Tuple{+c8, u}}}}}}}} Tuple{+g1, Tuple{+g2, Tuple{+g3, Tuple{+g4, Tuple{+g5, Tuple{+g6, Tuple{+g7, w}}}}}}} Tuple{+t1, Tuple{+t2, z}}:
      +ls = lsym(len)
      +le = lext(len)
      +lv = lval(len)
      +ds = dsym(d)
      +de = dext(d)
      +dv = dval(d)
      +db = D.cb(Z.cx.distance(d))
      +ebase : {Z.nth(Z.dist.base(), ds) == db : U32} = Equal.trans(U32, Z.nth(Z.dist.base(), ds), D.tb(ds), db, u32eq(Z.nth(Z.dist.base(), ds), D.tb(ds), t1), Equal.sym(U32, db, D.tb(ds), u32eq(db, D.tb(ds), g3)))
      +eext : {Z.nth(Z.dist.extra(), ds) == de : U32} = Equal.trans(U32, Z.nth(Z.dist.extra(), ds), D.te(ds), de, u32eq(Z.nth(Z.dist.extra(), ds), D.te(ds), t2), Equal.sym(U32, de, D.te(ds), u32eq(de, D.te(ds), g4)))
      +edist : {L.DIST(ds, dv) == d : U32} = (%Equal.sym(U32, Z.nth(Z.dist.base(), ds), db, ebase) : {(_ + dv : U32) == d : U32}; u32eq((db + dv : U32), d, g7))
      (((not_true(U32.is_lt(ls, 256), c1), (not_true(U32.is_eq(ls, 256), c2), (c3, c4))), ((u32eq(Z.nth(Z.len.extra(), (ls - 257 : U32)), le, c5), (c6, u32eq(B.u32of(T.field(le, lv)), lv, c7))), ((g1, g2), (eext, (g5, u32eq(B.u32of(T.field(de, dv)), dv, g6)))))), (u32eq(L.LEN(ls, lv), len, c8), edist))

# es.copy's token for a length of 3 to 258 and a distance of 1 to 32768: inflate's tables give back the
# length and the distance.
def copy_s(+len: U32, +d: U32, +h3: MNat.le(U32.to_nat(3), U32.to_nat(len)), +h258: MNat.le(U32.to_nat(len), U32.to_nat(258)), +hd0: MNat.lt(0n, U32.to_nat(d)), +hd32: MNat.le(U32.to_nat(d), U32.to_nat(32768))) -> L.And(CopyS(lsym(len), lext(len), lval(len), dsym(d), dext(d), dval(d)), L.And({L.LEN(lsym(len), lval(len)) == len : U32}, {L.DIST(dsym(d), dval(d)) == d : U32})):
  +ed = D.d_ok(d, hd0, hd32)
  +g2 = BM.and_left(Nat.is_lt(U32.to_nat(dsym(d)), 30n), D.andl([U32.is_eq(D.cb(Z.cx.distance(d)), D.tb(dsym(d))), U32.is_eq(dext(d), D.te(dsym(d))), Nat.is_le(U32.to_nat(dext(d)), 32n), U32.is_eq(B.u32of(T.field(dext(d), dval(d))), dval(d)), U32.is_eq((D.cb(Z.cx.distance(d)) + dval(d) : U32), d)]), BM.and_right(U32.is_lt(dsym(d), 30), D.andl([Nat.is_lt(U32.to_nat(dsym(d)), 30n), U32.is_eq(D.cb(Z.cx.distance(d)), D.tb(dsym(d))), U32.is_eq(dext(d), D.te(dsym(d))), Nat.is_le(U32.to_nat(dext(d)), 32n), U32.is_eq(B.u32of(T.field(dext(d), dval(d))), dval(d)), U32.is_eq((D.cb(Z.cx.distance(d)) + dval(d) : U32), d)]), ed))
  copy_go(len, d, D.all_of(llist(len), l_at(len, h3, h258)), D.all_of(D.dlist(d), ed), D.all_of(D.tlist(dsym(d)), D.t_at(dsym(d), g2)))
