# deflate's length and distance codes against inflate's tables, checked by computation over every value.
import Base
import ./zlib.bend as Z
import ./bit-proof.bend as B
import ./huff-proof.bend as H
import ./tok-proof.bend as T
import ./loop-proof.bend as L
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

# ---- lengths 3 to 258

def llist(+v: U32) -> List<&2, Bool>:
  +c = Z.cx.length(v)
  +ls = (ci(c) + 257 : U32)
  +le = ce(c)
  +lv = (v - cb(c) : U32)
  [Bool.not(U32.is_lt(ls, 256)), Bool.not(U32.is_eq(ls, 256)), U32.is_le(ls, 285), Nat.is_lt(U32.to_nat(ls), 286n), U32.is_eq(Z.nth(Z.len.extra(), (ls - 257 : U32)), le), Nat.is_le(U32.to_nat(le), 32n), U32.is_eq(B.u32of(T.field(le, lv)), lv), U32.is_eq(L.LEN(ls, lv), v)]

def lchk(+v: U32) -> Bool:
  andl(llist(v))

def lall(k: Nat, +v: U32) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(lchk(v), lall(p, (v + 1 : U32)))

def lall_ok(+u: Unit) -> {lall(256n, 3) == True{} : Bool}:
  {==}

def l_at.go(k: Nat, eq: Bool, +v0: U32, +v: U32, +ee: {Nat.is_eq(U32.to_nat(v0), U32.to_nat(v)) == eq : Bool}, +hlo: MNat.le(U32.to_nat(v0), U32.to_nat(v)), +hhi: MNat.lt(U32.to_nat(v), Nat.add(U32.to_nat(v0), k)), +e: {lall(k, v0) == True{} : Bool}) -> {lchk(v) == True{} : Bool}:
  match k eq:
    case 0n _:
      Empty.absurd({lchk(v) == True{} : Bool}, H.none_below(U32.to_nat(v0), U32.to_nat(v), hlo, hhi))
    case 1n+ +p True{}:
      %H.u32_eq(v0, v, ee) : {lchk(_) == True{} : Bool}
      BM.and_left(lchk(v0), lall(p, (v0 + 1 : U32)), e)
    case 1n+ +p False{}:
      +v1 = (v0 + 1 : U32)
      +hlt : MNat.lt(U32.to_nat(v0), U32.to_nat(v)) = H.lt_of_le_ne(U32.to_nat(v0), U32.to_nat(v), hlo, ee)
      +e1 : {U32.to_nat(v1) == 1n+U32.to_nat(v0) : Nat} = H.succ_u32(v0, v, hlt)
      +hlo1 : MNat.le(U32.to_nat(v1), U32.to_nat(v)) = (%Equal.sym(Nat, U32.to_nat(v1), 1n+U32.to_nat(v0), e1) : MNat.le(_, U32.to_nat(v)); MNat.succ_le_of_lt(U32.to_nat(v0), U32.to_nat(v), hlt))
      +hhi1 : MNat.lt(U32.to_nat(v), Nat.add(U32.to_nat(v1), p)) = (
        %Equal.sym(Nat, U32.to_nat(v1), 1n+U32.to_nat(v0), e1) : MNat.lt(U32.to_nat(v), Nat.add(_, p))
        %MNat.add_succ(U32.to_nat(v0), p) : MNat.lt(U32.to_nat(v), _)
        hhi)
      l_at.go(p, Nat.is_eq(U32.to_nat(v1), U32.to_nat(v)), v1, v, {==}, hlo1, hhi1, BM.and_right(lchk(v0), lall(p, v1), e))

# Every length from 3 to 258 passes lchk.
def l_at(+v: U32, +h3: MNat.le(U32.to_nat(3), U32.to_nat(v)), +h258: MNat.le(U32.to_nat(v), U32.to_nat(258))) -> {lchk(v) == True{} : Bool}:
  l_at.go(256n, Nat.is_eq(U32.to_nat(3), U32.to_nat(v)), 3, v, {==}, h3, MNat.lt_succ_of_le(U32.to_nat(v), U32.to_nat(258), h258), lall_ok(Unit{}))

# ---- distances 1 to 32768

def te(+ds: U32) -> U32:
  Bool.pick(U32, U32.is_lt(ds, 4), 0, (U32.shrn(ds, 1n) - 1 : U32))

def tb(+ds: U32) -> U32:
  Bool.pick(U32, U32.is_lt(ds, 4), (ds + 1 : U32), (1 + U32.shln((2 + (ds .&. 1) : U32), U32.to_nat(te(ds))) : U32))

def dlist(+d: U32) -> List<&2, Bool>:
  +c = Z.cx.distance(d)
  +ds = ci(c)
  +db = cb(c)
  +de = ce(c)
  +dv = (d - db : U32)
  [U32.is_lt(ds, 30), Nat.is_lt(U32.to_nat(ds), 30n), U32.is_eq(db, tb(ds)), U32.is_eq(de, te(ds)), Nat.is_le(U32.to_nat(de), 32n), U32.is_eq(B.u32of(T.field(de, dv)), dv), U32.is_eq((db + dv : U32), d)]

def dchk(+d: U32) -> Bool:
  andl(dlist(d))

def dall(k: Nat, +v: U32) -> Bool:
  match k:
    case 0n:
      dchk(v)
    case 1n+ +p:
      Bool.and(dall(p, v), dall(p, (v + U32.shln(1, p) : U32)))

def dall_ok(+u: Unit) -> {dall(15n, 1) == True{} : Bool}:
  {==}

def half(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      Lemmas.pow2(p)

def d_at(k: Nat, c: Bool, +v0: U32, +v: U32, +ec: {Nat.is_lt(U32.to_nat(v), Nat.add(U32.to_nat(v0), half(k))) == c : Bool}, +hlo: MNat.le(U32.to_nat(v0), U32.to_nat(v)), +hhi: MNat.lt(U32.to_nat(v), Nat.add(U32.to_nat(v0), Lemmas.pow2(k))), +hk: MNat.le(k, 31n), +n32: Nat, +e32: {n32 == 32n : Nat}, +e: {dall(k, v0) == True{} : Bool}) -> {dchk(v) == True{} : Bool}:
  match k c:
    case 0n _:
      +V0 = U32.to_nat(v0)
      +V = U32.to_nat(v)
      +hle : MNat.le(V, V0) = MNat.le_of_lt_succ(V, V0, (%MNat.add_comm(V0, 1n) : MNat.lt(V, _); hhi))
      %Lemmas.u32_to_nat_inj(v0, v, MNat.le_antisymm(V0, V, hlo, hle)) : {dchk(_) == True{} : Bool}
      e
    case 1n+ +p True{}:
      d_at(p, Nat.is_lt(U32.to_nat(v), Nat.add(U32.to_nat(v0), half(p))), v0, v, {==}, hlo, ec, MNat.le_trans(p, 1n+p, 31n, MNat.le_succ(p), hk), n32, e32, BM.and_left(dall(p, v0), dall(p, (v0 + U32.shln(1, p) : U32)), e))
    case 1n+ +p False{}:
      +V0 = U32.to_nat(v0)
      +V = U32.to_nat(v)
      +P = Lemmas.pow2(p)
      +sh = U32.shln(1, p)
      +v1 = (v0 + sh : U32)
      +esh : {U32.to_nat(sh) == P : Nat} = Field.shln_one_nat(p, MNat.lt_of_lt_of_le(p, 1n+p, 32n, MNat.lt_succ_self(p), MNat.le_trans(1n+p, 31n, 32n, hk, MNat.le_succ(31n))))
      +hge : MNat.le(Nat.add(V0, P), V) = MNat.le_of_not_lt(V, Nat.add(V0, P), ec)
      +hv : MNat.lt(V, Lemmas.pow2(n32)) = (%Equal.sym(Nat, n32, 32n, e32) : MNat.lt(V, Lemmas.pow2(_)); Lemmas.u32_to_nat_lt(v))
      +hsum : MNat.lt(Nat.add(V0, U32.to_nat(sh)), Lemmas.pow2(n32)) = (
        %Equal.sym(Nat, U32.to_nat(sh), P, esh) : MNat.lt(Nat.add(V0, _), Lemmas.pow2(n32))
        MNat.lt_of_le_of_lt(Nat.add(V0, P), V, Lemmas.pow2(n32), hge, hv))
      +e1 : {U32.to_nat(v1) == Nat.add(V0, P) : Nat} = Equal.trans(Nat, U32.to_nat(v1), Nat.add(V0, U32.to_nat(sh)), Nat.add(V0, P), Lemmas.u32_add_nat(v0, sh, (%e32 : MNat.lt(Nat.add(V0, U32.to_nat(sh)), Lemmas.pow2(_)); hsum)), Equal.cong(Nat, Nat, x => Nat.add(V0, x), U32.to_nat(sh), P, esh))
      +hlo1 : MNat.le(U32.to_nat(v1), V) = (%Equal.sym(Nat, U32.to_nat(v1), Nat.add(V0, P), e1) : MNat.le(_, V); hge)
      +hhi1 : MNat.lt(V, Nat.add(U32.to_nat(v1), P)) = (
        %Equal.sym(Nat, U32.to_nat(v1), Nat.add(V0, P), e1) : MNat.lt(V, Nat.add(_, P))
        %Equal.sym(Nat, Nat.add(Nat.add(V0, P), P), Nat.add(V0, Nat.add(P, P)), MNat.add_assoc(V0, P, P)) : MNat.lt(V, _)
        %MNat.double_eq_add(P) : MNat.lt(V, Nat.add(V0, _))
        hhi)
      d_at(p, Nat.is_lt(V, Nat.add(U32.to_nat(v1), half(p))), v1, v, {==}, hlo1, hhi1, MNat.le_trans(p, 1n+p, 31n, MNat.le_succ(p), hk), n32, e32, BM.and_right(dall(p, v0), dall(p, v1), e))

def s15(+u: Unit) -> {U32.shln(1, 15n) == 32768 : U32}:
  {==}

def p15(+u: Unit) -> {U32.to_nat(32768) == Lemmas.pow2(15n) : Nat}:
  %s15(Unit{}) : {U32.to_nat(_) == Lemmas.pow2(15n) : Nat}
  Field.shln_one_nat(15n, {==})

def one_add(+X: Nat) -> {Nat.add(U32.to_nat(1), X) == 1n+X : Nat}:
  {==}

# Every distance from 1 to 32768 passes dchk.
def d_ok(+d: U32, +h1: MNat.lt(0n, U32.to_nat(d)), +h32: MNat.le(U32.to_nat(d), U32.to_nat(32768)), +n32: Nat, +e32: {n32 == 32n : Nat}) -> {dchk(d) == True{} : Bool}:
  +P = Lemmas.pow2(15n)
  +h32p : MNat.le(U32.to_nat(d), P) = (%p15(Unit{}) : MNat.le(U32.to_nat(d), _); h32)
  +hhi : MNat.lt(U32.to_nat(d), Nat.add(U32.to_nat(1), P)) = (%Equal.sym(Nat, Nat.add(U32.to_nat(1), P), 1n+P, one_add(P)) : MNat.lt(U32.to_nat(d), _); MNat.lt_succ_of_le(U32.to_nat(d), P, h32p))
  d_at(15n, Nat.is_lt(U32.to_nat(d), Nat.add(U32.to_nat(1), half(15n))), 1, d, {==}, MNat.succ_le_of_lt(0n, U32.to_nat(d), h1), hhi, {==}, n32, e32, dall_ok(Unit{}))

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

# ---- a copy token's fields

def u32eq(+x: U32, +y: U32, +e: {U32.is_eq(x, y) == True{} : Bool}) -> {x == y : U32}:
  +e2 : {Nat.is_eq(U32.to_nat(x), U32.to_nat(y)) == True{} : Bool} = (%Lemmas.u32_is_eq_nat(x, y) : {_ == True{} : Bool}; e)
  Lemmas.u32_to_nat_inj(x, y, MNat.eq_of_is_eq(U32.to_nat(x), U32.to_nat(y), e2))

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
  (ci(Z.cx.length(v)) + 257 : U32)

def lext(+v: U32) -> U32:
  ce(Z.cx.length(v))

def lval(+v: U32) -> U32:
  (v - cb(Z.cx.length(v)) : U32)

def dsym(+d: U32) -> U32:
  ci(Z.cx.distance(d))

def dext(+d: U32) -> U32:
  ce(Z.cx.distance(d))

def dval(+d: U32) -> U32:
  (d - cb(Z.cx.distance(d)) : U32)

def copy_go(+len: U32, +d: U32, +la: AllT(llist(len)), +da: AllT(dlist(d)), +ta: AllT(tlist(dsym(d)))) -> L.And(CopyS(lsym(len), lext(len), lval(len), dsym(d), dext(d), dval(d)), L.And({L.LEN(lsym(len), lval(len)) == len : U32}, {L.DIST(dsym(d), dval(d)) == d : U32})):
  match la da ta:
    case Tuple{+c1, Tuple{+c2, Tuple{+c3, Tuple{+c4, Tuple{+c5, Tuple{+c6, Tuple{+c7, Tuple{+c8, u}}}}}}}} Tuple{+g1, Tuple{+g2, Tuple{+g3, Tuple{+g4, Tuple{+g5, Tuple{+g6, Tuple{+g7, w}}}}}}} Tuple{+t1, Tuple{+t2, z}}:
      +ls = lsym(len)
      +le = lext(len)
      +lv = lval(len)
      +ds = dsym(d)
      +de = dext(d)
      +dv = dval(d)
      +db = cb(Z.cx.distance(d))
      +ebase : {Z.nth(Z.dist.base(), ds) == db : U32} = Equal.trans(U32, Z.nth(Z.dist.base(), ds), tb(ds), db, u32eq(Z.nth(Z.dist.base(), ds), tb(ds), t1), Equal.sym(U32, db, tb(ds), u32eq(db, tb(ds), g3)))
      +eext : {Z.nth(Z.dist.extra(), ds) == de : U32} = Equal.trans(U32, Z.nth(Z.dist.extra(), ds), te(ds), de, u32eq(Z.nth(Z.dist.extra(), ds), te(ds), t2), Equal.sym(U32, de, te(ds), u32eq(de, te(ds), g4)))
      +edist : {L.DIST(ds, dv) == d : U32} = (%Equal.sym(U32, Z.nth(Z.dist.base(), ds), db, ebase) : {(_ + dv : U32) == d : U32}; u32eq((db + dv : U32), d, g7))
      (((not_true(U32.is_lt(ls, 256), c1), (not_true(U32.is_eq(ls, 256), c2), (c3, c4))), ((u32eq(Z.nth(Z.len.extra(), (ls - 257 : U32)), le, c5), (c6, u32eq(B.u32of(T.field(le, lv)), lv, c7))), ((g1, g2), (eext, (g5, u32eq(B.u32of(T.field(de, dv)), dv, g6)))))), (u32eq(L.LEN(ls, lv), len, c8), edist))

# es.copy's token for a length of 3 to 258 and a distance of 1 to 32768: inflate's tables give back the
# length and the distance.
def copy_s(+len: U32, +d: U32, +h3: MNat.le(U32.to_nat(3), U32.to_nat(len)), +h258: MNat.le(U32.to_nat(len), U32.to_nat(258)), +hd0: MNat.lt(0n, U32.to_nat(d)), +hd32: MNat.le(U32.to_nat(d), U32.to_nat(32768)), +n32: Nat, +e32: {n32 == 32n : Nat}) -> L.And(CopyS(lsym(len), lext(len), lval(len), dsym(d), dext(d), dval(d)), L.And({L.LEN(lsym(len), lval(len)) == len : U32}, {L.DIST(dsym(d), dval(d)) == d : U32})):
  +ed = d_ok(d, hd0, hd32, n32, e32)
  +g2 = BM.and_left(Nat.is_lt(U32.to_nat(dsym(d)), 30n), andl([U32.is_eq(cb(Z.cx.distance(d)), tb(dsym(d))), U32.is_eq(dext(d), te(dsym(d))), Nat.is_le(U32.to_nat(dext(d)), 32n), U32.is_eq(B.u32of(T.field(dext(d), dval(d))), dval(d)), U32.is_eq((cb(Z.cx.distance(d)) + dval(d) : U32), d)]), BM.and_right(U32.is_lt(dsym(d), 30), andl([Nat.is_lt(U32.to_nat(dsym(d)), 30n), U32.is_eq(cb(Z.cx.distance(d)), tb(dsym(d))), U32.is_eq(dext(d), te(dsym(d))), Nat.is_le(U32.to_nat(dext(d)), 32n), U32.is_eq(B.u32of(T.field(dext(d), dval(d))), dval(d)), U32.is_eq((cb(Z.cx.distance(d)) + dval(d) : U32), d)]), ed))
  copy_go(len, d, all_of(llist(len), l_at(len, h3, h258)), all_of(dlist(d), ed), all_of(tlist(dsym(d)), t_at(dsym(d), g2)))
