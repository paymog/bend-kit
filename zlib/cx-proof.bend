# Deflate copy tokens decode to the original length and distance.
import Base
import ./zlib.bend as Z
import ./bit-proof.bend as B
import ./huff-proof.bend as H
import ./tok-proof.bend as T
import ./loop-proof.bend as L
import ./distance-proof.bend as D
import ../bytes/canonical-model.bend as BM
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- lengths 3 to 258

def llist(+v: U32) -> List<&2, Bool>:
  +c = Z.cx.length(v)
  +ls = (D.ci(c) + 257 : U32)
  +le = D.ce(c)
  +lv = (v - D.cb(c) : U32)
  [Bool.not(U32.is_lt(ls, 256)), Bool.not(U32.is_eq(ls, 256)), U32.is_le(ls, 285), Nat.is_lt(U32.to_nat(ls), 286n), U32.is_eq(Z.nth(Z.len.extra(), (ls - 257 : U32)), le), Nat.is_le(U32.to_nat(le), 32n), U32.is_eq(B.u32of(T.field(le, lv)), lv), U32.is_eq(L.LEN(ls, lv), v)]

def lchk(+v: U32) -> Bool:
  D.andl(llist(v))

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
