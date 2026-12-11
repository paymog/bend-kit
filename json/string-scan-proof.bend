import Base
import ./json.bend as Json
import ./scan-proof.bend as Scan
import ./parser-proof.bend as Parse
import ./number-proof.bend as Num
import ./string-proof.bend as Text
import ./value-model.bend as Model
import ./writer-proof.bend as Writer
import ./grow-proof.bend as Grow
import ./number-scan-proof.bend as NumScan
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/list.bend as MList

def false_true(e: {False{} == True{} : Bool}) -> Empty:
  NumScan.false_true(e)

def ne.lit(+c: U32, +k: U32, +h: MNat.lt(U32.to_nat(k), U32.to_nat(c))) -> {U32.is_eq(c, k) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(c, k), Nat.is_eq(U32.to_nat(c), U32.to_nat(k)), False{}, Lemmas.u32_is_eq_nat(c, k), Packed.nat_eq_false_gt(U32.to_nat(k), U32.to_nat(c), h))

def ge.lit(+c: U32, +k: U32, +h: MNat.le(U32.to_nat(k), U32.to_nat(c))) -> {U32.is_lt(c, k) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(c, k), Nat.is_lt(U32.to_nat(c), U32.to_nat(k)), False{}, Lemmas.u32_is_lt_nat(c, k), MNat.not_lt_of_le(U32.to_nat(k), U32.to_nat(c), h))

def le.lit(+k: U32, +c: U32, +h: MNat.le(U32.to_nat(k), U32.to_nat(c))) -> {U32.is_le(k, c) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(k, c), Nat.is_le(U32.to_nat(k), U32.to_nat(c)), True{}, Lemmas.u32_is_le_nat(k, c), h)

def nat.le(+k: U32, +c: U32, +h: {U32.is_le(k, c) == True{} : Bool}) -> MNat.le(U32.to_nat(k), U32.to_nat(c)):
  Equal.trans(Bool, Nat.is_le(U32.to_nat(k), U32.to_nat(c)), U32.is_le(k, c), True{}, Equal.sym(Bool, U32.is_le(k, c), Nat.is_le(U32.to_nat(k), U32.to_nat(c)), Lemmas.u32_is_le_nat(k, c)), h)

def nat.lt(+c: U32, +k: U32, +h: {U32.is_lt(c, k) == True{} : Bool}) -> MNat.lt(U32.to_nat(c), U32.to_nat(k)):
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(c), U32.to_nat(k)), U32.is_lt(c, k), True{}, Equal.sym(Bool, U32.is_lt(c, k), Nat.is_lt(U32.to_nat(c), U32.to_nat(k)), Lemmas.u32_is_lt_nat(c, k)), h)

# A byte from 128 up is written raw and is no plain string byte.
def role.high(+c: U32, +h: MNat.le(128n, U32.to_nat(c))) -> {Json.escape.role(c) == Json.Raw{} : Json.Escape}:
  %Equal.sym(Bool, U32.is_eq(c, 34), False{}, ne.lit(c, 34, MNat.lt_of_lt_of_le(34n, 128n, U32.to_nat(c), {==}, h))) : {Json.escape.role.of(_, U32.is_eq(c, 92), U32.is_lt(c, 32)) == Json.Raw{} : Json.Escape}
  %Equal.sym(Bool, U32.is_eq(c, 92), False{}, ne.lit(c, 92, MNat.lt_of_lt_of_le(92n, 128n, U32.to_nat(c), {==}, h))) : {Json.escape.role.of(False{}, _, U32.is_lt(c, 32)) == Json.Raw{} : Json.Escape}
  %Equal.sym(Bool, U32.is_lt(c, 32), False{}, ge.lit(c, 32, MNat.le_trans(32n, 128n, U32.to_nat(c), {==}, h))) : {Json.escape.role.of(False{}, False{}, _) == Json.Raw{} : Json.Escape}
  {==}

def plain.high(+c: U32, +h: MNat.le(128n, U32.to_nat(c))) -> {Json.plain(c) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_le(32, c), True{}, le.lit(32, c, MNat.le_trans(32n, 128n, U32.to_nat(c), {==}, h))) : {Bool.and(Bool.and(Bool.and(_, U32.is_lt(c, 128)), U32.is_ne(c, 34)), U32.is_ne(c, 92)) == False{} : Bool}
  %Equal.sym(Bool, U32.is_lt(c, 128), False{}, ge.lit(c, 128, h)) : {Bool.and(Bool.and(Bool.and(True{}, _), U32.is_ne(c, 34)), U32.is_ne(c, 92)) == False{} : Bool}
  {==}

def is.raw(r: Json.Escape) -> Bool:
  match r:
    case Json.Raw{}:
      True{}
    case _:
      False{}

def raw.disc(-x: Json.Escape, e: {x == Json.Raw{} : Json.Escape}) -> {is.raw(x) == True{} : Bool}:
  Equal.cong(Json.Escape, Bool, y => is.raw(y), x, Json.Raw{}, e)

type RawFacts<-c: U32> is Type:
  RawFacts{q: {U32.is_eq(c, 34) == False{} : Bool}, b: {U32.is_eq(c, 92) == False{} : Bool}, ctl: {U32.is_lt(c, 32) == False{} : Bool}}

def raw.of(q: Bool, b: Bool, ctl: Bool, +c: U32, +eq: {U32.is_eq(c, 34) == q : Bool}, +eb: {U32.is_eq(c, 92) == b : Bool}, +ec: {U32.is_lt(c, 32) == ctl : Bool}, +r: {Json.escape.role.of(q, b, ctl) == Json.Raw{} : Json.Escape}) -> RawFacts<c>:
  match q b ctl:
    case False{} False{} False{}:
      RawFacts{eq, eb, ec}
    case True{} _ _:
      Empty.absurd(RawFacts<c>, false_true(raw.disc(Json.Quote{}, r)))
    case False{} True{} _:
      Empty.absurd(RawFacts<c>, false_true(raw.disc(Json.Backslash{}, r)))
    case False{} False{} True{}:
      Empty.absurd(RawFacts<c>, false_true(raw.disc(Json.Control{}, r)))

def plain.facts(+c: U32, +lt: {U32.is_lt(c, 128) == True{} : Bool}, facts: RawFacts<c>) -> {Json.plain(c) == True{} : Bool}:
  match facts:
    case RawFacts{+q, +b, +ctl}:
      +ge : MNat.le(32n, U32.to_nat(c)) = MNat.le_of_not_lt(U32.to_nat(c), 32n, Equal.trans(Bool, Nat.is_lt(U32.to_nat(c), 32n), U32.is_lt(c, 32), False{}, Equal.sym(Bool, U32.is_lt(c, 32), Nat.is_lt(U32.to_nat(c), 32n), Lemmas.u32_is_lt_nat(c, 32)), ctl))
      %Equal.sym(Bool, U32.is_le(32, c), True{}, le.lit(32, c, ge)) : {Bool.and(Bool.and(Bool.and(_, U32.is_lt(c, 128)), Bool.not(U32.is_eq(c, 34))), Bool.not(U32.is_eq(c, 92))) == True{} : Bool}
      %Equal.sym(Bool, U32.is_lt(c, 128), True{}, lt) : {Bool.and(Bool.and(Bool.and(True{}, _), Bool.not(U32.is_eq(c, 34))), Bool.not(U32.is_eq(c, 92))) == True{} : Bool}
      %Equal.sym(Bool, U32.is_eq(c, 34), False{}, q) : {Bool.and(Bool.and(True{}, Bool.not(_)), Bool.not(U32.is_eq(c, 92))) == True{} : Bool}
      %Equal.sym(Bool, U32.is_eq(c, 92), False{}, b) : {Bool.and(True{}, Bool.not(_)) == True{} : Bool}
      {==}

def plain.raw(+c: U32, +r: {Json.escape.role(c) == Json.Raw{} : Json.Escape}, +lt: {U32.is_lt(c, 128) == True{} : Bool}) -> {Json.plain(c) == True{} : Bool}:
  plain.facts(c, lt, raw.of(U32.is_eq(c, 34), U32.is_eq(c, 92), U32.is_lt(c, 32), c, {==}, {==}, {==}, r))

def cont.small(k: Nat, +c: U32, +e: {U32.to_nat(c) == k : Nat}, +hk: MNat.lt(k, 32n), h: {Json.cont(c) == True{} : Bool}) -> Empty:
  match k:
    case 0n:
      false_true((%Lemmas.u32_to_nat_inj(c, 0, e) : {Json.cont(_) == True{} : Bool}; h))
    case 1n:
      false_true((%Lemmas.u32_to_nat_inj(c, 1, e) : {Json.cont(_) == True{} : Bool}; h))
    case 2n:
      false_true((%Lemmas.u32_to_nat_inj(c, 2, e) : {Json.cont(_) == True{} : Bool}; h))
    case 3n:
      false_true((%Lemmas.u32_to_nat_inj(c, 3, e) : {Json.cont(_) == True{} : Bool}; h))
    case 4n:
      false_true((%Lemmas.u32_to_nat_inj(c, 4, e) : {Json.cont(_) == True{} : Bool}; h))
    case 5n:
      false_true((%Lemmas.u32_to_nat_inj(c, 5, e) : {Json.cont(_) == True{} : Bool}; h))
    case 6n:
      false_true((%Lemmas.u32_to_nat_inj(c, 6, e) : {Json.cont(_) == True{} : Bool}; h))
    case 7n:
      false_true((%Lemmas.u32_to_nat_inj(c, 7, e) : {Json.cont(_) == True{} : Bool}; h))
    case 8n:
      false_true((%Lemmas.u32_to_nat_inj(c, 8, e) : {Json.cont(_) == True{} : Bool}; h))
    case 9n:
      false_true((%Lemmas.u32_to_nat_inj(c, 9, e) : {Json.cont(_) == True{} : Bool}; h))
    case 10n:
      false_true((%Lemmas.u32_to_nat_inj(c, 10, e) : {Json.cont(_) == True{} : Bool}; h))
    case 11n:
      false_true((%Lemmas.u32_to_nat_inj(c, 11, e) : {Json.cont(_) == True{} : Bool}; h))
    case 12n:
      false_true((%Lemmas.u32_to_nat_inj(c, 12, e) : {Json.cont(_) == True{} : Bool}; h))
    case 13n:
      false_true((%Lemmas.u32_to_nat_inj(c, 13, e) : {Json.cont(_) == True{} : Bool}; h))
    case 14n:
      false_true((%Lemmas.u32_to_nat_inj(c, 14, e) : {Json.cont(_) == True{} : Bool}; h))
    case 15n:
      false_true((%Lemmas.u32_to_nat_inj(c, 15, e) : {Json.cont(_) == True{} : Bool}; h))
    case 16n:
      false_true((%Lemmas.u32_to_nat_inj(c, 16, e) : {Json.cont(_) == True{} : Bool}; h))
    case 17n:
      false_true((%Lemmas.u32_to_nat_inj(c, 17, e) : {Json.cont(_) == True{} : Bool}; h))
    case 18n:
      false_true((%Lemmas.u32_to_nat_inj(c, 18, e) : {Json.cont(_) == True{} : Bool}; h))
    case 19n:
      false_true((%Lemmas.u32_to_nat_inj(c, 19, e) : {Json.cont(_) == True{} : Bool}; h))
    case 20n:
      false_true((%Lemmas.u32_to_nat_inj(c, 20, e) : {Json.cont(_) == True{} : Bool}; h))
    case 21n:
      false_true((%Lemmas.u32_to_nat_inj(c, 21, e) : {Json.cont(_) == True{} : Bool}; h))
    case 22n:
      false_true((%Lemmas.u32_to_nat_inj(c, 22, e) : {Json.cont(_) == True{} : Bool}; h))
    case 23n:
      false_true((%Lemmas.u32_to_nat_inj(c, 23, e) : {Json.cont(_) == True{} : Bool}; h))
    case 24n:
      false_true((%Lemmas.u32_to_nat_inj(c, 24, e) : {Json.cont(_) == True{} : Bool}; h))
    case 25n:
      false_true((%Lemmas.u32_to_nat_inj(c, 25, e) : {Json.cont(_) == True{} : Bool}; h))
    case 26n:
      false_true((%Lemmas.u32_to_nat_inj(c, 26, e) : {Json.cont(_) == True{} : Bool}; h))
    case 27n:
      false_true((%Lemmas.u32_to_nat_inj(c, 27, e) : {Json.cont(_) == True{} : Bool}; h))
    case 28n:
      false_true((%Lemmas.u32_to_nat_inj(c, 28, e) : {Json.cont(_) == True{} : Bool}; h))
    case 29n:
      false_true((%Lemmas.u32_to_nat_inj(c, 29, e) : {Json.cont(_) == True{} : Bool}; h))
    case 30n:
      false_true((%Lemmas.u32_to_nat_inj(c, 30, e) : {Json.cont(_) == True{} : Bool}; h))
    case 31n:
      false_true((%Lemmas.u32_to_nat_inj(c, 31, e) : {Json.cont(_) == True{} : Bool}; h))
    case 32n+p:
      MNat.lt_zero(p)(hk)

def not.lit(b: Bool, +c: U32, +k: U32, +eq: {U32.is_eq(c, k) == b : Bool}, +h: {Json.cont(c) == True{} : Bool}, +bad: {Json.cont(k) == False{} : Bool}) -> {U32.is_eq(c, k) == False{} : Bool}:
  match b:
    case False{}:
      eq
    case True{}:
      +hk : {Json.cont(k) == True{} : Bool} = (%Packed.u32_eq_true(c, k, eq) : {Json.cont(_) == True{} : Bool}; h)
      Empty.absurd({U32.is_eq(c, k) == False{} : Bool}, false_true(Equal.trans(Bool, False{}, Json.cont(k), True{}, Equal.sym(Bool, Json.cont(k), False{}, bad), hk)))

def small.of(b: Bool, +c: U32, +eq: {U32.is_lt(c, 32) == b : Bool}, h: {Json.cont(c) == True{} : Bool}) -> {U32.is_lt(c, 32) == False{} : Bool}:
  match b:
    case False{}:
      eq
    case True{}:
      Empty.absurd({U32.is_lt(c, 32) == False{} : Bool}, cont.small(U32.to_nat(c), c, {==}, nat.lt(c, 32, eq), h))

# A continuation byte is written raw.
def role.cont(+c: U32, +h: {Json.cont(c) == True{} : Bool}) -> {Json.escape.role(c) == Json.Raw{} : Json.Escape}:
  %Equal.sym(Bool, U32.is_eq(c, 34), False{}, not.lit(U32.is_eq(c, 34), c, 34, {==}, h, {==})) : {Json.escape.role.of(_, U32.is_eq(c, 92), U32.is_lt(c, 32)) == Json.Raw{} : Json.Escape}
  %Equal.sym(Bool, U32.is_eq(c, 92), False{}, not.lit(U32.is_eq(c, 92), c, 92, {==}, h, {==})) : {Json.escape.role.of(False{}, _, U32.is_lt(c, 32)) == Json.Raw{} : Json.Escape}
  %Equal.sym(Bool, U32.is_lt(c, 32), False{}, small.of(U32.is_lt(c, 32), c, {==}, h)) : {Json.escape.role.of(False{}, False{}, _) == Json.Raw{} : Json.Escape}
  {==}

def lit.ne(+x: U32, +y: U32, e: {x == y : U32}, d: {U32.is_eq(x, y) == False{} : Bool}) -> Empty:
  false_true(Equal.trans(Bool, False{}, U32.is_eq(x, y), True{}, Equal.sym(Bool, U32.is_eq(x, y), False{}, d), (%e : {U32.is_eq(x, _) == True{} : Bool}; Equal.sym(Bool, True{}, U32.is_eq(x, x), Parse.eq.refl(x)))))

def pick.t(o: Bool, -x: Json.Cp, -y: Json.Cp, +e: {o == True{} : Bool}) -> {Bool.pick(Json.Cp, o, x, y) == x : Json.Cp}:
  match o:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({Bool.pick(Json.Cp, False{}, x, y) == x : Json.Cp}, false_true(e))

def pick.f(o: Bool, -x: Json.Cp, -y: Json.Cp, +e: {o == False{} : Bool}) -> {Bool.pick(Json.Cp, o, x, y) == y : Json.Cp}:
  match o:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({Bool.pick(Json.Cp, True{}, x, y) == y : Json.Cp}, false_true(Equal.sym(Bool, True{}, False{}, e)))

def two.ok(o2: Bool, +a: U32, +b: U32, +e: {Json.utf8.ok2(a, b) == o2 : Bool},
  h: {Model.width(Bool.pick(Json.Cp, o2, Json.Cp{Json.utf8.c2(a, b), 2}, Bool.pick(Json.Cp, Json.utf8.ok3(a, b, 256), Json.Cp{Json.utf8.c3(a, b, 256), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, 256, 256), Json.Cp{Json.utf8.c4(a, b, 256, 256), 4}, Json.Cp{0, 0})))) == 2 : U32}) -> {Json.utf8.ok2(a, b) == True{} : Bool}:
  match o2:
    case True{}:
      e
    case False{}:
      Empty.absurd({Json.utf8.ok2(a, b) == True{} : Bool}, lit.ne(0, 2, h, {==}))

def three.ok(o2: Bool, o3: Bool, +a: U32, +b: U32, +c: U32, +e2: {Json.utf8.ok2(a, b) == o2 : Bool}, +e3: {Json.utf8.ok3(a, b, c) == o3 : Bool},
  h: {Model.width(Bool.pick(Json.Cp, o2, Json.Cp{Json.utf8.c2(a, b), 2}, Bool.pick(Json.Cp, o3, Json.Cp{Json.utf8.c3(a, b, c), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, c, 256), Json.Cp{Json.utf8.c4(a, b, c, 256), 4}, Json.Cp{0, 0})))) == 3 : U32}) -> {Json.utf8.ok2(a, b) == False{} : Bool} & {Json.utf8.ok3(a, b, c) == True{} : Bool}:
  match o2 o3:
    case True{} _:
      Empty.absurd({Json.utf8.ok2(a, b) == False{} : Bool} & {Json.utf8.ok3(a, b, c) == True{} : Bool}, lit.ne(2, 3, h, {==}))
    case False{} True{}:
      (e2, e3)
    case False{} False{}:
      Empty.absurd({Json.utf8.ok2(a, b) == False{} : Bool} & {Json.utf8.ok3(a, b, c) == True{} : Bool}, lit.ne(0, 3, h, {==}))

def four.ok(o2: Bool, o3: Bool, o4: Bool, +a: U32, +b: U32, +c: U32, +d: U32, +e2: {Json.utf8.ok2(a, b) == o2 : Bool}, +e3: {Json.utf8.ok3(a, b, c) == o3 : Bool}, +e4: {Json.utf8.ok4(a, b, c, d) == o4 : Bool},
  h: {Model.width(Bool.pick(Json.Cp, o2, Json.Cp{Json.utf8.c2(a, b), 2}, Bool.pick(Json.Cp, o3, Json.Cp{Json.utf8.c3(a, b, c), 3}, Bool.pick(Json.Cp, o4, Json.Cp{Json.utf8.c4(a, b, c, d), 4}, Json.Cp{0, 0})))) == 4 : U32}) -> {Json.utf8.ok2(a, b) == False{} : Bool} & {Json.utf8.ok3(a, b, c) == False{} : Bool} & {Json.utf8.ok4(a, b, c, d) == True{} : Bool}:
  match o2 o3 o4:
    case True{} _ _:
      Empty.absurd({Json.utf8.ok2(a, b) == False{} : Bool} & {Json.utf8.ok3(a, b, c) == False{} : Bool} & {Json.utf8.ok4(a, b, c, d) == True{} : Bool}, lit.ne(2, 4, h, {==}))
    case False{} True{} _:
      Empty.absurd({Json.utf8.ok2(a, b) == False{} : Bool} & {Json.utf8.ok3(a, b, c) == False{} : Bool} & {Json.utf8.ok4(a, b, c, d) == True{} : Bool}, lit.ne(3, 4, h, {==}))
    case False{} False{} True{}:
      (e2, e3, e4)
    case False{} False{} False{}:
      Empty.absurd({Json.utf8.ok2(a, b) == False{} : Bool} & {Json.utf8.ok3(a, b, c) == False{} : Bool} & {Json.utf8.ok4(a, b, c, d) == True{} : Bool}, lit.ne(0, 4, h, {==}))

def andl(a: Bool, +b: Bool, +e: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  NumScan.and.left(a, b, e)

def andr(a: Bool, +b: Bool, +e: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  NumScan.and.right(a, b, e)

def lead.high(+a: U32, +k: U32, +lo: MNat.le(128n, U32.to_nat(k)), +h: {U32.is_le(k, a) == True{} : Bool}) -> MNat.le(128n, U32.to_nat(a)):
  MNat.le_trans(128n, U32.to_nat(k), U32.to_nat(a), lo, nat.le(k, a, h))

type Lead2<-a: U32, -b: U32> is Type:
  Lead2{high: MNat.le(128n, U32.to_nat(a)), cont: {Json.cont(b) == True{} : Bool}}

def lead2(+a: U32, +b: U32, +ok: {Json.utf8.ok2(a, b) == True{} : Bool}) -> Lead2<a, b>:
  +le192 = U32.is_le(192, a)
  +lt224 = U32.is_lt(a, 224)
  +cb = Json.cont(b)
  +x1 = andl(Bool.and(Bool.and(le192, lt224), cb), U32.is_le(128, Json.utf8.c2(a, b)), ok)
  +x2 = andl(Bool.and(le192, lt224), cb, x1)
  Lead2{lead.high(a, 192, {==}, andl(le192, lt224, x2)), andr(Bool.and(le192, lt224), cb, x1)}

type Lead3<-a: U32, -b: U32, -c: U32> is Type:
  Lead3{high: MNat.le(128n, U32.to_nat(a)), cb: {Json.cont(b) == True{} : Bool}, cc: {Json.cont(c) == True{} : Bool}}

def lead3(+a: U32, +b: U32, +c: U32, +ok: {Json.utf8.ok3(a, b, c) == True{} : Bool}) -> Lead3<a, b, c>:
  +c3 = Json.utf8.c3(a, b, c)
  +cc = Json.cont(c)
  +x1 = andl(Bool.and(Bool.and(Bool.and(Bool.and(cc, U32.is_le(224, a)), U32.is_lt(a, 240)), Json.cont(b)), U32.is_le(2048, c3)), U32.is_lt(c3, 55296) || U32.is_lt(57343, c3), ok)
  +x2 = andl(Bool.and(Bool.and(Bool.and(cc, U32.is_le(224, a)), U32.is_lt(a, 240)), Json.cont(b)), U32.is_le(2048, c3), x1)
  +x3 = andl(Bool.and(Bool.and(cc, U32.is_le(224, a)), U32.is_lt(a, 240)), Json.cont(b), x2)
  +x4 = andl(Bool.and(cc, U32.is_le(224, a)), U32.is_lt(a, 240), x3)
  Lead3{lead.high(a, 224, {==}, andr(cc, U32.is_le(224, a), x4)), andr(Bool.and(Bool.and(cc, U32.is_le(224, a)), U32.is_lt(a, 240)), Json.cont(b), x2), andl(cc, U32.is_le(224, a), x4)}

type Lead4<-a: U32, -b: U32, -c: U32, -d: U32> is Type:
  Lead4{high: MNat.le(128n, U32.to_nat(a)), cb: {Json.cont(b) == True{} : Bool}, cc: {Json.cont(c) == True{} : Bool}, cd: {Json.cont(d) == True{} : Bool}}

def lead4(+a: U32, +b: U32, +c: U32, +d: U32, +ok: {Json.utf8.ok4(a, b, c, d) == True{} : Bool}) -> Lead4<a, b, c, d>:
  +c4 = Json.utf8.c4(a, b, c, d)
  +cd = Json.cont(d)
  +cc = Json.cont(c)
  +x1 = andl(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(cd, cc), U32.is_le(240, a)), U32.is_lt(a, 248)), Json.cont(b)), U32.is_le(65536, c4)), U32.is_le(c4, 1114111), ok)
  +x2 = andl(Bool.and(Bool.and(Bool.and(Bool.and(cd, cc), U32.is_le(240, a)), U32.is_lt(a, 248)), Json.cont(b)), U32.is_le(65536, c4), x1)
  +x3 = andl(Bool.and(Bool.and(Bool.and(cd, cc), U32.is_le(240, a)), U32.is_lt(a, 248)), Json.cont(b), x2)
  +x4 = andl(Bool.and(Bool.and(cd, cc), U32.is_le(240, a)), U32.is_lt(a, 248), x3)
  +x5 = andl(Bool.and(cd, cc), U32.is_le(240, a), x4)
  Lead4{lead.high(a, 240, {==}, andr(Bool.and(cd, cc), U32.is_le(240, a), x4)), andr(Bool.and(Bool.and(Bool.and(cd, cc), U32.is_le(240, a)), U32.is_lt(a, 248)), Json.cont(b), x2), andr(cd, cc, x5), andl(cd, cc, x5)}

def pk.any(+t: Tree.Tree<U32>, +n: U32, +j: U32) -> {(Tree.reify(U32, t), Bool.pick(U32, U32.is_lt(j, n), Packed.peek(t, j), 256)) == Json.pk(Tree.reify(U32, t), n, j) : Array<U32> & U32}:
  Parse.pk.pair(U32.is_lt(j, n), t, j)

def pkv(+t: Tree.Tree<U32>, +n: U32, +j: U32) -> U32:
  Bool.pick(U32, U32.is_lt(j, n), Packed.peek(t, j), 256)


def lead2.hi(-a: U32, -b: U32, l: Lead2<a, b>) -> MNat.le(128n, U32.to_nat(a)):
  match l:
    case Lead2{h, c}:
      h

def lead2.cb(-a: U32, -b: U32, l: Lead2<a, b>) -> {Json.cont(b) == True{} : Bool}:
  match l:
    case Lead2{h, c}:
      c

def lead3.hi(-a: U32, -b: U32, -c: U32, l: Lead3<a, b, c>) -> MNat.le(128n, U32.to_nat(a)):
  match l:
    case Lead3{h, x, y}:
      h

def lead3.cb(-a: U32, -b: U32, -c: U32, l: Lead3<a, b, c>) -> {Json.cont(b) == True{} : Bool}:
  match l:
    case Lead3{h, x, y}:
      x

def lead3.cc(-a: U32, -b: U32, -c: U32, l: Lead3<a, b, c>) -> {Json.cont(c) == True{} : Bool}:
  match l:
    case Lead3{h, x, y}:
      y

def lead4.hi(-a: U32, -b: U32, -c: U32, -d: U32, l: Lead4<a, b, c, d>) -> MNat.le(128n, U32.to_nat(a)):
  match l:
    case Lead4{h, x, y, z}:
      h

def lead4.cb(-a: U32, -b: U32, -c: U32, -d: U32, l: Lead4<a, b, c, d>) -> {Json.cont(b) == True{} : Bool}:
  match l:
    case Lead4{h, x, y, z}:
      x

def lead4.cc(-a: U32, -b: U32, -c: U32, -d: U32, l: Lead4<a, b, c, d>) -> {Json.cont(c) == True{} : Bool}:
  match l:
    case Lead4{h, x, y, z}:
      y

def lead4.cd(-a: U32, -b: U32, -c: U32, -d: U32, l: Lead4<a, b, c, d>) -> {Json.cont(d) == True{} : Bool}:
  match l:
    case Lead4{h, x, y, z}:
      z

def u8.two(+cfg: NumScan.Config, +a: U32, +b: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -acc: Json.W, -key: Bool, -stack: List<&1, Json.Open>, +cur: Scan.Cur(a <> b <> rest, t, n, i), +ok: {Json.utf8.ok2(a, b) == True{} : Bool}) ->
  {Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), a), n, i, acc, key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Writer.feed(a <> b <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}:
  +high : MNat.le(128n, U32.to_nat(a)) = lead2.hi(a, b, lead2(a, b, ok))
  +V2 = pkv(t, n, U32.add(i, 2))
  +V3 = pkv(t, n, U32.add(i, 3))
  %Equal.sym(Bool, U32.is_lt(a, 128), False{}, ge.lit(a, 128, high)) : {Json.esc.b.at(_, NumScan.strict.mode(cfg), a, Tree.reify(U32, t), n, i, acc, key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Writer.feed(a <> b <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Scan.pk.cur(b, rest, t, n, U32.add(i, 1), Scan.cur.next(a, b <> rest, t, n, i, cur)) : {Json.esc.b.cp(acc, key, stack, i, Json.utf8.b1(n, i, a, _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Writer.feed(a <> b <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %pk.any(t, n, U32.add(i, 2)) : {Json.esc.b.cp(acc, key, stack, i, Json.utf8.b2(n, i, a, b, _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Writer.feed(a <> b <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %pk.any(t, n, U32.add(i, 3)) : {Json.esc.b.cp(acc, key, stack, i, Json.utf8.b3(a, b, V2, _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Writer.feed(a <> b <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Equal.sym(Json.Cp, Json.utf8.n(a, b, V2, V3), Json.Cp{Json.utf8.c2(a, b), 2}, pick.t(Json.utf8.ok2(a, b), Json.Cp{Json.utf8.c2(a, b), 2}, Bool.pick(Json.Cp, Json.utf8.ok3(a, b, V2), Json.Cp{Json.utf8.c3(a, b, V2), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, V2, V3), Json.Cp{Json.utf8.c4(a, b, V2, V3), 4}, Json.Cp{0, 0})), ok)) :
    {Json.esc.b.cp(acc, key, stack, i, (Tree.reify(U32, t), _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Writer.feed(a <> b <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Equal.sym(Array<U32> & Json.W, Json.w.span.go(2n, Bytes.peek(Tree.reify(U32, t), i), i, acc), (Tree.reify(U32, t), Writer.feed(a <> b <> Nil{}, acc)), Scan.span(a <> b <> Nil{}, rest, t, n, i, acc, cur)) :
    {Json.esc.b.raw(i, 2, key, stack, _) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Writer.feed(a <> b <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  {==}

def u8.k3(+cfg: NumScan.Config, +a: U32, +b: U32, +c: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -acc: Json.W, -key: Bool, -stack: List<&1, Json.Open>, +cur: Scan.Cur(a <> b <> c <> rest, t, n, i), +n2: {Json.utf8.ok2(a, b) == False{} : Bool}, +ok: {Json.utf8.ok3(a, b, c) == True{} : Bool}) ->
  {Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), a), n, i, acc, key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 3), Writer.feed(a <> b <> c <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}:
  +high : MNat.le(128n, U32.to_nat(a)) = lead3.hi(a, b, c, lead3(a, b, c, ok))
  %Equal.sym(Bool, U32.is_lt(a, 128), False{}, ge.lit(a, 128, high)) : {Json.esc.b.at(_, NumScan.strict.mode(cfg), a, Tree.reify(U32, t), n, i, acc, key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 3), Writer.feed(a <> b <> c <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Scan.pk.cur(b, c <> rest, t, n, U32.add(i, 1), Scan.cur.next(a, b <> c <> rest, t, n, i, cur)) : {Json.esc.b.cp(acc, key, stack, i, Json.utf8.b1(n, i, a, _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 3), Writer.feed(a <> b <> c <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Scan.pk.cur(c, rest, t, n, U32.add(i, 2), Scan.cur.skip(a <> b <> Nil{}, c <> rest, t, n, i, 2, {==}, cur)) : {Json.esc.b.cp(acc, key, stack, i, Json.utf8.b2(n, i, a, b, _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 3), Writer.feed(a <> b <> c <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %pk.any(t, n, U32.add(i, 3)) : {Json.esc.b.cp(acc, key, stack, i, Json.utf8.b3(a, b, c, _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 3), Writer.feed(a <> b <> c <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Equal.sym(Json.Cp, Bool.pick(Json.Cp, Json.utf8.ok2(a, b), Json.Cp{Json.utf8.c2(a, b), 2}, Bool.pick(Json.Cp, Json.utf8.ok3(a, b, c), Json.Cp{Json.utf8.c3(a, b, c), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, c, pkv(t, n, U32.add(i, 3))), Json.Cp{Json.utf8.c4(a, b, c, pkv(t, n, U32.add(i, 3))), 4}, Json.Cp{0, 0}))), Bool.pick(Json.Cp, Json.utf8.ok3(a, b, c), Json.Cp{Json.utf8.c3(a, b, c), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, c, pkv(t, n, U32.add(i, 3))), Json.Cp{Json.utf8.c4(a, b, c, pkv(t, n, U32.add(i, 3))), 4}, Json.Cp{0, 0})), pick.f(Json.utf8.ok2(a, b), Json.Cp{Json.utf8.c2(a, b), 2}, Bool.pick(Json.Cp, Json.utf8.ok3(a, b, c), Json.Cp{Json.utf8.c3(a, b, c), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, c, pkv(t, n, U32.add(i, 3))), Json.Cp{Json.utf8.c4(a, b, c, pkv(t, n, U32.add(i, 3))), 4}, Json.Cp{0, 0})), n2)) : {Json.esc.b.cp(acc, key, stack, i, (Tree.reify(U32, t), _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 3), Writer.feed(a <> b <> c <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Equal.sym(Json.Cp, Bool.pick(Json.Cp, Json.utf8.ok3(a, b, c), Json.Cp{Json.utf8.c3(a, b, c), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, c, pkv(t, n, U32.add(i, 3))), Json.Cp{Json.utf8.c4(a, b, c, pkv(t, n, U32.add(i, 3))), 4}, Json.Cp{0, 0})), Json.Cp{Json.utf8.c3(a, b, c), 3}, pick.t(Json.utf8.ok3(a, b, c), Json.Cp{Json.utf8.c3(a, b, c), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, c, pkv(t, n, U32.add(i, 3))), Json.Cp{Json.utf8.c4(a, b, c, pkv(t, n, U32.add(i, 3))), 4}, Json.Cp{0, 0}), ok)) : {Json.esc.b.cp(acc, key, stack, i, (Tree.reify(U32, t), _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 3), Writer.feed(a <> b <> c <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Equal.sym(Array<U32> & Json.W, Json.w.span.go(3n, Bytes.peek(Tree.reify(U32, t), i), i, acc), (Tree.reify(U32, t), Writer.feed(a <> b <> c <> Nil{}, acc)), Scan.span(a <> b <> c <> Nil{}, rest, t, n, i, acc, cur)) : {Json.esc.b.raw(i, 3, key, stack, _) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 3), Writer.feed(a <> b <> c <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  {==}

def u8.k4(+cfg: NumScan.Config, +a: U32, +b: U32, +c: U32, +d: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -acc: Json.W, -key: Bool, -stack: List<&1, Json.Open>, +cur: Scan.Cur(a <> b <> c <> d <> rest, t, n, i), +n2: {Json.utf8.ok2(a, b) == False{} : Bool}, +n3: {Json.utf8.ok3(a, b, c) == False{} : Bool}, +ok: {Json.utf8.ok4(a, b, c, d) == True{} : Bool}) ->
  {Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), a), n, i, acc, key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 4), Writer.feed(a <> b <> c <> d <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}:
  +high : MNat.le(128n, U32.to_nat(a)) = lead4.hi(a, b, c, d, lead4(a, b, c, d, ok))
  %Equal.sym(Bool, U32.is_lt(a, 128), False{}, ge.lit(a, 128, high)) : {Json.esc.b.at(_, NumScan.strict.mode(cfg), a, Tree.reify(U32, t), n, i, acc, key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 4), Writer.feed(a <> b <> c <> d <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Scan.pk.cur(b, c <> d <> rest, t, n, U32.add(i, 1), Scan.cur.next(a, b <> c <> d <> rest, t, n, i, cur)) : {Json.esc.b.cp(acc, key, stack, i, Json.utf8.b1(n, i, a, _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 4), Writer.feed(a <> b <> c <> d <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Scan.pk.cur(c, d <> rest, t, n, U32.add(i, 2), Scan.cur.skip(a <> b <> Nil{}, c <> d <> rest, t, n, i, 2, {==}, cur)) : {Json.esc.b.cp(acc, key, stack, i, Json.utf8.b2(n, i, a, b, _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 4), Writer.feed(a <> b <> c <> d <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Scan.pk.cur(d, rest, t, n, U32.add(i, 3), Scan.cur.skip(a <> b <> c <> Nil{}, d <> rest, t, n, i, 3, {==}, cur)) : {Json.esc.b.cp(acc, key, stack, i, Json.utf8.b3(a, b, c, _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 4), Writer.feed(a <> b <> c <> d <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Equal.sym(Json.Cp, Bool.pick(Json.Cp, Json.utf8.ok2(a, b), Json.Cp{Json.utf8.c2(a, b), 2}, Bool.pick(Json.Cp, Json.utf8.ok3(a, b, c), Json.Cp{Json.utf8.c3(a, b, c), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, c, d), Json.Cp{Json.utf8.c4(a, b, c, d), 4}, Json.Cp{0, 0}))), Bool.pick(Json.Cp, Json.utf8.ok3(a, b, c), Json.Cp{Json.utf8.c3(a, b, c), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, c, d), Json.Cp{Json.utf8.c4(a, b, c, d), 4}, Json.Cp{0, 0})), pick.f(Json.utf8.ok2(a, b), Json.Cp{Json.utf8.c2(a, b), 2}, Bool.pick(Json.Cp, Json.utf8.ok3(a, b, c), Json.Cp{Json.utf8.c3(a, b, c), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, c, d), Json.Cp{Json.utf8.c4(a, b, c, d), 4}, Json.Cp{0, 0})), n2)) : {Json.esc.b.cp(acc, key, stack, i, (Tree.reify(U32, t), _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 4), Writer.feed(a <> b <> c <> d <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Equal.sym(Json.Cp, Bool.pick(Json.Cp, Json.utf8.ok3(a, b, c), Json.Cp{Json.utf8.c3(a, b, c), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, c, d), Json.Cp{Json.utf8.c4(a, b, c, d), 4}, Json.Cp{0, 0})), Bool.pick(Json.Cp, Json.utf8.ok4(a, b, c, d), Json.Cp{Json.utf8.c4(a, b, c, d), 4}, Json.Cp{0, 0}), pick.f(Json.utf8.ok3(a, b, c), Json.Cp{Json.utf8.c3(a, b, c), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, c, d), Json.Cp{Json.utf8.c4(a, b, c, d), 4}, Json.Cp{0, 0}), n3)) : {Json.esc.b.cp(acc, key, stack, i, (Tree.reify(U32, t), _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 4), Writer.feed(a <> b <> c <> d <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Equal.sym(Json.Cp, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, c, d), Json.Cp{Json.utf8.c4(a, b, c, d), 4}, Json.Cp{0, 0}), Json.Cp{Json.utf8.c4(a, b, c, d), 4}, pick.t(Json.utf8.ok4(a, b, c, d), Json.Cp{Json.utf8.c4(a, b, c, d), 4}, Json.Cp{0, 0}, ok)) : {Json.esc.b.cp(acc, key, stack, i, (Tree.reify(U32, t), _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 4), Writer.feed(a <> b <> c <> d <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Equal.sym(Array<U32> & Json.W, Json.w.span.go(4n, Bytes.peek(Tree.reify(U32, t), i), i, acc), (Tree.reify(U32, t), Writer.feed(a <> b <> c <> d <> Nil{}, acc)), Scan.span(a <> b <> c <> d <> Nil{}, rest, t, n, i, acc, cur)) : {Json.esc.b.raw(i, 4, key, stack, _) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 4), Writer.feed(a <> b <> c <> d <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  {==}

def hstep(+acc: U32, +b: U32) -> U32:
  +h = Json.hexd(b)
  Bool.pick(U32, U32.is_eq(h, 99) || U32.is_eq(acc, 65536), 65536, (acc * 16 + h : U32))

def hexval(+b0: U32, +b1: U32, +b2: U32, +b3: U32) -> U32:
  hstep(hstep(hstep(hstep(0, b0), b1), b2), b3)

def hex4.cur(+b0: U32, +b1: U32, +b2: U32, +b3: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +j: U32, +cur: Scan.Cur(b0 <> b1 <> b2 <> b3 <> rest, t, n, j)) ->
  {Json.hex4.b(Tree.reify(U32, t), n, j) == (Tree.reify(U32, t), hexval(b0, b1, b2, b3)) : Array<U32> & U32}:
  +j1 = U32.add(j, 1)
  +j2 = U32.add(j1, 1)
  +j3 = U32.add(j2, 1)
  +c1 = Scan.cur.next(b0, b1 <> b2 <> b3 <> rest, t, n, j, cur)
  +c2 = Scan.cur.next(b1, b2 <> b3 <> rest, t, n, j1, c1)
  +c3 = Scan.cur.next(b2, b3 <> rest, t, n, j2, c2)
  %Scan.pk.cur(b0, b1 <> b2 <> b3 <> rest, t, n, j, cur) : {Json.hex4.b.go(4n, _, n, j, 0) == (Tree.reify(U32, t), hexval(b0, b1, b2, b3)) : Array<U32> & U32}
  %Scan.pk.cur(b1, b2 <> b3 <> rest, t, n, j1, c1) : {Json.hex4.b.go(3n, _, n, j1, hstep(0, b0)) == (Tree.reify(U32, t), hexval(b0, b1, b2, b3)) : Array<U32> & U32}
  %Scan.pk.cur(b2, b3 <> rest, t, n, j2, c2) : {Json.hex4.b.go(2n, _, n, j2, hstep(hstep(0, b0), b1)) == (Tree.reify(U32, t), hexval(b0, b1, b2, b3)) : Array<U32> & U32}
  %Scan.pk.cur(b3, rest, t, n, j3, c3) : {Json.hex4.b.go(1n, _, n, j3, hstep(hstep(hstep(0, b0), b1), b2)) == (Tree.reify(U32, t), hexval(b0, b1, b2, b3)) : Array<U32> & U32}
  %pk.any(t, n, U32.add(j3, 1)) : {Json.hex4.b.go(0n, _, n, U32.add(j3, 1), hexval(b0, b1, b2, b3)) == (Tree.reify(U32, t), hexval(b0, b1, b2, b3)) : Array<U32> & U32}
  {==}

# A two-byte escape whose decoded byte is v.
def esc.short(+cfg: NumScan.Config, +e: U32, +v: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -acc: Json.W, -key: Bool, -stack: List<&1, Json.Open>, +cur: Scan.Cur(92 <> e <> rest, t, n, i),
  one: {Json.esc.b.one(NumScan.strict.mode(cfg), n, i, acc, key, stack, (Tree.reify(U32, t), e)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Json.w.put(acc, v), key, stack}) : Array<U32> & Json.Sb}) ->
  {Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), 92), n, i, acc, key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Json.w.put(acc, v), key, stack}) : Array<U32> & Json.Sb}:
  %Scan.pk.cur(e, rest, t, n, U32.add(i, 1), Scan.cur.next(92, e <> rest, t, n, i, cur)) : {Json.esc.b.one(NumScan.strict.mode(cfg), n, i, acc, key, stack, _) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Json.w.put(acc, v), key, stack}) : Array<U32> & Json.Sb}
  one

# A \u00hl escape whose decoded byte is v.
def esc.uni(+cfg: NumScan.Config, +h: U32, +l: U32, +v: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -acc: Json.W, -key: Bool, -stack: List<&1, Json.Open>, +cur: Scan.Cur(92 <> 117 <> 48 <> 48 <> h <> l <> rest, t, n, i),
  one: {Json.esc.b.u(NumScan.strict.mode(cfg), n, i, acc, key, stack, (Tree.reify(U32, t), hexval(48, 48, h, l))) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 6), Json.w.put(acc, v), key, stack}) : Array<U32> & Json.Sb}) ->
  {Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), 92), n, i, acc, key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 6), Json.w.put(acc, v), key, stack}) : Array<U32> & Json.Sb}:
  %Scan.pk.cur(117, 48 <> 48 <> h <> l <> rest, t, n, U32.add(i, 1), Scan.cur.next(92, 117 <> 48 <> 48 <> h <> l <> rest, t, n, i, cur)) : {Json.esc.b.one(NumScan.strict.mode(cfg), n, i, acc, key, stack, _) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 6), Json.w.put(acc, v), key, stack}) : Array<U32> & Json.Sb}
  %Equal.sym(Array<U32> & U32, Json.hex4.b(Tree.reify(U32, t), n, U32.add(i, 2)), (Tree.reify(U32, t), hexval(48, 48, h, l)), hex4.cur(48, 48, h, l, rest, t, n, U32.add(i, 2), Scan.cur.skip(92 <> 117 <> Nil{}, 48 <> 48 <> h <> l <> rest, t, n, i, 2, {==}, cur))) :
    {Json.esc.b.u(NumScan.strict.mode(cfg), n, i, acc, key, stack, _) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 6), Json.w.put(acc, v), key, stack}) : Array<U32> & Json.Sb}
  one

# An escaped control byte: the parser's step and where it leaves the input.
def CtlOut(+cfg: NumScan.Config, +c: U32, +B: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -acc: Json.W, -key: Bool, -stack: List<&1, Json.Open>) -> Type:
  &j: U32 -> {Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), 92), n, i, acc, key, stack) == (Tree.reify(U32, t), Json.BEsc{j, Json.w.put(acc, c), key, stack}) : Array<U32> & Json.Sb} & Scan.Cur(B, t, n, j)

def ctl.tr(+cfg: NumScan.Config, +c: U32, +lit: U32, +eq: {c == lit : U32}, +B: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -acc: Json.W, -key: Bool, -stack: List<&1, Json.Open>, +cur: Scan.Cur(Text.emit.control(c, B), t, n, i),
  k: Scan.Cur(Text.emit.control(lit, B), t, n, i) -> CtlOut(cfg, lit, B, t, n, i, acc, key, stack)) -> CtlOut(cfg, c, B, t, n, i, acc, key, stack):
  %Equal.sym(U32, c, lit, eq) : CtlOut(cfg, _, B, t, n, i, acc, key, stack)
  k((%eq : Scan.Cur(Text.emit.control(_, B), t, n, i); cur))

def ctl.lit(+cfg: NumScan.Config, k: Nat, +c: U32, +e: {U32.to_nat(c) == k : Nat}, +hk: MNat.lt(k, 32n), +B: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -acc: Json.W, -key: Bool, -stack: List<&1, Json.Open>, +cur: Scan.Cur(Text.emit.control(c, B), t, n, i)) -> CtlOut(cfg, c, B, t, n, i, acc, key, stack):
  match k:
    case 0n:
      ctl.tr(cfg, c, 0, Lemmas.u32_to_nat_inj(c, 0, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 48, 48, 0, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 48 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 1n:
      ctl.tr(cfg, c, 1, Lemmas.u32_to_nat_inj(c, 1, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 48, 49, 1, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 49 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 2n:
      ctl.tr(cfg, c, 2, Lemmas.u32_to_nat_inj(c, 2, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 48, 50, 2, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 50 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 3n:
      ctl.tr(cfg, c, 3, Lemmas.u32_to_nat_inj(c, 3, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 48, 51, 3, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 51 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 4n:
      ctl.tr(cfg, c, 4, Lemmas.u32_to_nat_inj(c, 4, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 48, 52, 4, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 52 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 5n:
      ctl.tr(cfg, c, 5, Lemmas.u32_to_nat_inj(c, 5, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 48, 53, 5, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 53 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 6n:
      ctl.tr(cfg, c, 6, Lemmas.u32_to_nat_inj(c, 6, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 48, 54, 6, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 54 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 7n:
      ctl.tr(cfg, c, 7, Lemmas.u32_to_nat_inj(c, 7, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 48, 55, 7, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 55 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 8n:
      ctl.tr(cfg, c, 8, Lemmas.u32_to_nat_inj(c, 8, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 48, 56, 8, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 56 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 9n:
      ctl.tr(cfg, c, 9, Lemmas.u32_to_nat_inj(c, 9, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 2), esc.short(cfg, 116, 9, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 116 <> Nil{}, B, t, n, i, 2, {==}, cl)))
    case 10n:
      ctl.tr(cfg, c, 10, Lemmas.u32_to_nat_inj(c, 10, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 2), esc.short(cfg, 110, 10, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 110 <> Nil{}, B, t, n, i, 2, {==}, cl)))
    case 11n:
      ctl.tr(cfg, c, 11, Lemmas.u32_to_nat_inj(c, 11, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 48, 98, 11, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 98 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 12n:
      ctl.tr(cfg, c, 12, Lemmas.u32_to_nat_inj(c, 12, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 48, 99, 12, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 99 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 13n:
      ctl.tr(cfg, c, 13, Lemmas.u32_to_nat_inj(c, 13, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 2), esc.short(cfg, 114, 13, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 114 <> Nil{}, B, t, n, i, 2, {==}, cl)))
    case 14n:
      ctl.tr(cfg, c, 14, Lemmas.u32_to_nat_inj(c, 14, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 48, 101, 14, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 101 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 15n:
      ctl.tr(cfg, c, 15, Lemmas.u32_to_nat_inj(c, 15, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 48, 102, 15, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 102 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 16n:
      ctl.tr(cfg, c, 16, Lemmas.u32_to_nat_inj(c, 16, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 49, 48, 16, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 48 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 17n:
      ctl.tr(cfg, c, 17, Lemmas.u32_to_nat_inj(c, 17, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 49, 49, 17, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 49 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 18n:
      ctl.tr(cfg, c, 18, Lemmas.u32_to_nat_inj(c, 18, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 49, 50, 18, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 50 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 19n:
      ctl.tr(cfg, c, 19, Lemmas.u32_to_nat_inj(c, 19, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 49, 51, 19, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 51 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 20n:
      ctl.tr(cfg, c, 20, Lemmas.u32_to_nat_inj(c, 20, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 49, 52, 20, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 52 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 21n:
      ctl.tr(cfg, c, 21, Lemmas.u32_to_nat_inj(c, 21, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 49, 53, 21, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 53 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 22n:
      ctl.tr(cfg, c, 22, Lemmas.u32_to_nat_inj(c, 22, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 49, 54, 22, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 54 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 23n:
      ctl.tr(cfg, c, 23, Lemmas.u32_to_nat_inj(c, 23, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 49, 55, 23, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 55 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 24n:
      ctl.tr(cfg, c, 24, Lemmas.u32_to_nat_inj(c, 24, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 49, 56, 24, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 56 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 25n:
      ctl.tr(cfg, c, 25, Lemmas.u32_to_nat_inj(c, 25, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 49, 57, 25, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 57 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 26n:
      ctl.tr(cfg, c, 26, Lemmas.u32_to_nat_inj(c, 26, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 49, 97, 26, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 97 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 27n:
      ctl.tr(cfg, c, 27, Lemmas.u32_to_nat_inj(c, 27, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 49, 98, 27, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 98 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 28n:
      ctl.tr(cfg, c, 28, Lemmas.u32_to_nat_inj(c, 28, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 49, 99, 28, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 99 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 29n:
      ctl.tr(cfg, c, 29, Lemmas.u32_to_nat_inj(c, 29, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 49, 100, 29, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 100 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 30n:
      ctl.tr(cfg, c, 30, Lemmas.u32_to_nat_inj(c, 30, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 49, 101, 30, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 101 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 31n:
      ctl.tr(cfg, c, 31, Lemmas.u32_to_nat_inj(c, 31, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(cfg, 49, 102, 31, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 102 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 32n+p:
      Empty.absurd(CtlOut(cfg, c, B, t, n, i, acc, key, stack), MNat.lt_zero(p)(hk))

def R(+cfg: NumScan.Config, f: Nat, +g: Nat, +t: Tree.Tree<U32>, +n: U32, sb: Json.Sb, +depth: U32) -> Maybe<&1, Json.Val>:
  NumScan.R(cfg, f, g, t, n, sb, depth)

# One parser step inside a string: the plain run p, then the byte c that stops it.
def str.step(+cfg: NumScan.Config, +p: List<&2, U32>, +c: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +i0: U32, +i: U32, -acc: Json.W, -key: Bool, -stack: List<&1, Json.Open>, +depth: U32, +F: Nat,
  +cur0: Scan.Cur(List.append(&2, U32, p, c <> rest), t, n, i0), +oks: Scan.Oks(~Json.plain, p), +room: MNat.le(Scan.len(p), g), +stop: {Json.plain(c) == False{} : Bool}, +ei: {Nat.add(Scan.len(c <> rest), U32.to_nat(i)) == U32.to_nat(n) : Nat}) ->
  {R(cfg, 1n+F, g, t, n, Json.BEsc{i0, acc, key, stack}, depth) == Json.runb(F, g, Json.level.r(depth, Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), c), n, i, Writer.feed(p, acc), key, stack)), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) : Maybe<&1, Json.Val>}:
  %Equal.sym(Array<U32> & U32 & U32, Json.run(~Json.plain, g, Tree.reify(U32, t), n, i0), (Tree.reify(U32, t), i, Scan.first(c <> rest)), Scan.run.walk(~Json.plain, p, g, c <> rest, t, n, i0, i, cur0, oks, room, stop, ei)) :
    {Json.runb(F, g, Json.level.r(depth, Json.esc.r(NumScan.strict.mode(cfg), n, i0, acc, key, stack, _)), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == Json.runb(F, g, Json.level.r(depth, Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), c), n, i, Writer.feed(p, acc), key, stack)), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) : Maybe<&1, Json.Val>}
  %Equal.sym(Nat, U32.to_nat(U32.sub(i, i0)), Scan.len(p), Scan.gap(p, c <> rest, n, i0, i, Scan.cur.len(List.append(&2, U32, p, c <> rest), t, n, i0, cur0), ei)) :
    {Json.runb(F, g, Json.level.r(depth, Json.esc.r.go(NumScan.strict.mode(cfg), n, i, c, key, stack, Json.w.span.go(_, Bytes.peek(Tree.reify(U32, t), i0), i0, acc))), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == Json.runb(F, g, Json.level.r(depth, Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), c), n, i, Writer.feed(p, acc), key, stack)), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) : Maybe<&1, Json.Val>}
  %Equal.sym(Array<U32> & Json.W, Json.w.span.go(Scan.len(p), Bytes.peek(Tree.reify(U32, t), i0), i0, acc), (Tree.reify(U32, t), Writer.feed(p, acc)), Scan.span(p, c <> rest, t, n, i0, acc, cur0)) :
    {Json.runb(F, g, Json.level.r(depth, Json.esc.r.go(NumScan.strict.mode(cfg), n, i, c, key, stack, _)), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == Json.runb(F, g, Json.level.r(depth, Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), c), n, i, Writer.feed(p, acc), key, stack)), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) : Maybe<&1, Json.Val>}
  {==}

def extra(+c: U32) -> Nat:
  Bool.pick(Nat, U32.is_lt(c, 128), 0n, Bool.pick(Nat, U32.is_lt(c, 224), 1n, Bool.pick(Nat, U32.is_lt(c, 240), 2n, 3n)))

# Parser steps for the rest of a string's text: plain bytes ride the next
# step's run, and a UTF-8 sequence's continuation bytes ride its lead's step.
def ssteps(xs: List<&2, U32>, k: Nat) -> Nat:
  match xs k:
    case Nil{} _:
      1n
    case +c <> +t 1n+p:
      ssteps(t, p)
    case +c <> +t 0n:
      Bool.pick(Nat, Json.plain(c), ssteps(t, 0n), 1n+ssteps(t, extra(c)))

def body.raw(+c: U32, +B: List<&2, U32>, +r: {Json.escape.role(c) == Json.Raw{} : Json.Escape}) -> {Text.emit(c, B) == c <> B : List<&2, U32>}:
  %Equal.sym(Json.Escape, Json.escape.role(c), Json.Raw{}, r) : {Text.emit.of(_, c, B) == c <> B : List<&2, U32>}
  {==}

def is.q(r: Json.Escape) -> Bool:
  match r:
    case Json.Quote{}:
      True{}
    case _:
      False{}

def is.b(r: Json.Escape) -> Bool:
  match r:
    case Json.Backslash{}:
      True{}
    case _:
      False{}

def is.c(r: Json.Escape) -> Bool:
  match r:
    case Json.Control{}:
      True{}
    case _:
      False{}

def quote.inv(q: Bool, bk: Bool, ctl: Bool, +c: U32, +eq: {U32.is_eq(c, 34) == q : Bool}, +r: {Json.escape.role.of(q, bk, ctl) == Json.Quote{} : Json.Escape}) -> {c == 34 : U32}:
  match q bk ctl:
    case True{} _ _:
      Packed.u32_eq_true(c, 34, eq)
    case False{} True{} _:
      Empty.absurd({c == 34 : U32}, false_true(Equal.cong(Json.Escape, Bool, y => is.q(y), Json.Backslash{}, Json.Quote{}, r)))
    case False{} False{} True{}:
      Empty.absurd({c == 34 : U32}, false_true(Equal.cong(Json.Escape, Bool, y => is.q(y), Json.Control{}, Json.Quote{}, r)))
    case False{} False{} False{}:
      Empty.absurd({c == 34 : U32}, false_true(Equal.cong(Json.Escape, Bool, y => is.q(y), Json.Raw{}, Json.Quote{}, r)))

def back.inv(q: Bool, bk: Bool, ctl: Bool, +c: U32, +eb: {U32.is_eq(c, 92) == bk : Bool}, +r: {Json.escape.role.of(q, bk, ctl) == Json.Backslash{} : Json.Escape}) -> {c == 92 : U32}:
  match q bk ctl:
    case False{} True{} _:
      Packed.u32_eq_true(c, 92, eb)
    case True{} _ _:
      Empty.absurd({c == 92 : U32}, false_true(Equal.cong(Json.Escape, Bool, y => is.b(y), Json.Quote{}, Json.Backslash{}, r)))
    case False{} False{} True{}:
      Empty.absurd({c == 92 : U32}, false_true(Equal.cong(Json.Escape, Bool, y => is.b(y), Json.Control{}, Json.Backslash{}, r)))
    case False{} False{} False{}:
      Empty.absurd({c == 92 : U32}, false_true(Equal.cong(Json.Escape, Bool, y => is.b(y), Json.Raw{}, Json.Backslash{}, r)))

def ctl.inv(q: Bool, bk: Bool, ctl: Bool, +c: U32, +ec: {U32.is_lt(c, 32) == ctl : Bool}, +r: {Json.escape.role.of(q, bk, ctl) == Json.Control{} : Json.Escape}) -> {U32.is_lt(c, 32) == True{} : Bool}:
  match q bk ctl:
    case False{} False{} True{}:
      ec
    case True{} _ _:
      Empty.absurd({U32.is_lt(c, 32) == True{} : Bool}, false_true(Equal.cong(Json.Escape, Bool, y => is.c(y), Json.Quote{}, Json.Control{}, r)))
    case False{} True{} _:
      Empty.absurd({U32.is_lt(c, 32) == True{} : Bool}, false_true(Equal.cong(Json.Escape, Bool, y => is.c(y), Json.Backslash{}, Json.Control{}, r)))
    case False{} False{} False{}:
      Empty.absurd({U32.is_lt(c, 32) == True{} : Bool}, false_true(Equal.cong(Json.Escape, Bool, y => is.c(y), Json.Raw{}, Json.Control{}, r)))

def oks.snoc(+p: List<&2, U32>, +b: U32, +oks: Scan.Oks(~Json.plain, p), +h: {Json.plain(b) == True{} : Bool}) -> Scan.Oks(~Json.plain, List.append(&2, U32, p, b <> Nil{})):
  match p:
    case Nil{}:
      (h, Unit{})
    case +c <> +more:
      match oks:
        case Tuple{+okc, +rest}:
          (okc, oks.snoc(more, b, rest, h))

def len.next(+c: U32, +xs: List<&2, U32>, +n: U32, +i: U32, +e: {Nat.add(Scan.len(c <> xs), U32.to_nat(i)) == U32.to_nat(n) : Nat}) -> {Nat.add(Scan.len(xs), U32.to_nat(U32.add(i, 1))) == U32.to_nat(n) : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.add(i, 1)), 1n+U32.to_nat(i), Packed.add_one_nat(i, Scan.next.fits(i, n, Scan.len(xs), e))) : {Nat.add(Scan.len(xs), _) == U32.to_nat(n) : Nat}
  %Equal.sym(Nat, Nat.add(Scan.len(xs), 1n+U32.to_nat(i)), 1n+Nat.add(Scan.len(xs), U32.to_nat(i)), MNat.add_succ(Scan.len(xs), U32.to_nat(i))) : {_ == U32.to_nat(n) : Nat}
  e

def inv.step(+p: List<&2, U32>, +d: List<&2, U32>, +rest: List<&2, U32>, -acc: Json.W, -P: Bytes.Bytes, inv: {Json.w.done(Writer.feed(List.append(&2, U32, p, List.append(&2, U32, d, rest)), acc)) == P : Bytes.Bytes}) ->
  {Json.w.done(Writer.feed(rest, Writer.feed(d, Writer.feed(p, acc)))) == P : Bytes.Bytes}:
  %Scan.feed.append(d, rest, Writer.feed(p, acc)) : {Json.w.done(_) == P : Bytes.Bytes}
  %Scan.feed.append(p, List.append(&2, U32, d, rest), acc) : {Json.w.done(_) == P : Bytes.Bytes}
  inv

def room.of(+p: List<&2, U32>, +B: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i0: U32, +g: Nat, +hg: MNat.le(U32.to_nat(n), g), +cur0: Scan.Cur(List.append(&2, U32, p, B), t, n, i0)) -> MNat.le(Scan.len(p), g):
  +A = Scan.len(List.append(&2, U32, p, B))
  +la : MNat.le(Scan.len(p), A) = (%Equal.sym(Nat, Scan.len(List.append(&2, U32, p, B)), Nat.add(Scan.len(p), Scan.len(B)), Scan.len.append(p, B)) : MNat.le(Scan.len(p), _); MNat.le_add_right(Scan.len(p), Scan.len(B)))
  +ln : MNat.le(A, U32.to_nat(n)) = (%Scan.cur.len(List.append(&2, U32, p, B), t, n, i0, cur0) : MNat.le(A, _); MNat.le_add_right(A, U32.to_nat(i0)))
  MNat.le_trans(Scan.len(p), A, g, la, MNat.le_trans(A, U32.to_nat(n), g, ln, hg))

def lt224(+a: U32, +b: U32, +ok: {Json.utf8.ok2(a, b) == True{} : Bool}) -> {U32.is_lt(a, 224) == True{} : Bool}:
  +le192 = U32.is_le(192, a)
  +lt = U32.is_lt(a, 224)
  +cb = Json.cont(b)
  +x1 = andl(Bool.and(Bool.and(le192, lt), cb), U32.is_le(128, Json.utf8.c2(a, b)), ok)
  andr(le192, lt, andl(Bool.and(le192, lt), cb, x1))

def lt240(+a: U32, +b: U32, +c: U32, +ok: {Json.utf8.ok3(a, b, c) == True{} : Bool}) -> {U32.is_lt(a, 240) == True{} : Bool}:
  +c3 = Json.utf8.c3(a, b, c)
  +cc = Json.cont(c)
  +x1 = andl(Bool.and(Bool.and(Bool.and(Bool.and(cc, U32.is_le(224, a)), U32.is_lt(a, 240)), Json.cont(b)), U32.is_le(2048, c3)), U32.is_lt(c3, 55296) || U32.is_lt(57343, c3), ok)
  +x2 = andl(Bool.and(Bool.and(Bool.and(cc, U32.is_le(224, a)), U32.is_lt(a, 240)), Json.cont(b)), U32.is_le(2048, c3), x1)
  +x3 = andl(Bool.and(Bool.and(cc, U32.is_le(224, a)), U32.is_lt(a, 240)), Json.cont(b), x2)
  andr(Bool.and(cc, U32.is_le(224, a)), U32.is_lt(a, 240), x3)

def ge224(+a: U32, +b: U32, +c: U32, +ok: {Json.utf8.ok3(a, b, c) == True{} : Bool}) -> {U32.is_lt(a, 224) == False{} : Bool}:
  +c3 = Json.utf8.c3(a, b, c)
  +cc = Json.cont(c)
  +x1 = andl(Bool.and(Bool.and(Bool.and(Bool.and(cc, U32.is_le(224, a)), U32.is_lt(a, 240)), Json.cont(b)), U32.is_le(2048, c3)), U32.is_lt(c3, 55296) || U32.is_lt(57343, c3), ok)
  +x2 = andl(Bool.and(Bool.and(Bool.and(cc, U32.is_le(224, a)), U32.is_lt(a, 240)), Json.cont(b)), U32.is_le(2048, c3), x1)
  +x3 = andl(Bool.and(Bool.and(cc, U32.is_le(224, a)), U32.is_lt(a, 240)), Json.cont(b), x2)
  +x4 = andl(Bool.and(cc, U32.is_le(224, a)), U32.is_lt(a, 240), x3)
  ge.lit(a, 224, nat.le(224, a, andr(cc, U32.is_le(224, a), x4)))

def ge240(+a: U32, +b: U32, +c: U32, +d: U32, +ok: {Json.utf8.ok4(a, b, c, d) == True{} : Bool}) -> {U32.is_lt(a, 240) == False{} : Bool}:
  +c4 = Json.utf8.c4(a, b, c, d)
  +cd = Json.cont(d)
  +cc = Json.cont(c)
  +x1 = andl(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(cd, cc), U32.is_le(240, a)), U32.is_lt(a, 248)), Json.cont(b)), U32.is_le(65536, c4)), U32.is_le(c4, 1114111), ok)
  +x2 = andl(Bool.and(Bool.and(Bool.and(Bool.and(cd, cc), U32.is_le(240, a)), U32.is_lt(a, 248)), Json.cont(b)), U32.is_le(65536, c4), x1)
  +x3 = andl(Bool.and(Bool.and(Bool.and(cd, cc), U32.is_le(240, a)), U32.is_lt(a, 248)), Json.cont(b), x2)
  +x4 = andl(Bool.and(Bool.and(cd, cc), U32.is_le(240, a)), U32.is_lt(a, 248), x3)
  ge.lit(a, 240, nat.le(240, a, andr(Bool.and(cd, cc), U32.is_le(240, a), x4)))

def plain.ctl(+b: U32, +lt: {U32.is_lt(b, 32) == True{} : Bool}) -> {Json.plain(b) == False{} : Bool}:
  +no : {U32.is_le(32, b) == False{} : Bool} = Equal.trans(Bool, U32.is_le(32, b), Nat.is_le(32n, U32.to_nat(b)), False{}, Lemmas.u32_is_le_nat(32, b), MNat.not_le_of_lt(U32.to_nat(b), 32n, nat.lt(b, 32, lt)))
  %Equal.sym(Bool, U32.is_le(32, b), False{}, no) : {Bool.and(Bool.and(Bool.and(_, U32.is_lt(b, 128)), Bool.not(U32.is_eq(b, 34))), Bool.not(U32.is_eq(b, 92))) == False{} : Bool}
  {==}

def ss.esc(+b: U32, +tail: List<&2, U32>, +pl: {Json.plain(b) == False{} : Bool}, +lt: {U32.is_lt(b, 128) == True{} : Bool}) -> {ssteps(b <> tail, 0n) == 1n+ssteps(tail, 0n) : Nat}:
  %Equal.sym(Bool, Json.plain(b), False{}, pl) : {Bool.pick(Nat, _, ssteps(tail, 0n), 1n+ssteps(tail, extra(b))) == 1n+ssteps(tail, 0n) : Nat}
  %Equal.sym(Bool, U32.is_lt(b, 128), True{}, lt) : {1n+ssteps(tail, Bool.pick(Nat, _, 0n, Bool.pick(Nat, U32.is_lt(b, 224), 1n, Bool.pick(Nat, U32.is_lt(b, 240), 2n, 3n)))) == 1n+ssteps(tail, 0n) : Nat}
  {==}

def ss.two(+a: U32, +b: U32, +tail: List<&2, U32>, +high: MNat.le(128n, U32.to_nat(a)), +lt: {U32.is_lt(a, 224) == True{} : Bool}) -> {ssteps(a <> b <> tail, 0n) == 1n+ssteps(tail, 0n) : Nat}:
  %Equal.sym(Bool, Json.plain(a), False{}, plain.high(a, high)) : {Bool.pick(Nat, _, ssteps(b <> tail, 0n), 1n+ssteps(b <> tail, extra(a))) == 1n+ssteps(tail, 0n) : Nat}
  %Equal.sym(Bool, U32.is_lt(a, 128), False{}, ge.lit(a, 128, high)) : {1n+ssteps(b <> tail, Bool.pick(Nat, _, 0n, Bool.pick(Nat, U32.is_lt(a, 224), 1n, Bool.pick(Nat, U32.is_lt(a, 240), 2n, 3n)))) == 1n+ssteps(tail, 0n) : Nat}
  %Equal.sym(Bool, U32.is_lt(a, 224), True{}, lt) : {1n+ssteps(b <> tail, Bool.pick(Nat, _, 1n, Bool.pick(Nat, U32.is_lt(a, 240), 2n, 3n))) == 1n+ssteps(tail, 0n) : Nat}
  {==}

def ss.three(+a: U32, +b: U32, +c: U32, +tail: List<&2, U32>, +high: MNat.le(128n, U32.to_nat(a)), +ge: {U32.is_lt(a, 224) == False{} : Bool}, +lt: {U32.is_lt(a, 240) == True{} : Bool}) -> {ssteps(a <> b <> c <> tail, 0n) == 1n+ssteps(tail, 0n) : Nat}:
  %Equal.sym(Bool, Json.plain(a), False{}, plain.high(a, high)) : {Bool.pick(Nat, _, ssteps(b <> c <> tail, 0n), 1n+ssteps(b <> c <> tail, extra(a))) == 1n+ssteps(tail, 0n) : Nat}
  %Equal.sym(Bool, U32.is_lt(a, 128), False{}, ge.lit(a, 128, high)) : {1n+ssteps(b <> c <> tail, Bool.pick(Nat, _, 0n, Bool.pick(Nat, U32.is_lt(a, 224), 1n, Bool.pick(Nat, U32.is_lt(a, 240), 2n, 3n)))) == 1n+ssteps(tail, 0n) : Nat}
  %Equal.sym(Bool, U32.is_lt(a, 224), False{}, ge) : {1n+ssteps(b <> c <> tail, Bool.pick(Nat, _, 1n, Bool.pick(Nat, U32.is_lt(a, 240), 2n, 3n))) == 1n+ssteps(tail, 0n) : Nat}
  %Equal.sym(Bool, U32.is_lt(a, 240), True{}, lt) : {1n+ssteps(b <> c <> tail, Bool.pick(Nat, _, 2n, 3n)) == 1n+ssteps(tail, 0n) : Nat}
  {==}

def ss.four(+a: U32, +b: U32, +c: U32, +d: U32, +tail: List<&2, U32>, +high: MNat.le(128n, U32.to_nat(a)), +ge: {U32.is_lt(a, 240) == False{} : Bool}) -> {ssteps(a <> b <> c <> d <> tail, 0n) == 1n+ssteps(tail, 0n) : Nat}:
  +g2 : {U32.is_lt(a, 224) == False{} : Bool} = ge.lit(a, 224, MNat.le_trans(224n, 240n, U32.to_nat(a), {==}, MNat.le_of_not_lt(U32.to_nat(a), 240n, Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), 240n), U32.is_lt(a, 240), False{}, Equal.sym(Bool, U32.is_lt(a, 240), Nat.is_lt(U32.to_nat(a), 240n), Lemmas.u32_is_lt_nat(a, 240)), ge))))
  %Equal.sym(Bool, Json.plain(a), False{}, plain.high(a, high)) : {Bool.pick(Nat, _, ssteps(b <> c <> d <> tail, 0n), 1n+ssteps(b <> c <> d <> tail, extra(a))) == 1n+ssteps(tail, 0n) : Nat}
  %Equal.sym(Bool, U32.is_lt(a, 128), False{}, ge.lit(a, 128, high)) : {1n+ssteps(b <> c <> d <> tail, Bool.pick(Nat, _, 0n, Bool.pick(Nat, U32.is_lt(a, 224), 1n, Bool.pick(Nat, U32.is_lt(a, 240), 2n, 3n)))) == 1n+ssteps(tail, 0n) : Nat}
  %Equal.sym(Bool, U32.is_lt(a, 224), False{}, g2) : {1n+ssteps(b <> c <> d <> tail, Bool.pick(Nat, _, 1n, Bool.pick(Nat, U32.is_lt(a, 240), 2n, 3n))) == 1n+ssteps(tail, 0n) : Nat}
  %Equal.sym(Bool, U32.is_lt(a, 240), False{}, ge) : {1n+ssteps(b <> c <> d <> tail, Bool.pick(Nat, _, 2n, 3n)) == 1n+ssteps(tail, 0n) : Nat}
  {==}

def Goal(+cfg: NumScan.Config, xs: List<&2, U32>, +i0: U32, -acc: Json.W, +t: Tree.Tree<U32>, +n: U32, +g: Nat, -key: Bool, -stack: List<&1, Json.Open>, +depth: U32, +F: Nat, -P: Bytes.Bytes, +j: U32) -> Type:
  {R(cfg, Nat.add(ssteps(xs, 0n), F), g, t, n, Json.BEsc{i0, acc, key, stack}, depth) == R(cfg, F, g, t, n, Json.str.b.done(key, P, j, stack), depth) : Maybe<&1, Json.Val>}

# The rest of the walk, from any pending plain run q.
def K(+cfg: NumScan.Config, tail: List<&2, U32>, +T: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, -key: Bool, -stack: List<&1, Json.Open>, +depth: U32, +F: Nat, -P: Bytes.Bytes, +j: U32) -> Type:
  @+q: List<&2, U32> -> @+k0: U32 -> @+k: U32 -> @-o: Json.W -> @+c: Scan.Cur(List.append(&2, U32, q, Text.quoted.body(tail, T)), t, n, k0) -> @+ok: Scan.Oks(~Json.plain, q) -> @+e: {Nat.add(Scan.len(Text.quoted.body(tail, T)), U32.to_nat(k)) == U32.to_nat(n) : Nat} -> @+v: {Json.w.done(Writer.feed(List.append(&2, U32, q, tail), o)) == P : Bytes.Bytes} -> Goal(cfg, tail, k0, o, t, n, g, key, stack, depth, F, P, j)

def str.step.r(+cfg: NumScan.Config, +p: List<&2, U32>, +c: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +i0: U32, +i: U32, -acc: Json.W, -key: Bool, -stack: List<&1, Json.Open>, +depth: U32, +F: Nat,
  +cur0: Scan.Cur(List.append(&2, U32, p, c <> rest), t, n, i0), +oks: Scan.Oks(~Json.plain, p), +room: MNat.le(Scan.len(p), g), +stop: {Json.plain(c) == False{} : Bool}, +ei: {Nat.add(Scan.len(c <> rest), U32.to_nat(i)) == U32.to_nat(n) : Nat}) ->
  {Json.runb(F, g, Json.level.r(depth, Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), c), n, i, Writer.feed(p, acc), key, stack)), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == R(cfg, 1n+F, g, t, n, Json.BEsc{i0, acc, key, stack}, depth) : Maybe<&1, Json.Val>}:
  Equal.sym(Maybe<&1, Json.Val>, R(cfg, 1n+F, g, t, n, Json.BEsc{i0, acc, key, stack}, depth), Json.runb(F, g, Json.level.r(depth, Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), c), n, i, Writer.feed(p, acc), key, stack)), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)), str.step(cfg, p, c, rest, t, n, g, i0, i, acc, key, stack, depth, F, cur0, oks, room, stop, ei))

# A step that ends the plain run p at byte c and writes the decoded bytes o.
def w.step(+cfg: NumScan.Config, +c: U32, +rest: List<&2, U32>, +o: List<&2, U32>, +tail: List<&2, U32>, +p: List<&2, U32>, +i0: U32, +i: U32, -acc: Json.W, +j2: U32, +T: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +hg: MNat.le(U32.to_nat(n), g), -key: Bool, -stack: List<&1, Json.Open>, +depth: U32, +F: Nat, -P: Bytes.Bytes, +j: U32, +ej: {Nat.add(Scan.len(T), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  +cur0: Scan.Cur(List.append(&2, U32, p, c <> rest), t, n, i0), +oks: Scan.Oks(~Json.plain, p), +ei: {Nat.add(Scan.len(c <> rest), U32.to_nat(i)) == U32.to_nat(n) : Nat},
  +stop: {Json.plain(c) == False{} : Bool},
  +step: {Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), c), n, i, Writer.feed(p, acc), key, stack) == (Tree.reify(U32, t), Json.BEsc{j2, Writer.feed(o, Writer.feed(p, acc)), key, stack}) : Array<U32> & Json.Sb},
  +curj: Scan.Cur(Text.quoted.body(tail, T), t, n, j2),
  +inv: {Json.w.done(Writer.feed(List.append(&2, U32, p, List.append(&2, U32, o, tail)), acc)) == P : Bytes.Bytes},
  +ss: {ssteps(List.append(&2, U32, o, tail), 0n) == 1n+ssteps(tail, 0n) : Nat},
  rec: K(cfg, tail, T, t, n, g, key, stack, depth, F, P, j)) -> Goal(cfg, List.append(&2, U32, o, tail), i0, acc, t, n, g, key, stack, depth, F, P, j):
  +S = Nat.add(ssteps(tail, 0n), F)
  %Equal.sym(Nat, ssteps(List.append(&2, U32, o, tail), 0n), 1n+ssteps(tail, 0n), ss) : {R(cfg, Nat.add(_, F), g, t, n, Json.BEsc{i0, acc, key, stack}, depth) == R(cfg, F, g, t, n, Json.str.b.done(key, P, j, stack), depth) : Maybe<&1, Json.Val>}
  %str.step.r(cfg, p, c, rest, t, n, g, i0, i, acc, key, stack, depth, S, cur0, oks, room.of(p, c <> rest, t, n, i0, g, hg, cur0), stop, ei) : {_ == R(cfg, F, g, t, n, Json.str.b.done(key, P, j, stack), depth) : Maybe<&1, Json.Val>}
  %Equal.sym(Array<U32> & Json.Sb, Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), c), n, i, Writer.feed(p, acc), key, stack), (Tree.reify(U32, t), Json.BEsc{j2, Writer.feed(o, Writer.feed(p, acc)), key, stack}), step) : {Json.runb(S, g, Json.level.r(depth, _), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == R(cfg, F, g, t, n, Json.str.b.done(key, P, j, stack), depth) : Maybe<&1, Json.Val>}
  rec(Nil{}, j2, j2, Writer.feed(o, Writer.feed(p, acc)), curj, Unit{}, Scan.cur.len(Text.quoted.body(tail, T), t, n, j2, curj), inv.step(p, o, tail, acc, P, inv))

def w.plain(+cfg: NumScan.Config, +b: U32, +tail: List<&2, U32>, +p: List<&2, U32>, +i0: U32, +i: U32, -acc: Json.W, +T: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +hg: MNat.le(U32.to_nat(n), g), -key: Bool, -stack: List<&1, Json.Open>, +depth: U32, +F: Nat, -P: Bytes.Bytes, +j: U32, +ej: {Nat.add(Scan.len(T), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  +cur0: Scan.Cur(List.append(&2, U32, p, b <> Text.quoted.body(tail, T)), t, n, i0), +oks: Scan.Oks(~Json.plain, p), +ei: {Nat.add(Scan.len(b <> Text.quoted.body(tail, T)), U32.to_nat(i)) == U32.to_nat(n) : Nat},
  +inv: {Json.w.done(Writer.feed(List.append(&2, U32, p, b <> tail), acc)) == P : Bytes.Bytes},
  +pl: {Json.plain(b) == True{} : Bool}, rec: K(cfg, tail, T, t, n, g, key, stack, depth, F, P, j)) -> Goal(cfg, b <> tail, i0, acc, t, n, g, key, stack, depth, F, P, j):
  +q = List.append(&2, U32, p, b <> Nil{})
  %Equal.sym(Bool, Json.plain(b), True{}, pl) : {R(cfg, Nat.add(Bool.pick(Nat, _, ssteps(tail, 0n), 1n+ssteps(tail, extra(b))), F), g, t, n, Json.BEsc{i0, acc, key, stack}, depth) == R(cfg, F, g, t, n, Json.str.b.done(key, P, j, stack), depth) : Maybe<&1, Json.Val>}
  rec(q, i0, U32.add(i, 1), acc,
    (%MList.append_assoc_sym(&2, U32, p, b <> Nil{}, Text.quoted.body(tail, T)) : Scan.Cur(_, t, n, i0); cur0),
    oks.snoc(p, b, oks, pl),
    len.next(b, Text.quoted.body(tail, T), n, i, ei),
    (%MList.append_assoc_sym(&2, U32, p, b <> Nil{}, tail) : {Json.w.done(Writer.feed(_, acc)) == P : Bytes.Bytes}; inv))

def w.end(+cfg: NumScan.Config, -xs: List<&2, U32>, +end: {xs == Nil{} : List<&2, U32>}, +p: List<&2, U32>, +i0: U32, +i: U32, -acc: Json.W, +T: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +hg: MNat.le(U32.to_nat(n), g), -key: Bool, -stack: List<&1, Json.Open>, +depth: U32, +F: Nat, -P: Bytes.Bytes, +j: U32, +ej: {Nat.add(Scan.len(T), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  +cur0: Scan.Cur(List.append(&2, U32, p, Text.quoted.body(xs, T)), t, n, i0), +oks: Scan.Oks(~Json.plain, p), +ei: {Nat.add(Scan.len(Text.quoted.body(xs, T)), U32.to_nat(i)) == U32.to_nat(n) : Nat},
  +inv: {Json.w.done(Writer.feed(List.append(&2, U32, p, xs), acc)) == P : Bytes.Bytes}) -> Goal(cfg, xs, i0, acc, t, n, g, key, stack, depth, F, P, j):
  +cur1 : Scan.Cur(List.append(&2, U32, p, 34 <> T), t, n, i0) = (%end : Scan.Cur(List.append(&2, U32, p, Text.quoted.body(_, T)), t, n, i0); cur0)
  +ei1 : {Nat.add(Scan.len(34 <> T), U32.to_nat(i)) == U32.to_nat(n) : Nat} = (%end : {Nat.add(Scan.len(Text.quoted.body(_, T)), U32.to_nat(i)) == U32.to_nat(n) : Nat}; ei)
  +inv0 : {Json.w.done(Writer.feed(List.append(&2, U32, p, Nil{}), acc)) == P : Bytes.Bytes} = (%end : {Json.w.done(Writer.feed(List.append(&2, U32, p, _), acc)) == P : Bytes.Bytes}; inv)
  +inv1 : {Json.w.done(Writer.feed(p, acc)) == P : Bytes.Bytes} = (%MList.append_nil(&2, U32, p) : {Json.w.done(Writer.feed(_, acc)) == P : Bytes.Bytes}; inv0)
  +ej1 : {U32.add(i, 1) == j : U32} = Scan.pos.eq(U32.add(i, 1), j, Scan.len(T), n, len.next(34, T, n, i, ei1), ej)
  %Equal.sym(List<&2, U32>, xs, Nil{}, end) : Goal(cfg, _, i0, acc, t, n, g, key, stack, depth, F, P, j)
  %str.step.r(cfg, p, 34, T, t, n, g, i0, i, acc, key, stack, depth, F, cur1, oks, room.of(p, 34 <> T, t, n, i0, g, hg, cur1), {==}, ei1) : {_ == R(cfg, F, g, t, n, Json.str.b.done(key, P, j, stack), depth) : Maybe<&1, Json.Val>}
  %inv1 : {Json.runb(F, g, Json.level.r(depth, Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), 34), n, i, Writer.feed(p, acc), key, stack)), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == R(cfg, F, g, t, n, Json.str.b.done(key, _, j, stack), depth) : Maybe<&1, Json.Val>}
  %ej1 : {Json.runb(F, g, Json.level.r(depth, Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), 34), n, i, Writer.feed(p, acc), key, stack)), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == R(cfg, F, g, t, n, Json.str.b.done(key, Json.w.done(Writer.feed(p, acc)), _, stack), depth) : Maybe<&1, Json.Val>}
  {==}

def pfst(-A: Type, -B: Type, x: A & B) -> A:
  match x:
    case Tuple{l, r}:
      l

def psnd(-A: Type, -B: Type, x: A & B) -> B:
  match x:
    case Tuple{l, r}:
      r

def t3a(-A: Type, -B: Type, -C: Type, x: A & B & C) -> A:
  match x:
    case Tuple{l, Tuple{m, r}}:
      l

def t3b(-A: Type, -B: Type, -C: Type, x: A & B & C) -> B:
  match x:
    case Tuple{l, Tuple{m, r}}:
      m

def t3c(-A: Type, -B: Type, -C: Type, x: A & B & C) -> C:
  match x:
    case Tuple{l, Tuple{m, r}}:
      r

def w.u2(+cfg: NumScan.Config, -xs: List<&2, U32>, +a: U32, +b: U32, +tail: List<&2, U32>, +form: {xs == a <> b <> tail : List<&2, U32>}, +valid: {Model.width(Json.utf8.n(a, b, 256, 256)) == 2 : U32}, +p: List<&2, U32>, +i0: U32, +i: U32, -acc: Json.W, +T: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +hg: MNat.le(U32.to_nat(n), g), -key: Bool, -stack: List<&1, Json.Open>, +depth: U32, +F: Nat, -P: Bytes.Bytes, +j: U32, +ej: {Nat.add(Scan.len(T), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  +cur0: Scan.Cur(List.append(&2, U32, p, Text.quoted.body(xs, T)), t, n, i0), +oks: Scan.Oks(~Json.plain, p), +ei: {Nat.add(Scan.len(Text.quoted.body(xs, T)), U32.to_nat(i)) == U32.to_nat(n) : Nat},
  +inv: {Json.w.done(Writer.feed(List.append(&2, U32, p, xs), acc)) == P : Bytes.Bytes},
  rec: K(cfg, tail, T, t, n, g, key, stack, depth, F, P, j)) -> Goal(cfg, xs, i0, acc, t, n, g, key, stack, depth, F, P, j):
  +ok = two.ok(Json.utf8.ok2(a, b), a, b, {==}, valid)
  +high = lead2.hi(a, b, lead2(a, b, ok))
  +ra = role.high(a, high)
  +rb = role.cont(b, lead2.cb(a, b, lead2(a, b, ok)))
  %Equal.sym(List<&2, U32>, xs, a <> b <> tail, form) : Goal(cfg, _, i0, acc, t, n, g, key, stack, depth, F, P, j)
  +curx : Scan.Cur(List.append(&2, U32, p, Text.quoted.body((a <> b <> tail), T)), t, n, i0) = (%form : Scan.Cur(List.append(&2, U32, p, Text.quoted.body(_, T)), t, n, i0); cur0)
  +eix : {Nat.add(Scan.len(Text.quoted.body((a <> b <> tail), T)), U32.to_nat(i)) == U32.to_nat(n) : Nat} = (%form : {Nat.add(Scan.len(Text.quoted.body(_, T)), U32.to_nat(i)) == U32.to_nat(n) : Nat}; ei)
  +invx : {Json.w.done(Writer.feed(List.append(&2, U32, p, a <> b <> tail), acc)) == P : Bytes.Bytes} = (%form : {Json.w.done(Writer.feed(List.append(&2, U32, p, _), acc)) == P : Bytes.Bytes}; inv)
  +cura : Scan.Cur(List.append(&2, U32, p, a <> Text.emit(b, Text.quoted.body(tail, T))), t, n, i0) = (%body.raw(a, Text.emit(b, Text.quoted.body(tail, T)), ra) : Scan.Cur(List.append(&2, U32, p, _), t, n, i0); curx)
  +eia : {Nat.add(Scan.len(a <> Text.emit(b, Text.quoted.body(tail, T))), U32.to_nat(i)) == U32.to_nat(n) : Nat} = (%body.raw(a, Text.emit(b, Text.quoted.body(tail, T)), ra) : {Nat.add(Scan.len(_), U32.to_nat(i)) == U32.to_nat(n) : Nat}; eix)
  +curb : Scan.Cur(List.append(&2, U32, p, a <> b <> Text.quoted.body(tail, T)), t, n, i0) = (%body.raw(b, Text.quoted.body(tail, T), rb) : Scan.Cur(List.append(&2, U32, p, a <> _), t, n, i0); cura)
  +eib : {Nat.add(Scan.len(a <> b <> Text.quoted.body(tail, T)), U32.to_nat(i)) == U32.to_nat(n) : Nat} = (%body.raw(b, Text.quoted.body(tail, T), rb) : {Nat.add(Scan.len(a <> _), U32.to_nat(i)) == U32.to_nat(n) : Nat}; eia)
  +curi = Scan.cur.drop(p, a <> b <> Text.quoted.body(tail, T), t, n, i0, i, curb, eib)
  w.step(cfg, a, b <> Text.quoted.body(tail, T), a <> b <> Nil{}, tail, p, i0, i, acc, U32.add(i, 2), T, t, n, g, hg, key, stack, depth, F, P, j, ej, curb, oks, eib, plain.high(a, high), u8.two(cfg, a, b, Text.quoted.body(tail, T), t, n, i, Writer.feed(p, acc), key, stack, curi, ok), Scan.cur.skip(a <> b <> Nil{}, Text.quoted.body(tail, T), t, n, i, 2, {==}, curi), invx, ss.two(a, b, tail, high, lt224(a, b, ok)), rec)

def w.u3(+cfg: NumScan.Config, -xs: List<&2, U32>, +a: U32, +b: U32, +c: U32, +tail: List<&2, U32>, +form: {xs == a <> b <> c <> tail : List<&2, U32>}, +valid: {Model.width(Json.utf8.n(a, b, c, 256)) == 3 : U32}, +p: List<&2, U32>, +i0: U32, +i: U32, -acc: Json.W, +T: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +hg: MNat.le(U32.to_nat(n), g), -key: Bool, -stack: List<&1, Json.Open>, +depth: U32, +F: Nat, -P: Bytes.Bytes, +j: U32, +ej: {Nat.add(Scan.len(T), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  +cur0: Scan.Cur(List.append(&2, U32, p, Text.quoted.body(xs, T)), t, n, i0), +oks: Scan.Oks(~Json.plain, p), +ei: {Nat.add(Scan.len(Text.quoted.body(xs, T)), U32.to_nat(i)) == U32.to_nat(n) : Nat},
  +inv: {Json.w.done(Writer.feed(List.append(&2, U32, p, xs), acc)) == P : Bytes.Bytes},
  rec: K(cfg, tail, T, t, n, g, key, stack, depth, F, P, j)) -> Goal(cfg, xs, i0, acc, t, n, g, key, stack, depth, F, P, j):
  +n2 = pfst({Json.utf8.ok2(a, b) == False{} : Bool}, {Json.utf8.ok3(a, b, c) == True{} : Bool}, three.ok(Json.utf8.ok2(a, b), Json.utf8.ok3(a, b, c), a, b, c, {==}, {==}, valid))
  +ok = psnd({Json.utf8.ok2(a, b) == False{} : Bool}, {Json.utf8.ok3(a, b, c) == True{} : Bool}, three.ok(Json.utf8.ok2(a, b), Json.utf8.ok3(a, b, c), a, b, c, {==}, {==}, valid))
  +high = lead3.hi(a, b, c, lead3(a, b, c, ok))
  +ra = role.high(a, high)
  +rb = role.cont(b, lead3.cb(a, b, c, lead3(a, b, c, ok)))
  +rc = role.cont(c, lead3.cc(a, b, c, lead3(a, b, c, ok)))
  %Equal.sym(List<&2, U32>, xs, a <> b <> c <> tail, form) : Goal(cfg, _, i0, acc, t, n, g, key, stack, depth, F, P, j)
  +curx : Scan.Cur(List.append(&2, U32, p, Text.quoted.body((a <> b <> c <> tail), T)), t, n, i0) = (%form : Scan.Cur(List.append(&2, U32, p, Text.quoted.body(_, T)), t, n, i0); cur0)
  +eix : {Nat.add(Scan.len(Text.quoted.body((a <> b <> c <> tail), T)), U32.to_nat(i)) == U32.to_nat(n) : Nat} = (%form : {Nat.add(Scan.len(Text.quoted.body(_, T)), U32.to_nat(i)) == U32.to_nat(n) : Nat}; ei)
  +invx : {Json.w.done(Writer.feed(List.append(&2, U32, p, a <> b <> c <> tail), acc)) == P : Bytes.Bytes} = (%form : {Json.w.done(Writer.feed(List.append(&2, U32, p, _), acc)) == P : Bytes.Bytes}; inv)
  +cura : Scan.Cur(List.append(&2, U32, p, a <> Text.emit(b, Text.emit(c, Text.quoted.body(tail, T)))), t, n, i0) = (%body.raw(a, Text.emit(b, Text.emit(c, Text.quoted.body(tail, T))), ra) : Scan.Cur(List.append(&2, U32, p, _), t, n, i0); curx)
  +eia : {Nat.add(Scan.len(a <> Text.emit(b, Text.emit(c, Text.quoted.body(tail, T)))), U32.to_nat(i)) == U32.to_nat(n) : Nat} = (%body.raw(a, Text.emit(b, Text.emit(c, Text.quoted.body(tail, T))), ra) : {Nat.add(Scan.len(_), U32.to_nat(i)) == U32.to_nat(n) : Nat}; eix)
  +curb : Scan.Cur(List.append(&2, U32, p, a <> b <> Text.emit(c, Text.quoted.body(tail, T))), t, n, i0) = (%body.raw(b, Text.emit(c, Text.quoted.body(tail, T)), rb) : Scan.Cur(List.append(&2, U32, p, a <> _), t, n, i0); cura)
  +eib : {Nat.add(Scan.len(a <> b <> Text.emit(c, Text.quoted.body(tail, T))), U32.to_nat(i)) == U32.to_nat(n) : Nat} = (%body.raw(b, Text.emit(c, Text.quoted.body(tail, T)), rb) : {Nat.add(Scan.len(a <> _), U32.to_nat(i)) == U32.to_nat(n) : Nat}; eia)
  +curc : Scan.Cur(List.append(&2, U32, p, a <> b <> c <> Text.quoted.body(tail, T)), t, n, i0) = (%body.raw(c, Text.quoted.body(tail, T), rc) : Scan.Cur(List.append(&2, U32, p, a <> b <> _), t, n, i0); curb)
  +eic : {Nat.add(Scan.len(a <> b <> c <> Text.quoted.body(tail, T)), U32.to_nat(i)) == U32.to_nat(n) : Nat} = (%body.raw(c, Text.quoted.body(tail, T), rc) : {Nat.add(Scan.len(a <> b <> _), U32.to_nat(i)) == U32.to_nat(n) : Nat}; eib)
  +curi = Scan.cur.drop(p, a <> b <> c <> Text.quoted.body(tail, T), t, n, i0, i, curc, eic)
  w.step(cfg, a, b <> c <> Text.quoted.body(tail, T), a <> b <> c <> Nil{}, tail, p, i0, i, acc, U32.add(i, 3), T, t, n, g, hg, key, stack, depth, F, P, j, ej, curc, oks, eic, plain.high(a, high), u8.k3(cfg, a, b, c, Text.quoted.body(tail, T), t, n, i, Writer.feed(p, acc), key, stack, curi, n2, ok), Scan.cur.skip(a <> b <> c <> Nil{}, Text.quoted.body(tail, T), t, n, i, 3, {==}, curi), invx, ss.three(a, b, c, tail, high, ge224(a, b, c, ok), lt240(a, b, c, ok)), rec)

def w.u4(+cfg: NumScan.Config, -xs: List<&2, U32>, +a: U32, +b: U32, +c: U32, +d: U32, +tail: List<&2, U32>, +form: {xs == a <> b <> c <> d <> tail : List<&2, U32>}, +valid: {Model.width(Json.utf8.n(a, b, c, d)) == 4 : U32}, +p: List<&2, U32>, +i0: U32, +i: U32, -acc: Json.W, +T: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +hg: MNat.le(U32.to_nat(n), g), -key: Bool, -stack: List<&1, Json.Open>, +depth: U32, +F: Nat, -P: Bytes.Bytes, +j: U32, +ej: {Nat.add(Scan.len(T), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  +cur0: Scan.Cur(List.append(&2, U32, p, Text.quoted.body(xs, T)), t, n, i0), +oks: Scan.Oks(~Json.plain, p), +ei: {Nat.add(Scan.len(Text.quoted.body(xs, T)), U32.to_nat(i)) == U32.to_nat(n) : Nat},
  +inv: {Json.w.done(Writer.feed(List.append(&2, U32, p, xs), acc)) == P : Bytes.Bytes},
  rec: K(cfg, tail, T, t, n, g, key, stack, depth, F, P, j)) -> Goal(cfg, xs, i0, acc, t, n, g, key, stack, depth, F, P, j):
  +n2 = t3a({Json.utf8.ok2(a, b) == False{} : Bool}, {Json.utf8.ok3(a, b, c) == False{} : Bool}, {Json.utf8.ok4(a, b, c, d) == True{} : Bool}, four.ok(Json.utf8.ok2(a, b), Json.utf8.ok3(a, b, c), Json.utf8.ok4(a, b, c, d), a, b, c, d, {==}, {==}, {==}, valid))
  +n3 = t3b({Json.utf8.ok2(a, b) == False{} : Bool}, {Json.utf8.ok3(a, b, c) == False{} : Bool}, {Json.utf8.ok4(a, b, c, d) == True{} : Bool}, four.ok(Json.utf8.ok2(a, b), Json.utf8.ok3(a, b, c), Json.utf8.ok4(a, b, c, d), a, b, c, d, {==}, {==}, {==}, valid))
  +ok = t3c({Json.utf8.ok2(a, b) == False{} : Bool}, {Json.utf8.ok3(a, b, c) == False{} : Bool}, {Json.utf8.ok4(a, b, c, d) == True{} : Bool}, four.ok(Json.utf8.ok2(a, b), Json.utf8.ok3(a, b, c), Json.utf8.ok4(a, b, c, d), a, b, c, d, {==}, {==}, {==}, valid))
  +high = lead4.hi(a, b, c, d, lead4(a, b, c, d, ok))
  +ra = role.high(a, high)
  +rb = role.cont(b, lead4.cb(a, b, c, d, lead4(a, b, c, d, ok)))
  +rc = role.cont(c, lead4.cc(a, b, c, d, lead4(a, b, c, d, ok)))
  +rd = role.cont(d, lead4.cd(a, b, c, d, lead4(a, b, c, d, ok)))
  %Equal.sym(List<&2, U32>, xs, a <> b <> c <> d <> tail, form) : Goal(cfg, _, i0, acc, t, n, g, key, stack, depth, F, P, j)
  +curx : Scan.Cur(List.append(&2, U32, p, Text.quoted.body((a <> b <> c <> d <> tail), T)), t, n, i0) = (%form : Scan.Cur(List.append(&2, U32, p, Text.quoted.body(_, T)), t, n, i0); cur0)
  +eix : {Nat.add(Scan.len(Text.quoted.body((a <> b <> c <> d <> tail), T)), U32.to_nat(i)) == U32.to_nat(n) : Nat} = (%form : {Nat.add(Scan.len(Text.quoted.body(_, T)), U32.to_nat(i)) == U32.to_nat(n) : Nat}; ei)
  +invx : {Json.w.done(Writer.feed(List.append(&2, U32, p, a <> b <> c <> d <> tail), acc)) == P : Bytes.Bytes} = (%form : {Json.w.done(Writer.feed(List.append(&2, U32, p, _), acc)) == P : Bytes.Bytes}; inv)
  +cura : Scan.Cur(List.append(&2, U32, p, a <> Text.emit(b, Text.emit(c, Text.emit(d, Text.quoted.body(tail, T))))), t, n, i0) = (%body.raw(a, Text.emit(b, Text.emit(c, Text.emit(d, Text.quoted.body(tail, T)))), ra) : Scan.Cur(List.append(&2, U32, p, _), t, n, i0); curx)
  +eia : {Nat.add(Scan.len(a <> Text.emit(b, Text.emit(c, Text.emit(d, Text.quoted.body(tail, T))))), U32.to_nat(i)) == U32.to_nat(n) : Nat} = (%body.raw(a, Text.emit(b, Text.emit(c, Text.emit(d, Text.quoted.body(tail, T)))), ra) : {Nat.add(Scan.len(_), U32.to_nat(i)) == U32.to_nat(n) : Nat}; eix)
  +curb : Scan.Cur(List.append(&2, U32, p, a <> b <> Text.emit(c, Text.emit(d, Text.quoted.body(tail, T)))), t, n, i0) = (%body.raw(b, Text.emit(c, Text.emit(d, Text.quoted.body(tail, T))), rb) : Scan.Cur(List.append(&2, U32, p, a <> _), t, n, i0); cura)
  +eib : {Nat.add(Scan.len(a <> b <> Text.emit(c, Text.emit(d, Text.quoted.body(tail, T)))), U32.to_nat(i)) == U32.to_nat(n) : Nat} = (%body.raw(b, Text.emit(c, Text.emit(d, Text.quoted.body(tail, T))), rb) : {Nat.add(Scan.len(a <> _), U32.to_nat(i)) == U32.to_nat(n) : Nat}; eia)
  +curc : Scan.Cur(List.append(&2, U32, p, a <> b <> c <> Text.emit(d, Text.quoted.body(tail, T))), t, n, i0) = (%body.raw(c, Text.emit(d, Text.quoted.body(tail, T)), rc) : Scan.Cur(List.append(&2, U32, p, a <> b <> _), t, n, i0); curb)
  +eic : {Nat.add(Scan.len(a <> b <> c <> Text.emit(d, Text.quoted.body(tail, T))), U32.to_nat(i)) == U32.to_nat(n) : Nat} = (%body.raw(c, Text.emit(d, Text.quoted.body(tail, T)), rc) : {Nat.add(Scan.len(a <> b <> _), U32.to_nat(i)) == U32.to_nat(n) : Nat}; eib)
  +curd : Scan.Cur(List.append(&2, U32, p, a <> b <> c <> d <> Text.quoted.body(tail, T)), t, n, i0) = (%body.raw(d, Text.quoted.body(tail, T), rd) : Scan.Cur(List.append(&2, U32, p, a <> b <> c <> _), t, n, i0); curc)
  +eid : {Nat.add(Scan.len(a <> b <> c <> d <> Text.quoted.body(tail, T)), U32.to_nat(i)) == U32.to_nat(n) : Nat} = (%body.raw(d, Text.quoted.body(tail, T), rd) : {Nat.add(Scan.len(a <> b <> c <> _), U32.to_nat(i)) == U32.to_nat(n) : Nat}; eic)
  +curi = Scan.cur.drop(p, a <> b <> c <> d <> Text.quoted.body(tail, T), t, n, i0, i, curd, eid)
  w.step(cfg, a, b <> c <> d <> Text.quoted.body(tail, T), a <> b <> c <> d <> Nil{}, tail, p, i0, i, acc, U32.add(i, 4), T, t, n, g, hg, key, stack, depth, F, P, j, ej, curd, oks, eid, plain.high(a, high), u8.k4(cfg, a, b, c, d, Text.quoted.body(tail, T), t, n, i, Writer.feed(p, acc), key, stack, curi, n2, n3, ok), Scan.cur.skip(a <> b <> c <> d <> Nil{}, Text.quoted.body(tail, T), t, n, i, 4, {==}, curi), invx, ss.four(a, b, c, d, tail, high, ge240(a, b, c, d, ok)), rec)

def ctl.rest.of(hex: Bool, code: U32, +c: U32, tail: List<&2, U32>) -> List<&2, U32>:
  match hex:
    case False{}:
      code <> tail
    case True{}:
      117 <> 48 <> 48 <> Json.w.hex(U32.shrn(c, 4n)) <> Json.w.hex(U32.and(c, 15)) <> tail

def ctl.head.of(hex: Bool, code: U32, +c: U32, tail: List<&2, U32>) -> {Text.emit.control.of(hex, code, c, tail) == 92 <> ctl.rest.of(hex, code, c, tail) : List<&2, U32>}:
  match hex:
    case False{}:
      {==}
    case True{}:
      {==}

def ctl.rest(+c: U32, tail: List<&2, U32>) -> List<&2, U32>:
  ctl.rest.of(U32.is_eq(Json.escape.control.code(c), 117), Json.escape.control.code(c), c, tail)

def ctl.head(+c: U32, tail: List<&2, U32>) -> {Text.emit.control(c, tail) == 92 <> ctl.rest(c, tail) : List<&2, U32>}:
  ctl.head.of(U32.is_eq(Json.escape.control.code(c), 117), Json.escape.control.code(c), c, tail)

def w.ctl(+cfg: NumScan.Config, +b: U32, +tail: List<&2, U32>, +rest: List<&2, U32>, +p: List<&2, U32>, +i0: U32, +i: U32, -acc: Json.W, +T: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +hg: MNat.le(U32.to_nat(n), g), -key: Bool, -stack: List<&1, Json.Open>, +depth: U32, +F: Nat, -P: Bytes.Bytes, +j: U32, +ej: {Nat.add(Scan.len(T), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  out: CtlOut(cfg, b, Text.quoted.body(tail, T), t, n, i, Writer.feed(p, acc), key, stack),
  +cur0: Scan.Cur(List.append(&2, U32, p, 92 <> rest), t, n, i0), +oks: Scan.Oks(~Json.plain, p), +ei: {Nat.add(Scan.len(92 <> rest), U32.to_nat(i)) == U32.to_nat(n) : Nat},
  +inv: {Json.w.done(Writer.feed(List.append(&2, U32, p, b <> tail), acc)) == P : Bytes.Bytes},
  +ss: {ssteps(b <> tail, 0n) == 1n+ssteps(tail, 0n) : Nat}, rec: K(cfg, tail, T, t, n, g, key, stack, depth, F, P, j)) -> Goal(cfg, b <> tail, i0, acc, t, n, g, key, stack, depth, F, P, j):
  match out:
    case Tuple{+j2, Tuple{+st, +cj}}:
      w.step(cfg, 92, rest, b <> Nil{}, tail, p, i0, i, acc, j2, T, t, n, g, hg, key, stack, depth, F, P, j, ej, cur0, oks, ei, {==}, st, cj, inv, ss, rec)

def w.role(+cfg: NumScan.Config, +b: U32, r: Json.Escape, +er: {Json.escape.role(b) == r : Json.Escape}, +tail: List<&2, U32>, +p: List<&2, U32>, +i0: U32, +i: U32, -acc: Json.W, +T: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +hg: MNat.le(U32.to_nat(n), g), -key: Bool, -stack: List<&1, Json.Open>, +depth: U32, +F: Nat, -P: Bytes.Bytes, +j: U32, +ej: {Nat.add(Scan.len(T), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  +cur0: Scan.Cur(List.append(&2, U32, p, Text.emit.of(r, b, Text.quoted.body(tail, T))), t, n, i0), +oks: Scan.Oks(~Json.plain, p), +ei: {Nat.add(Scan.len(Text.emit.of(r, b, Text.quoted.body(tail, T))), U32.to_nat(i)) == U32.to_nat(n) : Nat},
  +inv: {Json.w.done(Writer.feed(List.append(&2, U32, p, b <> tail), acc)) == P : Bytes.Bytes},
  +ascii: {U32.is_lt(b, 128) == True{} : Bool}, rec: K(cfg, tail, T, t, n, g, key, stack, depth, F, P, j)) -> Goal(cfg, b <> tail, i0, acc, t, n, g, key, stack, depth, F, P, j):
  match r:
    case Json.Raw{}:
      w.plain(cfg, b, tail, p, i0, i, acc, T, t, n, g, hg, key, stack, depth, F, P, j, ej, cur0, oks, ei, inv, plain.raw(b, er, ascii), rec)
    case Json.Quote{}:
      +eq : {b == 34 : U32} = quote.inv(U32.is_eq(b, 34), U32.is_eq(b, 92), U32.is_lt(b, 32), b, {==}, er)
      +curi : Scan.Cur(92 <> 34 <> Text.quoted.body(tail, T), t, n, i) = Scan.cur.drop(p, 92 <> 34 <> Text.quoted.body(tail, T), t, n, i0, i, cur0, ei)
      +np : {Json.plain(b) == False{} : Bool} = (%Equal.sym(U32, b, 34, eq) : {Json.plain(_) == False{} : Bool}; {==})
      +st : {Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), 92), n, i, Writer.feed(p, acc), key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Json.w.put(Writer.feed(p, acc), b), key, stack}) : Array<U32> & Json.Sb} = (%Equal.sym(U32, b, 34, eq) : {Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), 92), n, i, Writer.feed(p, acc), key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Json.w.put(Writer.feed(p, acc), _), key, stack}) : Array<U32> & Json.Sb}; esc.short(cfg, 34, 34, Text.quoted.body(tail, T), t, n, i, Writer.feed(p, acc), key, stack, curi, {==}))
      w.step(cfg, 92, 34 <> Text.quoted.body(tail, T), b <> Nil{}, tail, p, i0, i, acc, U32.add(i, 2), T, t, n, g, hg, key, stack, depth, F, P, j, ej, cur0, oks, ei, {==}, st, Scan.cur.skip(92 <> 34 <> Nil{}, Text.quoted.body(tail, T), t, n, i, 2, {==}, curi), inv, ss.esc(b, tail, np, ascii), rec)
    case Json.Backslash{}:
      +eq : {b == 92 : U32} = back.inv(U32.is_eq(b, 34), U32.is_eq(b, 92), U32.is_lt(b, 32), b, {==}, er)
      +curi : Scan.Cur(92 <> 92 <> Text.quoted.body(tail, T), t, n, i) = Scan.cur.drop(p, 92 <> 92 <> Text.quoted.body(tail, T), t, n, i0, i, cur0, ei)
      +np : {Json.plain(b) == False{} : Bool} = (%Equal.sym(U32, b, 92, eq) : {Json.plain(_) == False{} : Bool}; {==})
      +st : {Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), 92), n, i, Writer.feed(p, acc), key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Json.w.put(Writer.feed(p, acc), b), key, stack}) : Array<U32> & Json.Sb} = (%Equal.sym(U32, b, 92, eq) : {Json.esc.b(NumScan.strict.mode(cfg), (Tree.reify(U32, t), 92), n, i, Writer.feed(p, acc), key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Json.w.put(Writer.feed(p, acc), _), key, stack}) : Array<U32> & Json.Sb}; esc.short(cfg, 92, 92, Text.quoted.body(tail, T), t, n, i, Writer.feed(p, acc), key, stack, curi, {==}))
      w.step(cfg, 92, 92 <> Text.quoted.body(tail, T), b <> Nil{}, tail, p, i0, i, acc, U32.add(i, 2), T, t, n, g, hg, key, stack, depth, F, P, j, ej, cur0, oks, ei, {==}, st, Scan.cur.skip(92 <> 92 <> Nil{}, Text.quoted.body(tail, T), t, n, i, 2, {==}, curi), inv, ss.esc(b, tail, np, ascii), rec)
    case Json.Control{}:
      +ec : {U32.is_lt(b, 32) == True{} : Bool} = ctl.inv(U32.is_eq(b, 34), U32.is_eq(b, 92), U32.is_lt(b, 32), b, {==}, er)
      +curi : Scan.Cur(Text.emit.control(b, Text.quoted.body(tail, T)), t, n, i) = Scan.cur.drop(p, Text.emit.control(b, Text.quoted.body(tail, T)), t, n, i0, i, cur0, ei)
      w.ctl(cfg, b, tail, ctl.rest(b, Text.quoted.body(tail, T)), p, i0, i, acc, T, t, n, g, hg, key, stack, depth, F, P, j, ej,
        ctl.lit(cfg, U32.to_nat(b), b, {==}, nat.lt(b, 32, ec), Text.quoted.body(tail, T), t, n, i, Writer.feed(p, acc), key, stack, curi),
        (%ctl.head(b, Text.quoted.body(tail, T)) : Scan.Cur(List.append(&2, U32, p, _), t, n, i0); cur0),
        oks,
        (%ctl.head(b, Text.quoted.body(tail, T)) : {Nat.add(Scan.len(_), U32.to_nat(i)) == U32.to_nat(n) : Nat}; ei),
        inv, ss.esc(b, tail, plain.ctl(b, ec), ascii), rec)

def w.one(+cfg: NumScan.Config, -xs: List<&2, U32>, +b: U32, +tail: List<&2, U32>, +form: {xs == b <> tail : List<&2, U32>}, +ascii: {U32.is_lt(b, 128) == True{} : Bool}, +p: List<&2, U32>, +i0: U32, +i: U32, -acc: Json.W, +T: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +hg: MNat.le(U32.to_nat(n), g), -key: Bool, -stack: List<&1, Json.Open>, +depth: U32, +F: Nat, -P: Bytes.Bytes, +j: U32, +ej: {Nat.add(Scan.len(T), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  +cur0: Scan.Cur(List.append(&2, U32, p, Text.quoted.body(xs, T)), t, n, i0), +oks: Scan.Oks(~Json.plain, p), +ei: {Nat.add(Scan.len(Text.quoted.body(xs, T)), U32.to_nat(i)) == U32.to_nat(n) : Nat},
  +inv: {Json.w.done(Writer.feed(List.append(&2, U32, p, xs), acc)) == P : Bytes.Bytes},
  rec: K(cfg, tail, T, t, n, g, key, stack, depth, F, P, j)) -> Goal(cfg, xs, i0, acc, t, n, g, key, stack, depth, F, P, j):
  %Equal.sym(List<&2, U32>, xs, b <> tail, form) : Goal(cfg, _, i0, acc, t, n, g, key, stack, depth, F, P, j)
  +curx : Scan.Cur(List.append(&2, U32, p, Text.quoted.body((b <> tail), T)), t, n, i0) = (%form : Scan.Cur(List.append(&2, U32, p, Text.quoted.body(_, T)), t, n, i0); cur0)
  +eix : {Nat.add(Scan.len(Text.quoted.body((b <> tail), T)), U32.to_nat(i)) == U32.to_nat(n) : Nat} = (%form : {Nat.add(Scan.len(Text.quoted.body(_, T)), U32.to_nat(i)) == U32.to_nat(n) : Nat}; ei)
  +invx : {Json.w.done(Writer.feed(List.append(&2, U32, p, b <> tail), acc)) == P : Bytes.Bytes} = (%form : {Json.w.done(Writer.feed(List.append(&2, U32, p, _), acc)) == P : Bytes.Bytes}; inv)
  w.role(cfg, b, Json.escape.role(b), {==}, tail, p, i0, i, acc, T, t, n, g, hg, key, stack, depth, F, P, j, ej, curx, oks, eix, invx, ascii, rec)

# The parser walks a valid UTF-8 string body to its closing quote.
def walk(+cfg: NumScan.Config, -xs: List<&2, U32>, u: Model.Utf8<xs>, +p: List<&2, U32>, +i0: U32, +i: U32, -acc: Json.W, +T: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +hg: MNat.le(U32.to_nat(n), g), -key: Bool, -stack: List<&1, Json.Open>, +depth: U32, +F: Nat, -P: Bytes.Bytes, +j: U32, +ej: {Nat.add(Scan.len(T), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  +cur0: Scan.Cur(List.append(&2, U32, p, Text.quoted.body(xs, T)), t, n, i0), +oks: Scan.Oks(~Json.plain, p), +ei: {Nat.add(Scan.len(Text.quoted.body(xs, T)), U32.to_nat(i)) == U32.to_nat(n) : Nat},
  +inv: {Json.w.done(Writer.feed(List.append(&2, U32, p, xs), acc)) == P : Bytes.Bytes}) -> Goal(cfg, xs, i0, acc, t, n, g, key, stack, depth, F, P, j):
  match u:
    case Model.Utf8End{+end}:
      w.end(cfg, xs, end, p, i0, i, acc, T, t, n, g, hg, key, stack, depth, F, P, j, ej, cur0, oks, ei, inv)
    case Model.Utf8One{+b, +tail, +form, +ascii, rest}:
      w.one(cfg, xs, b, tail, form, ascii, p, i0, i, acc, T, t, n, g, hg, key, stack, depth, F, P, j, ej, cur0, oks, ei, inv,
        q => k0 => k => o => c => ok => e => v => walk(cfg, tail, rest, q, k0, k, o, T, t, n, g, hg, key, stack, depth, F, P, j, ej, c, ok, e, v))
    case Model.Utf8Two{+a, +b, +tail, +form, +valid, rest}:
      w.u2(cfg, xs, a, b, tail, form, valid, p, i0, i, acc, T, t, n, g, hg, key, stack, depth, F, P, j, ej, cur0, oks, ei, inv,
        q => k0 => k => o => c => ok => e => v => walk(cfg, tail, rest, q, k0, k, o, T, t, n, g, hg, key, stack, depth, F, P, j, ej, c, ok, e, v))
    case Model.Utf8Three{+a, +b, +c3, +tail, +form, +valid, rest}:
      w.u3(cfg, xs, a, b, c3, tail, form, valid, p, i0, i, acc, T, t, n, g, hg, key, stack, depth, F, P, j, ej, cur0, oks, ei, inv,
        q => k0 => k => o => c => ok => e => v => walk(cfg, tail, rest, q, k0, k, o, T, t, n, g, hg, key, stack, depth, F, P, j, ej, c, ok, e, v))
    case Model.Utf8Four{+a, +b, +c3, +d, +tail, +form, +valid, rest}:
      w.u4(cfg, xs, a, b, c3, d, tail, form, valid, p, i0, i, acc, T, t, n, g, hg, key, stack, depth, F, P, j, ej, cur0, oks, ei, inv,
        q => k0 => k => o => c => ok => e => v => walk(cfg, tail, rest, q, k0, k, o, T, t, n, g, hg, key, stack, depth, F, P, j, ej, c, ok, e, v))

# A whole string body: the parser ends at its closing quote with the packed text.
def body(+cfg: NumScan.Config, +S: List<&2, U32>, u: Model.Utf8<S>, octs: Model.octets(S), +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +fit: MNat.lt(Nat.add(String.length(Model.byte.text(S)), 3n), limit),
  +T: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +hg: MNat.le(U32.to_nat(n), g), -key: Bool, -stack: List<&1, Json.Open>, +depth: U32, +F: Nat, +i: U32, +j: U32, +ej: {Nat.add(Scan.len(T), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  +cur: Scan.Cur(Text.quoted.body(S, T), t, n, i)) ->
  {R(cfg, Nat.add(ssteps(S, 0n), F), g, t, n, Json.BEsc{i, Json.w.new(), key, stack}, depth) == R(cfg, F, g, t, n, Json.str.b.done(key, Model.pack(S), j, stack), depth) : Maybe<&1, Json.Val>}:
  %Grow.written(S, octs, limit, fit, hu) : {R(cfg, Nat.add(ssteps(S, 0n), F), g, t, n, Json.BEsc{i, Json.w.new(), key, stack}, depth) == R(cfg, F, g, t, n, Json.str.b.done(key, _, j, stack), depth) : Maybe<&1, Json.Val>}
  walk(cfg, S, u, Nil{}, i, i, Json.w.new(), T, t, n, g, hg, key, stack, depth, F, Json.w.done(Writer.feed(S, Json.w.new())), j, ej, cur, Unit{}, Scan.cur.len(Text.quoted.body(S, T), t, n, i, cur), {==})

def key.step(+cfg: NumScan.Config, +F: Nat, +g: Nat, +t: Tree.Tree<U32>, +n: U32, +i: U32, +c: U32, +xs: List<&2, U32>, -stack: List<&1, Json.Open>, +depth: U32, -sb: Json.Sb,
  +cur: Scan.Cur(c <> xs, t, n, i), +ws: {Json.is_ws(c) == False{} : Bool}, kb: {Json.key.b((Tree.reify(U32, t), c), i, stack) == (Tree.reify(U32, t), sb) : Array<U32> & Json.Sb}) ->
  {R(cfg, 1n+F, g, t, n, Json.BKey{i, stack}, depth) == R(cfg, F, g, t, n, sb, depth) : Maybe<&1, Json.Val>}:
  %Equal.sym(Array<U32> & U32 & U32, Json.run(~Json.is_ws, g, Tree.reify(U32, t), n, i), (Tree.reify(U32, t), i, c), Scan.run.stop(~Json.is_ws, g, c <> xs, t, n, i, cur, ws)) :
    {Json.runb(F, g, Json.level.r(depth, Json.key.r(stack, _)), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == R(cfg, F, g, t, n, sb, depth) : Maybe<&1, Json.Val>}
  %Equal.sym(Array<U32> & Json.Sb, Json.key.b((Tree.reify(U32, t), c), i, stack), (Tree.reify(U32, t), sb), kb) :
    {Json.runb(F, g, Json.level.r(depth, _), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == R(cfg, F, g, t, n, sb, depth) : Maybe<&1, Json.Val>}
  {==}

# A string at value position.
def string(+cfg: NumScan.Config, +S: List<&2, U32>, u: Model.Utf8<S>, octs: Model.octets(S), +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +fit: MNat.lt(Nat.add(String.length(Model.byte.text(S)), 3n), limit),
  +T: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +hg: MNat.le(U32.to_nat(n), g), -stack: List<&1, Json.Open>, +depth: U32, +F: Nat, +i: U32, +j: U32, +ej: {Nat.add(Scan.len(T), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  +cur: Scan.Cur(Text.quoted(S, T), t, n, i)) ->
  {R(cfg, 1n+Nat.add(ssteps(S, 0n), F), g, t, n, Json.BValue{i, stack}, depth) == R(cfg, F, g, t, n, Json.BAfter{Json.Str{Model.pack(S)}, j, stack}, depth) : Maybe<&1, Json.Val>}:
  +X = Nat.add(ssteps(S, 0n), F)
  Equal.trans(Maybe<&1, Json.Val>, R(cfg, 1n+X, g, t, n, Json.BValue{i, stack}, depth), R(cfg, X, g, t, n, Json.BEsc{U32.add(i, 1), Json.w.new(), False{}, stack}, depth), R(cfg, F, g, t, n, Json.BAfter{Json.Str{Model.pack(S)}, j, stack}, depth),
    NumScan.value.step(cfg, X, g, t, n, i, 34, Text.quoted.body(S, T), stack, depth, Json.BEsc{U32.add(i, 1), Json.w.new(), False{}, stack}, cur, {==}, {==}),
    body(cfg, S, u, octs, limit, hu, fit, T, t, n, g, hg, False{}, stack, depth, F, U32.add(i, 1), j, ej, Scan.cur.next(34, Text.quoted.body(S, T), t, n, i, cur)))

# A string at key position.
def key(+cfg: NumScan.Config, +S: List<&2, U32>, u: Model.Utf8<S>, octs: Model.octets(S), +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +fit: MNat.lt(Nat.add(String.length(Model.byte.text(S)), 3n), limit),
  +T: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +hg: MNat.le(U32.to_nat(n), g), -stack: List<&1, Json.Open>, +depth: U32, +F: Nat, +i: U32, +j: U32, +ej: {Nat.add(Scan.len(T), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  +cur: Scan.Cur(Text.quoted(S, T), t, n, i)) ->
  {R(cfg, 1n+Nat.add(ssteps(S, 0n), F), g, t, n, Json.BKey{i, stack}, depth) == R(cfg, F, g, t, n, Json.BColon{Model.pack(S), j, stack}, depth) : Maybe<&1, Json.Val>}:
  +X = Nat.add(ssteps(S, 0n), F)
  Equal.trans(Maybe<&1, Json.Val>, R(cfg, 1n+X, g, t, n, Json.BKey{i, stack}, depth), R(cfg, X, g, t, n, Json.BEsc{U32.add(i, 1), Json.w.new(), True{}, stack}, depth), R(cfg, F, g, t, n, Json.BColon{Model.pack(S), j, stack}, depth),
    key.step(cfg, X, g, t, n, i, 34, Text.quoted.body(S, T), stack, depth, Json.BEsc{U32.add(i, 1), Json.w.new(), True{}, stack}, cur, {==}, {==}),
    body(cfg, S, u, octs, limit, hu, fit, T, t, n, g, hg, True{}, stack, depth, F, U32.add(i, 1), j, ej, Scan.cur.next(34, Text.quoted.body(S, T), t, n, i, cur)))
