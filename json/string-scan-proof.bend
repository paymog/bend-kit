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

def u8.two(+a: U32, +b: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -acc: Json.W, -key: Bool, -stack: List<&1, Json.Open>, +cur: Scan.Cur(a <> b <> rest, t, n, i), +ok: {Json.utf8.ok2(a, b) == True{} : Bool}) ->
  {Json.esc.b(False{}, (Tree.reify(U32, t), a), n, i, acc, key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Writer.feed(a <> b <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}:
  +high : MNat.le(128n, U32.to_nat(a)) = lead2.hi(a, b, lead2(a, b, ok))
  +V2 = pkv(t, n, U32.add(i, 2))
  +V3 = pkv(t, n, U32.add(i, 3))
  %Equal.sym(Bool, U32.is_lt(a, 128), False{}, ge.lit(a, 128, high)) : {Json.esc.b.at(_, False{}, a, Tree.reify(U32, t), n, i, acc, key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Writer.feed(a <> b <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Scan.pk.cur(b, rest, t, n, U32.add(i, 1), Scan.cur.next(a, b <> rest, t, n, i, cur)) : {Json.esc.b.cp(acc, key, stack, i, Json.utf8.b1(n, i, a, _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Writer.feed(a <> b <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %pk.any(t, n, U32.add(i, 2)) : {Json.esc.b.cp(acc, key, stack, i, Json.utf8.b2(n, i, a, b, _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Writer.feed(a <> b <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %pk.any(t, n, U32.add(i, 3)) : {Json.esc.b.cp(acc, key, stack, i, Json.utf8.b3(a, b, V2, _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Writer.feed(a <> b <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Equal.sym(Json.Cp, Json.utf8.n(a, b, V2, V3), Json.Cp{Json.utf8.c2(a, b), 2}, pick.t(Json.utf8.ok2(a, b), Json.Cp{Json.utf8.c2(a, b), 2}, Bool.pick(Json.Cp, Json.utf8.ok3(a, b, V2), Json.Cp{Json.utf8.c3(a, b, V2), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, V2, V3), Json.Cp{Json.utf8.c4(a, b, V2, V3), 4}, Json.Cp{0, 0})), ok)) :
    {Json.esc.b.cp(acc, key, stack, i, (Tree.reify(U32, t), _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Writer.feed(a <> b <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Equal.sym(Array<U32> & Json.W, Json.w.span.go(2n, Bytes.peek(Tree.reify(U32, t), i), i, acc), (Tree.reify(U32, t), Writer.feed(a <> b <> Nil{}, acc)), Scan.span(a <> b <> Nil{}, rest, t, n, i, acc, cur)) :
    {Json.esc.b.raw(i, 2, key, stack, _) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Writer.feed(a <> b <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  {==}

def u8.k3(+a: U32, +b: U32, +c: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -acc: Json.W, -key: Bool, -stack: List<&1, Json.Open>, +cur: Scan.Cur(a <> b <> c <> rest, t, n, i), +n2: {Json.utf8.ok2(a, b) == False{} : Bool}, +ok: {Json.utf8.ok3(a, b, c) == True{} : Bool}) ->
  {Json.esc.b(False{}, (Tree.reify(U32, t), a), n, i, acc, key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 3), Writer.feed(a <> b <> c <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}:
  +high : MNat.le(128n, U32.to_nat(a)) = lead3.hi(a, b, c, lead3(a, b, c, ok))
  %Equal.sym(Bool, U32.is_lt(a, 128), False{}, ge.lit(a, 128, high)) : {Json.esc.b.at(_, False{}, a, Tree.reify(U32, t), n, i, acc, key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 3), Writer.feed(a <> b <> c <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Scan.pk.cur(b, c <> rest, t, n, U32.add(i, 1), Scan.cur.next(a, b <> c <> rest, t, n, i, cur)) : {Json.esc.b.cp(acc, key, stack, i, Json.utf8.b1(n, i, a, _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 3), Writer.feed(a <> b <> c <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Scan.pk.cur(c, rest, t, n, U32.add(i, 2), Scan.cur.skip(a <> b <> Nil{}, c <> rest, t, n, i, 2, {==}, cur)) : {Json.esc.b.cp(acc, key, stack, i, Json.utf8.b2(n, i, a, b, _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 3), Writer.feed(a <> b <> c <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %pk.any(t, n, U32.add(i, 3)) : {Json.esc.b.cp(acc, key, stack, i, Json.utf8.b3(a, b, c, _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 3), Writer.feed(a <> b <> c <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Equal.sym(Json.Cp, Bool.pick(Json.Cp, Json.utf8.ok2(a, b), Json.Cp{Json.utf8.c2(a, b), 2}, Bool.pick(Json.Cp, Json.utf8.ok3(a, b, c), Json.Cp{Json.utf8.c3(a, b, c), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, c, pkv(t, n, U32.add(i, 3))), Json.Cp{Json.utf8.c4(a, b, c, pkv(t, n, U32.add(i, 3))), 4}, Json.Cp{0, 0}))), Bool.pick(Json.Cp, Json.utf8.ok3(a, b, c), Json.Cp{Json.utf8.c3(a, b, c), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, c, pkv(t, n, U32.add(i, 3))), Json.Cp{Json.utf8.c4(a, b, c, pkv(t, n, U32.add(i, 3))), 4}, Json.Cp{0, 0})), pick.f(Json.utf8.ok2(a, b), Json.Cp{Json.utf8.c2(a, b), 2}, Bool.pick(Json.Cp, Json.utf8.ok3(a, b, c), Json.Cp{Json.utf8.c3(a, b, c), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, c, pkv(t, n, U32.add(i, 3))), Json.Cp{Json.utf8.c4(a, b, c, pkv(t, n, U32.add(i, 3))), 4}, Json.Cp{0, 0})), n2)) : {Json.esc.b.cp(acc, key, stack, i, (Tree.reify(U32, t), _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 3), Writer.feed(a <> b <> c <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Equal.sym(Json.Cp, Bool.pick(Json.Cp, Json.utf8.ok3(a, b, c), Json.Cp{Json.utf8.c3(a, b, c), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, c, pkv(t, n, U32.add(i, 3))), Json.Cp{Json.utf8.c4(a, b, c, pkv(t, n, U32.add(i, 3))), 4}, Json.Cp{0, 0})), Json.Cp{Json.utf8.c3(a, b, c), 3}, pick.t(Json.utf8.ok3(a, b, c), Json.Cp{Json.utf8.c3(a, b, c), 3}, Bool.pick(Json.Cp, Json.utf8.ok4(a, b, c, pkv(t, n, U32.add(i, 3))), Json.Cp{Json.utf8.c4(a, b, c, pkv(t, n, U32.add(i, 3))), 4}, Json.Cp{0, 0}), ok)) : {Json.esc.b.cp(acc, key, stack, i, (Tree.reify(U32, t), _)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 3), Writer.feed(a <> b <> c <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  %Equal.sym(Array<U32> & Json.W, Json.w.span.go(3n, Bytes.peek(Tree.reify(U32, t), i), i, acc), (Tree.reify(U32, t), Writer.feed(a <> b <> c <> Nil{}, acc)), Scan.span(a <> b <> c <> Nil{}, rest, t, n, i, acc, cur)) : {Json.esc.b.raw(i, 3, key, stack, _) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 3), Writer.feed(a <> b <> c <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
  {==}

def u8.k4(+a: U32, +b: U32, +c: U32, +d: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -acc: Json.W, -key: Bool, -stack: List<&1, Json.Open>, +cur: Scan.Cur(a <> b <> c <> d <> rest, t, n, i), +n2: {Json.utf8.ok2(a, b) == False{} : Bool}, +n3: {Json.utf8.ok3(a, b, c) == False{} : Bool}, +ok: {Json.utf8.ok4(a, b, c, d) == True{} : Bool}) ->
  {Json.esc.b(False{}, (Tree.reify(U32, t), a), n, i, acc, key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 4), Writer.feed(a <> b <> c <> d <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}:
  +high : MNat.le(128n, U32.to_nat(a)) = lead4.hi(a, b, c, d, lead4(a, b, c, d, ok))
  %Equal.sym(Bool, U32.is_lt(a, 128), False{}, ge.lit(a, 128, high)) : {Json.esc.b.at(_, False{}, a, Tree.reify(U32, t), n, i, acc, key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 4), Writer.feed(a <> b <> c <> d <> Nil{}, acc), key, stack}) : Array<U32> & Json.Sb}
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
def esc.short(+e: U32, +v: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -acc: Json.W, -key: Bool, -stack: List<&1, Json.Open>, +cur: Scan.Cur(92 <> e <> rest, t, n, i),
  one: {Json.esc.b.one(False{}, n, i, acc, key, stack, (Tree.reify(U32, t), e)) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Json.w.put(acc, v), key, stack}) : Array<U32> & Json.Sb}) ->
  {Json.esc.b(False{}, (Tree.reify(U32, t), 92), n, i, acc, key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Json.w.put(acc, v), key, stack}) : Array<U32> & Json.Sb}:
  %Scan.pk.cur(e, rest, t, n, U32.add(i, 1), Scan.cur.next(92, e <> rest, t, n, i, cur)) : {Json.esc.b.one(False{}, n, i, acc, key, stack, _) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 2), Json.w.put(acc, v), key, stack}) : Array<U32> & Json.Sb}
  one

# A \u00hl escape whose decoded byte is v.
def esc.uni(+h: U32, +l: U32, +v: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -acc: Json.W, -key: Bool, -stack: List<&1, Json.Open>, +cur: Scan.Cur(92 <> 117 <> 48 <> 48 <> h <> l <> rest, t, n, i),
  one: {Json.esc.b.u(False{}, n, i, acc, key, stack, (Tree.reify(U32, t), hexval(48, 48, h, l))) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 6), Json.w.put(acc, v), key, stack}) : Array<U32> & Json.Sb}) ->
  {Json.esc.b(False{}, (Tree.reify(U32, t), 92), n, i, acc, key, stack) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 6), Json.w.put(acc, v), key, stack}) : Array<U32> & Json.Sb}:
  %Scan.pk.cur(117, 48 <> 48 <> h <> l <> rest, t, n, U32.add(i, 1), Scan.cur.next(92, 117 <> 48 <> 48 <> h <> l <> rest, t, n, i, cur)) : {Json.esc.b.one(False{}, n, i, acc, key, stack, _) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 6), Json.w.put(acc, v), key, stack}) : Array<U32> & Json.Sb}
  %Equal.sym(Array<U32> & U32, Json.hex4.b(Tree.reify(U32, t), n, U32.add(i, 2)), (Tree.reify(U32, t), hexval(48, 48, h, l)), hex4.cur(48, 48, h, l, rest, t, n, U32.add(i, 2), Scan.cur.skip(92 <> 117 <> Nil{}, 48 <> 48 <> h <> l <> rest, t, n, i, 2, {==}, cur))) :
    {Json.esc.b.u(False{}, n, i, acc, key, stack, _) == (Tree.reify(U32, t), Json.BEsc{U32.add(i, 6), Json.w.put(acc, v), key, stack}) : Array<U32> & Json.Sb}
  one

# An escaped control byte: the parser's step and where it leaves the input.
def CtlOut(+c: U32, +B: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -acc: Json.W, -key: Bool, -stack: List<&1, Json.Open>) -> Type:
  &j: U32 -> {Json.esc.b(False{}, (Tree.reify(U32, t), 92), n, i, acc, key, stack) == (Tree.reify(U32, t), Json.BEsc{j, Json.w.put(acc, c), key, stack}) : Array<U32> & Json.Sb} & Scan.Cur(B, t, n, j)

def ctl.tr(+c: U32, +lit: U32, +eq: {c == lit : U32}, +B: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -acc: Json.W, -key: Bool, -stack: List<&1, Json.Open>, +cur: Scan.Cur(Text.emit.control(c, B), t, n, i),
  k: Scan.Cur(Text.emit.control(lit, B), t, n, i) -> CtlOut(lit, B, t, n, i, acc, key, stack)) -> CtlOut(c, B, t, n, i, acc, key, stack):
  %Equal.sym(U32, c, lit, eq) : CtlOut(_, B, t, n, i, acc, key, stack)
  k((%eq : Scan.Cur(Text.emit.control(_, B), t, n, i); cur))

def ctl.lit(k: Nat, +c: U32, +e: {U32.to_nat(c) == k : Nat}, +hk: MNat.lt(k, 32n), +B: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -acc: Json.W, -key: Bool, -stack: List<&1, Json.Open>, +cur: Scan.Cur(Text.emit.control(c, B), t, n, i)) -> CtlOut(c, B, t, n, i, acc, key, stack):
  match k:
    case 0n:
      ctl.tr(c, 0, Lemmas.u32_to_nat_inj(c, 0, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(48, 48, 0, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 48 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 1n:
      ctl.tr(c, 1, Lemmas.u32_to_nat_inj(c, 1, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(48, 49, 1, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 49 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 2n:
      ctl.tr(c, 2, Lemmas.u32_to_nat_inj(c, 2, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(48, 50, 2, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 50 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 3n:
      ctl.tr(c, 3, Lemmas.u32_to_nat_inj(c, 3, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(48, 51, 3, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 51 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 4n:
      ctl.tr(c, 4, Lemmas.u32_to_nat_inj(c, 4, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(48, 52, 4, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 52 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 5n:
      ctl.tr(c, 5, Lemmas.u32_to_nat_inj(c, 5, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(48, 53, 5, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 53 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 6n:
      ctl.tr(c, 6, Lemmas.u32_to_nat_inj(c, 6, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(48, 54, 6, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 54 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 7n:
      ctl.tr(c, 7, Lemmas.u32_to_nat_inj(c, 7, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(48, 55, 7, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 55 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 8n:
      ctl.tr(c, 8, Lemmas.u32_to_nat_inj(c, 8, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(48, 56, 8, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 56 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 9n:
      ctl.tr(c, 9, Lemmas.u32_to_nat_inj(c, 9, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 2), esc.short(116, 9, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 116 <> Nil{}, B, t, n, i, 2, {==}, cl)))
    case 10n:
      ctl.tr(c, 10, Lemmas.u32_to_nat_inj(c, 10, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 2), esc.short(110, 10, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 110 <> Nil{}, B, t, n, i, 2, {==}, cl)))
    case 11n:
      ctl.tr(c, 11, Lemmas.u32_to_nat_inj(c, 11, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(48, 98, 11, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 98 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 12n:
      ctl.tr(c, 12, Lemmas.u32_to_nat_inj(c, 12, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(48, 99, 12, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 99 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 13n:
      ctl.tr(c, 13, Lemmas.u32_to_nat_inj(c, 13, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 2), esc.short(114, 13, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 114 <> Nil{}, B, t, n, i, 2, {==}, cl)))
    case 14n:
      ctl.tr(c, 14, Lemmas.u32_to_nat_inj(c, 14, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(48, 101, 14, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 101 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 15n:
      ctl.tr(c, 15, Lemmas.u32_to_nat_inj(c, 15, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(48, 102, 15, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 48 <> 102 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 16n:
      ctl.tr(c, 16, Lemmas.u32_to_nat_inj(c, 16, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(49, 48, 16, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 48 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 17n:
      ctl.tr(c, 17, Lemmas.u32_to_nat_inj(c, 17, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(49, 49, 17, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 49 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 18n:
      ctl.tr(c, 18, Lemmas.u32_to_nat_inj(c, 18, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(49, 50, 18, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 50 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 19n:
      ctl.tr(c, 19, Lemmas.u32_to_nat_inj(c, 19, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(49, 51, 19, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 51 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 20n:
      ctl.tr(c, 20, Lemmas.u32_to_nat_inj(c, 20, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(49, 52, 20, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 52 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 21n:
      ctl.tr(c, 21, Lemmas.u32_to_nat_inj(c, 21, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(49, 53, 21, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 53 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 22n:
      ctl.tr(c, 22, Lemmas.u32_to_nat_inj(c, 22, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(49, 54, 22, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 54 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 23n:
      ctl.tr(c, 23, Lemmas.u32_to_nat_inj(c, 23, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(49, 55, 23, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 55 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 24n:
      ctl.tr(c, 24, Lemmas.u32_to_nat_inj(c, 24, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(49, 56, 24, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 56 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 25n:
      ctl.tr(c, 25, Lemmas.u32_to_nat_inj(c, 25, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(49, 57, 25, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 57 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 26n:
      ctl.tr(c, 26, Lemmas.u32_to_nat_inj(c, 26, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(49, 97, 26, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 97 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 27n:
      ctl.tr(c, 27, Lemmas.u32_to_nat_inj(c, 27, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(49, 98, 27, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 98 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 28n:
      ctl.tr(c, 28, Lemmas.u32_to_nat_inj(c, 28, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(49, 99, 28, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 99 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 29n:
      ctl.tr(c, 29, Lemmas.u32_to_nat_inj(c, 29, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(49, 100, 29, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 100 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 30n:
      ctl.tr(c, 30, Lemmas.u32_to_nat_inj(c, 30, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(49, 101, 30, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 101 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 31n:
      ctl.tr(c, 31, Lemmas.u32_to_nat_inj(c, 31, e), B, t, n, i, acc, key, stack, cur,
        +cl => (U32.add(i, 6), esc.uni(49, 102, 31, B, t, n, i, acc, key, stack, cl, {==}), Scan.cur.skip(92 <> 117 <> 48 <> 48 <> 49 <> 102 <> Nil{}, B, t, n, i, 6, {==}, cl)))
    case 32n+p:
      Empty.absurd(CtlOut(c, B, t, n, i, acc, key, stack), MNat.lt_zero(p)(hk))
