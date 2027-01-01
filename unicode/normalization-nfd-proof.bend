import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./unicode.bend as U
import ./tables.bend as T
import ./decomposition-certificate.bend as Table
import ./normalization-order-proof.bend as Order
import ./normalization-replay-proof.bend as Replay
import ./normalization-jamo-proof.bend as J
import ./normalization-fixed-proof.bend as F
import ./normalization-hangul-proof.bend as Hangul
import ./normalization-constants-proof.bend as C

def cut() -> N.le(Nat.add(U32.to_nat(44032), U32.to_nat(11172)), L.pow2(32n)):
  +s = Nat.add(U32.to_nat(44032), U32.to_nat(11172))
  N.le_of_lt(s, L.pow2(32n), Hangul.sum_safe(44032, U32.to_nat(11172), 55204, C.add(44032, 11172, 55204, {==}, {==})))

def point_case(hangul: Bool, +c: U32, e: {U32.is_lt(U32.sub(c, 44032), 11172) == hangul : Bool}) -> F.fixed(U.decomp.if(hangul, U32.sub(c, 44032), c)):
  match hangul:
    case True{}: Hangul.fixed(U32.sub(c, 44032), J.lt(U32.sub(c, 44032), 11172, e), cut())
    case False{}:
      +st = U32.sub(c, 44032)
      +eq : {U.decomp(c) == T.dec(c) : String} = (%Equal.sym(Bool, U32.is_lt(st, 11172), False{}, e) : {U.decomp.if(_, st, c) == T.dec(c) : String}; {==})
      F.table_fixed(c, eq, Table.outputs(c))

def point(+c: U32) -> F.fixed(U.decomp(c)):
  point_case(U32.is_lt(U32.sub(c, 44032), 11172), c, {==})

def insert(acc: String, move: Bool, +c: U32, +k: U32, active: {U.decomp(c) == F.one(c) : String}, old: F.fixed(acc)) ->
    F.fixed(U.order.put(acc, move, c, k)):
  match acc move:
    case SNil{} _: (active, Unit{})
    case SCon{Chr{+h}, +tail} True{}:
      (eq, rest) = old
      (eq, insert(tail, U.order.gt(tail, k), c, k, active, rest))
    case SCon{Chr{+h}, +tail} False{}: (active, old)

def put(new: Bool, +acc: String, +c: U32, +k: U32, active: {U.decomp(c) == F.one(c) : String}, old: F.fixed(acc)) ->
    F.fixed(U.nfd.put(new, acc, c, k)):
  match new:
    case True{}: (active, old)
    case False{}: insert(acc, U.order.gt(acc, k), c, k, active, old)

def push(s: String, +acc: String, active: F.fixed(s), old: F.fixed(acc)) -> F.fixed(U.nfd.push(s, acc)):
  match s:
    case SNil{}: old
    case SCon{Chr{+c}, +tail}:
      (eq, rest) = active
      +k = T.ccc(c)
      +start = U32.is_eq(k, 0)
      push(tail, U.nfd.put(start, acc, c, k), rest, put(start, acc, c, k, eq, old))

def reverse(s: String, +acc: String, active: F.fixed(s), old: F.fixed(acc)) -> F.fixed(String.reverse.go(s, acc)):
  match s:
    case SNil{}: old
    case SCon{Chr{+c}, +tail}:
      (eq, rest) = active
      reverse(tail, SCon{Chr{c}, acc}, rest, (eq, old))

def stable(+acc: String, fixed: F.fixed(acc), ordered: Order.ordered(acc, None{})) -> {U.nfd(String.reverse(acc)) == String.reverse(acc) : String}:
  +s = String.reverse(acc)
  +load = Replay.load(acc, "")
  %Equal.sym(String, U.nfd(s), String.reverse(U.nfd.push(s, "")), Replay.fixed_push(s, "", reverse(acc, "", fixed, Unit{}))) : {_ == s : String}
  %Equal.sym(String, U.nfd.push(s, ""), load, Replay.reverse_push(acc, "", "")) : {String.reverse(_) == s : String}
  Equal.cong(String, String, String.reverse, load, acc, Replay.repeat(acc, None{}, ordered))

def replay(s: String, +acc: String, fixed: F.fixed(acc), ordered: Order.ordered(acc, None{})) -> {U.nfd(U.nfd.go(s, acc)) == U.nfd.go(s, acc) : String}:
  match s:
    case SNil{}: stable(acc, fixed, ordered)
    case SCon{Chr{+c}, tail}:
      +d = U.decomp(c)
      replay(tail, U.nfd.push(d, acc), push(d, acc, point(c), fixed), Order.push(d, acc, ordered))

def idempotent(s: String) -> {U.nfd(U.nfd(s)) == U.nfd(s) : String}:
  replay(s, "", Unit{}, Unit{})
