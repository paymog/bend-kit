import Base
import ./closure-reach-proof.bend as In
import ./closure-size-proof.bend as Size
import ./closure-unique-proof.bend as Unique
import ./dfa-first-proof.bend as Member
import ./dfa-lead-closure-proof.bend as Cover
import ../bytes/decimal-proof.bend as Decimal
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def remove.head(same: Bool, +h: U32, t: List<&2, U32>, rest: Unit -> List<&2, U32>) -> List<&2, U32>:
  match same:
    case True{}:
      t
    case False{}:
      h <> rest(Unit{})

def remove(xs: List<&2, U32>, +p: U32) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+h, +t}:
      remove.head(U32.is_eq(h, p), h, t, _ => remove(t, p))

def removal.size(same: Bool, +p: U32, +h: U32, +t: List<&2, U32>, eq: {U32.is_eq(h, p) == same : Bool},
    have: Cover.In(p, h <> t), recur: Cover.In(p, t) -> {1n+Size.len(remove(t, p)) == Size.len(t) : Nat}) ->
    {1n+Size.len(remove.head(same, h, t, _ => remove(t, p))) == Size.len(h <> t) : Nat}:
  match same:
    case True{}:
      {==}
    case False{}:
      m : Cover.In(p, t) = (%eq : {List.any.if(_ => List.contains(~U32, ~U32.is_eq, t, p), _) == True{} : Bool}; have)
      Equal.cong(Nat, Nat, n => 1n+n, 1n+Size.len(remove(t, p)), Size.len(t), recur(m))

def removal(xs: List<&2, U32>, +p: U32, have: Cover.In(p, xs)) -> {1n+Size.len(remove(xs, p)) == Size.len(xs) : Nat}:
  match xs:
    case Nil{}:
      Empty.absurd({1n == 0n : Nat}, B.false_ne_true()(have))
    case Con{+h, +t}:
      removal.size(U32.is_eq(h, p), p, h, t, {==}, have, m => removal(t, p, m))

def preserve.same(+h: U32, +p: U32, +q: U32, +t: List<&2, U32>, hp: {h == p : U32}, different: {p != q : U32},
    side: {h == q : U32} | Cover.In(q, t)) -> Cover.In(q, t):
  match side:
    case Inl{hq}:
      Empty.absurd(Cover.In(q, t), different(Equal.trans(U32, p, h, q, Equal.sym(U32, h, p, hp), hq)))
    case Inr{inTail}:
      inTail

def preserve.head(same: Bool, +h: U32, +p: U32, +q: U32, +t: List<&2, U32>, eq: {U32.is_eq(h, p) == same : Bool},
    diff: {p != q : U32}, side: {h == q : U32} | Cover.In(q, t), recur: Cover.In(q, t) -> Cover.In(q, remove(t, p))) ->
    Cover.In(q, remove.head(same, h, t, _ => remove(t, p))):
  match same:
    case True{}:
      preserve.same(h, p, q, t, Word.eq.word(h, p, eq), diff, side)
    case False{}:
      In.append.branch(h, q, t, remove(t, p), side, recur)

def unequal(+p: U32, +q: U32, no: {U32.is_eq(p, q) == False{} : Bool}, eq: {p == q : U32}) -> Empty:
  +same : {U32.is_eq(q, q) == False{} : Bool} = (%eq : {U32.is_eq(_, q) == False{} : Bool}; no)
  B.true_ne_false()((%Decimal.eq_refl(q) : {_ == False{} : Bool}; same))

def preserve(xs: List<&2, U32>, +p: U32, +q: U32, +diff: {U32.is_eq(p, q) == False{} : Bool}, have: Cover.In(q, xs)) -> Cover.In(q, remove(xs, p)):
  match xs:
    case Nil{}:
      have
    case Con{+h, +t}:
      preserve.head(U32.is_eq(h, p), h, p, q, t, {==}, unequal(p, q, diff), In.split(U32.is_eq(h, q), h, q, t, {==}, have), m => preserve(t, p, q, diff, m))

def Absent(+p: U32, xs: List<&2, U32>) -> Data:
  {List.contains(~U32, ~U32.is_eq, xs, p) == False{} : Bool}

def head.diff(+p: U32, +q: U32, +t: List<&2, U32>, absent: Absent(p, q <> t), eq: {p == q : U32}) -> Empty:
  +flag = List.contains(~U32, ~U32.is_eq, q <> t, p)
  +hit : Cover.In(p, q <> t) = (%Equal.sym(U32, p, q, eq) : Cover.In(_, q <> t); Member.ref.head(q, t))
  B.true_ne_false()(Equal.trans(Bool, True{}, flag, False{}, Equal.sym(Bool, flag, True{}, hit), absent))

def different(same: Bool, +p: U32, +q: U32, +t: List<&2, U32>, absent: Absent(p, q <> t), eq: {U32.is_eq(p, q) == same : Bool}) ->
    {U32.is_eq(p, q) == False{} : Bool}:
  match same:
    case False{}:
      eq
    case True{}:
      Empty.absurd({U32.is_eq(p, q) == False{} : Bool}, head.diff(p, q, t, absent, Word.eq.word(p, q, eq)))

def tail.absent(same: Bool, +p: U32, +t: List<&2, U32>, no: {List.any.if(_ => List.contains(~U32, ~U32.is_eq, t, p), same) == False{} : Bool}) -> Absent(p, t):
  match same:
    case False{}:
      no
    case True{}:
      Empty.absurd(Absent(p, t), B.true_ne_false()(no))

def refs.remove(xs: List<&2, U32>, +b: List<&2, U32>, +p: U32, +absent: Absent(p, xs), includes: Member.Refs(xs, b)) ->
    Member.Refs(xs, remove(b, p)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+q, +t}:
      (have, rest) = includes
      (preserve(b, p, q, different(U32.is_eq(p, q), p, q, t, absent, {==}), have), refs.remove(t, b, p, tail.absent(U32.is_eq(q, p), p, t, absent), rest))

def Apart(xs: List<&2, U32>, +ys: List<&2, U32>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{p, t}:
      +Sigma<Absent(p, ys), _ => Apart(t, ys)>

def apart.empty(xs: List<&2, U32>) -> Apart(xs, Nil{}):
  match xs:
    case Nil{}:
      Unit{}
    case Con{_, t}:
      ({==}, apart.empty(t))

def apart.prepend(xs: List<&2, U32>, +ys: List<&2, U32>, +p: U32, +absent: Absent(p, xs), proof: Apart(xs, ys)) -> Apart(xs, p <> ys):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+q, +t}:
      (before, rest) = proof
      +no = different(U32.is_eq(p, q), p, q, t, absent, {==})
      head : Absent(q, p <> ys) = (%Equal.sym(Bool, U32.is_eq(p, q), False{}, no) :
        {List.any.if(_ => List.contains(~U32, ~U32.is_eq, ys, q), _) == False{} : Bool}; before)
      (head, apart.prepend(t, ys, p, tail.absent(U32.is_eq(q, p), p, t, absent), rest))

def reverse(xs: List<&2, U32>, +acc: List<&2, U32>, uniq: Unique.Distinct(xs), done: Unique.Distinct(acc), apart: Apart(xs, acc)) ->
    Unique.Distinct(List.reverse.go(&2, U32, xs, acc)):
  match xs:
    case Nil{}:
      done
    case Con{+p, +t}:
      (no, tail) = uniq
      (fresh, other) = apart
      reverse(t, p <> acc, tail, (fresh, done), apart.prepend(t, acc, p, no, other))

def reversed(+xs: List<&2, U32>, uniq: Unique.Distinct(xs)) -> Unique.Distinct(List.reverse(&2, U32, xs)):
  reverse(xs, Nil{}, uniq, Unit{}, apart.empty(xs))

# A list of distinct PCs cannot be longer than a list covering its members.
def bound(xs: List<&2, U32>, +b: List<&2, U32>, uniq: Unique.Distinct(xs), includes: Member.Refs(xs, b)) -> N.le(Size.len(xs), Size.len(b)):
  match xs:
    case Nil{}:
      N.zero_le(Size.len(b))
    case Con{+p, +t}:
      (+no, unique) = uniq
      (have, refs) = includes
      %removal(b, p, have) : N.le(1n+Size.len(t), _)
      N.succ_le_succ(Size.len(t), Size.len(remove(b, p)), bound(t, remove(b, p), unique, refs.remove(t, b, p, no, refs)))
