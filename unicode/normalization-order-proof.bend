import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./unicode.bend as U
import ./tables.bend as T

def ceiling(+k: U32) -> Maybe<&2, U32>:
  Bool.pick(Maybe<&2, U32>, U32.is_eq(k, 0), None{}, Some{k})

def room(upper: Maybe<&2, U32>, k: U32) -> Data:
  match upper:
    case None{}:
      Unit
    case Some{h}:
      {U32.is_le(k, h) == True{} : Bool}

# In reverse order, classes decrease. A starter ends that comparison chain.
def ordered(s: String, upper: Maybe<&2, U32>) -> Data:
  match s:
    case SNil{}:
      Unit
    case SCon{Chr{+c}, tail}:
      +Sigma<room(upper, T.ccc(c)), _ => ordered(tail, ceiling(T.ccc(c)))>

def has_room(+k: U32, +h: U32, no: {U32.is_lt(h, k) == False{} : Bool}) -> room(Some{h}, k):
  %L.u32_le_nat_sym(k, h) : {_ == True{} : Bool}
  N.le_of_not_lt(U32.to_nat(h), U32.to_nat(k),
    (%L.u32_is_lt_nat(h, k) : {_ == False{} : Bool}; no))

def below_cap(zero: Bool, +k: U32, +h: U32, yes: {U32.is_lt(k, h) == True{} : Bool}) ->
    room(Bool.pick(Maybe<&2, U32>, zero, None{}, Some{h}), k):
  match zero:
    case True{}:
      Unit{}
    case False{}:
      %L.u32_le_nat_sym(k, h) : {_ == True{} : Bool}
      N.le_of_lt(U32.to_nat(k), U32.to_nat(h),
        (%L.u32_is_lt_nat(k, h) : {_ == True{} : Bool}; yes))

def fits_above(zero: Bool, +k: U32, +h: U32, noskip: {U32.is_lt(h, k) == False{} : Bool}) ->
    room(Bool.pick(Maybe<&2, U32>, zero, None{}, Some{h}), k):
  match zero:
    case True{}:
      Unit{}
    case False{}:
      has_room(k, h, noskip)

def insert_head(go: Bool, +c: U32, +h: U32, +tail: String, +cap: Maybe<&2, U32>,
    eq: {U32.is_lt(T.ccc(c), T.ccc(h)) == go : Bool},
    ok: ordered(SCon{Chr{h}, tail}, cap), rc: room(cap, T.ccc(c)),
    rec: ordered(tail, ceiling(T.ccc(h))) -> room(ceiling(T.ccc(h)), T.ccc(c)) ->
      ordered(U.order.put(tail, U.order.gt(tail, T.ccc(c)), c, T.ccc(c)), ceiling(T.ccc(h)))) ->
    ordered(U.order.put(SCon{Chr{h}, tail}, go, c, T.ccc(c)), cap):
  match go:
    case True{}:
      (head, rest) = ok
      (head, rec(rest, below_cap(U32.is_eq(T.ccc(h), 0), T.ccc(c), T.ccc(h), eq)))
    case False{}:
      (head, rest) = ok
      (rc, fits_above(U32.is_eq(T.ccc(c), 0), T.ccc(h), T.ccc(c), eq), rest)

def insert(s: String, +c: U32, +cap: Maybe<&2, U32>, ok: ordered(s, cap), rc: room(cap, T.ccc(c))) ->
    ordered(U.order.put(s, U.order.gt(s, T.ccc(c)), c, T.ccc(c)), cap):
  match s:
    case SNil{}:
      (rc, Unit{})
    case SCon{Chr{+h}, +tail}:
      insert_head(U32.is_lt(T.ccc(c), T.ccc(h)), c, h, tail, cap, {==}, ok, rc,
        p => r => insert(tail, c, ceiling(T.ccc(h)), p, r))

def push_one(starter: Bool, +acc: String, +c: U32, e: {U32.is_eq(T.ccc(c), 0) == starter : Bool}, ok: ordered(acc, None{})) ->
    ordered(U.nfd.put(starter, acc, c, T.ccc(c)), None{}):
  match starter:
    case True{}:
      (Unit{}, (%Equal.sym(Bool, U32.is_eq(T.ccc(c), 0), True{}, e) : ordered(acc, Bool.pick(Maybe<&2, U32>, _, None{}, Some{T.ccc(c)})); ok))
    case False{}:
      insert(acc, c, None{}, ok, Unit{})

def push(d: String, +acc: String, ok: ordered(acc, None{})) -> ordered(U.nfd.push(d, acc), None{}):
  match d:
    case SNil{}:
      ok
    case SCon{Chr{+c}, t}:
      +k = T.ccc(c)
      +start = U32.is_eq(k, 0)
      push(t, U.nfd.put(start, acc, c, k), push_one(start, acc, c, {==}, ok))
