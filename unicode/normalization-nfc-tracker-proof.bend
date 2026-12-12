import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./unicode.bend as U
import ./tables.bend as T
import ./normalization-fixed-proof.bend as F
import ./normalization-order-proof.bend as O
import ./normalization-replay-proof.bend as R
import ./normalization-composition-replay-proof.bend as D
import ./normalization-blocking-proof.bend as B
import ./normalization-pair-proof.bend as P
import ./normalization-nfc-step-proof.bend as Step

type Track<-pend: String, -last: U32, -prev: U32> is Type:
  Have{fixed: F.fixed(pend), marks: B.Bounded(pend, U32.to_nat(last)), upto: N.le(U32.to_nat(last), U32.to_nat(prev))}

def State(z: U.Nfc, +prev: U32) -> Type:
  match z:
    case U.Nfc{has, st, +last, +pend, out}: Track<pend, last, prev>

def Checked(+z: U.Nfc, +next: U.Nfc, +c: U32) -> Type:
  {D.encode(next) == R.put(c, D.encode(z)) : String} & State(next, T.ccc(c))

def mark_order(+prev: U32, +cc: U32, room: O.room(Some{cc}, prev)) -> N.le(U32.to_nat(prev), U32.to_nat(cc)):
  %L.u32_is_le_nat(prev, cc) : {_ == True{} : Bool}
  room

def miss(start: Bool, +has: Bool, +s: U32, +last: U32, +pend: String, +out: String, +c: U32, +prev: U32,
    e: {U32.is_eq(T.ccc(c), 0) == start : Bool}, +fixed: {U.decomp(c) == F.one(c) : String}, facts: Track<pend, last, prev>,
    follows: O.room(Bool.pick(Maybe<&2, U32>, start, None{}, Some{T.ccc(c)}), prev)) ->
    Checked(U.Nfc{has, s, last, pend, out}, U.nfc.miss(start, has, s, last, pend, out, c, T.ccc(c)), c):
  match start:
    case True{}:
      (Step.miss(True{}, has, s, last, pend, out, c, T.ccc(c), fixed), Have{Unit{}, Unit{}, N.zero_le(U32.to_nat(T.ccc(c)))})
    case False{}:
      Have{old, marks, upto} = facts
      +k = T.ccc(c)
      +bound = N.le_trans(U32.to_nat(last), U32.to_nat(prev), U32.to_nat(k), upto, mark_order(prev, k, follows))
      (Step.miss(False{}, has, s, last, pend, out, c, k, fixed),
        Have{(fixed, old), (e, N.le_refl(U32.to_nat(k)), B.widen(pend, U32.to_nat(last), U32.to_nat(k), bound, marks)), N.le_refl(U32.to_nat(k))})

def shift(+pend: String, +last: U32, +c: U32, +acc: String, fixed: F.fixed(pend), marks: B.Bounded(pend, U32.to_nat(last)), allow: B.Allowed<last, T.ccc(c)>) ->
    {D.load(pend, R.put(c, acc)) == R.put(c, D.load(pend, acc)) : String}:
  match allow:
    case B.AtStart{zero}:
      empty : {pend == "" : String} = B.none_before_zero(pend, (%zero : B.Bounded(pend, _); marks))
      %Equal.sym(String, pend, "", empty) : {D.load(_, R.put(c, acc)) == R.put(c, D.load(_, acc)) : String}
      {==}
    case B.Unblocked{+ord}:
      +a = U32.to_nat(last)
      +k = U32.to_nat(T.ccc(c))
      Step.cross(pend, c, acc, B.mark(c, N.lt_of_le_of_lt(0n, a, k, N.zero_le(a), ord)), fixed, B.lower(pend, a, c, ord, marks))

def hit(+s: U32, +x: U32, +last: U32, +pend: String, +out: String, +c: U32,
    fixed: {U.decomp(c) == F.one(c) : String}, pair: P.Verified(s, c, Some{x}), +allows: B.Allowed<last, T.ccc(c)>,
    +marks: B.Bounded(pend, U32.to_nat(last)), fixed_pend: F.fixed(pend) & F.fixed(pend)) ->
    Checked(U.Nfc{True{}, s, last, pend, out}, U.Nfc{True{}, x, last, pend, out}, c):
  (a, b) = fixed_pend
  +acc = D.step(s, D.load(out, ""))
  (Step.hit(s, c, x, last, pend, out, pair, fixed, shift(pend, last, c, acc, a, marks, allows)),
    Have{b, marks, B.stays(last, T.ccc(c), allows)})

def result(r: Maybe<&2, U32>, +s: U32, +last: U32, +pend: String, +out: String, +c: U32, +prev: U32,
    fixed: {U.decomp(c) == F.one(c) : String}, pair: P.Verified(s, c, r), allows: B.Allowed<last, T.ccc(c)>, facts: Track<pend, last, prev>,
    follows: O.room(O.ceiling(T.ccc(c)), prev)) ->
    Checked(U.Nfc{True{}, s, last, pend, out}, U.nfc.hit(r, True{}, s, last, pend, out, c, T.ccc(c)), c):
  match r:
    case None{}: miss(U32.is_eq(T.ccc(c), 0), True{}, s, last, pend, out, c, prev, {==}, fixed, facts, follows)
    case Some{+x}:
      Have{old, marks, upto} = facts
      hit(s, x, last, pend, out, c, fixed, pair, allows, marks, B.copy_fixed(pend, old))

def free(free: Bool, has: Bool, +s: U32, +last: U32, +pend: String, +out: String, +c: U32, +prev: U32,
    e: {Bool.and(has, Bool.not(Bool.and(U32.is_ne(last, 0), U32.is_le(T.ccc(c), last)))) == free : Bool},
    fixed: {U.decomp(c) == F.one(c) : String}, pair: P.Verified(s, c, U.compose(s, c)), facts: Track<pend, last, prev>, follows: O.room(O.ceiling(T.ccc(c)), prev)) ->
    Checked(U.Nfc{has, s, last, pend, out}, U.nfc.try(free, has, s, last, pend, out, c, T.ccc(c)), c):
  match free has:
    case False{} _:
      miss(U32.is_eq(T.ccc(c), 0), has, s, last, pend, out, c, prev, {==}, fixed, facts, follows)
    case True{} False{}:
      Empty.absurd(Checked(U.Nfc{False{}, s, last, pend, out}, U.nfc.try(True{}, False{}, s, last, pend, out, c, T.ccc(c)), c), N.internal_false_ne_true(e))
    case True{} True{}:
      result(U.compose(s, c), s, last, pend, out, c, prev, fixed, pair, B.admissible(last, T.ccc(c), e), facts, follows)

def step(~pair: @+a: U32 -> @+b: U32 -> P.Verified(a, b, U.compose(a, b)), +z: U.Nfc, +c: U32, +prev: U32,
    fixed: {U.decomp(c) == F.one(c) : String}, facts: State(z, prev), follows: O.room(O.ceiling(T.ccc(c)), prev)) -> Checked(z, U.nfc.step(z, c), c):
  match z:
    case U.Nfc{+has, +s, +last, +pend, +out}:
      +ok = Bool.and(has, Bool.not(Bool.and(U32.is_ne(last, 0), U32.is_le(T.ccc(c), last))))
      free(ok, has, s, last, pend, out, c, prev, {==}, fixed, pair(s, c), facts, follows)
