import Base
import ./regex.bend as R
import ./byte-reverse-frame-proof.bend as Frame
import ./byte-reverse-witness-proof.bend as Witness
import ./byte-reverse-origin-proof.bend as Origin
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as T
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def Early(st: Frame.State, +bound: U32) -> Data:
  Frame.State{_, _, best, _} = st
  Witness.Early(best, bound)

# A further hit can only move the restart to a smaller address.
def record(hit: Bool, +p: U32, +best: Maybe<&2, U32>, +bound: U32,
    le: N.le(U32.to_nat(p), U32.to_nat(bound)), have: Witness.Early(best, bound)) -> Witness.Early(R.rev.best(hit, p, best), bound):
  match hit:
    case True{}:
      le
    case False{}:
      have

def next(bs: R.Bs, +p: U32, +best: Maybe<&2, U32>, +bound: U32,
    le: N.le(U32.to_nat(p), U32.to_nat(bound)), have: Witness.Early(best, bound)) -> Early(Frame.next(bs, p, best), bound):
  R.Bs{_, hit, _} = bs
  record(hit, p, best, bound, le, have)

def keep(ok: Bool, +t: T.Tree<U32>, +p: U32, +mask: U32, +best: Maybe<&2, U32>, +sets: List<&2, R.Bit>, +bound: U32,
    le: N.le(U32.to_nat(p), U32.to_nat(bound)), have: Witness.Early(best, bound)) ->
    Early(Frame.decide(ok, Packed.peek(t, p), p, mask, best, sets), bound):
  match ok:
    case False{}:
      have
    case True{}:
      next(R.bits.step(sets, mask, Packed.peek(t, p), R.Bs{0, False{}, False{}}), p, best, bound, le, have)

def retained(+fuel: Nat, +t: T.Tree<U32>, st: Frame.State, +i: U32, +sets: List<&2, R.Bit>, +bound: U32,
    +enough: N.le(fuel, U32.to_nat(i)), below: N.le(U32.to_nat(i), U32.to_nat(bound)), have: Early(st, bound)) ->
    Early(Frame.walk(fuel, t, st, i, sets), bound):
  match fuel st:
    case 0n _:
      have
    case 1n+_ Frame.State{False{}, _, _, _}:
      have
    case 1n+f Frame.State{True{}, +mask, +best, _}:
      +p = (i - 1 : U32)
      +prev = Origin.down(f, i, p, {==}, enough)
      +left = N.le_of_lt_succ(f, U32.to_nat(p), Origin.before(f, 1n+U32.to_nat(p),
        (%Equal.sym(Nat, 1n+U32.to_nat(p), U32.to_nat(i), prev) : N.le(1n+f, _); enough)))
      +right = N.le_of_lt(U32.to_nat(p), U32.to_nat(bound), Origin.before(U32.to_nat(p), U32.to_nat(bound),
        (%Equal.sym(Nat, 1n+U32.to_nat(p), U32.to_nat(i), prev) : N.le(_, U32.to_nat(bound)); below)))
      retained(f, t, Frame.step(t, p, mask, best, sets), p, sets, bound, left, right,
        keep(U32.is_lt(Packed.peek(t, p), 128), t, p, mask, best, sets, bound, right, have))

def step(+t: T.Tree<U32>, +p: U32, +mask: U32, sets: List<&2, R.Bit>) -> R.Bs:
  R.bits.step(sets, mask, Packed.peek(t, p), R.Bs{0, False{}, False{}})

# An accepting backwards path is independent of the scan's early exits,
# best candidate, and cap. The scan may decline to finish it.
type Trail<-t: T.Tree<U32>, -i: U32, -sets: List<&2, R.Bit>, -mask: U32, -bound: U32> is Data:
  Wide{nonempty: N.le(1n, U32.to_nat(i)), byte: {U32.is_lt(Packed.peek(t, (i - 1 : U32)), 128) == False{} : Bool}}
  Hit{nonempty: N.le(1n, U32.to_nat(i)), dst: U32, end: Bool,
    step: {step(t, (i - 1 : U32), mask, sets) == R.Bs{dst, True{}, end} : R.Bs},
    early: N.le(U32.to_nat((i - 1 : U32)), U32.to_nat(bound))}
  More{nonempty: N.le(1n, U32.to_nat(i)), dst: U32, fin: Bool, end: Bool,
    step: {step(t, (i - 1 : U32), mask, sets) == R.Bs{dst, fin, end} : R.Bs},
    active: {U32.is_eq(dst, 0) == False{} : Bool},
    tail: Trail<t, (i - 1 : U32), sets, dst, bound>}

def nonempty(+t: T.Tree<U32>, +i: U32, +sets: List<&2, R.Bit>, +mask: U32, +bound: U32,
    proof: Trail<t, i, sets, mask, bound>) -> N.le(1n, U32.to_nat(i)):
  match proof:
    case Wide{yes, _}:
      yes
    case Hit{yes, _, _, _, _}:
      yes
    case More{yes, _, _, _, _, _, _}:
      yes

def safe(safe: Bool, +best: Maybe<&2, U32>, +bound: U32, have: Witness.Early(best, bound)) ->
    Witness.at.witness(Frame.Outcome{best, safe}, bound):
  match safe:
    case False{}:
      Unit{}
    case True{}:
      have

def result(st: Frame.State, +done: Bool, +bound: U32, have: Early(st, bound)) ->
    Witness.at.witness(Frame.status(done, st), bound):
  Frame.State{_, mask, best, ascii} = st
  safe(ascii && (done || U32.is_eq(mask, 0)), best, bound, have)

def Budget(done: Bool, +fuel: Nat, +i: U32) -> Data:
  match done:
    case True{}:
      {fuel == U32.to_nat(i) : Nat}
    case False{}:
      N.le(fuel, U32.to_nat(i))

def enough(done: Bool, +fuel: Nat, +i: U32, cap: Budget(done, fuel, i)) -> N.le(fuel, U32.to_nat(i)):
  match done:
    case True{}:
      %cap : N.le(fuel, _)
      N.le_refl(fuel)
    case False{}:
      cap

def lower(done: Bool, +f: Nat, +i: U32, +p: U32, cap: Budget(done, 1n+f, i), prev: {1n+U32.to_nat(p) == U32.to_nat(i) : Nat}) ->
    Budget(done, f, p):
  match done:
    case True{}:
      +same : {1n+f == 1n+U32.to_nat(p) : Nat} = (%Equal.sym(Nat, 1n+U32.to_nat(p), U32.to_nat(i), prev) : {1n+f == _ : Nat}; cap)
      %N.sub_zero(f) : {_ == U32.to_nat(p) : Nat}
      %N.sub_zero(U32.to_nat(p)) : {Nat.sub(f, 0n) == _ : Nat}
      Equal.cong(Nat, Nat, k => Nat.sub(k, 1n), 1n+f, 1n+U32.to_nat(p), same)
    case False{}:
      N.le_of_lt_succ(f, U32.to_nat(p), Origin.before(f, 1n+U32.to_nat(p),
        (%Equal.sym(Nat, 1n+U32.to_nat(p), U32.to_nat(i), prev) : N.le(1n+f, _); cap)))

def capped(done: Bool, +i: U32, +mask: U32, +best: Maybe<&2, U32>, +bound: U32, cap: Budget(done, 0n, i),
    positive: N.le(1n, U32.to_nat(i)), live: {U32.is_eq(mask, 0) == False{} : Bool}) ->
    Witness.at.witness(Frame.status(done, Frame.State{True{}, mask, best, True{}}), bound):
  match done:
    case True{}:
      no : N.le(1n, 0n) = (%Equal.sym(Nat, 0n, U32.to_nat(i), cap) : N.le(1n, _); positive)
      Empty.absurd(Witness.at.witness(Frame.status(True{}, Frame.State{True{}, mask, best, True{}}), bound), B.false_ne_true()(no))
    case False{}:
      %Equal.sym(Bool, U32.is_eq(mask, 0), False{}, live) : Witness.at.witness(Frame.Outcome{best, True{} && (False{} || _)}, bound)
      Unit{}

def stopped(fuel: Nat, +t: T.Tree<U32>, +i: U32, +sets: List<&2, R.Bit>, +mask: U32, +best: Maybe<&2, U32>, +done: Bool, +bound: U32) ->
    Witness.at.witness(Frame.status(done, Frame.walk(fuel, t, Frame.State{False{}, mask, best, False{}}, i, sets)), bound):
  match fuel:
    case 0n:
      Unit{}
    case 1n+_:
      Unit{}

def positive(ok: Bool, +f: Nat, +t: T.Tree<U32>, +i: U32, +sets: List<&2, R.Bit>, +mask: U32, +best: Maybe<&2, U32>, +done: Bool, +bound: U32,
    +cap: Budget(done, f, (i - 1 : U32)), trail: Trail<t, i, sets, mask, bound>,
    decision: {U32.is_lt(Packed.peek(t, (i - 1 : U32)), 128) == ok : Bool},
    recurse: @+dst:U32 -> @best:Maybe<&2, U32> -> {U32.is_eq(dst, 0) == False{} : Bool} ->
      Trail<t, (i - 1 : U32), sets, dst, bound> ->
      Witness.at.witness(Frame.status(done, Frame.walk(f, t, Frame.State{True{}, dst, best, True{}}, (i - 1 : U32), sets)), bound)) ->
    Witness.at.witness(Frame.status(done, Frame.walk(f, t, Frame.decide(ok, Packed.peek(t, (i - 1 : U32)), (i - 1 : U32), mask, best, sets),
      (i - 1 : U32), sets)), bound):
  match ok trail:
    case False{} _:
      stopped(f, t, (i - 1 : U32), sets, mask, best, done, bound)
    case True{} Wide{_, wide}:
      Empty.absurd(Witness.at.witness(Frame.status(done, Frame.walk(f, t,
        Frame.decide(True{}, Packed.peek(t, (i - 1 : U32)), (i - 1 : U32), mask, best, sets), (i - 1 : U32), sets)), bound),
        B.false_ne_true()(Equal.trans(Bool, False{}, U32.is_lt(Packed.peek(t, (i - 1 : U32)), 128), True{},
          Equal.sym(Bool, U32.is_lt(Packed.peek(t, (i - 1 : U32)), 128), False{}, wide), decision)))
    case True{} Hit{_, +dst, +end, eq, +early}:
      +p = (i - 1 : U32)
      %Equal.sym(R.Bs, step(t, p, mask, sets), R.Bs{dst, True{}, end}, eq) :
        Witness.at.witness(Frame.status(done, Frame.walk(f, t, Frame.next(_, p, best), p, sets)), bound)
      +st : Frame.State = Frame.State{U32.is_ne(dst, 0), dst, Some{p}, True{}}
      result(Frame.walk(f, t, st, p, sets), done, bound, retained(f, t, st, p, sets, bound, enough(done, f, p, cap), early, early))
    case True{} More{_, +dst, +fin, +end, eq, +live, tail}:
      +p = (i - 1 : U32)
      +new = R.rev.best(fin, p, best)
      %Equal.sym(R.Bs, step(t, p, mask, sets), R.Bs{dst, fin, end}, eq) :
        Witness.at.witness(Frame.status(done, Frame.walk(f, t, Frame.next(_, p, best), p, sets)), bound)
      %Equal.sym(Bool, U32.is_eq(dst, 0), False{}, live) :
        Witness.at.witness(Frame.status(done, Frame.walk(f, t, Frame.State{Bool.not(_), dst, new, True{}}, p, sets)), bound)
      recurse(dst, new, live, tail)

def walk(+fuel: Nat, +t: T.Tree<U32>, +i: U32, +sets: List<&2, R.Bit>, +mask: U32, +best: Maybe<&2, U32>, +done: Bool, +bound: U32,
    +cap: Budget(done, fuel, i), live: {U32.is_eq(mask, 0) == False{} : Bool}, trail: Trail<t, i, sets, mask, bound>) ->
    Witness.at.witness(Frame.status(done, Frame.walk(fuel, t, Frame.State{True{}, mask, best, True{}}, i, sets)), bound):
  match fuel:
    case 0n:
      capped(done, i, mask, best, bound, cap, nonempty(t, i, sets, mask, bound, trail), live)
    case 1n+f:
      +p = (i - 1 : U32)
      +prev = Origin.down(f, i, p, {==}, enough(done, 1n+f, i, cap))
      +next = lower(done, f, i, p, cap, prev)
      positive(U32.is_lt(Packed.peek(t, p), 128), f, t, i, sets, mask, best, done, bound, next, trail, {==},
        dst => prior => active => tail => walk(f, t, p, sets, dst, prior, done, bound, next, active, tail))

def budget(less: Bool, done: Bool, +i: U32, +limit: U32,
    lt: {U32.is_lt(i, limit) == less : Bool}, le: {U32.is_le(i, limit) == done : Bool}) ->
    Budget(done, U32.to_nat(Bool.pick(U32, less, i, limit)), i):
  match less done:
    case True{} True{}:
      {==}
    case True{} False{}:
      N.le_refl(U32.to_nat(i))
    case False{} True{}:
      N.le_antisymm(U32.to_nat(limit), U32.to_nat(i), Word.le.nat(limit, i, Word.not.lt.le(i, limit, lt)), Word.le.nat(i, limit, le))
    case False{} False{}:
      Word.le.nat(limit, i, Word.not.lt.le(i, limit, lt))

def Search(+t: T.Tree<U32>, +i: U32, b: R.Bits, +bound: U32) -> Data:
  R.Bits{sets, +at0, _, _, _, _} = b
  +Sigma<{U32.is_eq(at0, 0) == False{} : Bool}, _ => Trail<t, i, sets, at0, bound>>

def run(+t: T.Tree<U32>, +i: U32, b: R.Bits, +bound: U32, proof: Search(t, i, b, bound)) ->
    Witness.at.witness(Frame.run.model(t, i, b), bound):
  R.Bits{+sets, +at0, _, _, _, _} = b
  (active, trail) = proof
  +less = U32.is_lt(i, 4096)
  +done = U32.is_le(i, 4096)
  +f = U32.to_nat(Bool.pick(U32, less, i, 4096))
  walk(f, t, i, sets, at0, None{}, done, bound, budget(less, done, i, 4096, {==}, {==}), active, trail)
