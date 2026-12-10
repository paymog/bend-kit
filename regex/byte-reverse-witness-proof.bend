import Base
import ./regex.bend as R
import ./byte-reverse-frame-proof.bend as Frame
import ./byte-required-find-proof.bend as Find
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as T
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

# A safe answer must retain a restart at or before the bound. An unsafe answer
# uses the shipped zero-offset fallback, so its candidate is immaterial.
def Early(m: Maybe<&2, U32>, +bound: U32) -> Data:
  match m:
    case None{}:
      Empty
    case Some{k}:
      N.le(U32.to_nat(k), U32.to_nat(bound))

def SafeBest(r: Maybe<&2, U32> & Bool, +bound: U32) -> Data:
  (best, safe) = r
  match safe:
    case True{}:
      Early(best, bound)
    case False{}:
      Unit

def minimum.le(test: Bool, +i: U32, +j: U32, b: {U32.is_lt(i, j) == test : Bool}) ->
    N.le(U32.to_nat(Bool.pick(U32, test, i, j)), U32.to_nat(j)):
  match test:
    case True{}:
      N.le_of_lt(U32.to_nat(i), U32.to_nat(j), Word.lt.nat(i, j, b))
    case False{}:
      N.le_refl(U32.to_nat(j))

def keep.right(m: Maybe<&2, U32>, p: Maybe<&2, U32>, +bound: U32, early: Early(p, bound)) -> Early(R.rev.min(m, p), bound):
  match m p:
    case None{} _:
      early
    case Some{_} None{}:
      Empty.absurd(Early(m, bound), early)
    case Some{+i} Some{+j}:
      +test = U32.is_lt(i, j)
      N.le_trans(U32.to_nat(Bool.pick(U32, test, i, j)), U32.to_nat(j), U32.to_nat(bound), minimum.le(test, i, j, {==}), early)

def minimum.le.left(test: Bool, +i: U32, +j: U32, b: {U32.is_lt(i, j) == test : Bool}) ->
    N.le(U32.to_nat(Bool.pick(U32, test, i, j)), U32.to_nat(i)):
  match test:
    case True{}:
      N.le_refl(U32.to_nat(i))
    case False{}:
      Word.le.nat(j, i, Word.not.lt.le(i, j, b))

def keep.left(m: Maybe<&2, U32>, p: Maybe<&2, U32>, +bound: U32, early: Early(m, bound)) -> Early(R.rev.min(m, p), bound):
  match m p:
    case None{} _:
      Empty.absurd(Early(p, bound), early)
    case Some{_} None{}:
      early
    case Some{+i} Some{+j}:
      +test = U32.is_lt(i, j)
      N.le_trans(U32.to_nat(Bool.pick(U32, test, i, j)), U32.to_nat(i), U32.to_nat(bound), minimum.le.left(test, i, j, {==}), early)

def best(st: Frame.Phase) -> Maybe<&2, U32>:
  match st:
    case Frame.Seek{_, best}:
      best
    case Frame.Check{_, _, _, best}:
      best

def check.best(+at: U32, +old: Maybe<&2, U32>, r: Frame.Outcome, +bound: U32, early: Early(old, bound)) ->
    Early(best(Frame.checked(at, old, r)), bound):
  Frame.Outcome{_, _} = r
  early

def retained(fuel: Nat, +t: T.Tree<U32>, +len: U32, st: Frame.Phase, +needle: String, +bits: R.Bits, +bound: U32,
    early: Early(best(st), bound)) -> SafeBest(Frame.candidates(fuel, t, len, st, needle, bits), bound):
  match fuel st:
    case 0n Frame.Seek{_, _}:
      Unit{}
    case 0n Frame.Check{_, _, _, _}:
      Unit{}
    case 1n+_ Frame.Seek{None{}, _}:
      early
    case 1n+f Frame.Seek{Some{+i}, +old}:
      +r = Frame.run.model(t, (i + 1 : U32), bits)
      retained(f, t, len, Frame.checked(i, old, r), needle, bits, bound, check.best(i, old, r, bound, early))
    case 1n+_ Frame.Check{_, False{}, _, _}:
      Unit{}
    case 1n+f Frame.Check{+hit, True{}, +at, +old}:
      +rest = Hub.find_from_tree(len, t, needle, (at + 1 : U32))
      retained(f, t, len, Frame.Seek{rest, R.rev.min(hit, old)}, needle, bits, bound, keep.right(hit, old, bound, early))

def at.witness(r: Frame.Outcome, +bound: U32) -> Data:
  Frame.Outcome{best, safe} = r
  match safe:
    case True{}:
      Early(best, bound)
    case False{}:
      Unit

def after.fuel(+t: T.Tree<U32>, +len: U32, st: Frame.Phase, +s: String, +bits: R.Bits, +bound: U32) ->
    SafeBest(Frame.candidates(0n, t, len, st, s, bits), bound):
  match st:
    case Frame.Seek{_, _}:
      Unit{}
    case Frame.Check{_, _, _, _}:
      Unit{}

def found.later(+f: Nat, +t: T.Tree<U32>, +len: U32, +c: U32, +w: U32, +i: U32, +best: Maybe<&2, U32>, +bits: R.Bits, +bound: U32,
    hit: Find.Before<Hub.find_from_tree(len, t, Find.needle(c), i), i, w>,
    go: @j:U32 -> N.le(U32.to_nat(j), U32.to_nat(w)) ->
      SafeBest(Frame.candidates(f, t, len, Frame.Seek{Some{j}, best}, Find.needle(c), bits), bound)) ->
    SafeBest(Frame.candidates(f, t, len, Frame.Seek{Hub.find_from_tree(len, t, Find.needle(c), i), best}, Find.needle(c), bits), bound):
  Find.Hit{+j, eq, _, le} = hit
  +s = Find.needle(c)
  %Equal.sym(Maybe<&2, U32>, Hub.find_from_tree(len, t, s, i), Some{j}, eq) :
    SafeBest(Frame.candidates(f, t, len, Frame.Seek{_, best}, s, bits), bound)
  go(j, le)

def choice(before: Bool, +f: Nat, +t: T.Tree<U32>, +len: U32, +c: U32, +w: U32, +i: U32, +hit: Maybe<&2, U32>, +old: Maybe<&2, U32>,
    +bits: R.Bits, +bound: U32, eq: {U32.is_lt(i, w) == before : Bool}, le: N.le(U32.to_nat(i), U32.to_nat(w)),
    inside: N.lt(U32.to_nat(w), U32.to_nat(len)), seen: {Hub.find_match(Find.needle(c), t, w) == True{} : Bool},
    witness: {i == w : U32} -> Early(hit, bound),
    go: @j:U32 -> N.le(U32.to_nat(j), U32.to_nat(w)) ->
      SafeBest(Frame.candidates(f, t, len, Frame.Seek{Some{j}, R.rev.min(hit, old)}, Find.needle(c), bits), bound)) ->
    SafeBest(Frame.candidates(f, t, len, Frame.Seek{Hub.find_from_tree(len, t, Find.needle(c), (i + 1 : U32)), R.rev.min(hit, old)},
      Find.needle(c), bits), bound):
  match before:
    case True{}:
      +j = (i + 1 : U32)
      +new = R.rev.min(hit, old)
      +le1 = N.succ_le_of_lt(U32.to_nat(i), U32.to_nat(w), Word.lt.nat(i, w, eq))
      +near : N.le(U32.to_nat(j), U32.to_nat(w)) = (
        %Equal.sym(Nat, U32.to_nat(j), 1n+U32.to_nat(i), Find.advance(i, w, le1)) : N.le(_, U32.to_nat(w))
        le1)
      found.later(f, t, len, c, w, j, new, bits, bound, Find.from.model(t, len, c, j, w, near, inside, seen), go)
    case False{}:
      +s = Find.needle(c)
      +next = Hub.find_from_tree(len, t, s, (i + 1 : U32))
      +new = R.rev.min(hit, old)
      +same = N.le_antisymm(U32.to_nat(i), U32.to_nat(w), le, Word.le.nat(w, i, Word.not.lt.le(i, w, eq)))
      retained(f, t, len, Frame.Seek{next, new}, s, bits, bound, keep.left(hit, old, bound, witness(L.u32_to_nat_inj(i, w, same))))

def choose.checked(+f: Nat, +t: T.Tree<U32>, +len: U32, +c: U32, +w: U32, +i: U32, +old: Maybe<&2, U32>, +bits: R.Bits, +bound: U32,
    out: Frame.Outcome, got: {Frame.run.model(t, (i + 1 : U32), bits) == out : Frame.Outcome},
    le: N.le(U32.to_nat(i), U32.to_nat(w)), inside: N.lt(U32.to_nat(w), U32.to_nat(len)),
    seen: {Hub.find_match(Find.needle(c), t, w) == True{} : Bool}, prove: at.witness(Frame.run.model(t, (w + 1 : U32), bits), bound),
    go: @j:U32 -> @old:Maybe<&2, U32> -> N.le(U32.to_nat(j), U32.to_nat(w)) ->
      SafeBest(Frame.candidates(f, t, len, Frame.Seek{Some{j}, old}, Find.needle(c), bits), bound)) ->
    SafeBest(Frame.candidates(1n+f, t, len, Frame.checked(i, old, out), Find.needle(c), bits), bound):
  match out:
    case Frame.Outcome{_, False{}}:
      Unit{}
    case Frame.Outcome{+hit, True{}}:
      choice(U32.is_lt(i, w), f, t, len, c, w, i, hit, old, bits, bound, {==}, le, inside, seen,
        same => (
          %got : at.witness(_, bound)
          %Equal.sym(U32, i, w, same) : at.witness(Frame.run.model(t, (_ + 1 : U32), bits), bound)
          prove),
        j => near => go(j, R.rev.min(hit, old), near))

def reach(fuel: Nat, +t: T.Tree<U32>, +len: U32, +c: U32, +w: U32, +i: U32, +old: Maybe<&2, U32>, +bits: R.Bits, +bound: U32,
    le: N.le(U32.to_nat(i), U32.to_nat(w)), +inside: N.lt(U32.to_nat(w), U32.to_nat(len)),
    +seen: {Hub.find_match(Find.needle(c), t, w) == True{} : Bool}, +prove: at.witness(Frame.run.model(t, (w + 1 : U32), bits), bound)) ->
    SafeBest(Frame.candidates(fuel, t, len, Frame.Seek{Some{i}, old}, Find.needle(c), bits), bound):
  match fuel:
    case 0n:
      Unit{}
    case 1n:
      after.fuel(t, len, Frame.checked(i, old, Frame.run.model(t, (i + 1 : U32), bits)), Find.needle(c), bits, bound)
    case 2n++f:
      choose.checked(f, t, len, c, w, i, old, bits, bound,
        Frame.run.model(t, (i + 1 : U32), bits), {==}, le, inside, seen, prove,
        j => next => near => reach(f, t, len, c, w, j, next, bits, bound, near, inside, seen, prove))

def witnessed(+fuel: Nat, +t: T.Tree<U32>, +len: U32, +c: U32, +i: U32, +w: U32, +bits: R.Bits, +bound: U32,
    +inside: N.lt(U32.to_nat(w), U32.to_nat(len)), +seen: {Hub.find_match(Find.needle(c), t, w) == True{} : Bool},
    after: N.le(U32.to_nat(i), U32.to_nat(w)), prove: at.witness(Frame.run.model(t, (w + 1 : U32), bits), bound)) ->
    SafeBest(Frame.candidates(fuel, t, len, Frame.Seek{Hub.find_from_tree(len, t, Find.needle(c), i), None{}}, Find.needle(c), bits), bound):
  found.later(fuel, t, len, c, w, i, None{}, bits, bound, Find.from.model(t, len, c, i, w, after, inside, seen),
    j => near => reach(fuel, t, len, c, w, j, None{}, bits, bound, near, inside, seen, prove))

type Packed<-out: R.RevFound, -t: T.Tree<U32>, -len: U32, -bound: U32> is Data:
  Packed{hit: Maybe<&2, U32>, safe: Bool,
    exact: {out == R.RevFound{Bytes.Bytes{len, T.reify(U32, t)}, hit, safe} : R.RevFound},
    early: SafeBest((hit, safe), bound)}

def pack(-out: R.RevFound, +t: T.Tree<U32>, +len: U32, +bound: U32, pair: Maybe<&2, U32> & Bool,
    eq: {out == Frame.found(t, len, pair) : R.RevFound}, early: SafeBest(pair, bound)) -> Packed<out, t, len, bound>:
  (hit, safe) = pair
  Packed{hit, safe, eq, early}

def exact(+fuel: Nat, +t: T.Tree<U32>, +len: U32, +c: U32, +i: U32, +bits: R.Bits) ->
    {R.rev.candidates(fuel, R.rev.seek(Bytes.find.from(Bytes.Bytes{len, T.reify(U32, t)}, Find.needle(c), i), None{}), Find.needle(c), bits) ==
      Frame.found(t, len, Frame.candidates(fuel, t, len,
        Frame.Seek{Hub.find_from_tree(len, t, Find.needle(c), i), None{}}, Find.needle(c), bits)) : R.RevFound}:
  +s = Find.needle(c)
  +k = Hub.find_from_tree(len, t, s, i)
  -b : Bytes.Bytes = Bytes.Bytes{len, T.reify(U32, t)}
  +st : Frame.Phase = Frame.Seek{k, None{}}
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find.from(b, s, i), (b, k), Hub.find_from_bridge(len, t, s, i)) :
    {R.rev.candidates(fuel, R.rev.seek(_, None{}), s, bits) == Frame.found(t, len, Frame.candidates(fuel, t, len, st, s, bits)) : R.RevFound}
  Frame.candidates.packed(fuel, t, len, st, s, bits)

# At a witnessed required byte the reverse run is either unsafe or has
# already found an early restart. Every subsequent candidate keeps that bound.
def packed(+fuel: Nat, +t: T.Tree<U32>, +len: U32, +c: U32, +i: U32, +w: U32, +bits: R.Bits, +bound: U32,
    inside: N.lt(U32.to_nat(w), U32.to_nat(len)), seen: {Hub.find_match(Find.needle(c), t, w) == True{} : Bool},
    after: N.le(U32.to_nat(i), U32.to_nat(w)), prove: at.witness(Frame.run.model(t, (w + 1 : U32), bits), bound)) ->
    Packed<R.rev.candidates(fuel, R.rev.seek(Bytes.find.from(Bytes.Bytes{len, T.reify(U32, t)}, Find.needle(c), i), None{}), Find.needle(c), bits),
      t, len, bound>:
  +s = Find.needle(c)
  +k = Hub.find_from_tree(len, t, s, i)
  +st : Frame.Phase = Frame.Seek{k, None{}}
  -out = R.rev.candidates(fuel, R.rev.seek(Bytes.find.from(Bytes.Bytes{len, T.reify(U32, t)}, s, i), None{}), s, bits)
  pack(out, t, len, bound, Frame.candidates(fuel, t, len, st, s, bits), exact(fuel, t, len, c, i, bits),
    witnessed(fuel, t, len, c, i, w, bits, bound, inside, seen, after, prove))
