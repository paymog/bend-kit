import Base
import ./regex.bend as R
import ./capture-array-proof.bend as Ar
import ./capture-buffer-proof.bend as Buffer
import ./capture-same-proof.bend as Same
import ./dfa-array-proof.bend as A
import ./capture-capacity-proof.bend as Capacity
import ./capture-grow-proof.bend as Grow
import ../bits/field-proof.bend as Field
import ../bits/array-proof.bend as Bits
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def cap.nat(+d: Nat, hd: N.lt(d, 32n)) -> {U32.to_nat(U32.shln(1, d)) == L.pow2(d) : Nat}:
  %Bits.zeros_shln(d) : {U32.to_nat(_) == L.pow2(d) : Nat}
  Bits.zeros_size_nat(d, hd)

# Both buffers retain the same depth and never fall below the previous
# capacity. The initialized prefix contains the ordered logical threads.
def Loaded(-ar: R.Ar, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +min: Nat) -> Type:
  &d:Nat -> &old:T.Tree<R.Th> -> &spare:T.Tree<R.Th> -> &count:U32 ->
  {ar == Buffer.loaded(old, spare, count, U32.shln(1, d), R.Vm{xs, best}) : R.Ar} &
  (N.lt(d, 32n) & (N.le(Same.count(xs), L.pow2(d)) &
  ({U32.to_nat(count) == Same.count(xs) : Nat} & (A.Shape(R.Th, d, old) & (A.Shape(R.Th, d, spare) & N.le(min, L.pow2(d)))))))

def reused(+xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +count: U32,
    +d: Nat, +init: List<&2, Maybe<&2, U32>>) ->
    {R.ar.reset.size(True{}, xs, best, T.reify(R.Th, old), T.reify(R.Th, spare), count, U32.shln(1, d), init) ==
      Buffer.loaded(old, spare, count, U32.shln(1, d), R.Vm{xs, best}) : R.Ar}:
  %Equal.sym(Array<R.Th>, R.ar.fill(xs, T.reify(R.Th, old), 0), T.reify(R.Th, Ar.filled(xs, old, 0)), Ar.fill(xs, old, 0)) :
    {R.Ar{_, T.reify(R.Th, spare), count, U32.shln(1, d), best} ==
    Buffer.loaded(old, spare, count, U32.shln(1, d), R.Vm{xs, best}) : R.Ar}
  {==}

def grown(+xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, -old: Array<R.Th>, -spare: Array<R.Th>, +count: U32,
    +cap: U32, +init: List<&2, Maybe<&2, U32>>) ->
    {R.ar.reset.size(False{}, xs, best, old, spare, count, cap, init) ==
      Buffer.loaded(A.fill(R.Th, Nat.add(U32.log2(count), 1n), R.Th{0, init}), A.fill(R.Th, Nat.add(U32.log2(count), 1n), R.Th{0, init}),
        count, U32.shln(1, Nat.add(U32.log2(count), 1n)), R.Vm{xs, best}) : R.Ar}:
  +d = Nat.add(U32.log2(count), 1n)
  +pad = {R.Th{0, init} : R.Th}
  +buf = A.fill(R.Th, d, pad)
  %A.fill.bridge(R.Th, d, pad) : {R.Ar{R.ar.fill(xs, _, 0), _, count, U32.shln(1, d), best} == Buffer.loaded(buf, buf, count, U32.shln(1, d), R.Vm{xs, best}) : R.Ar}
  reused(xs, best, buf, buf, count, d, init)

def room(+xs: List<&2, R.Th>, +count: U32, +d: Nat, hd: N.lt(d, 32n), size: {U32.to_nat(count) == Same.count(xs) : Nat},
    fits: {U32.is_le(count, U32.shln(1, d)) == True{} : Bool}) -> N.le(Same.count(xs), L.pow2(d)):
  %size : N.le(_, L.pow2(d))
  %cap.nat(d, hd) : N.le(U32.to_nat(count), _)
  Equal.trans(Bool, Nat.is_le(U32.to_nat(count), U32.to_nat(U32.shln(1, d))), U32.is_le(count, U32.shln(1, d)), True{},
    L.u32_le_nat_sym(count, U32.shln(1, d)), fits)

def outgrew(+needed: Nat, +count: U32, +d: Nat, hd: N.lt(d, 32n), size: {U32.to_nat(count) == needed : Nat},
    no: {U32.is_le(count, U32.shln(1, d)) == False{} : Bool}) -> N.le(L.pow2(d), needed):
  +cap = U32.shln(1, d)
  +n = U32.to_nat(count)
  +m = U32.to_nat(cap)
  %size : N.le(L.pow2(d), _)
  %cap.nat(d, hd) : N.le(_, n)
  N.le_of_lt(m, n, N.lt_of_not_le(n, m,
    Equal.trans(Bool, Nat.is_le(n, m), U32.is_le(count, cap), False{}, L.u32_le_nat_sym(count, cap), no)))

def grown.at(+xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, -ar: R.Ar, +count: U32,
    +init: List<&2, Maybe<&2, U32>>, +min: Nat, +i: Nat, size: {U32.to_nat(count) == Same.count(xs) : Nat},
    lower: N.le(min, Same.count(xs)), bounds: Capacity.Bounds(i, Same.count(xs)),
    exact: {ar == Buffer.loaded(A.fill(R.Th, Nat.add(i, 1n), R.Th{0, init}), A.fill(R.Th, Nat.add(i, 1n), R.Th{0, init}),
      count, U32.shln(1, Nat.add(i, 1n)), R.Vm{xs, best}) : R.Ar}) -> Loaded(ar, xs, best, min):
  (hd, +room) = bounds
  +d = Nat.add(i, 1n)
  +pad = {R.Th{0, init} : R.Th}
  +buf = A.fill(R.Th, d, pad)
  +shape = A.fill.shape(R.Th, d, pad)
  enough = N.le_trans(min, Same.count(xs), L.pow2(d), lower, room)
  (d, (buf, (buf, (count, (exact, (hd, (room, (size, (shape, (shape, enough))))))))))

def grown.loaded(+xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, -old: Array<R.Th>, -spare: Array<R.Th>,
    +count: U32, +cap: U32, +init: List<&2, Maybe<&2, U32>>, size: {U32.to_nat(count) == Same.count(xs) : Nat},
    +min: Nat, lower: N.le(min, Same.count(xs)), bounds: Capacity.Bounds(U32.log2(count), Same.count(xs))) ->
    Loaded(R.ar.reset.size(False{}, xs, best, old, spare, count, cap, init), xs, best, min):
  grown.at(xs, best, R.ar.reset.size(False{}, xs, best, old, spare, count, cap, init), count, init,
    min, U32.log2(count), size, lower, bounds, grown(xs, best, old, spare, count, cap, init))

def resize(fits: Bool, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>,
    +count: U32, +d: Nat, +init: List<&2, Maybe<&2, U32>>, eq: {U32.is_le(count, U32.shln(1, d)) == fits : Bool},
    +size: {U32.to_nat(count) == Same.count(xs) : Nat}, +hd: N.lt(d, 32n),
    os: A.Shape(R.Th, d, old), ss: A.Shape(R.Th, d, spare),
    grow: {fits == False{} : Bool} -> Capacity.Bounds(U32.log2(count), Same.count(xs))) ->
    Loaded(R.ar.reset.size(fits, xs, best, T.reify(R.Th, old), T.reify(R.Th, spare), count, U32.shln(1, d), init), xs, best, L.pow2(d)):
  match fits:
    case True{}:
      +ok = room(xs, count, d, hd, size, eq)
      (d, (old, (spare, (count, (reused(xs, best, old, spare, count, d, init), (hd, (ok, (size, (os, (ss, N.le_refl(L.pow2(d))))))))))))
    case False{}:
      grown.loaded(xs, best, T.reify(R.Th, old), T.reify(R.Th, spare), count, U32.shln(1, d), init, size,
        L.pow2(d), outgrew(Same.count(xs), count, d, hd, size, eq), grow({==}))

def readback(-ar: R.Ar, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +min: Nat, cert: Loaded(ar, xs, best, min)) ->
    {R.ar.vm(ar) == (ar, R.Vm{xs, best}) : R.Ar & R.Vm}:
  (+d, (+old, (+spare, (+count, (exact, (+hd, (room, (size, (os, _))))))))) = cert
  +cap = U32.shln(1, d)
  %Equal.sym(R.Ar, ar, Buffer.loaded(old, spare, count, cap, R.Vm{xs, best}), exact) :
    {R.ar.vm(_) == (_, R.Vm{xs, best}) : R.Ar & R.Vm}
  Buffer.vm(xs, old, spare, count, cap, 4294967295, d, best, hd, Field.pow2_lt(d, 32n, hd), os, room, size, {==})

def reset.link(+xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, -old: Array<R.Th>, -spare: Array<R.Th>,
    +prior: U32, +prior_best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +cap: U32, +init: List<&2, Maybe<&2, U32>>) ->
    {R.ar.reset(R.Vm{xs, best}, R.Ar{old, spare, prior, cap, prior_best}, init) ==
      R.ar.reset.size(U32.is_le(U32.from_nat(Same.count(xs)), cap), xs, best, old, spare, U32.from_nat(Same.count(xs)), cap, init) : R.Ar}:
  {==}

def reset.count(+xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, -old: Array<R.Th>, -spare: Array<R.Th>,
    +prior: U32, +prior_best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +cap: U32, +init: List<&2, Maybe<&2, U32>>,
    +count: U32, convert: {count == U32.from_nat(Same.count(xs)) : U32}) ->
    {R.ar.reset(R.Vm{xs, best}, R.Ar{old, spare, prior, cap, prior_best}, init) ==
      R.ar.reset.size(U32.is_le(count, cap), xs, best, old, spare, count, cap, init) : R.Ar}:
  Equal.cong(U32, R.Ar, n => R.ar.reset.size(U32.is_le(n, cap), xs, best, old, spare, n, cap, init),
    U32.from_nat(Same.count(xs)), count, Equal.sym(U32, count, U32.from_nat(Same.count(xs)), convert))

def loaded.move(-actual: R.Ar, -model: R.Ar, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +min: Nat, exact: {actual == model : R.Ar}, ready: Loaded(model, xs, best, min)) -> Loaded(actual, xs, best, min):
  (+d, (+old, (+spare, (+count, (prior, rest))))) = ready
  (d, (old, (spare, (count, (Equal.trans(R.Ar, actual, model,
    Buffer.loaded(old, spare, count, U32.shln(1, d), R.Vm{xs, best}), exact, prior), rest)))))

def reset(+xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>,
    +prior: U32, +prior_best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +d: Nat, +init: List<&2, Maybe<&2, U32>>,
    +count: U32, convert: {count == U32.from_nat(Same.count(xs)) : U32}, size: {U32.to_nat(count) == Same.count(xs) : Nat},
    hd: N.lt(d, 32n), os: A.Shape(R.Th, d, old), ss: A.Shape(R.Th, d, spare),
    grow: {U32.is_le(count, U32.shln(1, d)) == False{} : Bool} -> Capacity.Bounds(U32.log2(count), Same.count(xs))) ->
    Loaded(R.ar.reset(R.Vm{xs, best}, R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), prior, U32.shln(1, d), prior_best}, init), xs, best, L.pow2(d)):
  +cap = U32.shln(1, d)
  -o = T.reify(R.Th, old)
  -s = T.reify(R.Th, spare)
  +fits = U32.is_le(count, cap)
  loaded.move(R.ar.reset(R.Vm{xs, best}, R.Ar{o, s, prior, cap, prior_best}, init),
    R.ar.reset.size(fits, xs, best, o, s, count, cap, init), xs, best, L.pow2(d),
    reset.count(xs, best, o, s, prior, prior_best, cap, init, count, convert),
    resize(fits, xs, best, old, spare, count, d, init, {==}, size, hd, os, ss, grow))

def nonzero(flag: Bool, +count: U32, +cap: U32, which: {U32.is_ne(count, 0) == flag : Bool},
    grow: {U32.is_le(count, cap) == False{} : Bool}) -> {U32.is_ne(count, 0) == True{} : Bool}:
  match flag:
    case True{}:
      which
    case False{}:
      +z = Capacity.zero.test(count, which)
      no : {U32.is_le(0, cap) == False{} : Bool} = (%z : {U32.is_le(_, cap) == False{} : Bool}; grow)
      +nat_le = Nat.is_le(0n, U32.to_nat(cap))
      +yes = Equal.sym(Bool, nat_le, True{}, N.zero_le(U32.to_nat(cap)))
      bad : {True{} == False{} : Bool} =
        Equal.trans(Bool, True{}, nat_le, False{}, yes,
          Equal.trans(Bool, nat_le, U32.is_le(0, cap), False{}, L.u32_le_nat_sym(0, cap), no))
      Empty.absurd({U32.is_ne(count, 0) == True{} : Bool}, B.true_ne_false()(bad))

def grow.bounds(+count: U32, +cap: U32, +needed: Nat, +lim: Nat, eq: {lim == L.pow2(31n) : Nat},
    size: {U32.to_nat(count) == needed : Nat}, fit: N.lt(U32.to_nat(count), lim),
    grow: {U32.is_le(count, cap) == False{} : Bool}) -> Capacity.Bounds(U32.log2(count), needed):
  Grow.grow(count, needed, lim, eq, fit, size, nonzero(U32.is_ne(count, 0), count, cap, {==}, grow))

def count.fit(+n: Nat, +lim: Nat, eq: {lim == L.pow2(31n) : Nat}, fit: N.lt(n, lim)) ->
    {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  +wider : N.lt(lim, L.pow2(32n)) =
    (%Equal.sym(Nat, lim, L.pow2(31n), eq) : N.lt(_, L.pow2(32n)); Field.pow2_lt(31n, 32n, {==}))
  L.u32_to_from_nat(n, N.lt_trans(n, lim, L.pow2(32n), fit, wider))

def reset.bounded(+xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>,
    +prior: U32, +prior_best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +d: Nat, +init: List<&2, Maybe<&2, U32>>,
    hd: N.lt(d, 32n), os: A.Shape(R.Th, d, old), ss: A.Shape(R.Th, d, spare),
    +count: U32, convert: {count == U32.from_nat(Same.count(xs)) : U32}, +size: {U32.to_nat(count) == Same.count(xs) : Nat},
    +lim: Nat, eq: {lim == L.pow2(31n) : Nat}, fit: N.lt(Same.count(xs), lim)) ->
    Loaded(R.ar.reset(R.Vm{xs, best}, R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), prior, U32.shln(1, d), prior_best}, init), xs, best, L.pow2(d)):
  +needed = Same.count(xs)
  # Keep the count abstract inside the growth callback (bendlang/bend#1071).
  word_fit : N.lt(U32.to_nat(count), lim) =
    (%Equal.sym(Nat, U32.to_nat(count), needed, size) : N.lt(_, lim); fit)
  reset(xs, best, old, spare, prior, prior_best, d, init, count, convert, size, hd, os, ss,
    no => grow.bounds(count, U32.shln(1, d), needed, lim, eq, size, word_fit, no))

def new.link(+xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +init: List<&2, Maybe<&2, U32>>) ->
    {R.ar.new(R.Vm{xs, best}, init) ==
      R.ar.reset(R.Vm{xs, best}, R.Ar{T.reify(R.Th, A.fill(R.Th, 2n, R.Th{0, init})),
        T.reify(R.Th, A.fill(R.Th, 2n, R.Th{0, init})), 0, U32.shln(1, 2n), None{}}, init) : R.Ar}:
  +pad = {R.Th{0, init} : R.Th}
  %Equal.sym(Array<R.Th>, T.reify(R.Th, A.fill(R.Th, 2n, pad)), Array.new(R.Th, 2n, pad), A.fill.bridge(R.Th, 2n, pad)) :
    {R.ar.new(R.Vm{xs, best}, init) == R.ar.reset(R.Vm{xs, best}, R.Ar{_, _, 0, U32.shln(1, 2n), None{}}, init) : R.Ar}
  {==}

def new(+xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +init: List<&2, Maybe<&2, U32>>,
    +lim: Nat, +eq: {lim == L.pow2(31n) : Nat}, +fit: N.lt(Same.count(xs), lim)) ->
    Loaded(R.ar.new(R.Vm{xs, best}, init), xs, best, L.pow2(2n)):
  +pad = {R.Th{0, init} : R.Th}
  +zero = A.fill(R.Th, 2n, pad)
  +shape = A.fill.shape(R.Th, 2n, pad)
  +needed = Same.count(xs)
  +count = U32.from_nat(needed)
  loaded.move(R.ar.new(R.Vm{xs, best}, init),
    R.ar.reset(R.Vm{xs, best}, R.Ar{T.reify(R.Th, zero), T.reify(R.Th, zero), 0, U32.shln(1, 2n), None{}}, init),
    xs, best, L.pow2(2n), new.link(xs, best, init),
    reset.bounded(xs, best, zero, zero, 0, None{}, 2n, init, {==}, shape, shape,
      count, {==}, count.fit(needed, lim, eq, fit), lim, eq, fit))

def status(ar: R.Ar, xs: List<&2, R.Th>, m: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> R.Qst:
  match xs m:
    case Nil{} None{}:
      R.QIdle{ar}
    case Nil{} Some{caps}:
      R.QDone{caps}
    case Con{_, _} _:
      R.QLive{ar}

def status.empty(best: Maybe<&2, List<&2, Maybe<&2, U32>>>, -old: Array<R.Th>, -spare: Array<R.Th>, +cap: U32) ->
    {R.qa.status(R.Ar{old, spare, 0, cap, best}) == status(R.Ar{old, spare, 0, cap, best}, Nil{}, best) : R.Qst}:
  match best:
    case None{}:
      {==}
    case Some{_}:
      {==}

def status.words(xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, -old: Array<R.Th>, -spare: Array<R.Th>,
    +count: U32, +cap: U32, size: {U32.to_nat(count) == Same.count(xs) : Nat}) ->
    {R.qa.status(R.Ar{old, spare, count, cap, best}) == status(R.Ar{old, spare, count, cap, best}, xs, best) : R.Qst}:
  match xs:
    case Nil{}:
      %Equal.sym(U32, count, 0, L.u32_to_nat_inj(count, 0, size)) :
        {R.qa.status(R.Ar{old, spare, _, cap, best}) == status(R.Ar{old, spare, _, cap, best}, Nil{}, best) : R.Qst}
      status.empty(best, old, spare, cap)
    case Con{_, tail}:
      +n = Same.count(tail)
      pos : N.lt(0n, U32.to_nat(count)) = (%Equal.sym(Nat, U32.to_nat(count), 1n+n, size) : N.lt(0n, _); {==})
      %Equal.sym(Bool, U32.is_zero(count), False{}, L.u32_nonzero(count, pos)) :
        {R.qa.status.if(_, old, spare, count, cap, best) == R.QLive{R.Ar{old, spare, count, cap, best}} : R.Qst}
      {==}

def status.move(-ar: R.Ar, -buf: R.Ar, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    exact: {ar == buf : R.Ar}, ready: {R.qa.status(buf) == status(buf, xs, best) : R.Qst}) ->
    {R.qa.status(ar) == status(ar, xs, best) : R.Qst}:
  %Equal.sym(R.Ar, ar, buf, exact) : {R.qa.status(_) == status(_, xs, best) : R.Qst}
  ready

def status.checked(-ar: R.Ar, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +min: Nat, ready: Loaded(ar, xs, best, min)) ->
    {R.qa.status(ar) == status(ar, xs, best) : R.Qst} & Loaded(ar, xs, best, min):
  (+d, (+old, (+spare, (+count, (+exact, (hd, (room, (+size, (os, rest))))))))) = ready
  +cap = U32.shln(1, d)
  -buf = Buffer.loaded(old, spare, count, cap, R.Vm{xs, best})
  (status.move(ar, buf, xs, best, exact,
    status.words(xs, best, T.reify(R.Th, Ar.filled(xs, old, 0)), T.reify(R.Th, spare), count, cap, size)),
    (d, (old, (spare, (count, (exact, (hd, (room, (size, (os, rest))))))))))

def from.model(cached: Bool, next: R.Ar, st: R.Vm) -> R.Qst:
  match cached:
    case False{}:
      R.QPlain{st}
    case True{}:
      R.Vm{xs, best} = st
      status(next, xs, best)

def first(-X: Type, -Y: Type, result: X & Y) -> X:
  (value, _) = result
  value

def FromReady(cached: Bool, -ar: R.Ar, -next: R.Ar, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +init: List<&2, Maybe<&2, U32>>, +min: Nat) -> Type:
  match cached:
    case False{}:
      Unit
    case True{}:
      {R.ar.reset(R.Vm{xs, best}, ar, init) == next : R.Ar} & Loaded(next, xs, best, min)

def from.state(cached: Bool, -ar: R.Ar, -next: R.Ar, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +init: List<&2, Maybe<&2, U32>>, +min: Nat, ready: FromReady(cached, ar, next, xs, best, init, min)) ->
    {R.qa.from.state(cached, R.Vm{xs, best}, ar, init) == from.model(cached, next, R.Vm{xs, best}) : R.Qst}:
  match cached:
    case False{}:
      {==}
    case True{}:
      (exact, loaded) = ready
      %Equal.sym(R.Ar, R.ar.reset(R.Vm{xs, best}, ar, init), next, exact) :
        {R.qa.status(_) == status(next, xs, best) : R.Qst}
      first({R.qa.status(next) == status(next, xs, best) : R.Qst}, Loaded(next, xs, best, min),
        status.checked(next, xs, best, min, loaded))
