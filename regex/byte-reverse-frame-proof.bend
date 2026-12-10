import Base
import ./regex.bend as R
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# Keep the array outside the reverse automaton's logical state.
type State is Data:
  State{running: Bool, mask: U32, best: Maybe<&2, U32>, ascii: Bool}

def packed(+t: T.Tree<U32>, s: State) -> R.RevBits:
  State{running, mask, best, ascii} = s
  R.RevBits{running, T.reify(U32, t), mask, best, ascii}

def next(step: R.Bs, +i: U32, best: Maybe<&2, U32>) -> State:
  R.Bs{+mask, hit, _} = step
  State{U32.is_ne(mask, 0), mask, R.rev.best(hit, i, best), True{}}

def decide(ok: Bool, +c: U32, +i: U32, +mask: U32, best: Maybe<&2, U32>, sets: List<&2, R.Bit>) -> State:
  match ok:
    case False{}:
      State{False{}, mask, best, False{}}
    case True{}:
      next(R.bits.step(sets, mask, c, R.Bs{0, False{}, False{}}), i, best)

def step(+t: T.Tree<U32>, +i: U32, +mask: U32, best: Maybe<&2, U32>, sets: List<&2, R.Bit>) -> State:
  +c = Packed.peek(t, i)
  decide(U32.is_lt(c, 128), c, i, mask, best, sets)

def after(+t: T.Tree<U32>, bs: R.Bs, +i: U32, best: Maybe<&2, U32>) ->
    {R.rev.bits.after(bs, T.reify(U32, t), best, i) == packed(t, next(bs, i, best)) : R.RevBits}:
  R.Bs{_, _, _} = bs
  {==}

def char(ok: Bool, +t: T.Tree<U32>, +c: U32, +i: U32, +mask: U32, +best: Maybe<&2, U32>, +sets: List<&2, R.Bit>) ->
    {R.rev.bits.char(ok, T.reify(U32, t), mask, best, c, i, sets) == packed(t, decide(ok, c, i, mask, best, sets)) : R.RevBits}:
  match ok:
    case False{}:
      {==}
    case True{}:
      after(t, R.bits.step(sets, mask, c, R.Bs{0, False{}, False{}}), i, best)

def read(+t: T.Tree<U32>, +i: U32, +mask: U32, +best: Maybe<&2, U32>, +sets: List<&2, R.Bit>) ->
    {R.rev.bits.read(Bytes.peek(T.reify(U32, t), i), mask, best, i, sets) == packed(t, step(t, i, mask, best, sets)) : R.RevBits}:
  +c = Packed.peek(t, i)
  %Equal.sym(Array<U32> & U32, Bytes.peek(T.reify(U32, t), i), (T.reify(U32, t), c), Hub.peek(t, i)) :
    {R.rev.bits.read(_, mask, best, i, sets) == packed(t, step(t, i, mask, best, sets)) : R.RevBits}
  char(U32.is_lt(c, 128), t, c, i, mask, best, sets)

def walk(fuel: Nat, +t: T.Tree<U32>, st: State, +i: U32, +sets: List<&2, R.Bit>) -> State:
  match fuel st:
    case 0n _:
      st
    case 1n+_ State{False{}, mask, best, ascii}:
      State{False{}, mask, best, ascii}
    case 1n+f State{True{}, mask, best, _}:
      +p = (i - 1 : U32)
      walk(f, t, step(t, p, mask, best, sets), p, sets)

def walk.packed(fuel: Nat, +t: T.Tree<U32>, st: State, +i: U32, +sets: List<&2, R.Bit>) ->
    {R.rev.bits.walk(fuel, packed(t, st), i, sets) == packed(t, walk(fuel, t, st, i, sets)) : R.RevBits}:
  match fuel st:
    case 0n _:
      {==}
    case 1n+_ State{False{}, _, _, _}:
      {==}
    case 1n+f State{True{}, +mask, +best, _}:
      +p = (i - 1 : U32)
      %Equal.sym(R.RevBits, R.rev.bits.read(Bytes.peek(T.reify(U32, t), p), mask, best, p, sets),
          packed(t, step(t, p, mask, best, sets)), read(t, p, mask, best, sets)) :
        {R.rev.bits.walk(f, _, p, sets) == packed(t, walk(f, t, step(t, p, mask, best, sets), p, sets)) : R.RevBits}
      walk.packed(f, t, step(t, p, mask, best, sets), p, sets)

type Outcome is Data:
  Outcome{best: Maybe<&2, U32>, safe: Bool}

def frame(+t: T.Tree<U32>, r: Outcome) -> R.Rv:
  Outcome{best, safe} = r
  R.Rv{T.reify(U32, t), best, safe}

def status(done: Bool, st: State) -> Outcome:
  State{_, mask, best, ascii} = st
  Outcome{best, ascii && (done || U32.is_eq(mask, 0))}

def result(+done: Bool, +t: T.Tree<U32>, st: State) ->
    {R.rev.bits.result(done, packed(t, st)) == frame(t, status(done, st)) : R.Rv}:
  State{_, _, _, _} = st
  {==}

def run.model(+t: T.Tree<U32>, +end: U32, bits: R.Bits) -> Outcome:
  R.Bits{sets, at0, _, _, _, _} = bits
  +limit = Bool.pick(U32, U32.is_lt(end, 4096), end, 4096)
  status(U32.is_le(end, 4096), walk(U32.to_nat(limit), t, State{True{}, at0, None{}, True{}}, end, sets))

def run(+t: T.Tree<U32>, +end: U32, bits: R.Bits) ->
    {R.rev.bits.run(T.reify(U32, t), end, bits) == frame(t, run.model(t, end, bits)) : R.Rv}:
  R.Bits{+sets, +at0, _, _, _, _} = bits
  +limit = U32.to_nat(Bool.pick(U32, U32.is_lt(end, 4096), end, 4096))
  +done = U32.is_le(end, 4096)
  +seed : State = State{True{}, at0, None{}, True{}}
  %Equal.sym(R.RevBits, R.rev.bits.walk(limit, packed(t, seed), end, sets), packed(t, walk(limit, t, seed, end, sets)),
      walk.packed(limit, t, seed, end, sets)) :
    {R.rev.bits.result(done, _) == frame(t, status(done, walk(limit, t, seed, end, sets))) : R.Rv}
  result(done, t, walk(limit, t, seed, end, sets))

type Phase is Data:
  Seek{hit: Maybe<&2, U32>, best: Maybe<&2, U32>}
  Check{hit: Maybe<&2, U32>, safe: Bool, at: U32, best: Maybe<&2, U32>}

def phase(+t: T.Tree<U32>, +len: U32, st: Phase) -> R.RevPhase:
  match st:
    case Seek{hit, best}:
      R.Seek{hit, Bytes.Bytes{len, T.reify(U32, t)}, best}
    case Check{hit, safe, at, best}:
      R.Check{R.Rv{T.reify(U32, t), hit, safe}, len, at, best}

def checked(+at: U32, best: Maybe<&2, U32>, r: Outcome) -> Phase:
  Outcome{hit, safe} = r
  Check{hit, safe, at, best}

def check.frame(+t: T.Tree<U32>, +len: U32, +at: U32, best: Maybe<&2, U32>, r: Outcome) ->
    {R.Check{frame(t, r), len, at, best} == phase(t, len, checked(at, best, r)) : R.RevPhase}:
  Outcome{_, _} = r
  {==}

def parked(st: Phase) -> Maybe<&2, U32> & Bool:
  match st:
    case Seek{_, best}:
      (best, False{})
    case Check{_, _, _, best}:
      (best, False{})

def found(+t: T.Tree<U32>, +len: U32, r: Maybe<&2, U32> & Bool) -> R.RevFound:
  (best, safe) = r
  R.RevFound{Bytes.Bytes{len, T.reify(U32, t)}, best, safe}

def abort(+t: T.Tree<U32>, +len: U32, st: Phase) ->
    {R.rev.abort(phase(t, len, st)) == found(t, len, parked(st)) : R.RevFound}:
  match st:
    case Seek{_, _}:
      {==}
    case Check{_, _, _, _}:
      {==}

def candidates(fuel: Nat, +t: T.Tree<U32>, +len: U32, st: Phase, +needle: String, +bits: R.Bits) -> Maybe<&2, U32> & Bool:
  match fuel st:
    case 0n _:
      parked(st)
    case 1n+_ Seek{None{}, best}:
      (best, True{})
    case 1n+f Seek{Some{+i}, best}:
      candidates(f, t, len, checked(i, best, run.model(t, (i + 1 : U32), bits)), needle, bits)
    case 1n+_ Check{_, False{}, _, best}:
      (best, False{})
    case 1n+f Check{hit, True{}, at, best}:
      candidates(f, t, len, Seek{Hub.find_from_tree(len, t, needle, (at + 1 : U32)), R.rev.min(hit, best)}, needle, bits)

def candidates.packed(fuel: Nat, +t: T.Tree<U32>, +len: U32, st: Phase, +needle: String, +bits: R.Bits) ->
    {R.rev.candidates(fuel, phase(t, len, st), needle, bits) == found(t, len, candidates(fuel, t, len, st, needle, bits)) : R.RevFound}:
  match fuel st:
    case 0n _:
      abort(t, len, st)
    case 1n+_ Seek{None{}, _}:
      {==}
    case 1n+f Seek{Some{+i}, +best}:
      +end = (i + 1 : U32)
      +model = run.model(t, end, bits)
      +next = checked(i, best, model)
      %Equal.sym(R.Rv, R.rev.bits.run(T.reify(U32, t), end, bits), frame(t, model), run(t, end, bits)) :
        {R.rev.candidates(f, R.Check{_, len, i, best}, needle, bits) == found(t, len, candidates(f, t, len, next, needle, bits)) : R.RevFound}
      %Equal.sym(R.RevPhase, R.Check{frame(t, model), len, i, best}, phase(t, len, next), check.frame(t, len, i, best, model)) :
        {R.rev.candidates(f, _, needle, bits) == found(t, len, candidates(f, t, len, next, needle, bits)) : R.RevFound}
      candidates.packed(f, t, len, next, needle, bits)
    case 1n+_ Check{_, False{}, _, _}:
      {==}
    case 1n+f Check{+hit, True{}, +at, +best}:
      +end = (at + 1 : U32)
      +new = R.rev.min(hit, best)
      +later = Hub.find_from_tree(len, t, needle, end)
      -buf : Bytes.Bytes = Bytes.Bytes{len, T.reify(U32, t)}
      %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find.from(buf, needle, end), (buf, later), Hub.find_from_bridge(len, t, needle, end)) :
        {R.rev.candidates(f, R.rev.seek(_, new), needle, bits) ==
          found(t, len, candidates(f, t, len, Seek{later, new}, needle, bits)) : R.RevFound}
      candidates.packed(f, t, len, Seek{later, new}, needle, bits)
