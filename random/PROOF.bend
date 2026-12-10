import Base
import ./LAWS.bend as Laws
import ./random.bend as Rand
import ./bounded-proof.bend as Bound
import ./shuffle-proof.bend as Shuffle

def Laws.next_reference():
  {==}

def reference.step(r: Rand.Rng) -> {Rand.next(r) == Laws.reference.next(r) : U32 & Rand.Rng}:
  match r:
    case Rand.Rng{a, b, c, d}:
      {==}

def reference.tail(+n: Nat, xr: U32 & Rand.Rng,
  rest: @r:Rand.Rng -> {Laws.draws(~Rand.next, n, r) == Laws.draws(~Laws.reference.next, n, r) : List<&2, U32>}) ->
  {Laws.draws.go(~Rand.next, 1n+n, xr) == Laws.draws.go(~Laws.reference.next, 1n+n, xr) : List<&2, U32>}:
  match xr:
    case Tuple{+x, +r}:
      Equal.cong(List<&2, U32>, List<&2, U32>, tail => x <> tail, Laws.draws(~Rand.next, n, r), Laws.draws(~Laws.reference.next, n, r), rest(r))

def Laws.xoshiro_reference_stream(n, state):
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      %reference.step(state) :
        {Laws.draws.go(~Rand.next, 1n+p, Rand.next(state)) == Laws.draws.go(~Laws.reference.next, 1n+p, _) : List<&2, U32>}
      reference.tail(p, Rand.next(state), r => Laws.xoshiro_reference_stream(p, r))

def Laws.seed_stream():
  {==}

def Laws.below_bound(n, r, positive):
  Bound.below(n, r, positive)

def Laws.below_large():
  {==}

def Laws.range_bound(lo, hi, r, ordered):
  Bound.range(lo, hi, r, ordered)

def Laws.shuffle_permutation(T, w, xs, r, width, fits):
  Shuffle.permutation(~T, ~w, xs, r, width, fits)
