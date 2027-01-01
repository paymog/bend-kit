import Base
import ./regex.bend as R
import ./capture-frontier-proof.bend as Frontier
import ./capture-reset-proof.bend as Reset
import ./capture-same-proof.bend as Same
import ./dfa-array-proof.bend as A
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def status(r: R.Qa) -> R.Qst:
  R.Qa{_, _, _, _, _, _, _, q, _} = r
  q

def machine(r: R.Rq) -> R.Vm:
  R.Rq{_, _, _, _, _, _, _, st, _} = r
  st

def row(r: R.Rq) -> U32:
  R.Rq{_, _, _, _, id, _, _, _, _} = r
  id

def loaded(st: R.Vm, -ar: R.Ar, -q: R.Qst, +min: Nat) -> Type:
  R.Vm{xs, best} = st
  {q == Reset.status(ar, xs, best) : R.Qst} & Reset.Loaded(ar, xs, best, min)

def new(st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +lim: Nat, eq: {lim == L.pow2(31n) : Nat}, fit: N.lt(Frontier.count(st), lim)) ->
    loaded(st, R.ar.new(st, init), R.qa.status(R.ar.new(st, init)), L.pow2(2n)):
  R.Vm{+xs, +best} = st
  Reset.status.checked(R.ar.new(R.Vm{xs, best}, init), xs, best, L.pow2(2n), Reset.new(xs, best, init, lim, eq, fit))

def seed(r: R.Rq, +init: List<&2, Maybe<&2, U32>>, +lim: Nat, eq: {lim == L.pow2(31n) : Nat}, fit: N.lt(Frontier.count(machine(r)), lim)) ->
    loaded(machine(r), R.ar.new(machine(r), init), status(R.qa.seed(r, init)), L.pow2(2n)):
  R.Rq{_, _, _, _, _, _, _, +st, _} = r
  new(st, init, lim, eq, fit)

def From(cached: Bool, +st: R.Vm, -ar: R.Ar, -q: R.Qst, +init: List<&2, Maybe<&2, U32>>, +min: Nat) -> Type:
  match cached:
    case False{}:
      {q == R.QPlain{st} : R.Qst}
    case True{}:
      loaded(st, R.ar.reset(st, ar, init), q, min)

def reset(cached: Bool, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +prior: U32,
    +prior_best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +d: Nat, +init: List<&2, Maybe<&2, U32>>,
    hd: N.lt(d, 32n), os: A.Shape(R.Th, d, old), ss: A.Shape(R.Th, d, spare),
    +count: U32, cast: {count == U32.from_nat(Same.count(xs)) : U32}, size: {U32.to_nat(count) == Same.count(xs) : Nat},
    +lim: Nat, +eq: {lim == L.pow2(31n) : Nat}, +fit: N.lt(Same.count(xs), lim)) ->
    From(cached, R.Vm{xs, best}, R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), prior, U32.shln(1, d), prior_best},
      R.qa.from.state(cached, R.Vm{xs, best}, R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), prior, U32.shln(1, d), prior_best}, init), init, L.pow2(d)):
  match cached:
    case False{}:
      {==}
    case True{}:
      -ar : R.Ar = R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), prior, U32.shln(1, d), prior_best}
      Reset.status.checked(R.ar.reset(R.Vm{xs, best}, ar, init), xs, best, L.pow2(d),
        Reset.reset.bounded(xs, best, old, spare, prior, prior_best, d, init, hd, os, ss,
          count, cast, size, lim, eq, fit))

def from(r: R.Rq, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +prior: U32, +prior_best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +d: Nat, +init: List<&2, Maybe<&2, U32>>, +cap: U32, hd: N.lt(d, 32n), os: A.Shape(R.Th, d, old), ss: A.Shape(R.Th, d, spare),
    +lim: Nat, +eq: {lim == L.pow2(31n) : Nat}, +fit: N.lt(Frontier.count(machine(r)), lim)) ->
    From(U32.is_lt(row(r), cap), machine(r), R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), prior, U32.shln(1, d), prior_best},
      status(R.qa.from(r, R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), prior, U32.shln(1, d), prior_best}, init, cap)), init, L.pow2(d)):
  R.Rq{_, _, _, _, +id, _, _, R.Vm{+xs, +best}, _} = r
  +n = Same.count(xs)
  reset(U32.is_lt(id, cap), xs, best, old, spare, prior, prior_best, d, init, hd, os, ss, U32.from_nat(n), {==},
    Reset.count.fit(n, lim, eq, fit), lim, eq, fit)

def active(-ar: R.Ar, +st: R.Vm, -a: Array<U32>, +prog: R.Trie<R.Inst>, +any: Bool,
    observed: {R.ar.vm(ar) == (ar, st) : R.Ar & R.Vm}) ->
    {R.qa.end(R.ar.vm(ar), a, prog, any) == R.qa.end.vm(st, a, prog, any) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  %Equal.sym(R.Ar & R.Vm, R.ar.vm(ar), (ar, st), observed) : {R.qa.end(_, a, prog, any) == R.qa.end.vm(st, a, prog, any) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}
  {==}

def known(xs: List<&2, R.Th>, best: Maybe<&2, List<&2, Maybe<&2, U32>>>, -ar: R.Ar, -a: Array<U32>,
    +prog: R.Trie<R.Inst>, +any: Bool, observed: {R.ar.vm(ar) == (ar, R.Vm{xs, best}) : R.Ar & R.Vm}) ->
    {R.qa.end.status(Reset.status(ar, xs, best), a, prog, any) == R.qa.end.vm(R.Vm{xs, best}, a, prog, any) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  match xs best:
    case Nil{} None{}:
      active(ar, R.Vm{Nil{}, None{}}, a, prog, any, observed)
    case Nil{} Some{_}:
      {==}
    case Con{h, t} b:
      active(ar, R.Vm{h <> t, b}, a, prog, any, observed)

def eof(st: R.Vm, -ar: R.Ar, -q: R.Qst, -a: Array<U32>, +prog: R.Trie<R.Inst>, +any: Bool,
    +min: Nat, ready: loaded(st, ar, q, min)) ->
    {R.qa.end.status(q, a, prog, any) == R.qa.end.vm(st, a, prog, any) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  R.Vm{+xs, +best} = st
  (exact, cert) = ready
  %Equal.sym(R.Qst, q, Reset.status(ar, xs, best), exact) :
    {R.qa.end.status(_, a, prog, any) == R.qa.end.vm(R.Vm{xs, best}, a, prog, any) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}
  known(xs, best, ar, a, prog, any, Reset.readback(ar, xs, best, min, cert))
