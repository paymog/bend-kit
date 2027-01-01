import Base
import ./regex.bend as R
import ./capture-shape-proof.bend as Shape
import ./capture-saves-proof.bend as Save
import bend-mathlib@0.8.0.0/nat.bend as N

type Env is Data:
  Env{sources: List<&2, R.Th>, init: List<&2, Maybe<&2, U32>>, pos: U32}

def caps(+env: Env, xs: List<&2, Maybe<&2, U32>>) -> List<&2, Maybe<&2, U32>>:
  Env{ths, init, pos} = env
  Shape.caps.put(xs, ths, init, pos)

def thread(+env: Env, h: R.Th) -> R.Th:
  R.Th{pc, old} = h
  R.Th{pc, caps(env, old)}

def threads(+env: Env, xs: List<&2, R.Th>) -> List<&2, R.Th>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      thread(env, h) <> threads(env, t)

def state(+env: Env, cl: R.Cl) -> R.Cl:
  R.Cl{stack, seen, out} = cl
  R.Cl{threads(env, stack), seen, threads(env, out)}

def position(env: Env) -> U32:
  Env{_, _, pos} = env
  pos

def replay(+env: Env, xs: List<&2, R.Th>) -> List<&2, R.Th>:
  Env{ths, init, pos} = env
  R.replay(R.sym.outs(xs), ths, init, pos)

def replay.agrees(+env: Env, xs: List<&2, R.Th>) -> {replay(env, xs) == threads(env, xs) : List<&2, R.Th>}:
  match env xs:
    case Env{_, _, _} Nil{}:
      {==}
    case Env{+ths, +init, +pos} Con{R.Th{+pc, +cs}, +t}:
      +e = {Env{ths, init, pos} : Env}
      Equal.cong(List<&2, R.Th>, List<&2, R.Th>, rest => R.Th{pc, caps(e, cs)} <> rest,
        replay(e, t), threads(e, t), replay.agrees(e, t))

def Ready(+slots: Nat, xs: List<&2, R.Th>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{R.Th{_, cs}, t}:
      +Sigma<Shape.Ready(slots, cs), _ => Ready(slots, t)>

def Fits(+slots: Nat, inst: Maybe<&2, R.Inst>) -> Data:
  match inst:
    case Some{R.ISave{k}}:
      N.lt(U32.to_nat(k), slots)
    case _:
      Unit

def Code(+slots: Nat, prog: R.Trie<R.Inst>) -> Data:
  match prog:
    case R.TTip{}:
      Unit
    case R.TNode{here, lo, hi}:
      +Sigma<Fits(slots, here), _ => +Sigma<Code(slots, lo), _ => Code(slots, hi)>>

def code.get(+slots: Nat, prog: R.Trie<R.Inst>, here: Bool, left: Bool, +n: U32, code: Code(slots, prog)) ->
    Fits(slots, R.trie.get(R.Inst, prog, here, left, n)):
  match prog:
    case R.TTip{}:
      Unit{}
    case R.TNode{_, +lo, +hi}:
      match here:
        case True{}:
          (data, _) = code
          data
        case False{}:
          match left:
            case True{}:
              (_, (valid, _)) = code
              +m = U32.shr(n)
              code.get(slots, lo, U32.is_eq(m, 1), U32.is_even(m), m, valid)
            case False{}:
              (_, (_, valid)) = code
              +m = U32.shr(n)
              code.get(slots, hi, U32.is_eq(m, 1), U32.is_even(m), m, valid)

def code.at(+slots: Nat, +prog: R.Trie<R.Inst>, +pc: U32, code: Code(slots, prog)) -> Fits(slots, R.trie.at(R.Inst, prog, pc)):
  +n = (pc + 1 : U32)
  code.get(slots, prog, U32.is_eq(n, 1), U32.is_even(n), n, code)

def Valid(+slots: Nat, cl: R.Cl) -> Data:
  R.Cl{stack, _, out} = cl
  +Sigma<Ready(slots, stack), _ => Ready(slots, out)>

def reverse(+env: Env, xs: List<&2, R.Th>, +acc: List<&2, R.Th>) ->
    {threads(env, List.reverse.go(&2, R.Th, xs, acc)) == List.reverse.go(&2, R.Th, threads(env, xs), threads(env, acc)) : List<&2, R.Th>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      reverse(env, t, h <> acc)

def assertion(ok: Bool, +env: Env, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>) ->
    {state(env, R.close.assert(ok, pc, cs, stack, seen, out)) ==
      R.close.assert(ok, pc, caps(env, cs), threads(env, stack), seen, threads(env, out)) : R.Cl}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def assertion.valid(ok: Bool, +slots: Nat, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>,
    cap: Shape.Ready(slots, cs), rest: Ready(slots, stack), ready: Ready(slots, out)) ->
    Valid(slots, R.close.assert(ok, pc, cs, stack, seen, out)):
  match ok:
    case True{}:
      ((cap, rest), ready)
    case False{}:
      (rest, ready)

def instruction(+i: Maybe<&2, R.Inst>, +env: Env, +slots: Nat, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>,
    +out: List<&2, R.Th>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, valid: Shape.Ready(slots, cs), fit: Fits(slots, i)) ->
    {state(env, R.close.inst(i, pc, cs, stack, seen, out, 0, prev, next)) ==
      R.close.inst(i, pc, caps(env, cs), threads(env, stack), seen, threads(env, out), position(env), prev, next) : R.Cl}:
  match i:
    case Some{R.ISave{+k}}:
      Env{+ths, +init, +pos} = env
      +e = {Env{ths, init, pos} : Env}
      +q = (pc + 1 : U32)
      +j = U32.to_nat(k)
      Equal.cong(List<&2, Maybe<&2, U32>>, R.Cl, cap => R.Cl{R.Th{q, cap} <> threads(e, stack), seen, threads(e, out)},
        Shape.caps.put(Save.mark(cs, j), ths, init, pos), Save.save(caps(e, cs), j, pos), Shape.restore(slots, cs, k, ths, init, pos, valid, fit))
    case Some{R.IAssert{k}}:
      assertion(R.assert.ok(k, prev, next), env, pc, cs, stack, seen, out)
    case Some{R.IJmp{_}}:
      {==}
    case Some{R.ISplit{_, _}}:
      {==}
    case Some{R.ISet{_, _}}:
      {==}
    case Some{R.IMatch{}}:
      {==}
    case None{}:
      {==}

def instruction.valid(+i: Maybe<&2, R.Inst>, +slots: Nat, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>,
    +out: List<&2, R.Th>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +valid: Shape.Ready(slots, cs), rest: Ready(slots, stack), ready: Ready(slots, out), fit: Fits(slots, i)) ->
    Valid(slots, R.close.inst(i, pc, cs, stack, seen, out, 0, prev, next)):
  match i:
    case Some{R.ISave{k}}:
      ((Shape.mark.ready(slots, cs, U32.to_nat(k), valid, fit), rest), ready)
    case Some{R.IAssert{k}}:
      assertion.valid(R.assert.ok(k, prev, next), slots, pc, cs, stack, seen, out, valid, rest, ready)
    case Some{R.IJmp{_}}:
      ((valid, rest), ready)
    case Some{R.ISplit{_, _}}:
      ((valid, (valid, rest)), ready)
    case Some{R.ISet{_, _}}:
      (rest, (valid, ready))
    case Some{R.IMatch{}}:
      (rest, (valid, ready))
    case None{}:
      (rest, ready)

def seen(hit: Bool, +env: Env, +slots: Nat, +prog: R.Trie<R.Inst>, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>,
    +past: R.Trie<Unit>, +out: List<&2, R.Th>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    code: Code(slots, prog), ready: Shape.Ready(slots, cs)) ->
    {state(env, R.close.seen(hit, prog, pc, cs, stack, past, out, 0, prev, next)) ==
      R.close.seen(hit, prog, pc, caps(env, cs), threads(env, stack), past, threads(env, out), position(env), prev, next) : R.Cl}:
  match hit:
    case True{}:
      {==}
    case False{}:
      instruction(R.trie.at(R.Inst, prog, pc), env, slots, pc, cs, stack, R.trie.set(Unit, past, pc, Unit{}), out, prev, next, ready, code.at(slots, prog, pc, code))

def seen.valid(hit: Bool, +slots: Nat, +prog: R.Trie<R.Inst>, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>,
    +past: R.Trie<Unit>, +out: List<&2, R.Th>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    code: Code(slots, prog), head: Shape.Ready(slots, cs), rest: Ready(slots, stack), ready: Ready(slots, out)) ->
    Valid(slots, R.close.seen(hit, prog, pc, cs, stack, past, out, 0, prev, next)):
  match hit:
    case True{}:
      (rest, ready)
    case False{}:
      instruction.valid(R.trie.at(R.Inst, prog, pc), slots, pc, cs, stack, R.trie.set(Unit, past, pc, Unit{}), out, prev, next, head, rest, ready,
        code.at(slots, prog, pc, code))

# The real priority-ordered closure, with one symbolic position, replays
# to the same ordered threads and captures as closing at the real position.
def close(fuel: Nat, +env: Env, +slots: Nat, +prog: R.Trie<R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, cl: R.Cl,
    +code: Code(slots, prog), valid: Valid(slots, cl)) ->
    {threads(env, R.close(fuel, prog, 0, prev, next, cl)) == R.close(fuel, prog, position(env), prev, next, state(env, cl)) : List<&2, R.Th>}:
  match fuel cl:
    case 0n R.Cl{_, _, out}:
      reverse(env, out, Nil{})
    case 1n+_ R.Cl{Nil{}, _, out}:
      reverse(env, out, Nil{})
    case 1n+ +f R.Cl{Con{R.Th{+pc, +cs}, +tail}, +past, +out}:
      ((+head, rest), ready) = valid
      +hit = Maybe.is_some(&2, Unit, R.trie.at(Unit, past, pc))
      +st = R.close.seen(hit, prog, pc, cs, tail, past, out, 0, prev, next)
      %seen(hit, env, slots, prog, pc, cs, tail, past, out, prev, next, code, head) :
        {threads(env, R.close(f, prog, 0, prev, next, st)) == R.close(f, prog, position(env), prev, next, _) : List<&2, R.Th>}
      close(f, env, slots, prog, prev, next, st, code, seen.valid(hit, slots, prog, pc, cs, tail, past, out, prev, next, code, head, rest, ready))

def symbolic(xs: List<&2, R.Th>, +slots: Nat, +i: U32) -> Ready(slots, R.sym.ths(xs, slots, i)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{R.Th{_, _}, t}:
      (Shape.fresh(slots, i), symbolic(t, slots, (i + 1 : U32)))

def replay.close(+fuel: Nat, +env: Env, +slots: Nat, +prog: R.Trie<R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +cl: R.Cl,
    code: Code(slots, prog), valid: Valid(slots, cl)) ->
    {replay(env, R.close(fuel, prog, 0, prev, next, cl)) == R.close(fuel, prog, position(env), prev, next, state(env, cl)) : List<&2, R.Th>}:
  +out = R.close(fuel, prog, 0, prev, next, cl)
  Equal.trans(List<&2, R.Th>, replay(env, out), threads(env, out),
    R.close(fuel, prog, position(env), prev, next, state(env, cl)), replay.agrees(env, out), close(fuel, env, slots, prog, prev, next, cl, code, valid))
