import Base
import ./regex.bend as R
import ../bytes/append-proof.bend as Bytes
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

# The array probe observes one packed byte, or stops at the end.
def test(+t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc) -> Bool:
  Bool.pick(Bool, U32.is_lt(i, len), R.asc.has(Bytes.peek(t, i), m), True{})

def probe.if(ok: Bool, +t: T.Tree<U32>, +i: U32, +m: R.Asc) ->
    {R.probe.if(ok, T.reify(U32, t), i, m) ==
      (T.reify(U32, t), Bool.pick(Bool, ok, R.asc.has(Bytes.peek(t, i), m), True{})) : Array<U32> & Bool}:
  match ok:
    case True{}:
      %Equal.sym(Array<U32> & U32, R.pk.if(True{}, T.reify(U32, t), i), (T.reify(U32, t), Bytes.peek(t, i)), Hub.peek(t, i)) :
        {R.probe.of(m, _) == (T.reify(U32, t), R.asc.has(Bytes.peek(t, i), m)) : Array<U32> & Bool}
      {==}
    case False{}:
      {==}

def probe(+t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc) ->
    {R.probe(T.reify(U32, t), len, i, m) == (T.reify(U32, t), test(t, len, i, m)) : Array<U32> & Bool}:
  probe.if(U32.is_lt(i, len), t, i, m)

# A certificate names the exact number of missed byte positions. The loop
# may stop at a passing byte or on exhaustion, but never crosses a passing byte.
def Missed(n: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+f:
      {test(t, len, i, m) == False{} : Bool} & Missed(f, t, len, (i + 1 : U32), m)

def Finished(exhausted: Bool, +used: Nat, +n: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc) -> Type:
  match exhausted:
    case True{}:
      {used == n : Nat}
    case False{}:
      {test(t, len, Bytes.advance(used, i), m) == True{} : Bool}

def lift.stop(+exhausted: Bool, +used: Nat, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc,
    done: Finished(exhausted, used, f, t, len, (i + 1 : U32), m)) ->
    Finished(exhausted, 1n+used, 1n+f, t, len, i, m):
  match exhausted:
    case True{}:
      Equal.cong(Nat, Nat, x => 1n+x, used, f, done)
    case False{}:
      done

def Exact(+n: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc, -r: Array<U32> & U32) -> Type:
  &used: Nat -> N.le(used, n) & Missed(used, t, len, i, m) &
    (&exhausted: Bool -> Finished(exhausted, used, n, t, len, i, m)) &
    {r == (T.reify(U32, t), Bytes.advance(used, i)) : Array<U32> & U32}

def lift(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc, -r: Array<U32> & U32,
    miss: {test(t, len, i, m) == False{} : Bool}, prev: Exact(f, t, len, (i + 1 : U32), m, r)) ->
    Exact(1n+f, t, len, i, m, r):
  (+used, (bound, (missed, ((+exhausted, stop), result)))) = prev
  (1n+used, (bound, ((miss, missed), ((exhausted, lift.stop(exhausted, used, f, t, len, i, m, stop)), result))))

def skip(n: Nat, hit: Bool, +t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc,
    seen: {test(t, len, i, m) == hit : Bool}) ->
    Exact(n, t, len, i, m, R.skip(n, (T.reify(U32, t), hit), len, i, m)):
  match n hit:
    case 0n _:
      (0n, ({==}, (Unit{}, ((True{}, {==}), {==}))))
    case 1n+f True{}:
      (0n, (N.zero_le(1n+f), (Unit{}, ((False{}, seen), {==}))))
    case 1n+ +f False{}:
      +j = (i + 1 : U32)
      +next = test(t, len, j, m)
      %Equal.sym(Array<U32> & Bool, R.probe(T.reify(U32, t), len, j, m), (T.reify(U32, t), next), probe(t, len, j, m)) :
        Exact(1n+f, t, len, i, m, R.skip(f, _, len, j, m))
      lift(f, t, len, i, m, R.skip(f, (T.reify(U32, t), next), len, j, m), seen, skip(f, next, t, len, j, m, {==}))

def from(+t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc) ->
    Exact(U32.to_nat((len - i : U32)), t, len, i, m, R.skip.from(T.reify(U32, t), len, i, m)):
  +fuel = U32.to_nat((len - i : U32))
  +hit = test(t, len, i, m)
  %Equal.sym(Array<U32> & Bool, R.probe(T.reify(U32, t), len, i, m), (T.reify(U32, t), hit), probe(t, len, i, m)) :
    Exact(fuel, t, len, i, m, R.skip(fuel, _, len, i, m))
  skip(fuel, hit, t, len, i, m, {==})

def missed.at(+j: Nat, +n: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc,
    within: N.lt(j, n), misses: Missed(n, t, len, i, m)) ->
    {test(t, len, Bytes.advance(j, i), m) == False{} : Bool}:
  match j n:
    case _ 0n:
      Empty.absurd({test(t, len, Bytes.advance(j, i), m) == False{} : Bool}, N.lt_zero(j)(within))
    case 0n 1n+f:
      (first, _) = misses
      first
    case 1n+d 1n+f:
      (_, rest) = misses
      missed.at(d, f, t, len, (i + 1 : U32), m, within, rest)

def fuel.end(+i: U32, +len: U32, +in: N.le(U32.to_nat(i), U32.to_nat(len))) ->
    {Nat.add(U32.to_nat((len - i : U32)), U32.to_nat(i)) == U32.to_nat(len) : Nat}:
  %Equal.sym(Nat, U32.to_nat((len - i : U32)), Nat.sub(U32.to_nat(len), U32.to_nat(i)), L.u32_sub_nat(len, i, in)) :
    {Nat.add(_, U32.to_nat(i)) == U32.to_nat(len) : Nat}
  N.sub_add_cancel(U32.to_nat(len), U32.to_nat(i), in)

def stop.end(+used: Nat, +n: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc, +end: {Bytes.advance(n, i) == len : U32},
    exhausted: Bool, stop: Finished(exhausted, used, n, t, len, i, m)) ->
    {test(t, len, Bytes.advance(used, i), m) == True{} : Bool}:
  match exhausted:
    case False{}:
      stop
    case True{}:
      %Equal.sym(Nat, used, n, stop) : {test(t, len, Bytes.advance(_, i), m) == True{} : Bool}
      %Equal.sym(U32, Bytes.advance(n, i), len, end) : {test(t, len, _, m) == True{} : Bool}
      %Equal.sym(Bool, U32.is_lt(len, len), False{}, Word.not.lt(len, len, Word.u32.le(len, len, N.le_refl(U32.to_nat(len))))) :
        {Bool.pick(Bool, _, R.asc.has(Bytes.peek(t, len), m), True{}) == True{} : Bool}
      {==}

def Bounded(+t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc, -r: Array<U32> & U32) -> Type:
  &used: Nat -> N.le(Nat.add(used, U32.to_nat(i)), U32.to_nat(len)) &
    Missed(used, t, len, i, m) & {test(t, len, Bytes.advance(used, i), m) == True{} : Bool} &
    {r == (T.reify(U32, t), Bytes.advance(used, i)) : Array<U32> & U32}

def advance.end(+n: Nat, +i: U32, +len: U32, +cap: Nat, cap_le: N.le(cap, L.pow2(32n)),
    len_lt: N.lt(U32.to_nat(len), cap), +sum: {Nat.add(n, U32.to_nat(i)) == U32.to_nat(len) : Nat}) ->
    {Bytes.advance(n, i) == len : U32}:
  +sum_rev = Equal.sym(Nat, Nat.add(n, U32.to_nat(i)), U32.to_nat(len), sum)
  +fit : N.lt(Nat.add(n, U32.to_nat(i)), cap) = (%sum_rev : N.lt(_, cap); len_lt)
  Equal.sym(U32, len, Bytes.advance(n, i), Bytes.advance_equal(len, i, n, cap, sum_rev, fit, cap_le))

def bounded.exact(+t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc, +n: Nat,
    +sum: {Nat.add(n, U32.to_nat(i)) == U32.to_nat(len) : Nat}, end: {Bytes.advance(n, i) == len : U32},
    -r: Array<U32> & U32, exact: Exact(n, t, len, i, m, r)) ->
    Bounded(t, len, i, m, r):
  (+used, (bound, (misses, ((+exhausted, stop), result)))) = exact
  +pos = U32.to_nat(i)
  +within : N.le(Nat.add(used, pos), U32.to_nat(len)) = (%sum : N.le(Nat.add(used, pos), _); N.add_le_add_right(used, n, pos, bound))
  (used, (within, (misses, (stop.end(used, n, t, len, i, m, end, exhausted, stop), result))))

# Production fuel reaches len without wrap; the returned position really passes.
def bounded(+t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc, in: N.le(U32.to_nat(i), U32.to_nat(len))) ->
    Bounded(t, len, i, m, R.skip.from(T.reify(U32, t), len, i, m)):
  +n = U32.to_nat((len - i : U32))
  +sum = fuel.end(i, len, in)
  bounded.exact(t, len, i, m, n, sum, advance.end(n, i, len, L.pow2(32n), N.le_refl(L.pow2(32n)), L.u32_to_nat_lt(len), sum),
    R.skip.from(T.reify(U32, t), len, i, m), from(t, len, i, m))
