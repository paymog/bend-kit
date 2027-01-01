import Base
import ./regex.bend as R
import ./closure-budget-proof.bend as Budget
import ./trie-from-proof.bend as Trie
import ./lead-scan-proof.bend as Range
import ./closure-coverage-proof.bend as C
import ./emit-width-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def unit(x: Maybe<&2, Bool>) -> Maybe<&2, Unit>:
  match x:
    case Some{True{}}:
      Some{Unit{}}
    case _:
      None{}

def erase(t: R.Trie<Bool>) -> R.Trie<Unit>:
  match t:
    case R.TTip{}:
      R.TTip{}
    case R.TNode{v, lo, hi}:
      R.TNode{unit(v), erase(lo), erase(hi)}

def lookup(t: R.Trie<Bool>, here: Bool, left: Bool, +key: U32) ->
    {R.trie.get(Unit, erase(t), here, left, key) == unit(R.trie.get(Bool, t, here, left, key)) : Maybe<&2, Unit>}:
  match t here left:
    case R.TTip{} _ _:
      {==}
    case R.TNode{_, _, _} True{} _:
      {==}
    case R.TNode{_, lo, _} False{} True{}:
      +n = U32.shr(key)
      lookup(lo, U32.is_eq(n, 1), U32.is_even(n), n)
    case R.TNode{_, _, hi} False{} False{}:
      +n = U32.shr(key)
      lookup(hi, U32.is_eq(n, 1), U32.is_even(n), n)

def bool.value(b: Bool) -> {Maybe.is_some(&2, Unit, unit(Some{b})) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def vector(~E: Data, ~bit: @+env:E -> @+p:U32 -> Bool, n: Nat, +i: Nat, +env: E) -> List<&2, Bool>:
  match n:
    case 0n:
      Nil{}
    case 1n+k:
      bit(env, U32.from_nat(i)) <> vector(E, bit, k, 1n+i, env)

def size(~E: Data, ~bit: @+env:E -> @+p:U32 -> Bool, n: Nat, +i: Nat, +env: E) ->
    {List.length(&2, Bool, vector(E, bit, n, i, env)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Bool, vector(E, bit, k, 1n+i, env)), k, size(E, bit, k, 1n+i, env))

def entry(~E: Data, ~bit: @+env:E -> @+p:U32 -> Bool, n: Nat, at: Nat, +i: Nat, +env: E, inrange: N.lt(at, n)) ->
    {List.get(&2, Bool, vector(E, bit, n, i, env), at) == Some{bit(env, U32.from_nat(Nat.add(at, i)))} : Maybe<&2, Bool>}:
  match n at:
    case 0n +at:
      Empty.absurd({None{} == Some{bit(env, U32.from_nat(Nat.add(at, i)))} : Maybe<&2, Bool>},
        Budget.impossible(Equal.trans(Bool, True{}, Nat.is_lt(at, 0n), False{}, Equal.sym(Bool, Nat.is_lt(at, 0n), True{}, inrange), Range.below.zero(at))))
    case 1n+_ 0n:
      {==}
    case 1n+ +k 1n+ +j:
      %N.add_succ(j, i) :
        {List.get(&2, Bool, vector(E, bit, k, 1n+i, env), j) == Some{bit(env, U32.from_nat(_))} : Maybe<&2, Bool>}
      entry(E, bit, k, j, 1n+i, env, N.lt_of_succ_lt_succ(j, k, inrange))

def make(~E: Data, ~bit: @+env:E -> @+p:U32 -> Bool, n: Nat, env: E) -> R.Trie<Unit>:
  erase(R.trie.from(Bool, vector(E, bit, n, 0n, env), 0, R.TTip{}))

def found(~E: Data, ~bit: @+env:E -> @+p:U32 -> Bool, +xs: List<&2, R.Inst>, +env: E, +p: U32, code: C.Bounded<xs>, +inside: N.lt(U32.to_nat(p), W.length(xs))) ->
    {Budget.marked(make(E, bit, W.length(xs), env), p) == bit(env, p) : Bool}:
  +n = W.length(xs)
  +list = vector(E, bit, n, 0n, env)
  +trie = R.trie.from(Bool, list, 0, R.TTip{})
  +k = (p + 1 : U32)
  +insertion = R.trie.at(Bool, trie, p)
  +index = U32.to_nat(p)
  +get = List.get(&2, Bool, list, index)
  +fits : N.le(List.length(&2, Bool, list), n) = (%Equal.sym(Nat, List.length(&2, Bool, list), n, size(E, bit, n, 0n, env)) : N.le(_, n); N.le_refl(n))
  +value : {get == Some{bit(env, p)} : Maybe<&2, Bool>} = (
    %Equal.trans(U32, U32.from_nat(Nat.add(index, 0n)), U32.from_nat(index), p,
      Equal.cong(Nat, U32, U32.from_nat, Nat.add(index, 0n), index, N.add_zero(index)), L.u32_from_to_nat(p)) :
      {get == Some{bit(env, _)} : Maybe<&2, Bool>}
    entry(E, bit, n, index, 0n, env, inside))
  %Equal.sym(Maybe<&2, Unit>, R.trie.at(Unit, erase(trie), p), unit(insertion), lookup(trie, U32.is_eq(k, 1), U32.is_even(k), k)) :
    {Maybe.is_some(&2, Unit, _) == bit(env, p) : Bool}
  %Equal.sym(Maybe<&2, Bool>, insertion, get, Trie.from(Bool, list, p, n, C.bounded.high(xs, code), fits, inside)) :
    {Maybe.is_some(&2, Unit, unit(_)) == bit(env, p) : Bool}
  %Equal.sym(Maybe<&2, Bool>, get, Some{bit(env, p)}, value) : {Maybe.is_some(&2, Unit, unit(_)) == bit(env, p) : Bool}
  bool.value(bit(env, p))
