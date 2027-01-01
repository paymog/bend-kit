import Base
import ./regex.bend as R
import ./closure-budget-proof.bend as Budget
import ./pike-closure-mask-proof.bend as Mask
import ./pike-proof-table.bend as T
import ./closure-coverage-proof.bend as C
import ./emit-width-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

type Marks is Data:
  Marks{mask: R.Trie<Unit>, a: R.Trie<Unit>, b: R.Trie<Unit>}

def Mark(+m: Marks, +p: U32) -> Data:
  Marks{+mask, a, b} = m
  {Bool.and(Budget.marked(mask, p), Budget.marked(a, p)) == Bool.and(Budget.marked(mask, p), Budget.marked(b, p)) : Bool}

def Table(n: Nat, mask: R.Trie<Unit>, a: R.Trie<Unit>, b: R.Trie<Unit>) -> Data:
  T.Table(Marks, Mark, n, Marks{mask, a, b})

def mark(flag: Bool, +mask: R.Trie<Unit>, +a: R.Trie<Unit>, +b: R.Trie<Unit>, +p: U32, check: {Budget.marked(mask, p) == flag : Bool},
    proof: {flag == True{} : Bool} -> {Budget.marked(a, p) == Budget.marked(b, p) : Bool}) -> Mark(Marks{mask, a, b}, p):
  match flag:
    case False{}:
      %Equal.sym(Bool, Budget.marked(mask, p), False{}, check) : {Bool.and(_, Budget.marked(a, p)) == Bool.and(_, Budget.marked(b, p)) : Bool}
      {==}
    case True{}:
      %Equal.sym(Bool, Budget.marked(mask, p), True{}, check) : {Bool.and(_, Budget.marked(a, p)) == Bool.and(_, Budget.marked(b, p)) : Bool}
      proof({==})

def equal(+n: Nat, +mask: R.Trie<Unit>, +a: R.Trie<Unit>, +b: R.Trie<Unit>, table: Table(n, mask, a, b)) -> Mask.Seen(n, mask, a, b):
  p => inside => kept => (
    %kept : {Bool.and(_, Budget.marked(a, p)) == Bool.and(_, Budget.marked(b, p)) : Bool}
    T.word(Marks, Mark, n, p, Marks{mask, a, b}, table, inside))

def flip(n: Nat, +mask: R.Trie<Unit>, +a: R.Trie<Unit>, +b: R.Trie<Unit>, table: Table(n, mask, a, b)) -> Table(n, mask, b, a):
  match n:
    case 0n:
      Unit{}
    case 1n+ +k:
      (head, tail) = table
      +p = U32.from_nat(k)
      (Equal.sym(Bool, Bool.and(Budget.marked(mask, p), Budget.marked(a, p)), Bool.and(Budget.marked(mask, p), Budget.marked(b, p)), head),
        flip(k, mask, a, b, tail))

def refl(n: Nat, +mask: R.Trie<Unit>, +a: R.Trie<Unit>) -> Table(n, mask, a, a):
  match n:
    case 0n:
      Unit{}
    case 1n+k:
      ({==}, refl(k, mask, a))

def WordAt(+xs: List<&2, R.Inst>, +k: Nat) -> Data:
  N.lt(U32.to_nat(U32.from_nat(k)), W.length(xs))

def word.at(+xs: List<&2, R.Inst>, code: C.Bounded<xs>, +k: Nat, +inside: N.lt(k, W.length(xs))) -> WordAt(xs, k):
  +n = W.length(xs)
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, L.u32_to_from_nat(k, N.lt_trans(k, n, L.pow2(32n), inside, C.bounded.room(xs, code)))) : N.lt(_, n)
  inside

def seen.skip(+xs: List<&2, R.Inst>, +mask: R.Trie<Unit>, +p: U32, +a: R.Trie<Unit>, +b: R.Trie<Unit>, +code: C.Bounded<xs>,
    live: N.lt(U32.to_nat(p), W.length(xs)), off: {Budget.marked(mask, p) == False{} : Bool}, same: Table(W.length(xs), mask, a, b)) ->
    Mask.Seen(W.length(xs), mask, R.trie.set(Unit, a, p, Unit{}), b):
  q => inside => kept => Equal.trans(Bool, Budget.marked(R.trie.set(Unit, a, p, Unit{}), q), Budget.marked(a, q), Budget.marked(b, q),
    Mask.skip.write(xs, mask, p, a, code, live, off)(q, inside, kept), equal(W.length(xs), mask, a, b, same)(q, inside, kept))

# The new seen state depends on whether just the left closure stepped, or both.
type Step is Data:
  Skip{}
  Sync{}

def written(step: Step, p: U32, b: R.Trie<Unit>) -> R.Trie<Unit>:
  match step:
    case Skip{}:
      b
    case Sync{}:
      R.trie.set(Unit, b, p, Unit{})

def ValidStep(step: Step, mask: R.Trie<Unit>, p: U32) -> Data:
  match step:
    case Skip{}:
      {Budget.marked(mask, p) == False{} : Bool}
    case Sync{}:
      Unit

def advance(step: Step, +xs: List<&2, R.Inst>, +mask: R.Trie<Unit>, +p: U32, +a: R.Trie<Unit>, +b: R.Trie<Unit>, code: C.Bounded<xs>,
    live: N.lt(U32.to_nat(p), W.length(xs)), how: ValidStep(step, mask, p), same: Table(W.length(xs), mask, a, b)) ->
    Mask.Seen(W.length(xs), mask, R.trie.set(Unit, a, p, Unit{}), written(step, p, b)):
  match step:
    case Skip{}:
      seen.skip(xs, mask, p, a, b, code, live, how, same)
    case Sync{}:
      Mask.keep.write(xs, mask, p, a, b, code, live, equal(W.length(xs), mask, a, b, same))

type Update is Data:
  Update{arr: List<&2, R.Inst>, code: C.Bounded<arr>, how: Step, mask: R.Trie<Unit>, p: U32,
    a: R.Trie<Unit>, b: R.Trie<Unit>, live: N.lt(U32.to_nat(p), W.length(arr)), valid: ValidStep(how, mask, p), old: Table(W.length(arr), mask, a, b)}

def limit(e: Update) -> Nat:
  Update{arr, _, _, _, _, _, _, _, _, _} = e
  W.length(arr)

def after(e: Update) -> Marks:
  Update{_, _, how, mask, +p, a, b, _, _, _} = e
  Marks{mask, R.trie.set(Unit, a, p, Unit{}), written(how, p, b)}

def cell(+e: Update, +k: Nat, valid: N.lt(k, limit(e))) -> Mark(after(e), U32.from_nat(k)):
  Update{+xs, +code, +how, +mask, +p, +a, +b, live, form, same} = e
  +q = U32.from_nat(k)
  mark(Budget.marked(mask, q), mask, R.trie.set(Unit, a, p, Unit{}), written(how, p, b), q, {==},
    on => advance(how, xs, mask, p, a, b, code, live, form, same)(q, word.at(xs, code, k, valid), on))

def update(+xs: List<&2, R.Inst>, code: C.Bounded<xs>, +how: Step, +mask: R.Trie<Unit>, +p: U32, +a: R.Trie<Unit>, +b: R.Trie<Unit>,
    live: N.lt(U32.to_nat(p), W.length(xs)), valid: ValidStep(how, mask, p), old: Table(W.length(xs), mask, a, b)) ->
    Table(W.length(xs), mask, R.trie.set(Unit, a, p, Unit{}), written(how, p, b)):
  +n = W.length(xs)
  T.make(Update, Marks, Mark, after, limit, cell, n, Update{xs, code, how, mask, p, a, b, live, valid, old}, N.le_refl(n))
