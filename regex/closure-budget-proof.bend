import Base
import ./regex.bend as R
import ./trie-from-proof.bend as Trie
import ./lead-scan-proof.bend as Range
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

# Each newly visited instruction can add at most two pending threads.
# Count the unvisited keys in the compiled program's finite index range.
def bump(flag: Bool, k: Nat) -> Nat:
  match flag:
    case False{}:
      k
    case True{}:
      1n+k

def marked(seen: R.Trie<Unit>, i: U32) -> Bool:
  Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, i))

def free(n: Nat, +seen: R.Trie<Unit>) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+ +f:
      bump(Bool.not(marked(seen, U32.from_nat(f))), free(f, seen))

def initial(n: Nat) -> {free(n, R.TTip{}) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+f:
      Equal.cong(Nat, Nat, k => 1n+k, free(f, R.TTip{}), f, initial(f))

def eq.swap(+a: Nat, +b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+x 1n+y:
      eq.swap(x, y)

def not.both(n: Nat, +k: Nat) -> {Bool.and(Nat.is_eq(n, k), Nat.is_lt(k, n)) == False{} : Bool}:
  match n k:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+a 1n+b:
      not.both(a, b)

def mark.pick(flag: Bool, +i: Maybe<&2, Unit>) ->
    {Maybe.is_some(&2, Unit, Bool.pick(Maybe<&2, Unit>, flag, Some{Unit{}}, i)) == Bool.or(flag, Maybe.is_some(&2, Unit, i)) : Bool}:
  match flag:
    case True{}:
      {==}
    case False{}:
      {==}

def mark.bounded(+seen: R.Trie<Unit>, +k: U32, +q: U32, +same: Bool, +limit: Nat,
    kfit: N.lt(U32.to_nat(k), limit), qfit: N.lt(U32.to_nat(q), limit), high: N.le(limit, U32.to_nat(4294967295)),
    eq: {U32.is_eq(k, q) == same : Bool}) ->
    {marked(R.trie.set(Unit, seen, k, Unit{}), q) == Bool.or(same, marked(seen, q)) : Bool}:
  %Equal.sym(Maybe<&2, Unit>, R.trie.at(Unit, R.trie.set(Unit, seen, k, Unit{}), q),
    Bool.pick(Maybe<&2, Unit>, same, Some{Unit{}}, R.trie.at(Unit, seen, q)),
    Trie.changed(Unit, seen, k, q, Unit{}, limit, kfit, qfit, high, same, eq)) :
    {Maybe.is_some(&2, Unit, _) == Bool.or(same, marked(seen, q)) : Bool}
  mark.pick(same, R.trie.at(Unit, seen, q))

def mark(+seen: R.Trie<Unit>, +k: U32, +q: U32, +same: Bool,
    kfit: N.lt(U32.to_nat(k), 32n), qfit: N.lt(U32.to_nat(q), 32n), eq: {U32.is_eq(k, q) == same : Bool}) ->
    {marked(R.trie.set(Unit, seen, k, Unit{}), q) == Bool.or(same, marked(seen, q)) : Bool}:
  mark.bounded(seen, k, q, same, 32n, kfit, qfit, {==}, eq)

def mark.fresh(flag: Bool, +seen: R.Trie<Unit>, +k: U32, +q: U32,
    same: {Nat.is_eq(U32.to_nat(q), U32.to_nat(k)) == flag : Bool}, unset: {marked(seen, k) == False{} : Bool}) ->
    {Bool.and(flag, marked(seen, q)) == False{} : Bool}:
  match flag:
    case False{}:
      {==}
    case True{}:
      +eq = L.u32_to_nat_inj(q, k, N.eq_of_is_eq(U32.to_nat(q), U32.to_nat(k), same))
      %Equal.sym(U32, q, k, eq) : {marked(seen, _) == False{} : Bool}
      unset

def impossible(eq: {True{} == False{} : Bool}) -> Empty:
  B.false_ne_true()(Equal.sym(Bool, True{}, False{}, eq))

def round(+same: Bool, +inside: Bool, +was: Bool, +old: Nat, +new: Nat,
    disjoint: {Bool.and(same, inside) == False{} : Bool}, fresh: {Bool.and(same, was) == False{} : Bool},
    rest: {old == bump(inside, new) : Nat}) ->
    {bump(Bool.not(was), old) == bump(Bool.or(same, inside), bump(Bool.not(Bool.or(same, was)), new)) : Nat}:
  match same inside was:
    case False{} False{} False{}:
      Equal.cong(Nat, Nat, x => 1n+x, old, new, rest)
    case False{} False{} True{}:
      rest
    case False{} True{} False{}:
      Equal.cong(Nat, Nat, x => 1n+x, old, 1n+new, rest)
    case False{} True{} True{}:
      rest
    case True{} False{} False{}:
      Equal.cong(Nat, Nat, x => 1n+x, old, new, rest)
    case True{} True{} +w:
      Empty.absurd({bump(Bool.not(w), old) == 1n+new : Nat}, impossible(disjoint))
    case True{} False{} True{}:
      Empty.absurd({old == 1n+new : Nat}, impossible(fresh))

def visit.bounded(n: Nat, +seen: R.Trie<Unit>, +k: U32, +limit: Nat, +fit: N.le(n, limit), +kfit: N.lt(U32.to_nat(k), limit),
    +high: N.le(limit, U32.to_nat(4294967295)),
    +unset: {marked(seen, k) == False{} : Bool}) ->
    {free(n, seen) == bump(Nat.is_lt(U32.to_nat(k), n), free(n, R.trie.set(Unit, seen, k, Unit{}))) : Nat}:
  match n:
    case 0n:
      %Equal.sym(Bool, Nat.is_lt(U32.to_nat(k), 0n), False{}, Range.below.zero(U32.to_nat(k))) : {0n == bump(_, 0n) : Nat}
      {==}
    case 1n+ +f:
      +q = U32.from_nat(f)
      +kpos = U32.to_nat(k)
      +qfit = N.lt_of_lt_of_le(f, 1n+f, limit, N.lt_succ_self(f), fit)
      +qpos = L.u32_to_from_nat(f, N.lt_trans(f, limit, L.pow2(32n), qfit, Trie.room(limit, high)))
      +same = Nat.is_eq(f, kpos)
      +was = marked(seen, q)
      +inside = Nat.is_lt(kpos, f)
      +updated = R.trie.set(Unit, seen, k, Unit{})
      +different : {U32.is_eq(k, q) == same : Bool} =
        (%Equal.sym(Bool, U32.is_eq(k, q), Nat.is_eq(kpos, U32.to_nat(q)), L.u32_is_eq_nat(k, q)) : {_ == same : Bool};
          %Equal.sym(Nat, U32.to_nat(q), f, qpos) : {Nat.is_eq(kpos, _) == same : Bool};
          eq.swap(kpos, f))
      +fresh : {Bool.and(same, was) == False{} : Bool} =
        mark.fresh(same, seen, k, q, Equal.cong(Nat, Bool, n => Nat.is_eq(n, kpos), U32.to_nat(q), f, qpos), unset)
      +bound : N.lt(U32.to_nat(q), limit) = (%Equal.sym(Nat, U32.to_nat(q), f, qpos) : N.lt(_, limit); qfit)
      %Equal.sym(Bool, Nat.is_lt(kpos, 1n+f), Bool.or(same, inside), Range.below.next(f, kpos)) :
        {free(1n+f, seen) == bump(_, free(1n+f, updated)) : Nat}
      %Equal.sym(Bool, marked(updated, q), Bool.or(same, was), mark.bounded(seen, k, q, same, limit, kfit, bound, high, different)) :
        {free(1n+f, seen) == bump(Bool.or(same, inside), bump(Bool.not(_), free(f, updated))) : Nat}
      round(same, inside, was, free(f, seen), free(f, updated), not.both(f, kpos), fresh,
        visit.bounded(f, seen, k, limit, N.le_trans(f, 1n+f, limit, N.le_of_lt(f, 1n+f, N.lt_succ_self(f)), fit), kfit, high, unset))

def visit(+n: Nat, +seen: R.Trie<Unit>, +k: U32, fit: N.le(n, 32n), kfit: N.lt(U32.to_nat(k), 32n),
    unset: {marked(seen, k) == False{} : Bool}) ->
    {free(n, seen) == bump(Nat.is_lt(U32.to_nat(k), n), free(n, R.trie.set(Unit, seen, k, Unit{}))) : Nat}:
  visit.bounded(n, seen, k, 32n, fit, kfit, {==}, unset)
