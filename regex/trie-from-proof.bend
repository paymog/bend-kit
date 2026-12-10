import Base
import ./regex.bend as R
import ./trie-lookup-proof.bend as Lookup
import ./bit-step-proof.bend as Rows
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

# Bit rows are built only for programs with at most 32 instruction slots.
def key(+k: U32, small: N.lt(U32.to_nat(k), 32n)) -> Lookup.BelowTop(k):
  eq => N.lt_irrefl(32n)(N.lt_trans(32n, U32.to_nat(4294967295), 32n, {==},
    (%eq : N.lt(U32.to_nat(_), 32n); small)))

def next(+k: U32, small: N.lt(U32.to_nat(k), 32n)) -> {U32.to_nat((k + 1 : U32)) == 1n+U32.to_nat(k) : Nat}:
  Packed.add_one_nat(k, N.lt_of_le_of_lt(1n+U32.to_nat(k), 32n, L.pow2(32n), N.succ_le_of_lt(U32.to_nat(k), 32n, small), {==}))

def distinct(flag: Bool, +a: U32, +b: U32, eq: {U32.is_eq(a, b) == flag : Bool}, different: {a != b : U32}) -> {flag == False{} : Bool}:
  match flag:
    case False{}:
      {==}
    case True{}:
      +same = N.eq_of_is_eq(U32.to_nat(a), U32.to_nat(b),
        Equal.trans(Bool, Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), U32.is_eq(a, b), True{},
          Equal.sym(Bool, U32.is_eq(a, b), Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), L.u32_is_eq_nat(a, b)), eq))
      Empty.absurd({True{} == False{} : Bool}, different(L.u32_to_nat_inj(a, b, same)))

def ordered(+a: U32, +b: U32, lt: N.lt(U32.to_nat(a), U32.to_nat(b))) -> {a != b : U32}:
  eq => N.lt_irrefl(U32.to_nat(a))((%Equal.sym(U32, a, b, eq) : N.lt(U32.to_nat(a), U32.to_nat(_)); lt))

def changed(-V: Data, +t: R.Trie<V>, +k: U32, +q: U32, +v: V, kfit: N.lt(U32.to_nat(k), 32n), qfit: N.lt(U32.to_nat(q), 32n),
    +flag: Bool, eq: {U32.is_eq(k, q) == flag : Bool}) ->
    {R.trie.at(V, R.trie.set(V, t, k, v), q) == Bool.pick(Maybe<&2, V>, flag, Some{v}, R.trie.at(V, t, q)) : Maybe<&2, V>}:
  %eq :
    {R.trie.at(V, R.trie.set(V, t, k, v), q) == Bool.pick(Maybe<&2, V>, _, Some{v}, R.trie.at(V, t, q)) : Maybe<&2, V>}
  Lookup.lookup.set(V, t, k, q, v, key(k, kfit), key(q, qfit))

def before(-V: Data, +xs: List<&2, V>, +k: U32, +q: U32, +t: R.Trie<V>,
    +fit: N.le(Nat.add(U32.to_nat(k), List.length(&2, V, xs)), 32n), +lo: N.lt(U32.to_nat(q), U32.to_nat(k))) ->
    {R.trie.at(V, R.trie.from(V, xs, k, t), q) == R.trie.at(V, t, q) : Maybe<&2, V>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +tail}:
      +len = List.length(&2, V, tail)
      +step = (k + 1 : U32)
      +small = Rows.pc.fit(k, len, fit)
      +advance : N.lt(U32.to_nat(q), U32.to_nat(step)) =
        (%Equal.sym(Nat, U32.to_nat(step), 1n+U32.to_nat(k), next(k, small)) : N.lt(U32.to_nat(q), _);
          N.lt_trans(U32.to_nat(q), U32.to_nat(k), 1n+U32.to_nat(k), lo, N.lt_succ_self(U32.to_nat(k))))
      +written = R.trie.set(V, t, k, h)
      +nk = distinct(U32.is_eq(k, q), k, q, {==}, eq => ordered(q, k, lo)(Equal.sym(U32, k, q, eq)))
      Equal.trans(Maybe<&2, V>, R.trie.at(V, R.trie.from(V, tail, step, written), q), R.trie.at(V, written, q), R.trie.at(V, t, q),
        before(V, tail, step, q, written, Rows.step.fit(k, len, fit), advance),
        changed(V, t, k, q, h, small, N.lt_trans(U32.to_nat(q), U32.to_nat(k), 32n, lo, small), False{}, nk))

def read(-V: Data, +xs: List<&2, V>, +i: Nat, +k: U32, +q: U32, +t: R.Trie<V>,
    +fit: N.le(Nat.add(U32.to_nat(k), List.length(&2, V, xs)), 32n), +qfit: N.lt(U32.to_nat(q), 32n),
    +at: {U32.to_nat(q) == Nat.add(U32.to_nat(k), i) : Nat}, missing: {R.trie.at(V, t, q) == None{} : Maybe<&2, V>}) ->
    {R.trie.at(V, R.trie.from(V, xs, k, t), q) == List.get(&2, V, xs, i) : Maybe<&2, V>}:
  match xs i:
    case Nil{} _:
      missing
    case Con{+h, +tail} 0n:
      +len = List.length(&2, V, tail)
      +small = Rows.pc.fit(k, len, fit)
      +step = (k + 1 : U32)
      +same = Equal.trans(Nat, U32.to_nat(q), Nat.add(U32.to_nat(k), 0n), U32.to_nat(k), at, N.add_zero(U32.to_nat(k)))
      +lo : N.lt(U32.to_nat(q), U32.to_nat(step)) =
        (%Equal.sym(Nat, U32.to_nat(q), U32.to_nat(k), same) : N.lt(_, U32.to_nat(step));
          %Equal.sym(Nat, U32.to_nat(step), 1n+U32.to_nat(k), next(k, small)) : N.lt(U32.to_nat(k), _);
          N.lt_succ_self(U32.to_nat(k)))
      +written = R.trie.set(V, t, k, h)
      +hit : {U32.is_eq(k, q) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_eq(k, q), Nat.is_eq(U32.to_nat(k), U32.to_nat(q)), L.u32_is_eq_nat(k, q)) : {_ == True{} : Bool};
          %Equal.sym(Nat, U32.to_nat(q), U32.to_nat(k), same) : {Nat.is_eq(U32.to_nat(k), _) == True{} : Bool};
          N.is_eq_refl(U32.to_nat(k)))
      Equal.trans(Maybe<&2, V>, R.trie.at(V, R.trie.from(V, tail, step, written), q), R.trie.at(V, written, q), Some{h},
        before(V, tail, step, q, written, Rows.step.fit(k, len, fit), lo), changed(V, t, k, q, h, small, qfit, True{}, hit))
    case Con{+h, +tail} 1n+ +j:
      +len = List.length(&2, V, tail)
      +small = Rows.pc.fit(k, len, fit)
      +step = (k + 1 : U32)
      +sum = N.add_succ(U32.to_nat(k), j)
      +lo : N.lt(U32.to_nat(k), U32.to_nat(q)) =
        (%Equal.sym(Nat, U32.to_nat(q), Nat.add(U32.to_nat(k), 1n+j), at) : N.lt(U32.to_nat(k), _);
          %Equal.sym(Nat, Nat.add(U32.to_nat(k), 1n+j), 1n+Nat.add(U32.to_nat(k), j), sum) : N.lt(U32.to_nat(k), _);
          N.lt_of_le_of_lt(U32.to_nat(k), Nat.add(U32.to_nat(k), j), 1n+Nat.add(U32.to_nat(k), j),
            N.le_add_right(U32.to_nat(k), j), N.lt_succ_self(Nat.add(U32.to_nat(k), j))))
      +advance : {U32.to_nat(q) == Nat.add(U32.to_nat(step), j) : Nat} =
        (%Equal.sym(Nat, U32.to_nat(step), 1n+U32.to_nat(k), next(k, small)) : {U32.to_nat(q) == Nat.add(_, j) : Nat};
          Equal.trans(Nat, U32.to_nat(q), Nat.add(U32.to_nat(k), 1n+j), 1n+Nat.add(U32.to_nat(k), j), at, sum))
      +unchanged = changed(V, t, k, q, h, small, qfit, False{}, distinct(U32.is_eq(k, q), k, q, {==}, ordered(k, q, lo)))
      read(V, tail, j, step, q, R.trie.set(V, t, k, h), Rows.step.fit(k, len, fit), qfit, advance,
        Equal.trans(Maybe<&2, V>, R.trie.at(V, R.trie.set(V, t, k, h), q), R.trie.at(V, t, q), None{}, unchanged, missing))

def from(-V: Data, +xs: List<&2, V>, +q: U32, fit: N.le(List.length(&2, V, xs), 32n), qfit: N.lt(U32.to_nat(q), 32n)) ->
    {R.trie.at(V, R.trie.from(V, xs, 0, R.TTip{}), q) == List.get(&2, V, xs, U32.to_nat(q)) : Maybe<&2, V>}:
  read(V, xs, U32.to_nat(q), 0, q, R.TTip{}, fit, qfit, {==}, {==})
