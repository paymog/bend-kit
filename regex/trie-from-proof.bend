import Base
import ./regex.bend as R
import ./trie-lookup-proof.bend as Lookup
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def key(+k: U32, +limit: Nat, small: N.lt(U32.to_nat(k), limit), high: N.le(limit, U32.to_nat(4294967295))) -> Lookup.BelowTop(k):
  eq => N.lt_irrefl(limit)(N.lt_of_le_of_lt(limit, U32.to_nat(4294967295), limit, high,
    (%eq : N.lt(U32.to_nat(_), limit); small)))

def room(+limit: Nat, high: N.le(limit, U32.to_nat(4294967295))) -> N.lt(limit, L.pow2(32n)):
  N.lt_of_le_of_lt(limit, U32.to_nat(4294967295), L.pow2(32n), high, L.u32_to_nat_lt(4294967295))

def next(+k: U32, +limit: Nat, small: N.lt(U32.to_nat(k), limit), high: N.le(limit, U32.to_nat(4294967295))) ->
    {U32.to_nat((k + 1 : U32)) == 1n+U32.to_nat(k) : Nat}:
  Packed.add_one_nat(k, N.lt_of_le_of_lt(1n+U32.to_nat(k), limit, L.pow2(32n), N.succ_le_of_lt(U32.to_nat(k), limit, small), room(limit, high)))

def pc.fit(+pc: U32, +len: Nat, +limit: Nat, fit: N.le(Nat.add(U32.to_nat(pc), 1n+len), limit)) -> N.lt(U32.to_nat(pc), limit):
  +j = U32.to_nat(pc)
  +total = Nat.add(j, 1n+len)
  +bound : N.lt(j, total) = (%Equal.sym(Nat, total, 1n+Nat.add(j, len), N.add_succ(j, len)) : N.lt(j, _);
    N.lt_of_le_of_lt(j, Nat.add(j, len), 1n+Nat.add(j, len), N.le_add_right(j, len), N.lt_succ_self(Nat.add(j, len))))
  N.lt_of_lt_of_le(j, total, limit, bound, fit)

def step.fit(+pc: U32, +len: Nat, +limit: Nat, fit: N.le(Nat.add(U32.to_nat(pc), 1n+len), limit),
    word: {U32.to_nat((pc + 1 : U32)) == 1n+U32.to_nat(pc) : Nat}) -> N.le(Nat.add(U32.to_nat((pc + 1 : U32)), len), limit):
  tail : N.le(1n+Nat.add(U32.to_nat(pc), len), limit) = (
    %N.add_succ(U32.to_nat(pc), len) : N.le(_, limit)
    fit)
  %Equal.sym(Nat, U32.to_nat((pc + 1 : U32)), 1n+U32.to_nat(pc), word) : N.le(Nat.add(_, len), limit)
  tail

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

def changed(-V: Data, +t: R.Trie<V>, +k: U32, +q: U32, +v: V, +limit: Nat,
    kfit: N.lt(U32.to_nat(k), limit), qfit: N.lt(U32.to_nat(q), limit), +high: N.le(limit, U32.to_nat(4294967295)),
    +flag: Bool, eq: {U32.is_eq(k, q) == flag : Bool}) ->
    {R.trie.at(V, R.trie.set(V, t, k, v), q) == Bool.pick(Maybe<&2, V>, flag, Some{v}, R.trie.at(V, t, q)) : Maybe<&2, V>}:
  %eq :
    {R.trie.at(V, R.trie.set(V, t, k, v), q) == Bool.pick(Maybe<&2, V>, _, Some{v}, R.trie.at(V, t, q)) : Maybe<&2, V>}
  Lookup.lookup.set(V, t, k, q, v, key(k, limit, kfit, high), key(q, limit, qfit, high))

def before(-V: Data, +xs: List<&2, V>, +k: U32, +q: U32, +t: R.Trie<V>, +limit: Nat,
    +high: N.le(limit, U32.to_nat(4294967295)), +fit: N.le(Nat.add(U32.to_nat(k), List.length(&2, V, xs)), limit),
    +lo: N.lt(U32.to_nat(q), U32.to_nat(k))) ->
    {R.trie.at(V, R.trie.from(V, xs, k, t), q) == R.trie.at(V, t, q) : Maybe<&2, V>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +tail}:
      +len = List.length(&2, V, tail)
      +step = (k + 1 : U32)
      +small = pc.fit(k, len, limit, fit)
      +word = next(k, limit, small, high)
      +advance : N.lt(U32.to_nat(q), U32.to_nat(step)) =
        (%Equal.sym(Nat, U32.to_nat(step), 1n+U32.to_nat(k), word) : N.lt(U32.to_nat(q), _);
          N.lt_trans(U32.to_nat(q), U32.to_nat(k), 1n+U32.to_nat(k), lo, N.lt_succ_self(U32.to_nat(k))))
      +written = R.trie.set(V, t, k, h)
      +nk = distinct(U32.is_eq(k, q), k, q, {==}, eq => ordered(q, k, lo)(Equal.sym(U32, k, q, eq)))
      Equal.trans(Maybe<&2, V>, R.trie.at(V, R.trie.from(V, tail, step, written), q), R.trie.at(V, written, q), R.trie.at(V, t, q),
        before(V, tail, step, q, written, limit, high, step.fit(k, len, limit, fit, word), advance),
        changed(V, t, k, q, h, limit, small, N.lt_trans(U32.to_nat(q), U32.to_nat(k), limit, lo, small), high, False{}, nk))

def read(-V: Data, +xs: List<&2, V>, +i: Nat, +k: U32, +q: U32, +t: R.Trie<V>, +limit: Nat,
    +high: N.le(limit, U32.to_nat(4294967295)), +fit: N.le(Nat.add(U32.to_nat(k), List.length(&2, V, xs)), limit),
    +qfit: N.lt(U32.to_nat(q), limit),
    +at: {U32.to_nat(q) == Nat.add(U32.to_nat(k), i) : Nat}, missing: {R.trie.at(V, t, q) == None{} : Maybe<&2, V>}) ->
    {R.trie.at(V, R.trie.from(V, xs, k, t), q) == List.get(&2, V, xs, i) : Maybe<&2, V>}:
  match xs i:
    case Nil{} _:
      missing
    case Con{+h, +tail} 0n:
      +len = List.length(&2, V, tail)
      +small = pc.fit(k, len, limit, fit)
      +word = next(k, limit, small, high)
      +step = (k + 1 : U32)
      +same = Equal.trans(Nat, U32.to_nat(q), Nat.add(U32.to_nat(k), 0n), U32.to_nat(k), at, N.add_zero(U32.to_nat(k)))
      +lo : N.lt(U32.to_nat(q), U32.to_nat(step)) =
        (%Equal.sym(Nat, U32.to_nat(q), U32.to_nat(k), same) : N.lt(_, U32.to_nat(step));
          %Equal.sym(Nat, U32.to_nat(step), 1n+U32.to_nat(k), word) : N.lt(U32.to_nat(k), _);
          N.lt_succ_self(U32.to_nat(k)))
      +written = R.trie.set(V, t, k, h)
      +hit : {U32.is_eq(k, q) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_eq(k, q), Nat.is_eq(U32.to_nat(k), U32.to_nat(q)), L.u32_is_eq_nat(k, q)) : {_ == True{} : Bool};
          %Equal.sym(Nat, U32.to_nat(q), U32.to_nat(k), same) : {Nat.is_eq(U32.to_nat(k), _) == True{} : Bool};
          N.is_eq_refl(U32.to_nat(k)))
      Equal.trans(Maybe<&2, V>, R.trie.at(V, R.trie.from(V, tail, step, written), q), R.trie.at(V, written, q), Some{h},
        before(V, tail, step, q, written, limit, high, step.fit(k, len, limit, fit, word), lo),
        changed(V, t, k, q, h, limit, small, qfit, high, True{}, hit))
    case Con{+h, +tail} 1n+ +j:
      +len = List.length(&2, V, tail)
      +small = pc.fit(k, len, limit, fit)
      +word = next(k, limit, small, high)
      +step = (k + 1 : U32)
      +sum = N.add_succ(U32.to_nat(k), j)
      +lo : N.lt(U32.to_nat(k), U32.to_nat(q)) =
        (%Equal.sym(Nat, U32.to_nat(q), Nat.add(U32.to_nat(k), 1n+j), at) : N.lt(U32.to_nat(k), _);
          %Equal.sym(Nat, Nat.add(U32.to_nat(k), 1n+j), 1n+Nat.add(U32.to_nat(k), j), sum) : N.lt(U32.to_nat(k), _);
          N.lt_of_le_of_lt(U32.to_nat(k), Nat.add(U32.to_nat(k), j), 1n+Nat.add(U32.to_nat(k), j),
            N.le_add_right(U32.to_nat(k), j), N.lt_succ_self(Nat.add(U32.to_nat(k), j))))
      +advance : {U32.to_nat(q) == Nat.add(U32.to_nat(step), j) : Nat} =
        (%Equal.sym(Nat, U32.to_nat(step), 1n+U32.to_nat(k), word) : {U32.to_nat(q) == Nat.add(_, j) : Nat};
          Equal.trans(Nat, U32.to_nat(q), Nat.add(U32.to_nat(k), 1n+j), 1n+Nat.add(U32.to_nat(k), j), at, sum))
      +unchanged = changed(V, t, k, q, h, limit, small, qfit, high, False{}, distinct(U32.is_eq(k, q), k, q, {==}, ordered(k, q, lo)))
      read(V, tail, j, step, q, R.trie.set(V, t, k, h), limit, high, step.fit(k, len, limit, fit, word), qfit, advance,
        Equal.trans(Maybe<&2, V>, R.trie.at(V, R.trie.set(V, t, k, h), q), R.trie.at(V, t, q), None{}, unchanged, missing))

def from(-V: Data, +xs: List<&2, V>, +q: U32, +limit: Nat, high: N.le(limit, U32.to_nat(4294967295)),
    fit: N.le(List.length(&2, V, xs), limit), qfit: N.lt(U32.to_nat(q), limit)) ->
    {R.trie.at(V, R.trie.from(V, xs, 0, R.TTip{}), q) == List.get(&2, V, xs, U32.to_nat(q)) : Maybe<&2, V>}:
  read(V, xs, U32.to_nat(q), 0, q, R.TTip{}, limit, high, fit, qfit, {==}, {==})
