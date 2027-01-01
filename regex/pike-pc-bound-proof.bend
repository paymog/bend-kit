import Base
import ./regex.bend as R
import ./trie-from-proof.bend as Trie
import ./bit-round-proof.bend as ListFit
import ./emit-width-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

# PC + 1 wraps to zero only at the sentinel. Trie zero never reaches a
# value: the walk keeps taking the zero branch until it hits a tip.
def zero(t: R.Trie<R.Inst>) -> {R.trie.get(R.Inst, t, False{}, True{}, 0) == None{} : Maybe<&2, R.Inst>}:
  match t:
    case R.TTip{}:
      {==}
    case R.TNode{_, lo, _}:
      zero(lo)

def neq(+p: U32, +t: R.Trie<R.Inst>, +i: R.Inst,
    lookup: {R.trie.at(R.Inst, t, p) == Some{i} : Maybe<&2, R.Inst>}, same: {p == R.seed.id() : U32}) -> Empty:
  +impossible : {None{} == Some{i} : Maybe<&2, R.Inst>} = (
    %zero(t) : {_ == Some{i} : Maybe<&2, R.Inst>}
    %same : {R.trie.at(R.Inst, t, _) == Some{i} : Maybe<&2, R.Inst>}
    lookup)
  B.false_ne_true()(Equal.cong(Maybe<&2, R.Inst>, Bool, m => Maybe.is_some(&2, R.Inst, m), None{}, Some{i}, impossible))

def not.ge(flag: Bool, +p: U32, +top: Nat, +eq: {top == U32.to_nat(R.seed.id()) : Nat},
    lo: N.le(U32.to_nat(p), top), le: {Nat.is_le(top, U32.to_nat(p)) == flag : Bool},
    different: {p != R.seed.id() : U32}) -> {flag == False{} : Bool}:
  match flag:
    case False{}:
      {==}
    case True{}:
      +sn = N.le_antisymm(U32.to_nat(p), top, lo, le)
      +same = L.u32_to_nat_inj(p, R.seed.id(), Equal.trans(Nat, U32.to_nat(p), top, U32.to_nat(R.seed.id()), sn, eq))
      Empty.absurd({True{} == False{} : Bool}, different(same))

def bounded(+p: U32, +top: Nat, +ceiling: Nat, bound: N.le(ceiling, 1n+top), small: N.lt(U32.to_nat(p), ceiling)) ->
    N.le(U32.to_nat(p), top):
  +n = U32.to_nat(p)
  N.le_of_lt_succ(n, top, N.lt_of_lt_of_le(n, ceiling, 1n+top, small, bound))

def top.bound(+p: U32, +top: Nat, +eq: {top == U32.to_nat(R.seed.id()) : Nat},
    ceiling: N.le(L.pow2(32n), 1n+top), other: {p != R.seed.id() : U32}) -> N.lt(U32.to_nat(p), top):
  +n = U32.to_nat(p)
  +le = bounded(p, top, L.pow2(32n), ceiling, L.u32_to_nat_lt(p))
  N.lt_of_not_le(top, n, not.ge(Nat.is_le(top, n), p, top, eq, le, {==}, other))

def inside(+p: U32, +t: R.Trie<R.Inst>, +i: R.Inst, +top: Nat, +eq: {top == U32.to_nat(R.seed.id()) : Nat},
    ceiling: N.le(L.pow2(32n), 1n+top), found: {R.trie.at(R.Inst, t, p) == Some{i} : Maybe<&2, R.Inst>}) -> N.lt(U32.to_nat(p), top):
  top.bound(p, top, eq, ceiling, same => neq(p, t, i, found, same))

def get(+p: U32, +xs: List<&2, R.Inst>, +i: R.Inst, +top: Nat, +eq: {top == U32.to_nat(R.seed.id()) : Nat},
    ceiling: N.le(L.pow2(32n), 1n+top), high: N.le(top, U32.to_nat(4294967295)), fit: N.le(W.length(xs), top),
    +found: {R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), p) == Some{i} : Maybe<&2, R.Inst>}) ->
    {List.get(&2, R.Inst, xs, U32.to_nat(p)) == Some{i} : Maybe<&2, R.Inst>}:
  +t = R.trie.from(R.Inst, xs, 0, R.TTip{})
  %Trie.from(R.Inst, xs, p, top, high, fit, inside(p, t, i, top, eq, ceiling, found)) : {_ == Some{i} : Maybe<&2, R.Inst>}
  found

def reached(+p: U32, +xs: List<&2, R.Inst>, +i: R.Inst, +top: Nat, +eq: {top == U32.to_nat(R.seed.id()) : Nat},
    ceiling: N.le(L.pow2(32n), 1n+top), high: N.le(top, U32.to_nat(4294967295)), fit: N.le(W.length(xs), top),
    found: {R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), p) == Some{i} : Maybe<&2, R.Inst>}) ->
    N.lt(U32.to_nat(p), W.length(xs)):
  ListFit.get.fit(xs, U32.to_nat(p), i, get(p, xs, i, top, eq, ceiling, high, fit, found))
