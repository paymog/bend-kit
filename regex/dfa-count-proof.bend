import Base
import ./regex.bend as R
import ../bits/array-proof.bend as Bits
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Count(+n: U32, +next: U32, +cap: U32) -> Data:
  +Sigma<N.le(U32.to_nat(n), U32.to_nat(next)), _ => N.le(U32.to_nat(next), U32.to_nat(cap))>

def stationary(+n: U32, +cap: U32, h: N.le(U32.to_nat(n), U32.to_nat(cap))) -> Count(n, n, cap):
  (N.le_refl(U32.to_nat(n)), h)

def added(+n: U32, +cap: U32, h: N.lt(U32.to_nat(n), U32.to_nat(cap))) -> Count(n, (n + 1 : U32), cap):
  +a = U32.to_nat(n)
  +b = U32.to_nat(cap)
  +top = N.succ_le_of_lt(a, b, h)
  +e = Packed.add_one_nat(n, N.lt_of_le_of_lt(1n+a, b, L.pow2(32n), top, L.u32_to_nat_lt(cap)))
  %Equal.sym(Nat, U32.to_nat((n + 1 : U32)), 1n+a, e) : +Sigma<N.le(a, _), _ => N.le(_, b)>
  (N.le_of_lt(a, 1n+a, N.lt_succ_self(a)), top)

def intern.count.at(miss: Bool, +found: U32, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +k: R.Sk, +hash: U32, +cap: U32,
    bound: N.lt(U32.to_nat(n), U32.to_nat(cap))) -> Count(n, R.ik.n(R.intern.if(miss, found, keys, n, k, hash)), cap):
  match miss:
    case True{}:
      added(n, cap, bound)
    case False{}:
      stationary(n, cap, N.le_of_lt(U32.to_nat(n), U32.to_nat(cap), bound))

def intern.count(room: Bool, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +k: R.Sk, +cap: U32,
    e: {U32.is_lt(n, cap) == room : Bool}, h: N.le(U32.to_nat(n), U32.to_nat(cap))) -> Count(n, R.ik.n(R.intern.full(room, keys, n, k)), cap):
  match room:
    case False{}:
      stationary(n, cap, h)
    case True{}:
      +hash = R.sk.hash(k)
      +found = R.intern.bucket(R.trie.at(List<&2, R.Ix>, keys, hash), k)
      intern.count.at(U32.is_eq(found, R.seed.id()), found, keys, n, k, hash, cap, Bits.u32_lt_bound(n, cap, e))

def count(+hit: Bool, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +k: R.Sk, +cap: U32,
    h: N.le(U32.to_nat(n), U32.to_nat(cap))) -> Count(n, R.ik.n(R.dfa.ik(hit, keys, n, cap, k)), cap):
  match hit:
    case True{}:
      stationary(n, cap, h)
    case False{}:
      intern.count(U32.is_lt(n, cap), keys, n, k, cap, {==}, h)
