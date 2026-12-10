import Base
import ./regex.bend as R
import ./dfa-cache-proof.bend as C
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-learn-proof.bend as Learn
import ./dfa-read-proof.bend as Read
import ./dfa-read-round-proof.bend as Round
import ./dfa-table-proof.bend as Table
import ./dfa-column-proof.bend as Col
import ../lemmas/array.bend as T
import ../encoding/utf8-arithmetic-proof.bend as U
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# The Read round either delegates to Learn, reports a real hit, or advances
# the array-free trace and the cached search to the same residual state.
def Refined(edge: Table.Edge, +f: Nat, +s: String, +x: U32, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +id: U32, +p: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32,
    -got: R.Dr) -> Type:
  match edge:
    case Table.Cold{}:
      {got == R.dfas(f, R.DsLearn{}, R.Dz0{}, s, Array.get(U32, T.reify(U32, tab), 0), T.reify(R.Sk, a), keys, n, i, id, x, p,
        prog, fuel, wb, lead, asc, am, sets, sk, cap) : R.Dr}
    case Table.Accept{}:
      {got == Round.hit.result(f, p) : R.Dr} & {Trace.trace(SCon{Chr{x}, s}, T.read(R.Sk, a, id), prog, fuel, wb) == True{} : Bool}
    case Table.Step{+dst}:
      {got == Round.follow(f, True{}, False{}, dst, x, s, T.reify(U32, tab), T.reify(R.Sk, a), keys, n, i, id, p,
        prog, fuel, wb, lead, asc, am, sets, sk, cap) : R.Dr} &
      {Trace.trace(SCon{Chr{x}, s}, T.read(R.Sk, a, id), prog, fuel, wb) == Trace.trace(s, T.read(R.Sk, a, dst), prog, fuel, wb) : Bool} &
      N.lt(U32.to_nat(dst), U32.to_nat(n)) &
      {T.read(R.Sk, a, dst) == Learn.target(R.dfa.go(prog, fuel, T.read(R.Sk, a, id), Some{Chr{x}}), wb, x) : R.Sk} &
      {R.dt.hit(R.dfa.go(prog, fuel, T.read(R.Sk, a, id), Some{Chr{x}})) == False{} : Bool}

def miss.flag(+x: U32, +bit: Bool, +ascii: {U32.is_lt(x, 128) == True{} : Bool}, no: {bit == False{} : Bool}) ->
    {(U32.is_lt(x, 128) && bit) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(x, 128), True{}, ascii) : {(_ && bit) == False{} : Bool}
  no

def refine.at(edge: Table.Edge, +f: Nat, +s: String, +x: U32, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +id: U32, +q: U32, +p: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32,
    +e: U32, +ascii: {U32.is_lt(x, 128) == True{} : Bool}, decoded: Read.Decoded(edge, e),
    means: Table.Means(edge, a, n, id, R.dfa.go(prog, fuel, T.read(R.Sk, a, id), Some{Chr{x}}), wb, x)) ->
    Refined(edge, f, s, x, a, tab, keys, n, i, id, p, prog, fuel, wb, lead, asc, am, sets, sk, cap,
      R.dfas(1n+f, R.DsRead{}, R.Dz0{}, SCon{Chr{x}, s}, (T.reify(U32, tab), e), T.reify(R.Sk, a), keys, n, i, id, q, p,
        prog, fuel, wb, lead, asc, am, sets, sk, cap)):
  match edge:
    case Table.Cold{}:
      (adv, hit) = decoded
      Round.miss.at(f, x, s, T.reify(U32, tab), T.reify(R.Sk, a), keys, n, i, id, q, p, prog, fuel, wb,
        lead, asc, am, sets, sk, cap, e, miss.flag(x, U32.is_le(2, e), ascii, adv), miss.flag(x, U32.is_eq(e, 1), ascii, hit))
    case Table.Accept{}:
      (_, yes) = means
      (Round.hit.at(f, x, s, T.reify(U32, tab), T.reify(R.Sk, a), keys, n, i, id, q, p, prog, fuel, wb,
        lead, asc, am, sets, sk, cap, e, ascii, decoded), Trace.hit(s, x, T.read(R.Sk, a, id), prog, fuel, wb, yes))
    case Table.Step{+dst}:
      (_, (+no, (+lo, +key))) = means
      (Round.take.at(f, x, s, T.reify(U32, tab), T.reify(R.Sk, a), keys, n, i, id, q, p, prog, fuel, wb,
        lead, asc, am, sets, sk, cap, e, dst, ascii, decoded),
        (Trace.step(s, x, T.read(R.Sk, a, id), a, n, dst, prog, fuel, wb, no, (lo, key)), (C.slot.old(dst, n, lo), (key, no))))

def refine.decoded(+f: Nat, +s: String, +x: U32, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +id: U32, +q: U32, +p: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32,
    +e: U32, ascii: {U32.is_lt(x, 128) == True{} : Bool},
    entry: Read.DecodedEntry(a, n, id, R.dfa.go(prog, fuel, T.read(R.Sk, a, id), Some{Chr{x}}), wb, x, e)) ->
    &edge: Table.Edge -> Refined(edge, f, s, x, a, tab, keys, n, i, id, p, prog, fuel, wb, lead, asc, am, sets, sk, cap,
      R.dfas(1n+f, R.DsRead{}, R.Dz0{}, SCon{Chr{x}, s}, (T.reify(U32, tab), e), T.reify(R.Sk, a), keys,
        n, i, id, q, p, prog, fuel, wb, lead, asc, am, sets, sk, cap)):
  (+edge, (means, decoded)) = entry
  (edge, refine.at(edge, f, s, x, a, tab, keys, n, i, id, q, p, prog, fuel, wb, lead, asc, am, sets, sk, cap, e, ascii, decoded, means))

def refine(+f: Nat, +s: String, +x: U32, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +id: U32, +q: U32, +p: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32,
    +limit: Nat, limit.eq: {limit == L.pow2(32n) : Nat}, room: N.lt(Nat.add(U32.to_nat(n), 2n), limit),
    hr: N.lt(U32.to_nat(id), L.pow2(d)), +ascii: {U32.is_lt(x, 128) == True{} : Bool}, table: Table.Table(a, tab, d, n, prog, fuel, wb)) ->
    &edge: Table.Edge -> Refined(edge, f, s, x, a, tab, keys, n, i, id, p, prog, fuel, wb, lead, asc, am, sets, sk, cap,
      R.dfas(1n+f, R.DsRead{}, R.Dz0{}, SCon{Chr{x}, s}, Array.get(U32, T.reify(U32, tab), Col.offset(id, x)), T.reify(R.Sk, a), keys,
        n, i, id, q, p, prog, fuel, wb, lead, asc, am, sets, sk, cap)):
  +idx = Col.offset(id, x)
  +e = T.read(U32, tab, idx)
  entry = table(id, x, hr, U.lt.nat(x, 128, ascii))
  decoded = Read.decode(a, n, id, R.dfa.go(prog, fuel, T.read(R.Sk, a, id), Some{Chr{x}}), wb, x, e, limit, limit.eq, room, entry)
  %T.tree_get(U32, tab, idx) :
    &edge: Table.Edge -> Refined(edge, f, s, x, a, tab, keys, n, i, id, p, prog, fuel, wb, lead, asc, am, sets, sk, cap,
      R.dfas(1n+f, R.DsRead{}, R.Dz0{}, SCon{Chr{x}, s}, _, T.reify(R.Sk, a), keys,
        n, i, id, q, p, prog, fuel, wb, lead, asc, am, sets, sk, cap))
  refine.decoded(f, s, x, a, tab, keys, n, i, id, q, p, prog, fuel, wb, lead, asc, am, sets, sk, cap, e, ascii, decoded)

def eof(+f: Nat, -tab: Array<U32>, +e: U32, +a: T.Tree<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>,
    +n: U32, +i: U32, +id: U32, +q: U32, +p: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32) ->
    {R.dfas(1n+f, R.DsRead{}, R.Dz0{}, SNil{}, (tab, e), T.reify(R.Sk, a), keys, n, i, id, q, p,
      prog, fuel, wb, lead, asc, am, sets, sk, cap) ==
      R.dr.end(Trace.trace(SNil{}, T.read(R.Sk, a, id), prog, fuel, wb), p) : R.Dr}:
  %T.tree_get(R.Sk, a, id) :
    {R.dfas.end(_, p, prog, fuel) == R.dr.end(Trace.trace(SNil{}, T.read(R.Sk, a, id), prog, fuel, wb), p) : R.Dr}
  {==}
