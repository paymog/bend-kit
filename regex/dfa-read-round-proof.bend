import Base
import ./regex.bend as R
import ./dfa-read-proof.bend as Read
import ./dfa-table-proof.bend as Table

# The control and array read shared by the three ASCII cases and the wide case.
def follow(+f: Nat, +adv: Bool, +hit: Bool, +dst: U32, +x: U32, +s: String, tab: Array<U32>, sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +id: U32, +p: U32, +prog: R.Trie<R.Inst>, +cfuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32) -> R.Dr:
  +j = Bool.pick(U32, adv, dst, id)
  +idle = adv && U32.is_le(j, 2)
  +i2 = Bool.pick(U32, adv, (i + 1 : U32), i)
  +p2 = Bool.pick(U32, idle, i2, p)
  +h = R.str.head(s)
  +skip = idle && sk && Bool.not(R.lead.has(h, am, sets))
  +mode = Bool.pick(R.Ds, adv, Bool.pick(R.Ds, skip, R.DsSkip{}, R.DsRead{}), Bool.pick(R.Ds, hit, R.DsHit{}, R.DsLearn{}))
  +address = Bool.pick(U32, adv, ((j * 128) + h : U32), 0)
  R.dfas(f, mode, R.Dz0{}, s, Array.get(U32, tab, address), sts, keys, n, i2, j, x, p2, prog, cfuel, wb, lead, asc, am, sets, sk, cap)

def unfold(+f: Nat, +x: U32, +s: String, -tab: Array<U32>, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>,
    +n: U32, +i: U32, +id: U32, +q: U32, +p: U32, +prog: R.Trie<R.Inst>, +cfuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32, +e: U32) ->
    {R.dfas(1n+f, R.DsRead{}, R.Dz0{}, SCon{Chr{x}, s}, (tab, e), sts, keys, n, i, id, q, p,
      prog, cfuel, wb, lead, asc, am, sets, sk, cap) ==
      follow(f, U32.is_lt(x, 128) && U32.is_le(2, e), U32.is_lt(x, 128) && U32.is_eq(e, 1), U32.sub(e, 2),
        x, s, tab, sts, keys, n, i, id, p, prog, cfuel, wb, lead, asc, am, sets, sk, cap) : R.Dr}:
  {==}

def hit.result(f: Nat, +p: U32) -> R.Dr:
  match f:
    case 0n:
      R.DFull{p}
    case 1n+_:
      R.DHit{p}

def hit.follow(f: Nat, +dst: U32, +x: U32, +s: String, -tab: Array<U32>, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>,
    +n: U32, +i: U32, +id: U32, +p: U32, +prog: R.Trie<R.Inst>, +cfuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32) ->
    {follow(f, False{}, True{}, dst, x, s, tab, sts, keys, n, i, id, p, prog, cfuel, wb, lead, asc, am, sets, sk, cap) == hit.result(f, p) : R.Dr}:
  match f:
    case 0n:
      {==}
    case 1n+_:
      {==}

# A cached ASCII hit ends the production DFA at the saved restart point.
def hit.at(+f: Nat, +x: U32, +s: String, -tab: Array<U32>, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>,
    +n: U32, +i: U32, +id: U32, +q: U32, +p: U32, +prog: R.Trie<R.Inst>, +cfuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32,
    +e: U32, ascii: {U32.is_lt(x, 128) == True{} : Bool}, decoded: Read.Decoded(Table.Accept{}, e)) ->
    {R.dfas(1n+f, R.DsRead{}, R.Dz0{}, SCon{Chr{x}, s}, (tab, e), sts, keys, n, i, id, q, p,
      prog, cfuel, wb, lead, asc, am, sets, sk, cap) == hit.result(f, p) : R.Dr}:
  (adv, hit) = decoded
  %unfold(f, x, s, tab, sts, keys, n, i, id, q, p, prog, cfuel, wb, lead, asc, am, sets, sk, cap, e) :
    {_ == hit.result(f, p) : R.Dr}
  %Equal.sym(Bool, U32.is_lt(x, 128), True{}, ascii) :
    {follow(f, _ && U32.is_le(2, e), _ && U32.is_eq(e, 1), U32.sub(e, 2),
      x, s, tab, sts, keys, n, i, id, p, prog, cfuel, wb, lead, asc, am, sets, sk, cap) == hit.result(f, p) : R.Dr}
  %Equal.sym(Bool, U32.is_le(2, e), False{}, adv) :
    {follow(f, _, U32.is_eq(e, 1), U32.sub(e, 2), x, s, tab, sts, keys, n, i, id, p, prog, cfuel, wb,
      lead, asc, am, sets, sk, cap) == hit.result(f, p) : R.Dr}
  %Equal.sym(Bool, U32.is_eq(e, 1), True{}, hit) :
    {follow(f, False{}, _, U32.sub(e, 2), x, s, tab, sts, keys, n, i, id, p, prog, cfuel, wb,
      lead, asc, am, sets, sk, cap) == hit.result(f, p) : R.Dr}
  hit.follow(f, U32.sub(e, 2), x, s, tab, sts, keys, n, i, id, p, prog, cfuel, wb, lead, asc, am, sets, sk, cap)

def miss.at(+f: Nat, +x: U32, +s: String, -tab: Array<U32>, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>,
    +n: U32, +i: U32, +id: U32, +q: U32, +p: U32, +prog: R.Trie<R.Inst>, +cfuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32,
    +e: U32, adv: {(U32.is_lt(x, 128) && U32.is_le(2, e)) == False{} : Bool},
    hit: {(U32.is_lt(x, 128) && U32.is_eq(e, 1)) == False{} : Bool}) ->
    {R.dfas(1n+f, R.DsRead{}, R.Dz0{}, SCon{Chr{x}, s}, (tab, e), sts, keys, n, i, id, q, p,
      prog, cfuel, wb, lead, asc, am, sets, sk, cap) ==
      R.dfas(f, R.DsLearn{}, R.Dz0{}, s, Array.get(U32, tab, 0), sts, keys, n, i, id, x, p,
        prog, cfuel, wb, lead, asc, am, sets, sk, cap) : R.Dr}:
  -want = R.dfas(f, R.DsLearn{}, R.Dz0{}, s, Array.get(U32, tab, 0), sts, keys, n, i, id, x, p,
    prog, cfuel, wb, lead, asc, am, sets, sk, cap)
  %Equal.sym(Bool, U32.is_lt(x, 128) && U32.is_le(2, e), False{}, adv) :
    {follow(f, _, U32.is_lt(x, 128) && U32.is_eq(e, 1), U32.sub(e, 2), x, s, tab, sts, keys, n, i, id, p,
      prog, cfuel, wb, lead, asc, am, sets, sk, cap) == want : R.Dr}
  %Equal.sym(Bool, U32.is_lt(x, 128) && U32.is_eq(e, 1), False{}, hit) :
    {follow(f, False{}, _, U32.sub(e, 2), x, s, tab, sts, keys, n, i, id, p,
      prog, cfuel, wb, lead, asc, am, sets, sk, cap) == want : R.Dr}
  {==}

def wide.flag(+x: U32, +bit: Bool, wide: {U32.is_lt(x, 128) == False{} : Bool}) ->
    {(U32.is_lt(x, 128) && bit) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(x, 128), False{}, wide) : {(_ && bit) == False{} : Bool}
  {==}

def wide(+f: Nat, +x: U32, +s: String, -tab: Array<U32>, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>,
    +n: U32, +i: U32, +id: U32, +q: U32, +p: U32, +prog: R.Trie<R.Inst>, +cfuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32,
    +e: U32, +h: {U32.is_lt(x, 128) == False{} : Bool}) ->
    {R.dfas(1n+f, R.DsRead{}, R.Dz0{}, SCon{Chr{x}, s}, (tab, e), sts, keys, n, i, id, q, p,
      prog, cfuel, wb, lead, asc, am, sets, sk, cap) ==
      R.dfas(f, R.DsLearn{}, R.Dz0{}, s, Array.get(U32, tab, 0), sts, keys, n, i, id, x, p,
        prog, cfuel, wb, lead, asc, am, sets, sk, cap) : R.Dr}:
  miss.at(f, x, s, tab, sts, keys, n, i, id, q, p, prog, cfuel, wb, lead, asc, am, sets, sk, cap, e,
    wide.flag(x, U32.is_le(2, e), h), wide.flag(x, U32.is_eq(e, 1), h))

def take.at(+f: Nat, +x: U32, +s: String, -tab: Array<U32>, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>,
    +n: U32, +i: U32, +id: U32, +q: U32, +p: U32, +prog: R.Trie<R.Inst>, +cfuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32,
    +e: U32, +dst: U32, ascii: {U32.is_lt(x, 128) == True{} : Bool}, decoded: Read.Decoded(Table.Step{dst}, e)) ->
    {R.dfas(1n+f, R.DsRead{}, R.Dz0{}, SCon{Chr{x}, s}, (tab, e), sts, keys, n, i, id, q, p,
      prog, cfuel, wb, lead, asc, am, sets, sk, cap) ==
      follow(f, True{}, False{}, dst, x, s, tab, sts, keys, n, i, id, p, prog, cfuel, wb, lead, asc, am, sets, sk, cap) : R.Dr}:
  (adv, (hit, next)) = decoded
  -want = follow(f, True{}, False{}, dst, x, s, tab, sts, keys, n, i, id, p, prog, cfuel, wb, lead, asc, am, sets, sk, cap)
  %Equal.sym(Bool, U32.is_lt(x, 128), True{}, ascii) :
    {follow(f, _ && U32.is_le(2, e), _ && U32.is_eq(e, 1), U32.sub(e, 2),
      x, s, tab, sts, keys, n, i, id, p, prog, cfuel, wb, lead, asc, am, sets, sk, cap) == want : R.Dr}
  %Equal.sym(Bool, U32.is_le(2, e), True{}, adv) :
    {follow(f, _, U32.is_eq(e, 1), U32.sub(e, 2), x, s, tab, sts, keys, n, i, id, p, prog, cfuel, wb,
      lead, asc, am, sets, sk, cap) == want : R.Dr}
  %Equal.sym(U32, U32.sub(e, 2), dst, next) :
    {follow(f, True{}, U32.is_eq(e, 1), _, x, s, tab, sts, keys, n, i, id, p, prog, cfuel, wb,
      lead, asc, am, sets, sk, cap) == want : R.Dr}
  {==}
