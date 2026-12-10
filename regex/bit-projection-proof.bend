import Base
import ./regex.bend as R
import ./bit-step-proof.bend as Bit
import ./dfa-search-proof.bend as Search
import ./lead-bit-proof.bend as Packed
import ../bits/field-proof.bend as Field
import bend-mathlib@0.8.0.0/nat.bend as N

def hit(sc: R.Sc) -> Bool:
  R.dt.hit(R.dt.of(sc))

def set.stop(ok: Bool, pc: U32, caps: List<&2, Maybe<&2, U32>>, xs: List<&2, R.Th>, best: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {hit(R.scan.set(ok, pc, caps, xs, best)) == False{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def char.stop(c: Maybe<&2, Char>, neg: Bool, set: List<&2, R.Item>, pc: U32, caps: List<&2, Maybe<&2, U32>>, xs: List<&2, R.Th>, best: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {hit(R.scan.char(c, neg, set, pc, caps, xs, best)) == False{} : Bool}:
  match c:
    case None{}:
      {==}
    case Some{Chr{x}}:
      set.stop(Bool.xor(neg, R.items.has(set, x)), pc, caps, xs, best)

def hit.inst(+i: Maybe<&2, R.Inst>, +stop: Bool, +c: Maybe<&2, Char>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +mask: U32) ->
    {R.Ew.hit(R.eps.pack.inst(i, pc, R.Ew{mask, stop})) == hit(Bool.pick(R.Sc, stop, R.Sc{xs, best, True{}}, R.scan.inst(i, c, True{}, pc, caps, xs, best))) : Bool}:
  match i stop:
    case Some{R.ISet{_, _}} True{}:
      {==}
    case Some{R.ISet{neg, set}} False{}:
      Equal.sym(Bool, hit(R.scan.char(c, neg, set, pc, caps, xs, best)), False{}, char.stop(c, neg, set, pc, caps, xs, best))
    case Some{R.IMatch{}} True{}:
      {==}
    case Some{R.IMatch{}} False{}:
      {==}
    case Some{R.IJmp{_}} True{}:
      {==}
    case Some{R.IJmp{_}} False{}:
      {==}
    case Some{R.ISplit{_, _}} True{}:
      {==}
    case Some{R.ISplit{_, _}} False{}:
      {==}
    case Some{R.ISave{_}} True{}:
      {==}
    case Some{R.ISave{_}} False{}:
      {==}
    case Some{R.IAssert{_}} True{}:
      {==}
    case Some{R.IAssert{_}} False{}:
      {==}
    case None{} True{}:
      {==}
    case None{} False{}:
      {==}

def hit.go(+stop: Bool, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +mask: U32) ->
    {R.Ew.hit(R.eps.pack.inst(R.trie.at(R.Inst, prog, pc), pc, R.Ew{mask, stop})) == hit(R.scan.go(stop, R.Th{pc, caps}, prog, c, True{}, xs, best)) : Bool}:
  match stop:
    case True{}:
      hit.inst(R.trie.at(R.Inst, prog, pc), True{}, c, pc, caps, xs, best, mask)
    case False{}:
      hit.inst(R.trie.at(R.Inst, prog, pc), False{}, c, pc, caps, xs, best, mask)

def step(+th: R.Th, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +sc: R.Sc, +w: R.Ew, same: {R.Ew.hit(w) == hit(sc) : Bool}) ->
    {R.Ew.hit(R.eps.pack([th], prog, w)) == hit(R.scan.step(sc, th, prog, c, True{})) : Bool}:
  R.Th{+pc, +caps} = th
  R.Sc{+xs, +best, +stop} = sc
  R.Ew{+mask, +flag} = w
  +i = R.trie.at(R.Inst, prog, pc)
  %Equal.sym(Bool, flag, stop, same) : {R.Ew.hit(R.eps.pack.inst(i, pc, R.Ew{mask, _})) == hit(R.scan.go(stop, R.Th{pc, caps}, prog, c, True{}, xs, best)) : Bool}
  hit.go(stop, prog, c, pc, caps, xs, best, mask)

def scan(xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +sc: R.Sc, +w: R.Ew, same: {R.Ew.hit(w) == hit(sc) : Bool}) ->
    {R.Ew.hit(R.eps.pack(xs, prog, w)) == hit(R.scan(xs, prog, c, True{}, sc)) : Bool}:
  match xs:
    case Nil{}:
      same
    case Con{R.Th{+pc, +caps}, tail}:
      +th : R.Th = R.Th{pc, caps}
      scan(tail, prog, c, R.scan.step(sc, th, prog, c, True{}), R.eps.pack.inst(R.trie.at(R.Inst, prog, pc), pc, w), step(th, prog, c, sc, w, same))

# A bit row's acceptance flag is the real Boolean Pike scan of its singleton closure.
def row(+fuel: Nat, +prog: R.Trie<R.Inst>, +pc: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, tags: Search.TagsWith(2n, prog)) ->
    {R.Ew.hit(R.eps(fuel, prog, pc, Maybe.is_none(&2, Char, prev), Maybe.is_none(&2, Char, next))) ==
      hit(R.scan(R.close(fuel, prog, 0, prev, next, R.Cl{[R.Th{pc, Nil{}}], R.TTip{}, Nil{}}), prog, next, True{}, R.Sc{Nil{}, None{}, False{}})) : Bool}:
  +xs = R.close(fuel, prog, 0, prev, next, R.Cl{[R.Th{pc, Nil{}}], R.TTip{}, Nil{}})
  %Equal.sym(R.Ew, R.eps(fuel, prog, pc, Maybe.is_none(&2, Char, prev), Maybe.is_none(&2, Char, next)), R.eps.pack(xs, prog, R.Ew{0, False{}}),
    Bit.closure(fuel, prog, pc, prev, next, tags)) : {R.Ew.hit(_) == hit(R.scan(xs, prog, next, True{}, R.Sc{Nil{}, None{}, False{}})) : Bool}
  scan(xs, prog, next, R.Sc{Nil{}, None{}, False{}}, R.Ew{0, False{}}, {==})

def power.at(d: Nat, +j: Nat, +k: Nat, inside: N.lt(j, d)) ->
    {Packed.bit(d, j, Field.power(d, k)) == Nat.is_eq(j, k) : Bool}:
  match d:
    case 0n:
      Empty.absurd({False{} == Nat.is_eq(j, k) : Bool}, N.lt_zero(j)(inside))
    case 1n+p:
      match j k:
        case 0n 0n:
          {==}
        case 0n 1n+q:
          {==}
        case 1n+r 0n:
          Packed.zero(p, r)
        case 1n+r 1n+q:
          power.at(p, r, q, inside)

def observed(+j: Nat, m: U32) -> Bool:
  Packed.bit(32n, j, Packed.word(m))

def insert(+j: Nat, +k: Nat, +m: U32, fit: N.lt(j, 32n)) ->
    {observed(j, U32.or(m, U32.shln(1, k))) == (observed(j, m) || Nat.is_eq(j, k)) : Bool}:
  match m:
    case U32{+w}:
      +x = Field.power(32n, k)
      %Equal.sym(U32, U32.shln(1, k), U32{x}, Field.shln_one(k)) :
        {observed(j, U32.or(U32{w}, _)) == (Packed.bit(32n, j, w) || Nat.is_eq(j, k)) : Bool}
      %Equal.sym(Bool, Packed.bit(32n, j, Word.or(32n, w, x)), Packed.bit(32n, j, w) || Packed.bit(32n, j, x), Packed.or(32n, j, w, x)) :
        {_ == (Packed.bit(32n, j, w) || Nat.is_eq(j, k)) : Bool}
      %power.at(32n, j, k, fit) :
        {(Packed.bit(32n, j, w) || Packed.bit(32n, j, x)) == (Packed.bit(32n, j, w) || _) : Bool}
      {==}

def contains.inst(i: Maybe<&2, R.Inst>, pc: U32, +j: Nat, found: Bool) -> Bool:
  match i:
    case Some{R.ISet{_, _}}:
      found || Nat.is_eq(j, U32.to_nat(pc))
    case _:
      found

def contains(xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +j: Nat, found: Bool) -> Bool:
  match xs:
    case Nil{}:
      found
    case Con{R.Th{+pc, _}, tail}:
      contains(tail, prog, j, contains.inst(R.trie.at(R.Inst, prog, pc), pc, j, found))

def mask.inst(+i: Maybe<&2, R.Inst>, +pc: U32, +j: Nat, +w: R.Ew, fit: N.lt(j, 32n)) ->
    {observed(j, R.Ew.mask(R.eps.pack.inst(i, pc, w))) == contains.inst(i, pc, j, observed(j, R.Ew.mask(w))) : Bool}:
  match i:
    case Some{R.ISet{_, _}}:
      R.Ew{m, _} = w
      insert(j, U32.to_nat(pc), m, fit)
    case Some{R.IMatch{}}:
      R.Ew{_, _} = w
      {==}
    case Some{R.IJmp{_}}:
      {==}
    case Some{R.ISplit{_, _}}:
      {==}
    case Some{R.ISave{_}}:
      {==}
    case Some{R.IAssert{_}}:
      {==}
    case None{}:
      {==}

# Each in-range bit says exactly whether its consuming PC occurs in the closure.
def mask(xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +j: Nat, +w: R.Ew, +fit: N.lt(j, 32n)) ->
    {observed(j, R.Ew.mask(R.eps.pack(xs, prog, w))) == contains(xs, prog, j, observed(j, R.Ew.mask(w))) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{+pc, _}, +tail}:
      +i = R.trie.at(R.Inst, prog, pc)
      +next = R.eps.pack.inst(i, pc, w)
      %mask.inst(i, pc, j, w, fit) : {observed(j, R.Ew.mask(R.eps.pack(tail, prog, next))) == contains(tail, prog, j, _) : Bool}
      mask(tail, prog, j, next, fit)

def row.mask(+fuel: Nat, +prog: R.Trie<R.Inst>, +pc: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    +j: Nat, fit: N.lt(j, 32n), tags: Search.TagsWith(2n, prog)) ->
    {observed(j, R.Ew.mask(R.eps(fuel, prog, pc, Maybe.is_none(&2, Char, prev), Maybe.is_none(&2, Char, next)))) ==
      contains(R.close(fuel, prog, 0, prev, next, R.Cl{[R.Th{pc, Nil{}}], R.TTip{}, Nil{}}), prog, j, False{}) : Bool}:
  +xs = R.close(fuel, prog, 0, prev, next, R.Cl{[R.Th{pc, Nil{}}], R.TTip{}, Nil{}})
  %Equal.sym(R.Ew, R.eps(fuel, prog, pc, Maybe.is_none(&2, Char, prev), Maybe.is_none(&2, Char, next)), R.eps.pack(xs, prog, R.Ew{0, False{}}),
    Bit.closure(fuel, prog, pc, prev, next, tags)) : {observed(j, R.Ew.mask(_)) == contains(xs, prog, j, False{}) : Bool}
  Equal.trans(Bool, observed(j, R.Ew.mask(R.eps.pack(xs, prog, R.Ew{0, False{}}))),
    contains(xs, prog, j, observed(j, 0)), contains(xs, prog, j, False{}),
    mask(xs, prog, j, R.Ew{0, False{}}, fit),
    Equal.cong(Bool, Bool, found => contains(xs, prog, j, found), observed(j, 0), False{}, Packed.zero(32n, j)))
