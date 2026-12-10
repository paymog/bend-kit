import Base
import ./regex.bend as R
import ./byte-literal-proof.bend as Search
import ./byte-anchor-fuel-proof.bend as Fuel
import ./closure-budget-proof.bend as Closure
import ./byte-mask-proof.bend as Mask
import ../bytes/append-proof.bend as Packed
import ../encoding/utf8-arithmetic-proof.bend as Word
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Boundary comparison stays in word/lane coordinates throughout the scan.
type Col is Data:
  C0{}
  C1{}
  C2{}
  C3{}

def value(j: Col) -> U32:
  match j:
    case C0{}:
      0
    case C1{}:
      1
    case C2{}:
      2
    case C3{}:
      3

def cost(j: Col) -> Nat:
  match j:
    case C0{}:
      8n
    case C1{}:
      6n
    case C2{}:
      4n
    case C3{}:
      2n

def addr(+w: U32, j: Col) -> U32:
  ((w * 4) + value(j) : U32)

def marked(+m: U32, j: Col) -> Bool:
  U32.is_ne((U32.shrn(m, U32.to_nat(((value(j) * 8) + 7 : U32))) .&. 1 : U32), 0)

def mask(+t: T.Tree<U32>, +w: U32, +first: List<&2, U32>) -> U32:
  R.swar.has(first, T.read(U32, t, w), 0)

def tested(+t: T.Tree<U32>, +len: U32, +w: U32, +j: Col, +m: U32, +ls: List<&2, R.Anc>) -> Bool:
  Search.any(Bool.pick(List<&2, R.Anc>, marked(m, j), ls, Nil{}), t, len, addr(w, j), False{})

type Position<-w: U32, -j: Col, -limit: U32, -last: Col> is Data:
  Earlier{early: N.lt(U32.to_nat(w), U32.to_nat(limit))}
  Last{word: {w == limit : U32}, col: N.le(U32.to_nat(value(j)), U32.to_nat(value(last)))}

type Witness<-t: T.Tree<U32>, -len: U32, -nw: U32, -first: List<&2, U32>, -ls: List<&2, R.Anc>, -limit: U32, -last: Col> is Data:
  Anchor{inside: N.lt(U32.to_nat(limit), U32.to_nat(nw)),
    word: {Search.probe(t, limit, nw, first) == True{} : Bool},
    byte: {tested(t, len, limit, last, mask(t, limit, first), ls) == True{} : Bool}}

type HitBy<-t: T.Tree<U32>, -limit: U32, -last: Col, -got: Search.Find()> is Type:
  Hit{w: U32, j: Col, result: {got == (T.reify(U32, t), Some{addr(w, j)}) : Search.Find()},
    within: Position<w, j, limit, last>}

# The fuel induction uses only these states. In particular an in-range
# witnessed word cannot reach the shipped Absent phase.
type State<-t: T.Tree<U32>, -len: U32, -first: List<&2, U32>, -ls: List<&2, R.Anc>, -limit: U32, -last: Col,
    -phase: Search.Phase, -r: U32, -w: U32, -j: U32, -m: U32, -rank: Nat> is Data:
  SSkip{before: N.le(U32.to_nat(w), U32.to_nat(limit)),
    ph: {phase == Search.SkipWords{} : Search.Phase}, rk: {rank == Fuel.cost(Fuel.remain(limit, w), 12n) : Nat}}
  SRead{before: N.le(U32.to_nat(r), U32.to_nat(limit)),
    ph: {phase == Search.ReadWord{} : Search.Phase}, rk: {rank == Fuel.cost(Fuel.remain(limit, r), 11n) : Nat}}
  SMark{before: N.le(U32.to_nat(w), U32.to_nat(limit)), src: {r == T.read(U32, t, w) : U32},
    ph: {phase == Search.MarkWord{} : Search.Phase}, rk: {rank == Fuel.cost(Fuel.remain(limit, w), 10n) : Nat}}
  STest{+col: Col, before: Position<w, col, limit, last>,
    at: {j == value(col) : U32}, bits: {m == mask(t, w, first) : U32},
    ph: {phase == Search.TestByte{} : Search.Phase}, rk: {rank == Fuel.cost(Fuel.remain(limit, w), 1n+cost(col)) : Nat}}
  STake{+col: Col, before: Position<w, col, limit, last>,
    at: {j == value(col) : U32}, bits: {m == mask(t, w, first) : U32},
    src: {r == Bool.pick(U32, tested(t, len, w, col, m, ls), 1, 0) : U32},
    ph: {phase == Search.TakeTest{} : Search.Phase}, rk: {rank == Fuel.cost(Fuel.remain(limit, w), cost(col)) : Nat}}
  SFound{+col: Col, before: Position<w, col, limit, last>,
    at: {j == value(col) : U32}, ph: {phase == Search.Found{} : Search.Phase}, rk: {rank == 1n : Nat}}

def Goal(+f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>, +limit: U32, +last: Col) -> Type:
  @+ph:Search.Phase -> @+r:U32 -> @+w:U32 -> @+j:U32 -> @+m:U32 -> @+rank:Nat -> @s:State<t, len, first, ls, limit, last, ph, r, w, j, m, rank> ->
    N.le(rank, f) -> HitBy<t, limit, last, R.bfind(f, Search.phase(ph), (T.reify(U32, t), r), len, w, j, m, first, ls, nw)>

def first.col(less: Bool, +w: U32, +limit: U32, +j: Col,
    split: {Nat.is_lt(U32.to_nat(w), U32.to_nat(limit)) == less : Bool},
    within: N.le(U32.to_nat(w), U32.to_nat(limit))) -> Position<w, C0{}, limit, j>:
  match less:
    case True{}:
      Earlier{split}
    case False{}:
      Last{L.u32_to_nat_inj(w, limit, Search.same.or.less(U32.to_nat(w), U32.to_nat(limit), within, split)), N.zero_le(U32.to_nat(value(j)))}

def skip.step(+f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    +limit: U32, +last: Col, +r: U32, +w: U32, +j: U32, +m: U32,
    +before: N.le(U32.to_nat(w), U32.to_nat(limit)), +stop: {Search.probe(t, limit, nw, first) == True{} : Bool},
    budget: N.le(Fuel.cost(Fuel.remain(limit, w), 12n), 1n+f), below: Goal(f, t, len, nw, first, ls, limit, last)) ->
    HitBy<t, limit, last, R.bfind(1n+f, 0, (T.reify(U32, t), r), len, w, j, m, first, ls, nw)>:
  -a = T.reify(U32, t)
  +g = Nat.add(U32.to_nat((nw - w : U32)), 1n)
  +v = Search.skip(t, w, nw, first)
  +lo = Fuel.skip.lower(t, w, limit, nw, first, before, stop)
  +hi = Search.words.until(g, Search.probe(t, w, nw, first), t, w, limit, nw, first, before, {==}, stop)
  +rank = Fuel.cost(Fuel.remain(limit, v), 11n)
  +short = Fuel.forward(U32.to_nat(limit), U32.to_nat(w), U32.to_nat(v), lo)
  %Equal.sym(Array<U32> & U32, R.wskip(g, R.wprobe(a, w, nw, first), w, nw, first), (a, v), Search.wskip.from(t, w, nw, first)) :
    HitBy<t, limit, last, R.bfind(f, 3, _, len, w, j, m, first, ls, nw)>
  below(Search.ReadWord{}, v, w, j, m, rank, SRead{hi, {==}, {==}},
    Fuel.stay(Fuel.remain(limit, v), Fuel.remain(limit, w), 12n, 11n, f, short, {==}, budget))

def read.step(+f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    +limit: U32, +last: Col, +r: U32, +w: U32, +j: U32, +m: U32,
    +before: N.le(U32.to_nat(r), U32.to_nat(limit)), inside: N.lt(U32.to_nat(limit), U32.to_nat(nw)),
    budget: N.le(Fuel.cost(Fuel.remain(limit, r), 11n), 1n+f), below: Goal(f, t, len, nw, first, ls, limit, last)) ->
    HitBy<t, limit, last, R.bfind(1n+f, 3, (T.reify(U32, t), r), len, w, j, m, first, ls, nw)>:
  +n = Fuel.remain(limit, r)
  +v = T.read(U32, t, r)
  +nr = U32.to_nat(nw)
  +wr = U32.to_nat(r)
  +less = N.lt_of_le_of_lt(wr, U32.to_nat(limit), nr, before, inside)
  +ok = Equal.trans(Bool, U32.is_le(nw, r), Nat.is_le(nr, wr), False{}, L.u32_is_le_nat(nw, r), N.not_le_of_lt(wr, nr, less))
  %T.tree_get(U32, t, r) : HitBy<t, limit, last, R.bfind(f, Bool.pick(U32, U32.is_le(nw, r), 6, 4), _, len, r, 0, m, first, ls, nw)>
  %Equal.sym(Bool, U32.is_le(nw, r), False{}, ok) :
    HitBy<t, limit, last, R.bfind(f, Bool.pick(U32, _, 6, 4), (T.reify(U32, t), v), len, r, 0, m, first, ls, nw)>
  below(Search.MarkWord{}, v, r, 0, m, Fuel.cost(n, 10n), SMark{before, {==}, {==}, {==}},
    Fuel.stay(n, n, 11n, 10n, f, N.le_refl(n), {==}, budget))

def mark.step(+f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    +limit: U32, +last: Col, +r: U32, +w: U32, +j: U32, +m: U32,
    before: N.le(U32.to_nat(w), U32.to_nat(limit)), src: {r == T.read(U32, t, w) : U32},
    budget: N.le(Fuel.cost(Fuel.remain(limit, w), 10n), 1n+f), below: Goal(f, t, len, nw, first, ls, limit, last)) ->
    HitBy<t, limit, last, R.bfind(1n+f, 4, (T.reify(U32, t), r), len, w, j, m, first, ls, nw)>:
  +n = Fuel.remain(limit, w)
  +pos = first.col(Nat.is_lt(U32.to_nat(w), U32.to_nat(limit)), w, limit, last, {==}, before)
  %Equal.sym(U32, r, T.read(U32, t, w), src) :
    HitBy<t, limit, last, R.bfind(f, 1, (T.reify(U32, t), 0), len, w, 0, R.swar.has(first, _, 0), first, ls, nw)>
  below(Search.TestByte{}, 0, w, 0, mask(t, w, first), Fuel.cost(n, 9n), STest{C0{}, pos, {==}, {==}, {==}, {==}},
    Fuel.stay(n, n, 10n, 9n, f, N.le_refl(n), {==}, budget))

def test.step(+f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    +limit: U32, +last: Col, +r: U32, +w: U32, +col: Col, +m: U32,
    pos: Position<w, col, limit, last>, bits: {m == mask(t, w, first) : U32},
    budget: N.le(Fuel.cost(Fuel.remain(limit, w), 1n+cost(col)), 1n+f), below: Goal(f, t, len, nw, first, ls, limit, last)) ->
    HitBy<t, limit, last, R.bfind(1n+f, 1, (T.reify(U32, t), r), len, w, value(col), m, first, ls, nw)>:
  -a = T.reify(U32, t)
  +k = addr(w, col)
  +selected = Bool.pick(List<&2, R.Anc>, marked(m, col), ls, Nil{})
  +ok = tested(t, len, w, col, m, ls)
  +n = Fuel.remain(limit, w)
  %Equal.sym(Array<U32> & Bool, R.blits.go(selected, (a, False{}), len, k), (a, ok), Search.test(selected, t, len, k, False{})) :
    HitBy<t, limit, last, R.bfind(f, 2, R.blits.u(_), len, w, value(col), m, first, ls, nw)>
  below(Search.TakeTest{}, Bool.pick(U32, ok, 1, 0), w, value(col), m, Fuel.cost(n, cost(col)),
    STake{col, pos, {==}, bits, {==}, {==}, {==}},
    Fuel.stay(n, n, 1n+cost(col), cost(col), f, N.le_refl(n), N.le_refl(1n+cost(col)), budget))

def decode(n: Nat) -> Col:
  match n:
    case 0n:
      C0{}
    case 1n:
      C1{}
    case 2n:
      C2{}
    case _:
      C3{}

def col.roundtrip(j: Col) -> {decode(U32.to_nat(value(j))) == j : Col}:
  match j:
    case C0{}:
      {==}
    case C1{}:
      {==}
    case C2{}:
      {==}
    case C3{}:
      {==}

def col.same(+j: Col, +last: Col, h: {U32.to_nat(value(j)) == U32.to_nat(value(last)) : Nat}) -> {j == last : Col}:
  %col.roundtrip(j) : {_ == last : Col}
  %col.roundtrip(last) : {decode(U32.to_nat(value(j))) == _ : Col}
  Equal.cong(Nat, Col, decode, U32.to_nat(value(j)), U32.to_nat(value(last)), h)

def col.more(less: Bool, +t: T.Tree<U32>, +len: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    +limit: U32, +last: Col, +j: Col, before: N.le(U32.to_nat(value(j)), U32.to_nat(value(last))),
    split: {Nat.is_lt(U32.to_nat(value(j)), U32.to_nat(value(last))) == less : Bool},
    miss: {tested(t, len, limit, j, mask(t, limit, first), ls) == False{} : Bool},
    hit: {tested(t, len, limit, last, mask(t, limit, first), ls) == True{} : Bool}) -> N.lt(U32.to_nat(value(j)), U32.to_nat(value(last))):
  match less:
    case True{}:
      split
    case False{}:
      +same = col.same(j, last, Search.same.or.less(U32.to_nat(value(j)), U32.to_nat(value(last)), before, split))
      contra : {True{} == False{} : Bool} = (
        %hit : {_ == False{} : Bool}
        %same : {tested(t, len, limit, _, mask(t, limit, first), ls) == False{} : Bool}
        miss)
      Empty.absurd(N.lt(U32.to_nat(value(j)), U32.to_nat(value(last))), Closure.impossible(contra))

def lane.more(+t: T.Tree<U32>, +len: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    +limit: U32, +last: Col, +w: U32, +j: Col, +m: U32, same: {w == limit : U32},
    bound: N.le(U32.to_nat(value(j)), U32.to_nat(value(last))), bits: {m == mask(t, w, first) : U32},
    miss: {tested(t, len, w, j, m, ls) == False{} : Bool},
    hit: {tested(t, len, limit, last, mask(t, limit, first), ls) == True{} : Bool}) -> N.lt(U32.to_nat(value(j)), U32.to_nat(value(last))):
  +failed : {tested(t, len, limit, j, mask(t, limit, first), ls) == False{} : Bool} = (
    %same : {tested(t, len, _, j, mask(t, _, first), ls) == False{} : Bool}
    %bits : {tested(t, len, w, j, _, ls) == False{} : Bool}
    miss)
  col.more(Nat.is_lt(U32.to_nat(value(j)), U32.to_nat(value(last))), t, len, first, ls, limit, last, j, bound, {==}, failed, hit)

def pos.next(+t: T.Tree<U32>, +len: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    +limit: U32, +last: Col, +w: U32, +j: Col, +next: Col, +m: U32,
    pos: Position<w, j, limit, last>, bits: {m == mask(t, w, first) : U32},
    miss: {tested(t, len, w, j, m, ls) == False{} : Bool}, successor: {1n+U32.to_nat(value(j)) == U32.to_nat(value(next)) : Nat},
    hit: {tested(t, len, limit, last, mask(t, limit, first), ls) == True{} : Bool}) -> Position<w, next, limit, last>:
  match pos:
    case Earlier{early}:
      Earlier{early}
    case Last{+same, bound}:
      +less = lane.more(t, len, first, ls, limit, last, w, j, m, same, bound, bits, miss, hit)
      Last{same, (%successor : N.le(_, U32.to_nat(value(last))); N.le_of_lt_succ(1n+U32.to_nat(value(j)), U32.to_nat(value(last)), less))}

def col.max(j: Col) -> N.le(U32.to_nat(value(j)), 3n):
  match j:
    case C0{}:
      {==}
    case C1{}:
      {==}
    case C2{}:
      {==}
    case C3{}:
      {==}

def pos.next.word(+t: T.Tree<U32>, +len: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    +limit: U32, +last: Col, +w: U32, +m: U32, pos: Position<w, C3{}, limit, last>,
    bits: {m == mask(t, w, first) : U32}, miss: {tested(t, len, w, C3{}, m, ls) == False{} : Bool},
    hit: {tested(t, len, limit, last, mask(t, limit, first), ls) == True{} : Bool}) -> N.lt(U32.to_nat(w), U32.to_nat(limit)):
  match pos:
    case Earlier{early}:
      early
    case Last{same, bound}:
      +less = lane.more(t, len, first, ls, limit, last, w, C3{}, m, same, bound, bits, miss, hit)
      +no = N.not_le_of_lt(3n, U32.to_nat(value(last)), less)
      Empty.absurd(N.lt(U32.to_nat(w), U32.to_nat(limit)),
        Closure.impossible(Equal.trans(Bool, True{}, Nat.is_le(U32.to_nat(value(last)), 3n), False{},
          Equal.sym(Bool, Nat.is_le(U32.to_nat(value(last)), 3n), True{}, col.max(last)), no)))

def again.lane(+f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    +limit: U32, +last: Col, +w: U32, +j: Col, +next: Col, +m: U32,
    pos: Position<w, j, limit, last>, +bits: {m == mask(t, w, first) : U32},
    miss: {tested(t, len, w, j, m, ls) == False{} : Bool}, successor: {1n+U32.to_nat(value(j)) == U32.to_nat(value(next)) : Nat},
    hit: {tested(t, len, limit, last, mask(t, limit, first), ls) == True{} : Bool},
    cheaper: N.le(2n+cost(next), cost(j)), budget: N.le(Fuel.cost(Fuel.remain(limit, w), cost(j)), 1n+f),
    below: Goal(f, t, len, nw, first, ls, limit, last)) ->
    HitBy<t, limit, last, R.bfind(f, 1, (T.reify(U32, t), 0), len, w, value(next), m, first, ls, nw)>:
  +n = Fuel.remain(limit, w)
  +p = pos.next(t, len, first, ls, limit, last, w, j, next, m, pos, bits, miss, successor, hit)
  below(Search.TestByte{}, 0, w, value(next), m, Fuel.cost(n, 1n+cost(next)), STest{next, p, {==}, bits, {==}, {==}},
    Fuel.stay(n, n, cost(j), 1n+cost(next), f, N.le_refl(n), cheaper, budget))

def again.word(+f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    +limit: U32, +last: Col, +w: U32, +m: U32,
    pos: Position<w, C3{}, limit, last>, bits: {m == mask(t, w, first) : U32},
    miss: {tested(t, len, w, C3{}, m, ls) == False{} : Bool},
    hit: {tested(t, len, limit, last, mask(t, limit, first), ls) == True{} : Bool},
    budget: N.le(Fuel.cost(Fuel.remain(limit, w), 2n), 1n+f),
    below: Goal(f, t, len, nw, first, ls, limit, last)) ->
    HitBy<t, limit, last, R.bfind(f, 0, (T.reify(U32, t), 0), len, (w + 1 : U32), 0, m, first, ls, nw)>:
  +next = (w + 1 : U32)
  +n = Fuel.remain(limit, next)
  +less = pos.next.word(t, len, first, ls, limit, last, w, m, pos, bits, miss, hit)
  below(Search.SkipWords{}, 0, next, 0, m, Fuel.cost(n, 12n), SSkip{Search.next.before(w, limit, less), {==}, {==}},
    Fuel.move(n, Fuel.remain(limit, w), 1n, 12n, f, Fuel.advance(w, limit, less), {==}, budget))

def take.miss(+f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    +limit: U32, +last: Col, +w: U32, +j: Col, +m: U32,
    pos: Position<w, j, limit, last>, bits: {m == mask(t, w, first) : U32},
    miss: {tested(t, len, w, j, m, ls) == False{} : Bool},
    hit: {tested(t, len, limit, last, mask(t, limit, first), ls) == True{} : Bool},
    budget: N.le(Fuel.cost(Fuel.remain(limit, w), cost(j)), 1n+f),
    below: Goal(f, t, len, nw, first, ls, limit, last)) ->
    HitBy<t, limit, last, R.bfind(1n+f, 2, (T.reify(U32, t), 0), len, w, value(j), m, first, ls, nw)>:
  match j:
    case C0{}:
      again.lane(f, t, len, nw, first, ls, limit, last, w, C0{}, C1{}, m, pos, bits, miss, {==}, hit, {==}, budget, below)
    case C1{}:
      again.lane(f, t, len, nw, first, ls, limit, last, w, C1{}, C2{}, m, pos, bits, miss, {==}, hit, {==}, budget, below)
    case C2{}:
      again.lane(f, t, len, nw, first, ls, limit, last, w, C2{}, C3{}, m, pos, bits, miss, {==}, hit, {==}, budget, below)
    case C3{}:
      again.word(f, t, len, nw, first, ls, limit, last, w, m, pos, bits, miss, hit, budget, below)

def col.budget(j: Col) -> N.le(2n, cost(j)):
  match j:
    case C0{}:
      {==}
    case C1{}:
      {==}
    case C2{}:
      {==}
    case C3{}:
      {==}

def take.result(found: Bool, +f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    +limit: U32, +last: Col, +w: U32, +j: Col, +m: U32,
    pos: Position<w, j, limit, last>, bits: {m == mask(t, w, first) : U32},
    tested.eq: {tested(t, len, w, j, m, ls) == found : Bool},
    hit: {tested(t, len, limit, last, mask(t, limit, first), ls) == True{} : Bool},
    budget: N.le(Fuel.cost(Fuel.remain(limit, w), cost(j)), 1n+f), below: Goal(f, t, len, nw, first, ls, limit, last)) ->
    HitBy<t, limit, last, R.bfind(1n+f, 2, (T.reify(U32, t), Bool.pick(U32, found, 1, 0)), len, w, value(j), m, first, ls, nw)>:
  match found:
    case False{}:
      take.miss(f, t, len, nw, first, ls, limit, last, w, j, m, pos, bits, tested.eq, hit, budget, below)
    case True{}:
      +n = Fuel.remain(limit, w)
      +phase = cost(j)
      +rank = Fuel.cost(n, phase)
      +minimum = N.le_trans(2n, phase, rank, col.budget(j), N.le_add_left(phase, Fuel.base(n)))
      +room = N.le_trans(2n, rank, 1n+f, minimum, budget)
      below(Search.Found{}, 0, w, value(j), m, 1n, SFound{j, pos, {==}, {==}, {==}}, room)

def rank.floor(+rank: Nat, +r: Nat, +s: Nat, eq: {rank == Fuel.cost(r, s) : Nat}, pos: N.le(1n, s)) -> N.le(1n, rank):
  %Equal.sym(Nat, rank, Fuel.cost(r, s), eq) : N.le(1n, _)
  N.le_trans(1n, s, Fuel.cost(r, s), pos, N.le_add_left(s, Fuel.base(r)))

def rank.min(+t: T.Tree<U32>, +len: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>, +limit: U32, +last: Col,
    +ph: Search.Phase, +r: U32, +w: U32, +j: U32, +m: U32, +rank: Nat,
    s: State<t, len, first, ls, limit, last, ph, r, w, j, m, rank>) -> N.le(1n, rank):
  match s:
    case SSkip{_, _, eq}:
      rank.floor(rank, Fuel.remain(limit, w), 12n, eq, {==})
    case SRead{_, _, eq}:
      rank.floor(rank, Fuel.remain(limit, r), 11n, eq, {==})
    case SMark{_, _, _, eq}:
      rank.floor(rank, Fuel.remain(limit, w), 10n, eq, {==})
    case STest{col, _, _, _, _, eq}:
      rank.floor(rank, Fuel.remain(limit, w), 1n+cost(col), eq, N.zero_le(cost(col)))
    case STake{col, _, _, _, _, _, eq}:
      rank.floor(rank, Fuel.remain(limit, w), cost(col), eq, N.le_trans(1n, 2n, cost(col), {==}, col.budget(col)))
    case SFound{_, _, _, _, eq}:
      %Equal.sym(Nat, rank, 1n, eq) : N.le(1n, _)
      {==}

def empty.step(+t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>, +limit: U32, +last: Col,
    +ph: Search.Phase, +r: U32, +w: U32, +j: U32, +m: U32, +rank: Nat,
    s: State<t, len, first, ls, limit, last, ph, r, w, j, m, rank>, budget: N.le(rank, 0n)) ->
    HitBy<t, limit, last, R.bfind(0n, Search.phase(ph), (T.reify(U32, t), r), len, w, j, m, first, ls, nw)>:
  +min = rank.min(t, len, first, ls, limit, last, ph, r, w, j, m, rank, s)
  Empty.absurd(HitBy<t, limit, last, (T.reify(U32, t), None{})>,
    Closure.impossible(Equal.sym(Bool, False{}, True{}, N.le_trans(1n, rank, 0n, min, budget))))

def positive(+f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>, +limit: U32, +last: Col,
    witness: Witness<t, len, nw, first, ls, limit, last>, below: Goal(f, t, len, nw, first, ls, limit, last),
    +ph: Search.Phase, +r: U32, +w: U32, +j: U32, +m: U32, +rank: Nat,
    s: State<t, len, first, ls, limit, last, ph, r, w, j, m, rank>, budget: N.le(rank, 1n+f)) ->
    HitBy<t, limit, last, R.bfind(1n+f, Search.phase(ph), (T.reify(U32, t), r), len, w, j, m, first, ls, nw)>:
  Anchor{inside, stop, hit} = witness
  match s:
    case SSkip{before, mode, eq}:
      %Equal.sym(Search.Phase, ph, Search.SkipWords{}, mode) :
        HitBy<t, limit, last, R.bfind(1n+f, Search.phase(_), (T.reify(U32, t), r), len, w, j, m, first, ls, nw)>
      skip.step(f, t, len, nw, first, ls, limit, last, r, w, j, m, before, stop, (%eq : N.le(_, 1n+f); budget), below)
    case SRead{before, mode, eq}:
      %Equal.sym(Search.Phase, ph, Search.ReadWord{}, mode) :
        HitBy<t, limit, last, R.bfind(1n+f, Search.phase(_), (T.reify(U32, t), r), len, w, j, m, first, ls, nw)>
      read.step(f, t, len, nw, first, ls, limit, last, r, w, j, m, before, inside, (%eq : N.le(_, 1n+f); budget), below)
    case SMark{before, src, mode, eq}:
      %Equal.sym(Search.Phase, ph, Search.MarkWord{}, mode) :
        HitBy<t, limit, last, R.bfind(1n+f, Search.phase(_), (T.reify(U32, t), r), len, w, j, m, first, ls, nw)>
      mark.step(f, t, len, nw, first, ls, limit, last, r, w, j, m, before, src, (%eq : N.le(_, 1n+f); budget), below)
    case STest{+col, pos, at, bits, mode, eq}:
      %Equal.sym(Search.Phase, ph, Search.TestByte{}, mode) :
        HitBy<t, limit, last, R.bfind(1n+f, Search.phase(_), (T.reify(U32, t), r), len, w, j, m, first, ls, nw)>
      %Equal.sym(U32, j, value(col), at) :
        HitBy<t, limit, last, R.bfind(1n+f, 1, (T.reify(U32, t), r), len, w, _, m, first, ls, nw)>
      test.step(f, t, len, nw, first, ls, limit, last, r, w, col, m, pos, bits, (%eq : N.le(_, 1n+f); budget), below)
    case STake{+col, pos, at, bits, src, mode, eq}:
      +seen = tested(t, len, w, col, m, ls)
      %Equal.sym(Search.Phase, ph, Search.TakeTest{}, mode) :
        HitBy<t, limit, last, R.bfind(1n+f, Search.phase(_), (T.reify(U32, t), r), len, w, j, m, first, ls, nw)>
      %Equal.sym(U32, j, value(col), at) :
        HitBy<t, limit, last, R.bfind(1n+f, 2, (T.reify(U32, t), r), len, w, _, m, first, ls, nw)>
      %Equal.sym(U32, r, Bool.pick(U32, seen, 1, 0), src) :
        HitBy<t, limit, last, R.bfind(1n+f, 2, (T.reify(U32, t), _), len, w, value(col), m, first, ls, nw)>
      take.result(seen, f, t, len, nw, first, ls, limit, last, w, col, m, pos, bits, {==}, hit, (%eq : N.le(_, 1n+f); budget), below)
    case SFound{+col, pos, at, mode, _}:
      %Equal.sym(Search.Phase, ph, Search.Found{}, mode) :
        HitBy<t, limit, last, R.bfind(1n+f, Search.phase(_), (T.reify(U32, t), r), len, w, j, m, first, ls, nw)>
      %Equal.sym(U32, j, value(col), at) :
        HitBy<t, limit, last, R.bfind(1n+f, 5, (T.reify(U32, t), r), len, w, _, m, first, ls, nw)>
      Hit{w, col, {==}, pos}

def run(+f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    +limit: U32, +last: Col, +witness: Witness<t, len, nw, first, ls, limit, last>) -> Goal(f, t, len, nw, first, ls, limit, last):
  match f:
    case 0n:
      empty.step(t, len, nw, first, ls, limit, last)
    case 1n+p:
      positive(p, t, len, nw, first, ls, limit, last, witness, run(p, t, len, nw, first, ls, limit, last, witness))

def start.with(+t: T.Tree<U32>, +len: U32, +ls: List<&2, R.Anc>, +limit: U32, +last: Col,
    +v: Witness<t, len, ((len + 3) >> 2n : U32), R.ancs.sets(ls, Nil{}), ls, limit, last>) ->
    HitBy<t, limit, last, R.bfind.start(T.reify(U32, t), len, ls)>:
  Anchor{+inside, word, byte} = v
  +nw = ((len + 3) >> 2n : U32)
  +first = R.ancs.sets(ls, Nil{})
  +f = Nat.add(Nat.mul(12n, U32.to_nat(nw)), 8n)
  +rank = Fuel.cost(Fuel.remain(limit, 0), 12n)
  run(f, t, len, nw, first, ls, limit, last, Anchor{inside, word, byte})(Search.SkipWords{}, 0, 0, 0, 0, rank,
    SSkip{N.zero_le(U32.to_nat(limit)), {==}, {==}}, Fuel.enough(limit, nw, inside))

def column(l: Mask.Lane) -> Col:
  match l:
    case Mask.Low{}:
      C0{}
    case Mask.Second{}:
      C1{}
    case Mask.Third{}:
      C2{}
    case Mask.High{}:
      C3{}

def col.of(i: U32) -> Col:
  column(Search.lane.of(i))

def col.low(a: Bool, b: Bool) ->
    {value(column(Search.lane(a, b))) == U32{WCon{a, WCon{b, Word.zero(30n)}}} : U32}:
  match a b:
    case False{} False{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} True{}:
      {==}

def col.value(+i: U32) -> {value(col.of(i)) == U32.and(i, 3) : U32}:
  U32{WCon{+a, WCon{+b, +t}}} = i
  %Equal.sym(U32, U32.and(i, 3), U32{WCon{a, WCon{b, Word.zero(30n)}}}, Packed.low2(a, b, t)) : {value(column(Search.lane(a, b))) == _ : U32}
  col.low(a, b)

def address.value(+w: U32, +j: U32, +radix: U32, +cap: Nat, +same: {cap == L.pow2(32n) : Nat},
    +fits: N.lt(Nat.add(Nat.mul(U32.to_nat(w), U32.to_nat(radix)), U32.to_nat(j)), cap)) ->
    {U32.to_nat(((w * radix) + j : U32)) == Nat.add(Nat.mul(U32.to_nat(w), U32.to_nat(radix)), U32.to_nat(j)) : Nat}:
  +p = (w * radix : U32)
  +n = Nat.mul(U32.to_nat(w), U32.to_nat(radix))
  +k = U32.to_nat(j)
  +pfit : N.lt(n, cap) = N.lt_of_le_of_lt(n, Nat.add(n, k), cap, N.le_add_right(n, k), fits)
  +prod : {U32.to_nat(p) == n : Nat} = Word.mul.bounded(w, radix, cap, same, pfit)
  +ha : N.lt(Nat.add(U32.to_nat(p), k), cap) = (%Equal.sym(Nat, U32.to_nat(p), n, prod) : N.lt(Nat.add(_, k), cap); fits)
  %prod : {U32.to_nat((p + j : U32)) == Nat.add(_, k) : Nat}
  Word.add.bounded(p, j, cap, same, ha)

def address.of(+i: U32, +cap: Nat, same: {cap == L.pow2(32n) : Nat}, bound: N.lt(U32.to_nat(i), cap)) ->
    {addr(U32.shrn(i, 2n), col.of(i)) == i : U32}:
  +w = U32.shrn(i, 2n)
  +j = U32.and(i, 3)
  +sum = Nat.add(Nat.mul(U32.to_nat(w), 4n), U32.to_nat(j))
  +index = Packed.index_nat(i)
  +room : N.lt(sum, cap) = (%Equal.sym(Nat, sum, U32.to_nat(i), index) : N.lt(_, cap); bound)
  %Equal.sym(U32, value(col.of(i)), j, col.value(i)) : {((w * 4) + _ : U32) == i : U32}
  L.u32_to_nat_inj(((w * 4) + j : U32), i, Equal.trans(Nat, U32.to_nat(((w * 4) + j : U32)), sum, U32.to_nat(i),
    address.value(w, j, 4, cap, same, room), index))

def word.inside(+i: U32, +len: U32, +cap: Nat, pad: N.lt(Nat.add(U32.to_nat(len), 3n), cap), fit: N.le(cap, L.pow2(32n)),
    h: N.lt(U32.to_nat(i), U32.to_nat(len))) -> N.lt(U32.to_nat(U32.shrn(i, 2n)), U32.to_nat(((len + 3) >> 2n : U32))):
  +n = U32.to_nat(len)
  +end = Nat.div(Nat.add(n, 3n), 4n)
  %Equal.sym(Nat, U32.to_nat(((len + 3) >> 2n : U32)), end, Packed.words_nat(len, cap, pad, fit)) : N.lt(U32.to_nat(U32.shrn(i, 2n)), _)
  Packed.div4_lt(i, end, N.lt_of_lt_of_le(U32.to_nat(i), n, Nat.mul(end, 4n), h, Packed.rounded_cover(n)))

def witness.at(+t: T.Tree<U32>, +len: U32, +nw: U32, +ls: List<&2, R.Anc>, +i: U32, +a: Nat,
    valid: N.lt(U32.to_nat(U32.shrn(i, 2n)), U32.to_nat(nw)),
    +member: Mask.At(R.ancs.sets(ls, Nil{}), a, Packed.peek(t, i)), ok: {Search.any(ls, t, len, i, False{}) == True{} : Bool}) ->
    Witness<t, len, nw, R.ancs.sets(ls, Nil{}), ls, U32.shrn(i, 2n), col.of(i)>:
  +first = R.ancs.sets(ls, Nil{})
  +w = U32.shrn(i, 2n)
  +j = col.of(i)
  +m = mask(t, w, first)
  +mark = Search.marks.peek(t, i, first, a, member)
  +test : {marked(m, j) == True{} : Bool} = (
    %Equal.sym(U32, value(j), U32.and(i, 3), col.value(i)) :
      {U32.is_ne(U32.and(U32.shrn(m, U32.to_nat(((_ * 8) + 7 : U32))), 1), 0) == True{} : Bool}
    Search.candidate.peek(t, i, first, a, member))
  +found : {tested(t, len, w, j, m, ls) == True{} : Bool} = (
    %Equal.sym(Bool, marked(m, j), True{}, test) : {Search.any(Bool.pick(List<&2, R.Anc>, _, ls, Nil{}), t, len, addr(w, j), False{}) == True{} : Bool}
    %Equal.sym(U32, addr(w, j), i, address.of(i, L.pow2(32n), {==}, L.u32_to_nat_lt(i))) : {Search.any(ls, t, len, _, False{}) == True{} : Bool}
    ok)
  Anchor{valid, Search.probe.true(U32.is_lt(w, nw), t, i, first, mark), found}

def linear(+w: U32, j: Col) -> Nat:
  Nat.add(Nat.mul(U32.to_nat(w), 4n), U32.to_nat(value(j)))

def position.linear(+w: U32, +j: Col, +limit: U32, +last: Col, pos: Position<w, j, limit, last>) ->
    N.le(linear(w, j), linear(limit, last)):
  match pos:
    case Earlier{less}:
      +n = U32.to_nat(w)
      +top = U32.to_nat(limit)
      +b = Nat.mul(n, 4n)
      +end = Nat.mul(top, 4n)
      +hi = Nat.mul(1n+n, 4n)
      +first = N.add_le_add_left(U32.to_nat(value(j)), 4n, b, N.le_trans(U32.to_nat(value(j)), 3n, 4n, col.max(j), {==}))
      +order : N.le(linear(w, j), hi) = (%N.add_comm(b, 4n) : N.le(linear(w, j), _); first)
      +room = N.mul_le_mul_right(1n+n, top, 4n, N.succ_le_of_lt(n, top, less))
      N.le_trans(linear(w, j), end, linear(limit, last),
        N.le_trans(linear(w, j), hi, end, order, room), N.le_add_right(end, U32.to_nat(value(last))))
    case Last{same, bound}:
      %Equal.sym(U32, w, limit, same) : N.le(linear(_, j), linear(limit, last))
      N.add_le_add_left(U32.to_nat(value(j)), U32.to_nat(value(last)), Nat.mul(U32.to_nat(limit), 4n), bound)

type Answer<-t: T.Tree<U32>, -i: U32, -got: Search.Find()> is Type:
  FoundAt{k: U32, result: {got == (T.reify(U32, t), Some{k}) : Search.Find()}, before: N.le(U32.to_nat(k), U32.to_nat(i))}

def address.before(+w: U32, +j: Col, +i: U32, +cap: Nat, same: {cap == L.pow2(32n) : Nat},
    bound: N.lt(U32.to_nat(i), cap), h: N.le(linear(w, j), linear(U32.shrn(i, 2n), col.of(i)))) ->
    N.le(U32.to_nat(addr(w, j)), U32.to_nat(i)):
  +index : {linear(U32.shrn(i, 2n), col.of(i)) == U32.to_nat(i) : Nat} = (
    %Equal.sym(U32, value(col.of(i)), U32.and(i, 3), col.value(i)) :
      {Nat.add(Nat.mul(U32.to_nat(U32.shrn(i, 2n)), 4n), U32.to_nat(_)) == U32.to_nat(i) : Nat}
    Packed.index_nat(i))
  +less : N.le(linear(w, j), U32.to_nat(i)) = (%index : N.le(linear(w, j), _); h)
  +room = N.lt_of_le_of_lt(linear(w, j), U32.to_nat(i), cap, less, bound)
  %Equal.sym(Nat, U32.to_nat(addr(w, j)), linear(w, j), address.value(w, value(j), 4, cap, same, room)) : N.le(_, U32.to_nat(i))
  less

def answer(+t: T.Tree<U32>, +i: U32, +cap: Nat, same: {cap == L.pow2(32n) : Nat},
    bound: N.lt(U32.to_nat(i), cap), -got: Search.Find(), h: HitBy<t, U32.shrn(i, 2n), col.of(i), got>) ->
    Answer<t, i, got>:
  Hit{+w, +j, result, pos} = h
  FoundAt{addr(w, j), result, address.before(w, j, i, cap, same, bound, position.linear(w, j, U32.shrn(i, 2n), col.of(i), pos))}

# A witnessed literal forces the actual packed scan to return at or before it.
def start.at(+t: T.Tree<U32>, +len: U32, +ls: List<&2, R.Anc>, +i: U32, +a: Nat,
    +cap: Nat, fit: N.le(cap, L.pow2(32n)), pad: N.lt(Nat.add(U32.to_nat(len), 3n), cap),
    +inside: N.lt(U32.to_nat(i), U32.to_nat(len)), member: Mask.At(R.ancs.sets(ls, Nil{}), a, Packed.peek(t, i)),
    ok: {Search.any(ls, t, len, i, False{}) == True{} : Bool}) -> Answer<t, i, R.bfind.start(T.reify(U32, t), len, ls)>:
  +nw = ((len + 3) >> 2n : U32)
  +v = witness.at(t, len, nw, ls, i, a, word.inside(i, len, cap, pad, fit, inside), member, ok)
  answer(t, i, L.pow2(32n), {==}, L.u32_to_nat_lt(i), R.bfind.start(T.reify(U32, t), len, ls),
    start.with(t, len, ls, U32.shrn(i, 2n), col.of(i), v))
