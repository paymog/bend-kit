import Base
import ./regex.bend as R
import ./bit-round-proof.bend as Bit
import ./bit-projection-proof.bend as P
import ./bit-step-proof.bend as Rows
import ./closure-observe-proof.bend as O
import ./scan-member-proof.bend as Scan
import ./scan-successor-proof.bend as Size
import ./dfa-lead-closure-proof.bend as Cover
import ./closure-coverage-proof.bend as C
import ./closure-union-proof.bend as Union
import ./closure-drain-proof.bend as Drain
import ./closure-range-proof.bend as Range
import ./closure-reach-proof.bend as In
import ./dfa-first-proof.bend as Ref
import ./dfa-search-proof.bend as Search
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as W
import ../encoding/utf8-arithmetic-proof.bend as U

def iff.with(-T: Type, a: Bool, b: Bool, state: T,
    f: T -> {a == True{} : Bool} -> {b == True{} : Bool},
    g: T -> {b == True{} : Bool} -> {a == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      Empty.absurd({True{} == False{} : Bool}, B.false_ne_true()(f(state, {==})))
    case False{} True{}:
      Empty.absurd({False{} == True{} : Bool}, B.false_ne_true()(g(state, {==})))

def index.true(inst: Maybe<&2, R.Inst>, +pc: U32, +other: U32,
    yes: {O.probe.inst(O.Consume{U32.to_nat(pc)}, inst, other) == True{} : Bool}) -> {pc == other : U32}:
  match inst:
    case Some{R.ISet{_, _}}:
      W.u32_to_nat_inj(pc, other, N.eq_of_is_eq(U32.to_nat(pc), U32.to_nat(other), yes))
    case Some{R.IMatch{}}:
      Empty.absurd({pc == other : U32}, B.false_ne_true()(yes))
    case Some{R.IJmp{_}}:
      Empty.absurd({pc == other : U32}, B.false_ne_true()(yes))
    case Some{R.ISplit{_, _}}:
      Empty.absurd({pc == other : U32}, B.false_ne_true()(yes))
    case Some{R.ISave{_}}:
      Empty.absurd({pc == other : U32}, B.false_ne_true()(yes))
    case Some{R.IAssert{_}}:
      Empty.absurd({pc == other : U32}, B.false_ne_true()(yes))
    case None{}:
      Empty.absurd({pc == other : U32}, B.false_ne_true()(yes))

def witness.at(+ready: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +pc: U32,
    w: O.Witness(R.vm.pcs(ready), prog, O.Consume{U32.to_nat(pc)})) -> Cover.In(pc, R.vm.pcs(ready)):
  (+other, (has, hit)) = w
  %Equal.sym(U32, pc, other, index.true(R.trie.at(R.Inst, prog, other), pc, other, hit)) : Cover.In(_, R.vm.pcs(ready))
  has

def contains.consume(+ready: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +pc: U32, +neg: Bool, +set: List<&2, R.Item>,
    op: {R.trie.at(R.Inst, prog, pc) == Some{R.ISet{neg, set}} : Maybe<&2, R.Inst>}, has: Cover.In(pc, R.vm.pcs(ready))) ->
    {O.observed(R.vm.pcs(ready), prog, O.Consume{U32.to_nat(pc)}) == True{} : Bool}:
  O.sound(R.vm.pcs(ready), prog, O.Consume{U32.to_nat(pc)}, pc, has,
    (%Equal.sym(Maybe<&2, R.Inst>, R.trie.at(R.Inst, prog, pc), Some{R.ISet{neg, set}}, op) :
      {O.probe.inst(O.Consume{U32.to_nat(pc)}, _, pc) == True{} : Bool}; N.is_eq_refl(U32.to_nat(pc))))

def consume.contains(+ready: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +pc: U32,
    yes: {O.observed(R.vm.pcs(ready), prog, O.Consume{U32.to_nat(pc)}) == True{} : Bool}) -> Cover.In(pc, R.vm.pcs(ready)):
  witness.at(ready, prog, pc, O.witness(R.vm.pcs(ready), prog, O.Consume{U32.to_nat(pc)}, yes))

def MaskOf(+ready: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +cur: U32) -> Type:
  @j:Nat -> N.lt(j, 32n) -> {P.observed(j, cur) == O.observed(R.vm.pcs(ready), prog, O.Consume{j}) : Bool}

def live.contains(+ready: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +cur: U32, +pc: U32, small: N.lt(U32.to_nat(pc), 32n),
    layout: MaskOf(ready, prog, cur), active: {P.observed(U32.to_nat(pc), cur) == True{} : Bool}) -> Cover.In(pc, R.vm.pcs(ready)):
  consume.contains(ready, prog, pc,
    (%layout(U32.to_nat(pc), small) : {_ == True{} : Bool}; active))

def contains.live(+ready: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +cur: U32, +pc: U32, +neg: Bool, +set: List<&2, R.Item>,
    small: N.lt(U32.to_nat(pc), 32n), layout: MaskOf(ready, prog, cur), op: {R.trie.at(R.Inst, prog, pc) == Some{R.ISet{neg, set}} : Maybe<&2, R.Inst>},
    has: Cover.In(pc, R.vm.pcs(ready))) -> {P.observed(U32.to_nat(pc), cur) == True{} : Bool}:
  +t = O.observed(R.vm.pcs(ready), prog, O.Consume{U32.to_nat(pc)})
  Equal.trans(Bool, P.observed(U32.to_nat(pc), cur), t, True{}, layout(U32.to_nat(pc), small), contains.consume(ready, prog, pc, neg, set, op, has))

def both.true(+a: Bool, +b: Bool, left: {a == True{} : Bool}, right: {b == True{} : Bool}) -> {(a && b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, left) : {(_ && b) == True{} : Bool}
  right

# Forget the compiled row number, retaining the real consuming PC and its next closure.
def Depart(+ready: List<&2, R.Th>, +xs: List<&2, R.Inst>, +fuel: Nat, +view: Bit.View, +c: U32) -> Data:
  +Sigma<U32, pc => +Sigma<Bool, neg => +Sigma<List<&2, R.Item>, set =>
    +Sigma<N.lt(U32.to_nat(pc), List.length(&2, R.Inst, xs)), _ =>
      +Sigma<{R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc) == Some{R.ISet{neg, set}} : Maybe<&2, R.Inst>}, _ =>
        +Sigma<Cover.In(pc, R.vm.pcs(ready)), _ =>
          +Sigma<{Bool.xor(neg, R.items.has(set, c)) == True{} : Bool}, _ =>
            {Bit.see(view, Bit.effect(Rows.row(fuel, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc, neg, set))) == True{} : Bool}>>>>>>>

def split.and(+a: Bool, +b: Bool, -goal: Data, proof: +Sigma<{a == True{} : Bool}, _ => {b == True{} : Bool}>,
    then: {a == True{} : Bool} -> {b == True{} : Bool} -> goal) -> goal:
  (left, right) = proof
  then(left, right)

def with.and(+a: Bool, +b: Bool, -goal: Data, proof: {(a && b) == True{} : Bool},
    then: {a == True{} : Bool} -> {b == True{} : Bool} -> goal) -> goal:
  split.and(a, b, goal, Scan.and.true(a, b, proof), then)

def from.active(+ready: List<&2, R.Th>, +xs: List<&2, R.Inst>, +fuel: Nat, +view: Bit.View, +cur: U32, +c: U32,
    +pc: U32, +neg: Bool, +set: List<&2, R.Item>, +fit: N.le(List.length(&2, R.Inst, xs), 32n),
    +bound: N.lt(U32.to_nat(pc), List.length(&2, R.Inst, xs)),
    op: {R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc) == Some{R.ISet{neg, set}} : Maybe<&2, R.Inst>},
    layout: MaskOf(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), cur),
    hit: Bit.Emits(Rows.row(fuel, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc, neg, set), view, cur, c)) -> Depart(ready, xs, fuel, view, c):
  +prog = R.trie.from(R.Inst, xs, 0, R.TTip{})
  +row = Rows.row(fuel, prog, pc, neg, set)
  +live = P.observed(U32.to_nat(pc), cur)
  +text = Bool.xor(neg, R.items.has(set, c))
  +effect = Bit.see(view, Bit.effect(row))
  +small = N.lt_of_lt_of_le(U32.to_nat(pc), List.length(&2, R.Inst, xs), 32n, bound, fit)
  with.and(live && text, effect, Depart(ready, xs, fuel, view, c), hit, active => out =>
    with.and(live, text, Depart(ready, xs, fuel, view, c), active, in_cur => matches =>
      (pc, (neg, (set, (bound, (op, (live.contains(ready, prog, cur, pc, small, layout, in_cur), (matches, out)))))))))

def actual.depart(+ready: List<&2, R.Th>, +xs: List<&2, R.Inst>, +fuel: Nat, +view: Bit.View, +cur: U32, +c: U32,
    +row: Rows.Row, +fit: N.le(List.length(&2, R.Inst, xs), 32n), layout: MaskOf(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), cur),
    actual: Bit.Actual(xs, fuel, row), hit: Bit.Emits(row, view, cur, c)) -> Depart(ready, xs, fuel, view, c):
  (+pc, (+neg, (+set, (bound, (op, made))))) = actual
  +r = Rows.row(fuel, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc, neg, set)
  from.active(ready, xs, fuel, view, cur, c, pc, neg, set, fit, bound, op, layout, (%made : Bit.Emits(_, view, cur, c); hit))

def bit.depart(+ready: List<&2, R.Th>, +xs: List<&2, R.Inst>, +fuel: Nat, +view: Bit.View, +cur: U32, +c: U32,
    +fit: N.le(List.length(&2, R.Inst, xs), 32n), layout: MaskOf(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), cur),
    w: Bit.Witness(Rows.generated(xs, fuel, R.trie.from(R.Inst, xs, 0, R.TTip{}), 0), view, cur, c)) -> Depart(ready, xs, fuel, view, c):
  (+i, (+row, (at, hit))) = w
  actual.depart(ready, xs, fuel, view, cur, c, row, fit, layout, Bit.actual(xs, fuel, i, row, fit, at), hit)

def bit.pack(+rows: List<&2, Rows.Row>, +view: Bit.View, +cur: U32, +c: U32, +row: Rows.Row,
    made: Bit.Made(rows, row), yes: Bit.Emits(row, view, cur, c)) -> Bit.Witness(rows, view, cur, c):
  (+i, at) = made
  (i, (row, (at, yes)))

def depart.bit(+ready: List<&2, R.Th>, +xs: List<&2, R.Inst>, +fuel: Nat, +view: Bit.View, +cur: U32, +c: U32,
    +fit: N.le(List.length(&2, R.Inst, xs), 32n), layout: MaskOf(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), cur),
    from: Depart(ready, xs, fuel, view, c)) -> Bit.Witness(Rows.generated(xs, fuel, R.trie.from(R.Inst, xs, 0, R.TTip{}), 0), view, cur, c):
  (+pc, (+neg, (+set, (bound, (+op, (has, (text, effect))))))) = from
  +prog = R.trie.from(R.Inst, xs, 0, R.TTip{})
  +row = Rows.row(fuel, prog, pc, neg, set)
  +rows = Rows.generated(xs, fuel, prog, 0)
  +small = N.lt_of_lt_of_le(U32.to_nat(pc), List.length(&2, R.Inst, xs), 32n, bound, fit)
  live = contains.live(ready, prog, cur, pc, neg, set, small, layout, op, has)
  bit.pack(rows, view, cur, c, row, Bit.actual.made(xs, fuel, pc, neg, set, fit, small, op),
    both.true(Bit.active(row, cur, c), Bit.see(view, Bit.effect(row)), both.true(P.observed(U32.to_nat(pc), cur),
      Bool.xor(neg, R.items.has(set, c)), live, text), effect))

def next.char(view: Bit.View) -> Maybe<&2, Char>:
  match view:
    case Bit.Mask{_}:
      Some{Chr{0}}
    case Bit.Interior{}:
      Some{Chr{0}}
    case Bit.End{}:
      None{}

def next(+xs: List<&2, R.Inst>, +c: U32, view: Bit.View) -> C.Context:
  C.Context{xs, Some{Chr{c}}, next.char(view)}

def query(view: Bit.View) -> O.Query:
  match view:
    case Bit.Mask{j}:
      O.Consume{j}
    case Bit.Interior{}:
      O.Accept{}
    case Bit.End{}:
      O.Accept{}

def effect.agrees(view: Bit.View, +xs: List<&2, R.Inst>, +c: U32, +pc: U32, +neg: Bool, +set: List<&2, R.Item>) ->
    {Bit.see(view, Bit.effect(Rows.row(Union.Fuel(next(xs, c, view)), R.trie.from(R.Inst, xs, 0, R.TTip{}), pc, neg, set))) ==
      O.read(query(view), O.row(next(xs, c, view), (pc + 1 : U32))) : Bool}:
  match view:
    case Bit.Mask{_}:
      {==}
    case Bit.Interior{}:
      {==}
    case Bit.End{}:
      {==}

def successors(ready: List<&2, R.Th>, prog: R.Trie<R.Inst>, c: U32) -> List<&2, R.Th>:
  Size.items(R.scan(ready, prog, Some{Chr{c}}, True{}, R.Sc{Nil{}, None{}, False{}}))

def seeds(ready: List<&2, R.Th>, prog: R.Trie<R.Inst>, c: U32) -> List<&2, R.Th>:
  R.Th{0, Nil{}} <> successors(ready, prog, c)

def Miss(+ready: List<&2, R.Th>, +prog: R.Trie<R.Inst>) -> Data:
  {O.observed(R.vm.pcs(ready), prog, O.Accept{}) == False{} : Bool}

def depart.seed(+ready: List<&2, R.Th>, +xs: List<&2, R.Inst>, +view: Bit.View, +c: U32,
    miss: Miss(ready, R.trie.from(R.Inst, xs, 0, R.TTip{})), from: Depart(ready, xs, Union.Fuel(next(xs, c, view)), view, c)) ->
    O.AtPackedSeed(next(xs, c, view), seeds(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), c), query(view)):
  (+pc, (+neg, (+set, (_, (op, (has, (text, effect))))))) = from
  +prog = R.trie.from(R.Inst, xs, 0, R.TTip{})
  +dest = (pc + 1 : U32)
  +hit : {Scan.takes(R.trie.at(R.Inst, prog, pc), pc, c, dest) == True{} : Bool} =
    (%Equal.sym(Maybe<&2, R.Inst>, R.trie.at(R.Inst, prog, pc), Some{R.ISet{neg, set}}, op) : {Scan.takes(_, pc, c, dest) == True{} : Bool};
      both.true(Bool.xor(neg, R.items.has(set, c)), U32.is_eq(dest, dest), text,
        Equal.trans(Bool, U32.is_eq(dest, dest), Nat.is_eq(U32.to_nat(dest), U32.to_nat(dest)), True{},
          W.u32_is_eq_nat(dest, dest), N.is_eq_refl(U32.to_nat(dest)))))
  +walk = Scan.show(ready, prog, c, dest, pc, has, hit)
  passed : Cover.In(dest, R.vm.pcs(successors(ready, prog, c))) =
    (%Equal.sym(Bool, Scan.member(dest, successors(ready, prog, c)), Scan.advances(ready, prog, c, dest),
      Scan.present(ready, prog, c, dest, miss)) : {_ == True{} : Bool}; walk)
  (dest, (In.skip(0, dest, R.vm.pcs(successors(ready, prog, c)), passed),
    (%effect.agrees(view, xs, c, pc, neg, set) : {_ == True{} : Bool}; effect)))

def found.set(inst: Maybe<&2, R.Inst>, +ready: List<&2, R.Th>, +xs: List<&2, R.Inst>, +view: Bit.View, +c: U32, +pc: U32, +dest: U32,
    op: {R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc) == inst : Maybe<&2, R.Inst>},
    bound: N.lt(U32.to_nat(pc), List.length(&2, R.Inst, xs)), has: Cover.In(pc, R.vm.pcs(ready)), passed: Scan.Passed(inst, pc, c, dest),
    yes: {O.read(query(view), O.row(next(xs, c, view), dest)) == True{} : Bool}) -> Depart(ready, xs, Union.Fuel(next(xs, c, view)), view, c):
  match inst:
    case Some{R.ISet{+neg, +set}}:
      (text, eq) = passed
      (pc, (neg, (set, (bound, (op, (has, (text, Equal.trans(Bool,
        Bit.see(view, Bit.effect(Rows.row(Union.Fuel(next(xs, c, view)), R.trie.from(R.Inst, xs, 0, R.TTip{}), pc, neg, set))),
        O.read(query(view), O.row(next(xs, c, view), (pc + 1 : U32))), True{}, effect.agrees(view, xs, c, pc, neg, set),
        (%Equal.sym(U32, (pc + 1 : U32), dest, U.eq.word((pc + 1 : U32), dest, eq)) :
          {O.read(query(view), O.row(next(xs, c, view), _)) == True{} : Bool}; yes)))))))))
    case Some{R.IJmp{_}}:
      match passed:
    case Some{R.ISplit{_, _}}:
      match passed:
    case Some{R.ISave{_}}:
      match passed:
    case Some{R.IAssert{_}}:
      match passed:
    case Some{R.IMatch{}}:
      match passed:
    case None{}:
      match passed:

def scan.depart(+ready: List<&2, R.Th>, +xs: List<&2, R.Inst>, +view: Bit.View, +c: U32, +dest: U32,
    live: Drain.Live(ready, List.length(&2, R.Inst, xs)),
    w: Scan.Witness(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), c, dest),
    yes: {O.read(query(view), O.row(next(xs, c, view), dest)) == True{} : Bool}) -> Depart(ready, xs, Union.Fuel(next(xs, c, view)), view, c):
  (+pc, (+has, hit)) = w
  +op = R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc)
  +n = List.length(&2, R.Inst, xs)
  found.set(op, ready, xs, view, c, pc, dest, {==}, Range.at(R.vm.pcs(ready), n, pc, Range.of.threads(ready, n, live), has),
    has, Scan.passed(op, pc, c, dest, hit), yes)

def seed.depart(+ready: List<&2, R.Th>, +xs: List<&2, R.Inst>, +view: Bit.View, +c: U32, +dest: U32,
    live: Drain.Live(ready, List.length(&2, R.Inst, xs)), miss: Miss(ready, R.trie.from(R.Inst, xs, 0, R.TTip{})),
    from: Cover.In(dest, R.vm.pcs(successors(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), c))),
    yes: {O.read(query(view), O.row(next(xs, c, view), dest)) == True{} : Bool}) -> Depart(ready, xs, Union.Fuel(next(xs, c, view)), view, c):
  +prog = R.trie.from(R.Inst, xs, 0, R.TTip{})
  scan.depart(ready, xs, view, c, dest, live, Scan.witness(ready, prog, c, dest,
    (%Scan.present(ready, prog, c, dest, miss) : {_ == True{} : Bool}; from)), yes)

def Initial(+xs: List<&2, R.Inst>, +view: Bit.View, +c: U32, +acc: R.Bs) -> Data:
  {Bit.see(view, acc) == O.read(query(view), O.row(next(xs, c, view), 0)) : Bool}

def Source(+xs: List<&2, R.Inst>, +view: Bit.View, +cur: U32, +c: U32, +acc: R.Bs) -> Type:
  Bit.From(Rows.generated(xs, Union.Fuel(next(xs, c, view)), R.trie.from(R.Inst, xs, 0, R.TTip{}), 0), view, cur, c, acc)

def FromSeed(+xs: List<&2, R.Inst>, +ready: List<&2, R.Th>, +view: Bit.View, +c: U32) -> Data:
  O.AtPackedSeed(next(xs, c, view), seeds(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), c), query(view))

def bit.seed(+xs: List<&2, R.Inst>, +ready: List<&2, R.Th>, +view: Bit.View, +cur: U32, +c: U32, +acc: R.Bs,
    fit: N.le(List.length(&2, R.Inst, xs), 32n), layout: MaskOf(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), cur),
    miss: Miss(ready, R.trie.from(R.Inst, xs, 0, R.TTip{})), initial: Initial(xs, view, c, acc),
    found: Source(xs, view, cur, c, acc)) -> FromSeed(xs, ready, view, c):
  match found:
    case Inl{fresh}:
      (0, (Ref.ref.head(0, R.vm.pcs(successors(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), c))),
        (%initial : {_ == True{} : Bool}; fresh)))
    case Inr{branch}:
      depart.seed(ready, xs, view, c, miss, bit.depart(ready, xs, Union.Fuel(next(xs, c, view)), view, cur, c, fit, layout, branch))

def seed.branch(+xs: List<&2, R.Inst>, +ready: List<&2, R.Th>, +view: Bit.View, +cur: U32, +c: U32, +acc: R.Bs, +dest: U32,
    fit: N.le(List.length(&2, R.Inst, xs), 32n), layout: MaskOf(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), cur),
    live: Drain.Live(ready, List.length(&2, R.Inst, xs)), miss: Miss(ready, R.trie.from(R.Inst, xs, 0, R.TTip{})),
    initial: Initial(xs, view, c, acc),
    from: {0 == dest : U32} | Cover.In(dest, R.vm.pcs(successors(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), c))),
    yes: {O.read(query(view), O.row(next(xs, c, view), dest)) == True{} : Bool}) -> Source(xs, view, cur, c, acc):
  match from:
    case Inl{eq}:
      Inl{Equal.trans(Bool, Bit.see(view, acc), O.read(query(view), O.row(next(xs, c, view), 0)), True{}, initial,
        (%Equal.sym(U32, 0, dest, eq) : {O.read(query(view), O.row(next(xs, c, view), _)) == True{} : Bool}; yes))}
    case Inr{other}:
      Inr{depart.bit(ready, xs, Union.Fuel(next(xs, c, view)), view, cur, c, fit, layout,
        seed.depart(ready, xs, view, c, dest, live, miss, other, yes))}

def seed.bit(+xs: List<&2, R.Inst>, +ready: List<&2, R.Th>, +view: Bit.View, +cur: U32, +c: U32, +acc: R.Bs,
    fit: N.le(List.length(&2, R.Inst, xs), 32n), layout: MaskOf(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), cur),
    live: Drain.Live(ready, List.length(&2, R.Inst, xs)), miss: Miss(ready, R.trie.from(R.Inst, xs, 0, R.TTip{})),
    initial: Initial(xs, view, c, acc), found: FromSeed(xs, ready, view, c)) -> Source(xs, view, cur, c, acc):
  (+dest, (seed, yes)) = found
  seed.branch(xs, ready, view, cur, c, acc, dest, fit, layout, live, miss, initial,
    In.split(U32.is_eq(0, dest), 0, dest, R.vm.pcs(successors(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), c)), {==}, seed), yes)

def outcome(+xs: List<&2, R.Inst>, +view: Bit.View, +cur: U32, +c: U32, +acc: R.Bs) -> Bool:
  +prog = R.trie.from(R.Inst, xs, 0, R.TTip{})
  Bit.see(view, R.bits.step(R.bits.sets(xs, Union.Fuel(next(xs, c, view)), prog, 0), cur, c, acc))

def continued(+xs: List<&2, R.Inst>, +ready: List<&2, R.Th>, +view: Bit.View, +c: U32) -> Bool:
  +ctx = next(xs, c, view)
  O.observed(O.pcs(ctx, 0, seeds(ready, O.prog(ctx), c)), O.prog(ctx), query(view))

def step.to.pike(+xs: List<&2, R.Inst>, +ready: List<&2, R.Th>, +view: Bit.View, +cur: U32, +c: U32, +acc: R.Bs,
    +fit: N.le(List.length(&2, R.Inst, xs), 32n), layout: MaskOf(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), cur),
    miss: Miss(ready, R.trie.from(R.Inst, xs, 0, R.TTip{})), initial: Initial(xs, view, c, acc), query_fit: O.Fit(query(view)),
    tags: Search.TagsWith(2n, O.prog(next(xs, c, view))), code: C.Code(next(xs, c, view)),
    live: Drain.Live(seeds(ready, O.prog(next(xs, c, view)), c), C.size(next(xs, c, view))),
    budget: N.le(Drain.count(seeds(ready, O.prog(next(xs, c, view)), c)), Nat.add(C.size(next(xs, c, view)), 2n)),
    yes: {outcome(xs, view, cur, c, acc) == True{} : Bool}) -> {continued(xs, ready, view, c) == True{} : Bool}:
  +ctx = next(xs, c, view)
  +prog = O.prog(ctx)
  +later = seeds(ready, prog, c)
  +fuel = Union.Fuel(ctx)
  from = Bit.observed.source(xs, prog, fuel, view, cur, c, acc, fit, yes)
  O.single.to.multi(ctx, 0, later, query(view), code, live, budget,
    O.from.packed(ctx, 0, later, query(view), query_fit, tags, bit.seed(xs, ready, view, cur, c, acc, fit, layout, miss, initial, from)))

def pike.to.step(+xs: List<&2, R.Inst>, +ready: List<&2, R.Th>, +view: Bit.View, +cur: U32, +c: U32, +acc: R.Bs,
    +fit: N.le(List.length(&2, R.Inst, xs), 32n), layout: MaskOf(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), cur),
    miss: Miss(ready, R.trie.from(R.Inst, xs, 0, R.TTip{})), initial: Initial(xs, view, c, acc), query_fit: O.Fit(query(view)),
    tags: Search.TagsWith(2n, O.prog(next(xs, c, view))), code: C.Code(next(xs, c, view)),
    live: Drain.Live(seeds(ready, O.prog(next(xs, c, view)), c), C.size(next(xs, c, view))),
    current_live: Drain.Live(ready, List.length(&2, R.Inst, xs)),
    yes: {continued(xs, ready, view, c) == True{} : Bool}) -> {outcome(xs, view, cur, c, acc) == True{} : Bool}:
  +ctx = next(xs, c, view)
  +prog = O.prog(ctx)
  +later = seeds(ready, prog, c)
  +fuel = Union.Fuel(ctx)
  +q = query(view)
  from = O.to.packed(ctx, 0, later, q, query_fit, tags, O.multi.to.single(ctx, 0, later, q, code, live, yes))
  Bit.source.observed(xs, prog, fuel, view, cur, c, acc, fit, seed.bit(xs, ready, view, cur, c, acc, fit, layout, current_live, miss, initial, from))

# The real generated bit step and the next unfiltered Pike closure agree on
# each consuming bit and both acceptance observations.
def step.agrees(+xs: List<&2, R.Inst>, +ready: List<&2, R.Th>, +view: Bit.View, +cur: U32, +c: U32, +acc: R.Bs,
    +fit: N.le(List.length(&2, R.Inst, xs), 32n), layout: MaskOf(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), cur),
    +miss: Miss(ready, R.trie.from(R.Inst, xs, 0, R.TTip{})), +initial: Initial(xs, view, c, acc), +query_fit: O.Fit(query(view)),
    +tags: Search.TagsWith(2n, O.prog(next(xs, c, view))), +code: C.Code(next(xs, c, view)),
    +live: Drain.Live(seeds(ready, O.prog(next(xs, c, view)), c), C.size(next(xs, c, view))),
    budget: N.le(Drain.count(seeds(ready, O.prog(next(xs, c, view)), c)), Nat.add(C.size(next(xs, c, view)), 2n)),
    current_live: Drain.Live(ready, List.length(&2, R.Inst, xs))) -> {outcome(xs, view, cur, c, acc) == continued(xs, ready, view, c) : Bool}:
  iff.with(MaskOf(ready, R.trie.from(R.Inst, xs, 0, R.TTip{}), cur), outcome(xs, view, cur, c, acc), continued(xs, ready, view, c), layout,
    mask => yes => step.to.pike(xs, ready, view, cur, c, acc, fit, mask, miss, initial, query_fit, tags, code, live, budget, yes),
    mask => yes => pike.to.step(xs, ready, view, cur, c, acc, fit, mask, miss, initial, query_fit, tags, code, live, current_live, yes))
