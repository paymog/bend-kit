import Base
import ./regex.bend as R
import bend-mathlib@0.8.0.0/bool.bend as B
import ./bit-step-proof.bend as Step
import ./bit-projection-proof.bend as P
import ./closure-observe-proof.bend as O
import ./lead-bit-proof.bend as Packed
import ./trie-from-proof.bend as Trie
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as WordProof

type View is Data:
  Mask{pc: Nat}
  Interior{}
  End{}

def see(view: View, st: R.Bs) -> Bool:
  match view st:
    case Mask{pc} R.Bs{mask, _, _}:
      P.observed(pc, mask)
    case Interior{} R.Bs{_, fin, _}:
      fin
    case End{} R.Bs{_, _, end}:
      end

def effect(row: Step.Row) -> R.Bs:
  Step.Row{_, _, _, next, fin, end} = row
  R.Bs{next, fin, end}

def word.or(+j: Nat, a: U32, b: U32) -> {P.observed(j, U32.or(a, b)) == (P.observed(j, a) || P.observed(j, b)) : Bool}:
  match a b:
    case U32{x} U32{y}:
      Packed.or(32n, j, x, y)

def take.hit(view: View, +next: U32, +fin: Bool, +end: Bool, +st: R.Bs) ->
    {see(view, R.bits.take(True{}, next, fin, end, st)) == (see(view, st) || see(view, R.Bs{next, fin, end})) : Bool}:
  match view st:
    case Mask{j} R.Bs{mask, _, _}:
      word.or(j, mask, next)
    case Interior{} R.Bs{_, _, _}:
      {==}
    case End{} R.Bs{_, _, _}:
      {==}

def take(hit: Bool, +view: View, +next: U32, +fin: Bool, +end: Bool, +st: R.Bs) ->
    {see(view, R.bits.take(hit, next, fin, end, st)) == (see(view, st) || (hit && see(view, R.Bs{next, fin, end}))) : Bool}:
  match hit:
    case True{}:
      take.hit(view, next, fin, end, st)
    case False{}:
      Equal.sym(Bool, (see(view, st) || False{}), see(view, st), O.right.false(see(view, st)))

def active(row: Step.Row, +cur: U32, +c: U32) -> Bool:
  Step.Row{pc, neg, set, _, _, _} = row
  P.observed(pc, cur) && Bool.xor(neg, R.items.has(set, c))

def edge.when(live: Bool, +view: View, +c: U32, +neg: Bool, +set: List<&2, R.Item>, +next: U32, +fin: Bool, +end: Bool, +st: R.Bs) ->
    {see(view, R.bits.char(live, c, neg, set, next, fin, end, st)) ==
      (see(view, st) || ((live && Bool.xor(neg, R.items.has(set, c))) && see(view, R.Bs{next, fin, end}))) : Bool}:
  match live:
    case False{}:
      Equal.sym(Bool, (see(view, st) || False{}), see(view, st), O.right.false(see(view, st)))
    case True{}:
      take(Bool.xor(neg, R.items.has(set, c)), view, next, fin, end, st)

def index(row: Step.Row) -> Nat:
  Step.Row{pc, _, _, _, _, _} = row
  pc

def edge(row: Step.Row, +view: View, +cur: U32, +c: U32, +st: R.Bs) ->
    {see(view, Step.edge(P.observed(index(row), cur), c, row, st)) ==
      (see(view, st) || (active(row, cur, c) && see(view, effect(row)))) : Bool}:
  match row:
    case Step.Row{pc, neg, set, next, fin, end}:
      edge.when(P.observed(pc, cur), view, c, neg, set, next, fin, end, st)

def reads(rows: List<&2, Step.Row>, +view: View, +cur: U32, +c: U32) -> Bool:
  match rows:
    case Nil{}:
      False{}
    case Con{+row, tail}:
      (active(row, cur, c) && see(view, effect(row))) || reads(tail, view, cur, c)

# Every observed destination bit or hit flag is in the accumulator or an active row.
def step(rows: List<&2, Step.Row>, +view: View, +cur: U32, +c: U32, +st: R.Bs) ->
    {see(view, Step.step(rows, cur, c, st)) == (see(view, st) || reads(rows, view, cur, c)) : Bool}:
  match rows:
    case Nil{}:
      Equal.sym(Bool, (see(view, st) || False{}), see(view, st), O.right.false(see(view, st)))
    case Con{Step.Row{+pc, +neg, +set, +next, +fin, +end}, +tail}:
      +row : Step.Row = Step.Row{pc, neg, set, next, fin, end}
      +st1 = Step.edge(P.observed(pc, cur), c, row, st)
      +a = see(view, st)
      +b = (active(row, cur, c) && see(view, effect(row)))
      +d = reads(tail, view, cur, c)
      %Equal.sym(Bool, see(view, Step.step(tail, cur, c, st1)), (see(view, st1) || d), step(tail, view, cur, c, st1)) :
        {_ == (a || (b || d)) : Bool}
      %Equal.sym(Bool, see(view, st1), (a || b), edge(row, view, cur, c, st)) :
        {(_ || d) == (a || (b || d)) : Bool}
      O.assoc(a, b, d)

def generated(+xs: List<&2, R.Inst>, +prog: R.Trie<R.Inst>, +fuel: Nat, +view: View, +cur: U32, +c: U32, +st: R.Bs,
    fit: N.le(List.length(&2, R.Inst, xs), 32n)) ->
    {see(view, R.bits.step(R.bits.sets(xs, fuel, prog, 0), cur, c, st)) ==
      (see(view, st) || reads(Step.generated(xs, fuel, prog, 0), view, cur, c)) : Bool}:
  %Equal.sym(R.Bs, R.bits.step(R.bits.sets(xs, fuel, prog, 0), cur, c, st), Step.step(Step.generated(xs, fuel, prog, 0), cur, c, st),
    Step.generated.step(xs, prog, fuel, cur, c, st, fit)) :
    {see(view, _) == (see(view, st) || reads(Step.generated(xs, fuel, prog, 0), view, cur, c)) : Bool}
  step(Step.generated(xs, fuel, prog, 0), view, cur, c, st)

def Emits(+row: Step.Row, +view: View, +cur: U32, +c: U32) -> Data:
  {(active(row, cur, c) && see(view, effect(row))) == True{} : Bool}

def Witness(+rows: List<&2, Step.Row>, +view: View, +cur: U32, +c: U32) -> Data:
  +Sigma<Nat, i => +Sigma<Step.Row, row => +Sigma<{List.get(&2, Step.Row, rows, i) == Some{row} : Maybe<&2, Step.Row>},
    _ => Emits(row, view, cur, c)>>>

def find.tail(+head: Step.Row, +tail: List<&2, Step.Row>, +view: View, +cur: U32, +c: U32, proof: Witness(tail, view, cur, c)) ->
    Witness(head <> tail, view, cur, c):
  (+i, (row, (at, yes))) = proof
  (1n+i, (row, (at, yes)))

def find.at(emit: Bool, +head: Step.Row, +tail: List<&2, Step.Row>, +view: View, +cur: U32, +c: U32,
    exact: {(active(head, cur, c) && see(view, effect(head))) == emit : Bool}, some: {(emit || reads(tail, view, cur, c)) == True{} : Bool},
    next: {reads(tail, view, cur, c) == True{} : Bool} -> Witness(tail, view, cur, c)) -> Witness(head <> tail, view, cur, c):
  match emit:
    case True{}:
      (0n, (head, ({==}, exact)))
    case False{}:
      find.tail(head, tail, view, cur, c, next(some))

def find(rows: List<&2, Step.Row>, +view: View, +cur: U32, +c: U32, some: {reads(rows, view, cur, c) == True{} : Bool}) ->
    Witness(rows, view, cur, c):
  match rows:
    case Nil{}:
      Empty.absurd(Witness(Nil{}, view, cur, c), B.false_ne_true()(some))
    case Con{+head, +tail}:
      find.at(active(head, cur, c) && see(view, effect(head)), head, tail, view, cur, c, {==}, some, yes => find(tail, view, cur, c, yes))

def EmitsAt(m: Maybe<&2, Step.Row>, +view: View, +cur: U32, +c: U32) -> Data:
  match m:
    case None{}:
      Empty
    case Some{row}:
      Emits(row, view, cur, c)

def at(+rows: List<&2, Step.Row>, +i: Nat, +view: View, +cur: U32, +c: U32, +row: Step.Row,
    exact: {List.get(&2, Step.Row, rows, i) == Some{row} : Maybe<&2, Step.Row>}, yes: Emits(row, view, cur, c)) ->
    EmitsAt(List.get(&2, Step.Row, rows, i), view, cur, c):
  %Equal.sym(Maybe<&2, Step.Row>, List.get(&2, Step.Row, rows, i), Some{row}, exact) : EmitsAt(_, view, cur, c)
  yes

def shows(rows: List<&2, Step.Row>, +i: Nat, +view: View, +cur: U32, +c: U32,
    yes: EmitsAt(List.get(&2, Step.Row, rows, i), view, cur, c)) -> {reads(rows, view, cur, c) == True{} : Bool}:
  match rows i:
    case Nil{} _:
      match yes:
    case Con{+head, +tail} 0n:
      O.first.true(active(head, cur, c) && see(view, effect(head)), reads(tail, view, cur, c), yes)
    case Con{+head, +tail} 1n+j:
      O.later.true(active(head, cur, c) && see(view, effect(head)), reads(tail, view, cur, c), shows(tail, j, view, cur, c, yes))

def reads.witness(+rows: List<&2, Step.Row>, +view: View, +cur: U32, +c: U32, w: Witness(rows, view, cur, c)) ->
    {reads(rows, view, cur, c) == True{} : Bool}:
  (+i, (row, (exact, yes))) = w
  shows(rows, i, view, cur, c, at(rows, i, view, cur, c, row, exact, yes))

def From(+xs: List<&2, Step.Row>, +view: View, +cur: U32, +c: U32, +st: R.Bs) -> Type:
  {see(view, st) == True{} : Bool} | Witness(xs, view, cur, c)

def source(initial: Bool, +xs: List<&2, Step.Row>, +view: View, +cur: U32, +c: U32, +st: R.Bs,
    eq: {see(view, st) == initial : Bool}, yes: {(initial || reads(xs, view, cur, c)) == True{} : Bool}) -> From(xs, view, cur, c, st):
  match initial:
    case True{}:
      Inl{eq}
    case False{}:
      Inr{find(xs, view, cur, c, yes)}

def observed.source(+xs: List<&2, R.Inst>, +prog: R.Trie<R.Inst>, +fuel: Nat, +view: View, +cur: U32, +c: U32, +st: R.Bs,
    fit: N.le(List.length(&2, R.Inst, xs), 32n), yes: {see(view, R.bits.step(R.bits.sets(xs, fuel, prog, 0), cur, c, st)) == True{} : Bool}) ->
    From(Step.generated(xs, fuel, prog, 0), view, cur, c, st):
  source(see(view, st), Step.generated(xs, fuel, prog, 0), view, cur, c, st, {==},
    (%generated(xs, prog, fuel, view, cur, c, st, fit) : {_ == True{} : Bool}; yes))

def source.seen(+xs: List<&2, Step.Row>, +view: View, +cur: U32, +c: U32, +st: R.Bs,
    src: From(xs, view, cur, c, st)) -> {(see(view, st) || reads(xs, view, cur, c)) == True{} : Bool}:
  match src:
    case Inl{init}:
      O.first.true(see(view, st), reads(xs, view, cur, c), init)
    case Inr{from_row}:
      O.later.true(see(view, st), reads(xs, view, cur, c), reads.witness(xs, view, cur, c, from_row))

def source.observed(+xs: List<&2, R.Inst>, +prog: R.Trie<R.Inst>, +fuel: Nat, +view: View, +cur: U32, +c: U32, +st: R.Bs,
    fit: N.le(List.length(&2, R.Inst, xs), 32n), src: From(Step.generated(xs, fuel, prog, 0), view, cur, c, st)) ->
    {see(view, R.bits.step(R.bits.sets(xs, fuel, prog, 0), cur, c, st)) == True{} : Bool}:
  Equal.trans(Bool, see(view, R.bits.step(R.bits.sets(xs, fuel, prog, 0), cur, c, st)),
    (see(view, st) || reads(Step.generated(xs, fuel, prog, 0), view, cur, c)), True{},
    generated(xs, prog, fuel, view, cur, c, st, fit), source.seen(Step.generated(xs, fuel, prog, 0), view, cur, c, st, src))

def Origin(+xs: List<&2, R.Inst>, +fuel: Nat, +prog: R.Trie<R.Inst>, +base: U32, +row: Step.Row) -> Data:
  +Sigma<Nat, off => +Sigma<U32, pc => +Sigma<Bool, neg => +Sigma<List<&2, R.Item>, set =>
    +Sigma<{U32.to_nat(pc) == Nat.add(U32.to_nat(base), off) : Nat}, _ =>
      +Sigma<{List.get(&2, R.Inst, xs, off) == Some{R.ISet{neg, set}} : Maybe<&2, R.Inst>}, _ =>
        {row == Step.row(fuel, prog, pc, neg, set) : Step.Row}>>>>>>

def origin.tail(+inst: R.Inst, +xs: List<&2, R.Inst>, +fuel: Nat, +prog: R.Trie<R.Inst>, +base: U32, +row: Step.Row,
    +inside: N.lt(U32.to_nat(base), 32n), proof: Origin(xs, fuel, prog, (base + 1 : U32), row)) ->
    Origin(inst <> xs, fuel, prog, base, row):
  (+off, (pc, (neg, (set, (index, (at, made)))))) = proof
  +a = U32.to_nat(base)
  +b = U32.to_nat((base + 1 : U32))
  +same = Equal.trans(Nat, Nat.add(b, off), 1n+Nat.add(a, off), Nat.add(a, 1n+off),
    Equal.cong(Nat, Nat, u => Nat.add(u, off), b, 1n+a, Trie.next(base, 32n, inside, {==})),
    Equal.sym(Nat, Nat.add(a, 1n+off), 1n+Nat.add(a, off), N.add_succ(a, off)))
  (1n+off, (pc, (neg, (set, (Equal.trans(Nat, U32.to_nat(pc), Nat.add(b, off), Nat.add(a, 1n+off), index, same), (at, made))))))

def row.or(m: Maybe<&2, Step.Row>, fallback: Step.Row) -> Step.Row:
  match m:
    case None{}:
      fallback
    case Some{row}:
      row

def origin.head(+xs: List<&2, R.Inst>, +fuel: Nat, +prog: R.Trie<R.Inst>, +base: U32, +neg: Bool, +set: List<&2, R.Item>,
    +row: Step.Row, exact: {Some{Step.row(fuel, prog, base, neg, set)} == Some{row} : Maybe<&2, Step.Row>}) ->
    Origin(R.ISet{neg, set} <> xs, fuel, prog, base, row):
  +head = Step.row(fuel, prog, base, neg, set)
  (0n, (base, (neg, (set, (Equal.sym(Nat, Nat.add(U32.to_nat(base), 0n), U32.to_nat(base), N.add_zero(U32.to_nat(base))),
    ({==}, Equal.cong(Maybe<&2, Step.Row>, Step.Row, m => row.or(m, row), Some{row}, Some{head},
      Equal.sym(Maybe<&2, Step.Row>, Some{head}, Some{row}, exact))))))))

def origin(xs: List<&2, R.Inst>, +fuel: Nat, +prog: R.Trie<R.Inst>, +base: U32, +i: Nat, +row: Step.Row,
    +fit: N.le(Nat.add(U32.to_nat(base), List.length(&2, R.Inst, xs)), 32n),
    exact: {List.get(&2, Step.Row, Step.generated(xs, fuel, prog, base), i) == Some{row} : Maybe<&2, Step.Row>}) ->
    Origin(xs, fuel, prog, base, row):
  match xs:
    case Nil{}:
      Empty.absurd(Origin(Nil{}, fuel, prog, base, row), B.false_ne_true()(
        Equal.cong(Maybe<&2, Step.Row>, Bool, m => Maybe.is_some(&2, Step.Row, m), None{}, Some{row}, exact)))
    case Con{R.ISet{+neg, +set}, +tail}:
      match i:
        case 0n:
          origin.head(tail, fuel, prog, base, neg, set, row, exact)
        case 1n+j:
          +len = List.length(&2, R.Inst, tail)
          origin.tail(R.ISet{neg, set}, tail, fuel, prog, base, row, Step.pc.fit(base, len, fit),
            origin(tail, fuel, prog, (base + 1 : U32), j, row, Step.step.fit(base, len, fit), exact))
    case Con{R.IJmp{+pc}, +tail}:
      +len = List.length(&2, R.Inst, tail)
      origin.tail(R.IJmp{pc}, tail, fuel, prog, base, row, Step.pc.fit(base, len, fit),
        origin(tail, fuel, prog, (base + 1 : U32), i, row, Step.step.fit(base, len, fit), exact))
    case Con{R.ISplit{+a, +b}, +tail}:
      +len = List.length(&2, R.Inst, tail)
      origin.tail(R.ISplit{a, b}, tail, fuel, prog, base, row, Step.pc.fit(base, len, fit),
        origin(tail, fuel, prog, (base + 1 : U32), i, row, Step.step.fit(base, len, fit), exact))
    case Con{R.ISave{+k}, +tail}:
      +len = List.length(&2, R.Inst, tail)
      origin.tail(R.ISave{k}, tail, fuel, prog, base, row, Step.pc.fit(base, len, fit),
        origin(tail, fuel, prog, (base + 1 : U32), i, row, Step.step.fit(base, len, fit), exact))
    case Con{R.IAssert{+k}, +tail}:
      +len = List.length(&2, R.Inst, tail)
      origin.tail(R.IAssert{k}, tail, fuel, prog, base, row, Step.pc.fit(base, len, fit),
        origin(tail, fuel, prog, (base + 1 : U32), i, row, Step.step.fit(base, len, fit), exact))
    case Con{R.IMatch{}, +tail}:
      +len = List.length(&2, R.Inst, tail)
      origin.tail(R.IMatch{}, tail, fuel, prog, base, row, Step.pc.fit(base, len, fit),
        origin(tail, fuel, prog, (base + 1 : U32), i, row, Step.step.fit(base, len, fit), exact))

def get.fit(xs: List<&2, R.Inst>, +i: Nat, +v: R.Inst, exact: {List.get(&2, R.Inst, xs, i) == Some{v} : Maybe<&2, R.Inst>}) ->
    N.lt(i, List.length(&2, R.Inst, xs)):
  match xs i:
    case Nil{} _:
      Empty.absurd(N.lt(i, 0n), B.false_ne_true()(
        Equal.cong(Maybe<&2, R.Inst>, Bool, m => Maybe.is_some(&2, R.Inst, m), None{}, Some{v}, exact)))
    case Con{_, _} 0n:
      {==}
    case Con{_, tail} 1n+j:
      get.fit(tail, j, v, exact)

def Actual(+xs: List<&2, R.Inst>, +fuel: Nat, +row: Step.Row) -> Data:
  +Sigma<U32, pc => +Sigma<Bool, neg => +Sigma<List<&2, R.Item>, set =>
    +Sigma<N.lt(U32.to_nat(pc), List.length(&2, R.Inst, xs)), _ =>
      +Sigma<{R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc) == Some{R.ISet{neg, set}} : Maybe<&2, R.Inst>}, _ =>
        {row == Step.row(fuel, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc, neg, set) : Step.Row}>>>>>

def actual.origin(+xs: List<&2, R.Inst>, +fuel: Nat, +row: Step.Row, +fit: N.le(List.length(&2, R.Inst, xs), 32n),
    proof: Origin(xs, fuel, R.trie.from(R.Inst, xs, 0, R.TTip{}), 0, row)) -> Actual(xs, fuel, row):
  (+off, (+pc, (+neg, (+set, (+index, (+at, made)))))) = proof
  +n = List.length(&2, R.Inst, xs)
  +valid : N.lt(U32.to_nat(pc), n) = (%Equal.sym(Nat, U32.to_nat(pc), off, index) : N.lt(_, n); get.fit(xs, off, R.ISet{neg, set}, at))
  +lemma = Trie.from(R.Inst, xs, pc, 32n, {==}, fit, N.lt_of_lt_of_le(U32.to_nat(pc), n, 32n, valid, fit))
  (pc, (neg, (set, (valid, (Equal.trans(Maybe<&2, R.Inst>, R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc),
    List.get(&2, R.Inst, xs, U32.to_nat(pc)), Some{R.ISet{neg, set}}, lemma,
    (%Equal.sym(Nat, U32.to_nat(pc), off, index) : {List.get(&2, R.Inst, xs, _) == Some{R.ISet{neg, set}} : Maybe<&2, R.Inst>}; at)), made)))))

def actual(+xs: List<&2, R.Inst>, +fuel: Nat, +i: Nat, +row: Step.Row, +fit: N.le(List.length(&2, R.Inst, xs), 32n),
    exact: {List.get(&2, Step.Row, Step.generated(xs, fuel, R.trie.from(R.Inst, xs, 0, R.TTip{}), 0), i) == Some{row} : Maybe<&2, Step.Row>}) ->
    Actual(xs, fuel, row):
  actual.origin(xs, fuel, row, fit, origin(xs, fuel, R.trie.from(R.Inst, xs, 0, R.TTip{}), 0, i, row, fit, exact))

def Made(+rows: List<&2, Step.Row>, +row: Step.Row) -> Data:
  +Sigma<Nat, i => {List.get(&2, Step.Row, rows, i) == Some{row} : Maybe<&2, Step.Row>}>

def Produced(inst: Maybe<&2, R.Inst>, +rows: List<&2, Step.Row>, +fuel: Nat, +prog: R.Trie<R.Inst>, +pc: U32) -> Data:
  match inst:
    case Some{R.ISet{neg, set}}:
      Made(rows, Step.row(fuel, prog, pc, neg, set))
    case _:
      Unit

def wider(inst: Maybe<&2, R.Inst>, +head: Step.Row, +rows: List<&2, Step.Row>, +fuel: Nat, +prog: R.Trie<R.Inst>,
    +pc: U32, proof: Produced(inst, rows, fuel, prog, pc)) -> Produced(inst, head <> rows, fuel, prog, pc):
  match inst:
    case Some{R.ISet{_, _}}:
      (i, at) = proof
      (1n+i, at)
    case Some{R.IMatch{}}:
      Unit{}
    case Some{R.IJmp{_}}:
      Unit{}
    case Some{R.ISplit{_, _}}:
      Unit{}
    case Some{R.ISave{_}}:
      Unit{}
    case Some{R.IAssert{_}}:
      Unit{}
    case None{}:
      Unit{}

def offset.next(+base: U32, +off: Nat, +pc: U32, inside: N.lt(U32.to_nat(base), 32n),
    index: {U32.to_nat(pc) == Nat.add(U32.to_nat(base), 1n+off) : Nat}) ->
    {U32.to_nat(pc) == Nat.add(U32.to_nat((base + 1 : U32)), off) : Nat}:
  %Equal.sym(Nat, U32.to_nat((base + 1 : U32)), 1n+U32.to_nat(base), Trie.next(base, 32n, inside, {==})) : {U32.to_nat(pc) == Nat.add(_, off) : Nat}
  Equal.trans(Nat, U32.to_nat(pc), Nat.add(U32.to_nat(base), 1n+off), 1n+Nat.add(U32.to_nat(base), off), index, N.add_succ(U32.to_nat(base), off))

def made.head(+neg: Bool, +set: List<&2, R.Item>, +tail: List<&2, Step.Row>, +fuel: Nat, +prog: R.Trie<R.Inst>, +base: U32, +pc: U32,
    index: {U32.to_nat(pc) == Nat.add(U32.to_nat(base), 0n) : Nat}) ->
    Made(Step.row(fuel, prog, base, neg, set) <> tail, Step.row(fuel, prog, pc, neg, set)):
  +eq = WordProof.u32_to_nat_inj(pc, base, Equal.trans(Nat, U32.to_nat(pc), Nat.add(U32.to_nat(base), 0n), U32.to_nat(base), index, N.add_zero(U32.to_nat(base))))
  %eq : Made(Step.row(fuel, prog, _, neg, set) <> tail, Step.row(fuel, prog, pc, neg, set))
  (0n, {==})

def produced(xs: List<&2, R.Inst>, +fuel: Nat, +prog: R.Trie<R.Inst>, +base: U32, +off: Nat, +pc: U32,
    +fit: N.le(Nat.add(U32.to_nat(base), List.length(&2, R.Inst, xs)), 32n),
    index: {U32.to_nat(pc) == Nat.add(U32.to_nat(base), off) : Nat}) ->
    Produced(List.get(&2, R.Inst, xs, off), Step.generated(xs, fuel, prog, base), fuel, prog, pc):
  match xs off:
    case Nil{} _:
      Unit{}
    case Con{R.ISet{+neg, +set}, +tail} 0n:
      made.head(neg, set, Step.generated(tail, fuel, prog, (base + 1 : U32)), fuel, prog, base, pc, index)
    case Con{R.ISet{+neg, +set}, +tail} 1n+j:
      +len = List.length(&2, R.Inst, tail)
      wider(List.get(&2, R.Inst, tail, j), Step.row(fuel, prog, base, neg, set), Step.generated(tail, fuel, prog, (base + 1 : U32)), fuel, prog, pc,
        produced(tail, fuel, prog, (base + 1 : U32), j, pc, Step.step.fit(base, len, fit), offset.next(base, j, pc, Step.pc.fit(base, len, fit), index)))
    case Con{R.IJmp{_}, _} 0n:
      Unit{}
    case Con{R.ISplit{_, _}, _} 0n:
      Unit{}
    case Con{R.ISave{_}, _} 0n:
      Unit{}
    case Con{R.IAssert{_}, _} 0n:
      Unit{}
    case Con{R.IMatch{}, _} 0n:
      Unit{}
    case Con{R.IJmp{_}, +tail} 1n+j:
      +len = List.length(&2, R.Inst, tail)
      produced(tail, fuel, prog, (base + 1 : U32), j, pc, Step.step.fit(base, len, fit), offset.next(base, j, pc, Step.pc.fit(base, len, fit), index))
    case Con{R.ISplit{_, _}, +tail} 1n+j:
      +len = List.length(&2, R.Inst, tail)
      produced(tail, fuel, prog, (base + 1 : U32), j, pc, Step.step.fit(base, len, fit), offset.next(base, j, pc, Step.pc.fit(base, len, fit), index))
    case Con{R.ISave{_}, +tail} 1n+j:
      +len = List.length(&2, R.Inst, tail)
      produced(tail, fuel, prog, (base + 1 : U32), j, pc, Step.step.fit(base, len, fit), offset.next(base, j, pc, Step.pc.fit(base, len, fit), index))
    case Con{R.IAssert{_}, +tail} 1n+j:
      +len = List.length(&2, R.Inst, tail)
      produced(tail, fuel, prog, (base + 1 : U32), j, pc, Step.step.fit(base, len, fit), offset.next(base, j, pc, Step.pc.fit(base, len, fit), index))
    case Con{R.IMatch{}, +tail} 1n+j:
      +len = List.length(&2, R.Inst, tail)
      produced(tail, fuel, prog, (base + 1 : U32), j, pc, Step.step.fit(base, len, fit), offset.next(base, j, pc, Step.pc.fit(base, len, fit), index))

def actual.made(+xs: List<&2, R.Inst>, +fuel: Nat, +pc: U32, +neg: Bool, +set: List<&2, R.Item>,
    +fit: N.le(List.length(&2, R.Inst, xs), 32n), small: N.lt(U32.to_nat(pc), 32n),
    exact: {R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc) == Some{R.ISet{neg, set}} : Maybe<&2, R.Inst>}) ->
    Made(Step.generated(xs, fuel, R.trie.from(R.Inst, xs, 0, R.TTip{}), 0),
      Step.row(fuel, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc, neg, set)):
  +prog = R.trie.from(R.Inst, xs, 0, R.TTip{})
  +rows = Step.generated(xs, fuel, prog, 0)
  %exact : Produced(_, rows, fuel, prog, pc)
  %Equal.sym(Maybe<&2, R.Inst>, R.trie.at(R.Inst, prog, pc), List.get(&2, R.Inst, xs, U32.to_nat(pc)),
    Trie.from(R.Inst, xs, pc, 32n, {==}, fit, small)) : Produced(_, rows, fuel, prog, pc)
  produced(xs, fuel, prog, 0, U32.to_nat(pc), pc, fit, {==})
