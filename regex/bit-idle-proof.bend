import Base
import ./regex.bend as R
import ./bit-dfa-context-proof.bend as Dfa
import ./bit-round-proof.bend as Bit
import ./bit-scan-proof.bend as Scan
import ./closure-coverage-proof.bend as C
import ./closure-observe-proof.bend as O
import ./dfa-first-proof.bend as First
import ./dfa-plain-trace-proof.bend as Plain
import ./dfa-search-proof.bend as Search
import ./emit-target-proof.bend as Target
import ./lead-table-proof.bend as Word
import bend-mathlib@0.8.0.0/bool.bend as B

# A skipped fresh seed has neither a consuming successor nor a match.
def Missed(start: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32) -> Type:
  match start:
    case None{}:
      Unit
    case Some{sets}:
      {R.starts(sets, c) == False{} : Bool} -> First.NoScan(prog, fuel, 0, R.dk.prev(1), Some{Chr{c}}, True{}, Nil{})

def missed(start: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, cover: First.RootCover(start, prog, Some{Chr{c}})) ->
    Missed(start, prog, fuel, c):
  match start:
    case None{}:
      Unit{}
    case Some{_}:
      miss => First.scan.from(prog, fuel, 0, R.dk.prev(1), Some{Chr{c}}, True{}, Nil{}, cover(miss))

def Compiled(re: Maybe<&2, R.Regex>, +c: U32) -> Type:
  match re:
    case None{}:
      Unit
    case Some{R.Regex{prog, fuel, _, start, _, _, _, _, _, _, _, _, _}}:
      Missed(start, prog, fuel, c)

def from.cover(re: Maybe<&2, R.Regex>, +c: U32, cover: First.Covered(re, True{}, Some{Chr{c}})) -> Compiled(re, c):
  match re:
    case None{}:
      Unit{}
    case Some{R.Regex{prog, fuel, _, start, _, _, _, _, _, _, _, _, _}}:
      missed(start, prog, fuel, c, cover)

def compile(+pat: String, +c: U32) -> Compiled(R.compile(pat), c):
  from.cover(R.compile(pat), c, First.compile.cover(pat, True{}, Some{Chr{c}}))

def atn(+xs: List<&2, R.Inst>) -> U32:
  R.Ew.mask(R.eps(Dfa.fuel(xs), Dfa.program(xs), 0, False{}, False{}))

def hitn(+xs: List<&2, R.Inst>) -> Bool:
  R.Ew.hit(R.eps(Dfa.fuel(xs), Dfa.program(xs), 0, False{}, False{}))

def hit1(+xs: List<&2, R.Inst>) -> Bool:
  R.Ew.hit(R.eps(Dfa.fuel(xs), Dfa.program(xs), 0, False{}, True{}))

def acc(+xs: List<&2, R.Inst>) -> R.Bs:
  R.Bs{atn(xs), False{}, hit1(xs)}

def accumulator(view: Bit.View, +xs: List<&2, R.Inst>, +c: U32, silent: {False{} == hitn(xs) : Bool}) -> Scan.Initial(xs, view, c, acc(xs)):
  match view:
    case Bit.Mask{_}:
      {==}
    case Bit.Interior{}:
      silent
    case Bit.End{}:
      {==}

def fresh.mask(+xs: List<&2, R.Inst>, +c: U32, tags: Search.TagsWith(2n, Dfa.program(xs))) ->
    Scan.MaskOf(Dfa.ready(xs, R.dk.key(1, Nil{}), Some{Chr{c}}), Dfa.program(xs), atn(xs)):
  j => fit => O.row.agrees(C.Context{xs, R.dk.prev(1), Some{Chr{c}}}, 0, 0, O.Consume{j}, fit, tags)

def fresh.miss(+xs: List<&2, R.Inst>, +c: U32, none: First.NoScan(Dfa.program(xs), Dfa.fuel(xs), 0, R.dk.prev(1), Some{Chr{c}}, True{}, Nil{})) ->
    Scan.Miss(Dfa.ready(xs, R.dk.key(1, Nil{}), Some{Chr{c}}), Dfa.program(xs)):
  +next : Maybe<&2, Char> = Some{Chr{c}}
  +key = R.dk.key(1, Nil{})
  Equal.trans(Bool, O.observed(R.vm.pcs(Dfa.ready(xs, key, next)), Dfa.program(xs), O.Accept{}),
    R.dt.hit(R.dfa.go(Dfa.program(xs), Dfa.fuel(xs), key, next)), False{},
    Equal.sym(Bool, R.dt.hit(R.dfa.go(Dfa.program(xs), Dfa.fuel(xs), key, next)),
      O.observed(R.vm.pcs(Dfa.ready(xs, key, next)), Dfa.program(xs), O.Accept{}), Dfa.hit(xs, key, next)),
    Equal.cong(R.Sc, Bool, sc => R.dt.hit(R.dt.of(sc)), Dfa.scan(xs, Dfa.ready(xs, key, next), next), R.Sc{Nil{}, None{}, False{}}, none))

def fresh.row(+xs: List<&2, R.Inst>, +view: Bit.View, +tags: Search.TagsWith(2n, Dfa.program(xs)), +fit: O.Fit(Scan.query(view)),
    silent: {False{} == hitn(xs) : Bool}) ->
    {Bit.see(view, acc(xs)) == O.observed(R.vm.pcs(Dfa.ready(xs, R.dk.key(1, Nil{}), Scan.next.char(view))), Dfa.program(xs), Scan.query(view)) : Bool}:
  +ctx : C.Context = C.Context{xs, R.dk.prev(1), Scan.next.char(view)}
  +q = Scan.query(view)
  Equal.trans(Bool, Bit.see(view, acc(xs)), O.read(q, O.row(ctx, 0)),
    O.observed(R.vm.pcs(Dfa.ready(xs, R.dk.key(1, Nil{}), Scan.next.char(view))), Dfa.program(xs), q),
    accumulator(view, xs, 0, silent), O.row.agrees(ctx, 0, 0, q, fit, tags))

def skipped(+xs: List<&2, R.Inst>, +c: U32, +view: Bit.View, +code: C.Code(C.Context{xs, None{}, None{}}),
    +zero: Target.At(Dfa.size(xs), 0), +tags: Search.TagsWith(2n, Dfa.program(xs)), +fit: O.Fit(Scan.query(view)), +silent: {False{} == hitn(xs) : Bool},
    +none: First.NoScan(Dfa.program(xs), Dfa.fuel(xs), 0, R.dk.prev(1), Some{Chr{c}}, True{}, Nil{})) ->
    {Scan.outcome(xs, view, atn(xs), c, acc(xs)) == Bit.see(view, acc(xs)) : Bool}:
  +key = R.dk.key(1, Nil{})
  +here : Maybe<&2, Char> = Some{Chr{c}}
  +later = Scan.next.char(view)
  +st = Dfa.scan(xs, Dfa.ready(xs, key, here), here)
  +q = Scan.query(view)
  +obs = O.observed(R.vm.pcs(Dfa.ready(xs, key, later)), Dfa.program(xs), q)
  +out = Scan.outcome(xs, view, atn(xs), c, acc(xs))
  seen : R.Sc -> Bool = sc => O.observed(R.vm.pcs(Dfa.ready(xs, R.dk.key(1, R.dt.pcs(R.dt.of(sc))), later)), Dfa.program(xs), q)
  +moved = O.observed(R.vm.pcs(Dfa.ready(xs, R.dk.key(1, R.dt.pcs(R.dt.of(st))), later)), Dfa.program(xs), q)
  Equal.trans(Bool, out, moved, Bit.see(view, acc(xs)),
    Dfa.step(xs, key, view, atn(xs), c, acc(xs), later, code, zero, tags, (zero, Unit{}), fresh.mask(xs, c, tags), fresh.miss(xs, c, none),
      accumulator(view, xs, c, silent), fit, {==}),
    Equal.trans(Bool, moved, obs, Bit.see(view, acc(xs)),
      Equal.cong(R.Sc, Bool, seen, st, R.Sc{Nil{}, None{}, False{}}, none),
      Equal.sym(Bool, Bit.see(view, acc(xs)), obs, fresh.row(xs, view, tags, fit, silent))))

def miss(start: Maybe<&2, List<&2, R.Inst>>, +xs: List<&2, R.Inst>, +cur: U32, +c: U32, proof: Missed(start, Dfa.program(xs), Dfa.fuel(xs), c),
    +idle: {R.bits.idle(start, cur, atn(xs), c) == True{} : Bool}) ->
    +Sigma<{cur == atn(xs) : U32}, _ => First.NoScan(Dfa.program(xs), Dfa.fuel(xs), 0, R.dk.prev(1), Some{Chr{c}}, True{}, Nil{})>:
  match start:
    case None{}:
      Empty.absurd(+Sigma<{cur == atn(xs) : U32}, _ => First.NoScan(Dfa.program(xs), Dfa.fuel(xs), 0, R.dk.prev(1), Some{Chr{c}}, True{}, Nil{})>, B.false_ne_true()(idle))
    case Some{+sets}:
      +a = U32.is_eq(cur, atn(xs))
      +b = Bool.not(R.starts(sets, c))
      (Word.word.eq(cur, atn(xs), Plain.both.left(a, b, idle)), proof(First.seed.miss(R.starts(sets, c), Plain.both.right(a, b, idle))))
