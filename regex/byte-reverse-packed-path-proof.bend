import Base
import ./regex.bend as R
import ./byte-reverse-bit-path-proof.bend as Path
import ./byte-reverse-compile-proof.bend as Compile
import ./byte-reverse-trail-proof.bend as Trail
import ./bit-round-proof.bend as Bit
import ./bit-start-proof.bend as Start
import ./bit-scan-proof.bend as Scan
import ./bit-projection-proof.bend as P
import ./lead-bit-proof.bend as WordBit
import ./closure-coverage-proof.bend as C
import ./closure-observe-proof.bend as Observe
import ./closure-sound-proof.bend as Sound
import ./emit-target-proof.bend as Target
import ./dfa-search-proof.bend as Search
import ./bit-dfa-context-proof.bend as Dfa
import ../bytes/append-proof.bend as Packed
import ../encoding/utf8-arithmetic-proof.bend as A
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def row(+xs: List<&2, R.Inst>) -> List<&2, R.Bit>:
  R.bits.sets(xs, Dfa.fuel(xs), Dfa.program(xs), 0)

def next(+xs: List<&2, R.Inst>, +t: T.Tree<U32>, +i: U32) -> C.Context:
  Scan.next(xs, Packed.peek(t, (i - 1 : U32)), Bit.Interior{})

type Take<-xs: List<&2, R.Inst>, -t: T.Tree<U32>, -i: U32, -pc: U32> is Data:
  Take{neg: Bool, items: List<&2, R.Item>, small: N.lt(U32.to_nat(pc), 32n),
    inst: {R.trie.at(R.Inst, Dfa.program(xs), pc) == Some{R.ISet{neg, items}} : Maybe<&2, R.Inst>},
    text: {Bool.xor(neg, R.items.has(items, Packed.peek(t, (i - 1 : U32)))) == True{} : Bool},
    advance: Target.At(Dfa.size(xs), (pc + 1 : U32))}

type SetAt<-xs: List<&2, R.Inst>, -pc: U32> is Data:
  SetAt{neg: Bool, items: List<&2, R.Item>, small: N.lt(U32.to_nat(pc), 32n),
    inst: {R.trie.at(R.Inst, Dfa.program(xs), pc) == Some{R.ISet{neg, items}} : Maybe<&2, R.Inst>}}

def set.at(+xs: List<&2, R.Inst>, +t: T.Tree<U32>, +i: U32, +pc: U32, take: Take<xs, t, i, pc>) -> SetAt<xs, pc>:
  Take{neg, items, small, inst, _, _} = take
  SetAt{neg, items, small, inst}

type Steps is Data:
  Wide{}
  Last{}
  More{tail: Steps}

type Finish<-xs: List<&2, R.Inst>, -t: T.Tree<U32>, -i: U32, -pc: U32, -bound: U32> is Data:
  Finish{nonempty: N.le(1n, U32.to_nat(i)), read: Take<xs, t, i, pc>, accept: U32,
    path: Sound.Reach(C.graph(next(xs, t, i)), [(pc + 1 : U32)], accept),
    inst: {R.trie.at(R.Inst, Dfa.program(xs), accept) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    early: N.le(U32.to_nat((i - 1 : U32)), U32.to_nat(bound))}

def Trace(steps: Steps, +xs: List<&2, R.Inst>, +t: T.Tree<U32>, +i: U32, +pc: U32, +bound: U32) -> Data:
  match steps:
    case Wide{}:
      +Sigma<N.le(1n, U32.to_nat(i)), _ => +Sigma<{U32.is_lt(Packed.peek(t, (i - 1 : U32)), 128) == False{} : Bool}, _ => SetAt<xs, pc>>>
    case Last{}:
      Finish<xs, t, i, pc, bound>
    case More{tail}:
      +Sigma<N.le(1n, U32.to_nat(i)), _ => +Sigma<Take<xs, t, i, pc>, _ => +Sigma<U32, dest =>
        +Sigma<Sound.Reach(C.graph(next(xs, t, i)), [(pc + 1 : U32)], dest), _ => Trace(tail, xs, t, (i - 1 : U32), dest, bound)>>>>

def instruction(steps: Steps, +xs: List<&2, R.Inst>, +t: T.Tree<U32>, +i: U32, +pc: U32, +bound: U32,
    trace: Trace(steps, xs, t, i, pc, bound)) -> SetAt<xs, pc>:
  match steps:
    case Wide{}:
      (_, (_, op)) = trace
      op
    case Last{}:
      Finish{_, op, _, _, _, _} = trace
      set.at(xs, t, i, pc, op)
    case More{_}:
      (_, (op, _)) = trace
      set.at(xs, t, i, pc, op)

def nonzero(zero: Bool, +m: U32, +pc: U32, eq: {U32.is_eq(m, 0) == zero : Bool}, live: {P.observed(U32.to_nat(pc), m) == True{} : Bool}) ->
    {zero == False{} : Bool}:
  match zero:
    case True{}:
      +j = U32.to_nat(pc)
      no : {False{} == True{} : Bool} = (
        %WordBit.zero(32n, j) : {_ == True{} : Bool}
        %A.eq.word(m, 0, eq) : {P.observed(j, _) == True{} : Bool}
        live)
      Empty.absurd({True{} == False{} : Bool}, B.false_ne_true()(no))
    case False{}:
      {==}

def finish(bs: R.Bs, +t: T.Tree<U32>, +i: U32, +rows: List<&2, R.Bit>, +cur: U32, +bound: U32,
    eq: {Trail.step(t, (i - 1 : U32), cur, rows) == bs : R.Bs}, hit: {Bit.see(Bit.Interior{}, bs) == True{} : Bool},
    pos: N.le(1n, U32.to_nat(i)), early: N.le(U32.to_nat((i - 1 : U32)), U32.to_nat(bound))) -> Trail.Trail<t, i, rows, cur, bound>:
  R.Bs{+mask, +fin, +end} = bs
  Trail.Hit{pos, mask, end, Equal.trans(R.Bs, Trail.step(t, (i - 1 : U32), cur, rows), R.Bs{mask, fin, end}, R.Bs{mask, True{}, end}, eq,
    Equal.cong(Bool, R.Bs, x => R.Bs{mask, x, end}, fin, True{}, hit)), early}

def after(bs: R.Bs, +t: T.Tree<U32>, +i: U32, +rows: List<&2, R.Bit>, +cur: U32, +bound: U32, +dest: U32,
    eq: {Trail.step(t, (i - 1 : U32), cur, rows) == bs : R.Bs}, set: {Bit.see(Bit.Mask{U32.to_nat(dest)}, bs) == True{} : Bool},
    pos: N.le(1n, U32.to_nat(i)),
    rec: @m:U32 -> {P.observed(U32.to_nat(dest), m) == True{} : Bool} -> Trail.Trail<t, (i - 1 : U32), rows, m, bound>) -> Trail.Trail<t, i, rows, cur, bound>:
  R.Bs{+mask, fin, end} = bs
  +live = set
  Trail.More{pos, mask, fin, end, eq, nonzero(U32.is_eq(mask, 0), mask, dest, {==}, live), rec(mask, live)}

def final(+xs: List<&2, R.Inst>, +t: T.Tree<U32>, +i: U32, +pc: U32, +cur: U32, +m: U32,
    +code: C.Code(next(xs, t, i)), tags: Search.TagsWith(2n, Dfa.program(xs)),
    op: Take<xs, t, i, pc>, live: {P.observed(U32.to_nat(pc), cur) == True{} : Bool},
    path: Sound.Reach(C.graph(next(xs, t, i)), [(pc + 1 : U32)], m),
    eq: {R.trie.at(R.Inst, Dfa.program(xs), m) == Some{R.IMatch{}} : Maybe<&2, R.Inst>}) ->
    {Bit.see(Bit.Interior{}, Trail.step(t, (i - 1 : U32), cur, row(xs))) == True{} : Bool}:
  Take{neg, items, small, inst, text, advance} = op
  +c = Packed.peek(t, (i - 1 : U32))
  +ctx = next(xs, t, i)
  Path.step(xs, Bit.Interior{}, cur, c, pc, neg, items, C.cap(ctx, code), small, inst, live, text,
    Path.accept(ctx, (pc + 1 : U32), m, code, advance, tags, path, eq))

def prev.live(+xs: List<&2, R.Inst>, +t: T.Tree<U32>, +i: U32, +pc: U32, +cur: U32, +dest: U32,
    +code: C.Code(next(xs, t, i)), tags: Search.TagsWith(2n, Dfa.program(xs)),
    op: Take<xs, t, i, pc>, target: SetAt<xs, dest>, live: {P.observed(U32.to_nat(pc), cur) == True{} : Bool},
    path: Sound.Reach(C.graph(next(xs, t, i)), [(pc + 1 : U32)], dest)) ->
    {Bit.see(Bit.Mask{U32.to_nat(dest)}, Trail.step(t, (i - 1 : U32), cur, row(xs))) == True{} : Bool}:
  Take{neg, items, small, inst, text, advance} = op
  SetAt{dneg, ditems, dsmall, dinst} = target
  +c = Packed.peek(t, (i - 1 : U32))
  +ctx = next(xs, t, i)
  Path.step(xs, Bit.Mask{U32.to_nat(dest)}, cur, c, pc, neg, items, C.cap(ctx, code), small, inst, live, text,
    Path.set(ctx, (pc + 1 : U32), dest, dneg, ditems, code, advance, dsmall, tags, path, dinst))

def walk(+steps: Steps, +xs: List<&2, R.Inst>, +t: T.Tree<U32>, +i: U32, +pc: U32, +cur: U32, +bound: U32,
    +code: C.Code(C.Context{xs, None{}, None{}}), +tags: Search.TagsWith(2n, Dfa.program(xs)),
    live: {P.observed(U32.to_nat(pc), cur) == True{} : Bool}, trace: Trace(steps, xs, t, i, pc, bound)) -> Trail.Trail<t, i, row(xs), cur, bound>:
  match steps:
    case Wide{}:
      (pos, (wide, _)) = trace
      Trail.Wide{pos, wide}
    case Last{}:
      Finish{pos, op, m, path, eq, early} = trace
      +r = row(xs)
      finish(Trail.step(t, (i - 1 : U32), cur, r), t, i, r, cur, bound, {==},
        final(xs, t, i, pc, cur, m, code, tags, op, live, path, eq), pos, early)
    case More{+tail}:
      (pos, (op, (+dest, (path, +rest)))) = trace
      +p = (i - 1 : U32)
      +r = row(xs)
      after(Trail.step(t, p, cur, r), t, i, r, cur, bound, dest, {==},
        prev.live(xs, t, i, pc, cur, dest, code, tags, op, instruction(tail, xs, t, p, dest, bound, rest), live, path), pos,
        mask => set => walk(tail, xs, t, p, dest, mask, bound, code, tags, set, rest))

def begin(+xs: List<&2, R.Inst>) -> C.Context:
  Start.context(xs, 0, Some{Chr{0}})

def initial.mask(+xs: List<&2, R.Inst>, +pc: U32, +code: C.Code(C.Context{xs, None{}, None{}}), zero: Target.At(Dfa.size(xs), 0),
    tags: Search.TagsWith(2n, Dfa.program(xs)), path: Sound.Reach(C.graph(begin(xs)), [0], pc),
    op: SetAt<xs, pc>) -> {P.observed(U32.to_nat(pc), R.Ew.mask(Start.interior(xs, 0))) == True{} : Bool}:
  SetAt{neg, items, small, inst} = op
  Path.set(begin(xs), 0, pc, neg, items, code, zero, small, tags, path, inst)

def initial(+steps: Steps, +xs: List<&2, R.Inst>, +t: T.Tree<U32>, +i: U32, +pc: U32, +bound: U32, +code: C.Code(C.Context{xs, None{}, None{}}),
    zero: Target.At(Dfa.size(xs), 0), +tags: Search.TagsWith(2n, Dfa.program(xs)),
    path: Sound.Reach(C.graph(begin(xs)), [0], pc), +trace: Trace(steps, xs, t, i, pc, bound)) ->
    Trail.Search(t, i, Start.bits(xs), bound):
  +mask = R.Ew.mask(Start.interior(xs, 0))
  +live = initial.mask(xs, pc, code, zero, tags, path, instruction(steps, xs, t, i, pc, bound, trace))
  (nonzero(U32.is_eq(mask, 0), mask, pc, {==}, live), walk(steps, xs, t, i, pc, mask, bound, code, tags, live, trace))

def generated(steps: Steps, +n: R.Node, +t: T.Tree<U32>, +i: U32, +pc: U32, +bits: R.Bits, +bound: U32,
    ready: Compile.Ready(Some{bits}, n), path: Sound.Reach(C.graph(begin(Compile.code(n))), [0], pc),
    trace: Trace(steps, Compile.code(n), t, i, pc, bound)) -> Trail.Search(t, i, bits, bound):
  (code, (zero, (tags, eq))) = ready
  +xs = Compile.code(n)
  %Equal.sym(R.Bits, bits, Start.bits(xs), eq) : Trail.Search(t, i, _, bound)
  initial(steps, xs, t, i, pc, bound, code, zero, tags, path, trace)
