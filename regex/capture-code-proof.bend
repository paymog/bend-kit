import Base
import ./regex.bend as R
import ./capture-close-proof.bend as C
import ../bytes/append-proof.bend as Packed
import ../lemmas/perfect.bend as P
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def put(fuel: Nat, t: R.Trie<R.Inst>, here: Bool, left: Bool, +n: U32, +v: R.Inst, +slots: Nat,
    valid: C.Code(slots, t), +fits: C.Fits(slots, Some{v})) -> C.Code(slots, R.trie.put(R.Inst, fuel, t, here, left, n, v)):
  match fuel:
    case 0n:
      valid
    case 1n+f:
      match t here left:
        case R.TTip{} True{} _:
          (fits, (Unit{}, Unit{}))
        case R.TTip{} False{} True{}:
          +m = U32.shr(n)
          (Unit{}, (put(f, R.TTip{}, U32.is_eq(m, 1), U32.is_even(m), m, v, slots, Unit{}, fits), Unit{}))
        case R.TTip{} False{} False{}:
          +m = U32.shr(n)
          (Unit{}, (Unit{}, put(f, R.TTip{}, U32.is_eq(m, 1), U32.is_even(m), m, v, slots, Unit{}, fits)))
        case R.TNode{_, _, _} True{} _:
          (_, children) = valid
          (fits, children)
        case R.TNode{_, lo, _} False{} True{}:
          (root, (a, b)) = valid
          +m = U32.shr(n)
          (root, (put(f, lo, U32.is_eq(m, 1), U32.is_even(m), m, v, slots, a, fits), b))
        case R.TNode{_, _, hi} False{} False{}:
          (root, (a, b)) = valid
          +m = U32.shr(n)
          (root, (a, put(f, hi, U32.is_eq(m, 1), U32.is_even(m), m, v, slots, b, fits)))

def set(+t: R.Trie<R.Inst>, +k: U32, +v: R.Inst, +slots: Nat, valid: C.Code(slots, t), fits: C.Fits(slots, Some{v})) ->
    C.Code(slots, R.trie.set(R.Inst, t, k, v)):
  +n = (k + 1 : U32)
  put(32n, t, U32.is_eq(n, 1), U32.is_even(n), n, v, slots, valid, fits)

def Insts(+slots: Nat, xs: List<&2, R.Inst>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{h, t}:
      +Sigma<C.Fits(slots, Some{h}), _ => Insts(slots, t)>

def trie(xs: List<&2, R.Inst>, +k: U32, +t: R.Trie<R.Inst>, +slots: Nat, valid: C.Code(slots, t), insts: Insts(slots, xs)) ->
    C.Code(slots, R.trie.from(R.Inst, xs, k, t)):
  match xs:
    case Nil{}:
      valid
    case Con{+h, tail}:
      (one, rest) = insts
      trie(tail, (k + 1 : U32), R.trie.set(R.Inst, t, k, h), slots, set(t, k, h, slots, valid, one), rest)

def Group(+slots: Nat, +i: U32) -> Data:
  +Sigma<N.lt(U32.to_nat((2 * i : U32)), slots), _ => N.lt(U32.to_nat((2 * i + 1 : U32)), slots)>

def Groups(+slots: Nat, n: R.Node) -> Data:
  match n:
    case R.NEmpty{}:
      Unit
    case R.NSet{_, _}:
      Unit
    case R.NAssert{_}:
      Unit
    case R.NCat{a, b}:
      +Sigma<Groups(slots, a), _ => Groups(slots, b)>
    case R.NAlt{a, b}:
      +Sigma<Groups(slots, a), _ => Groups(slots, b)>
    case R.NPlus{_, a}:
      Groups(slots, a)
    case R.NQuest{_, a}:
      Groups(slots, a)
    case R.NGroup{i, a}:
      +Sigma<Group(slots, i), _ => Groups(slots, a)>

def emit(n: R.Node, +pc: U32, +rest: List<&2, R.Inst>, +slots: Nat, groups: Groups(slots, n), insts: Insts(slots, rest)) ->
    Insts(slots, R.emit(n, pc, rest)):
  match n:
    case R.NEmpty{}:
      insts
    case R.NSet{_, _}:
      (Unit{}, insts)
    case R.NAssert{_}:
      (Unit{}, insts)
    case R.NCat{+a, +b}:
      (left, right) = groups
      +j = (pc + R.size(a) : U32)
      emit(a, pc, R.emit(b, j, rest), slots, left, emit(b, j, rest, slots, right, insts))
    case R.NAlt{+a, +b}:
      (left, right) = groups
      +j = (pc + 1 + R.size(a) : U32)
      +k = (j + 1 : U32)
      +end = (j + 1 + R.size(b) : U32)
      (Unit{}, emit(a, (pc + 1 : U32), R.IJmp{end} <> R.emit(b, k, rest), slots, left, (Unit{}, emit(b, k, rest, slots, right, insts))))
    case R.NPlus{+g, +a}:
      +out = (pc + 1 + R.size(a) : U32)
      +split = {R.ISplit{Bool.pick(U32, g, pc, out), Bool.pick(U32, g, out, pc)} : R.Inst}
      emit(a, pc, split <> rest, slots, groups, (Unit{}, insts))
    case R.NQuest{_, a}:
      (Unit{}, emit(a, (pc + 1 : U32), rest, slots, groups, insts))
    case R.NGroup{+i, a}:
      ((open, close), inside) = groups
      (open, emit(a, (pc + 1 : U32), R.ISave{(2 * i + 1 : U32)} <> rest, slots, inside, (close, insts)))

def Code(re: R.Regex) -> Data:
  R.Regex{prog, _, slots, _, _, _, _, _, _, _, _, _, _} = re
  C.Code(slots, prog)

def build(+n: R.Node, +count: U32, groups: Groups(U32.to_nat((2 * count : U32)), n), +full: N.lt(1n, U32.to_nat((2 * count : U32)))) ->
    Code(R.build(n, count)):
  +slots = U32.to_nat((2 * count : U32))
  +tail = {[R.ISave{1}, R.IMatch{}] : List<&2, R.Inst>}
  +xs = {R.ISave{0} <> R.emit(n, 1, tail) : List<&2, R.Inst>}
  trie(xs, 0, R.TTip{}, slots, Unit{}, (N.lt_trans(0n, 1n, slots, {==}, full), emit(n, 1, tail, slots, groups, (full, (Unit{}, Unit{})))))

def cat.right(a: R.Node, b: R.Node, +slots: Nat, left: Groups(slots, a), right: Groups(slots, b)) -> Groups(slots, R.cat(a, b)):
  match a b:
    case R.NEmpty{} _:
      right
    case R.NSet{_, _} R.NEmpty{}:
      left
    case R.NSet{_, _} R.NSet{_, _}:
      (left, right)
    case R.NSet{_, _} R.NAssert{_}:
      (left, right)
    case R.NSet{_, _} R.NCat{_, _}:
      (left, right)
    case R.NSet{_, _} R.NAlt{_, _}:
      (left, right)
    case R.NSet{_, _} R.NPlus{_, _}:
      (left, right)
    case R.NSet{_, _} R.NQuest{_, _}:
      (left, right)
    case R.NSet{_, _} R.NGroup{_, _}:
      (left, right)
    case R.NAssert{_} R.NEmpty{}:
      left
    case R.NAssert{_} R.NSet{_, _}:
      (left, right)
    case R.NAssert{_} R.NAssert{_}:
      (left, right)
    case R.NAssert{_} R.NCat{_, _}:
      (left, right)
    case R.NAssert{_} R.NAlt{_, _}:
      (left, right)
    case R.NAssert{_} R.NPlus{_, _}:
      (left, right)
    case R.NAssert{_} R.NQuest{_, _}:
      (left, right)
    case R.NAssert{_} R.NGroup{_, _}:
      (left, right)
    case R.NCat{_, _} R.NEmpty{}:
      left
    case R.NCat{_, _} R.NSet{_, _}:
      (left, right)
    case R.NCat{_, _} R.NAssert{_}:
      (left, right)
    case R.NCat{_, _} R.NCat{_, _}:
      (left, right)
    case R.NCat{_, _} R.NAlt{_, _}:
      (left, right)
    case R.NCat{_, _} R.NPlus{_, _}:
      (left, right)
    case R.NCat{_, _} R.NQuest{_, _}:
      (left, right)
    case R.NCat{_, _} R.NGroup{_, _}:
      (left, right)
    case R.NAlt{_, _} R.NEmpty{}:
      left
    case R.NAlt{_, _} R.NSet{_, _}:
      (left, right)
    case R.NAlt{_, _} R.NAssert{_}:
      (left, right)
    case R.NAlt{_, _} R.NCat{_, _}:
      (left, right)
    case R.NAlt{_, _} R.NAlt{_, _}:
      (left, right)
    case R.NAlt{_, _} R.NPlus{_, _}:
      (left, right)
    case R.NAlt{_, _} R.NQuest{_, _}:
      (left, right)
    case R.NAlt{_, _} R.NGroup{_, _}:
      (left, right)
    case R.NPlus{_, _} R.NEmpty{}:
      left
    case R.NPlus{_, _} R.NSet{_, _}:
      (left, right)
    case R.NPlus{_, _} R.NAssert{_}:
      (left, right)
    case R.NPlus{_, _} R.NCat{_, _}:
      (left, right)
    case R.NPlus{_, _} R.NAlt{_, _}:
      (left, right)
    case R.NPlus{_, _} R.NPlus{_, _}:
      (left, right)
    case R.NPlus{_, _} R.NQuest{_, _}:
      (left, right)
    case R.NPlus{_, _} R.NGroup{_, _}:
      (left, right)
    case R.NQuest{_, _} R.NEmpty{}:
      left
    case R.NQuest{_, _} R.NSet{_, _}:
      (left, right)
    case R.NQuest{_, _} R.NAssert{_}:
      (left, right)
    case R.NQuest{_, _} R.NCat{_, _}:
      (left, right)
    case R.NQuest{_, _} R.NAlt{_, _}:
      (left, right)
    case R.NQuest{_, _} R.NPlus{_, _}:
      (left, right)
    case R.NQuest{_, _} R.NQuest{_, _}:
      (left, right)
    case R.NQuest{_, _} R.NGroup{_, _}:
      (left, right)
    case R.NGroup{_, _} R.NEmpty{}:
      left
    case R.NGroup{_, _} R.NSet{_, _}:
      (left, right)
    case R.NGroup{_, _} R.NAssert{_}:
      (left, right)
    case R.NGroup{_, _} R.NCat{_, _}:
      (left, right)
    case R.NGroup{_, _} R.NAlt{_, _}:
      (left, right)
    case R.NGroup{_, _} R.NPlus{_, _}:
      (left, right)
    case R.NGroup{_, _} R.NQuest{_, _}:
      (left, right)
    case R.NGroup{_, _} R.NGroup{_, _}:
      (left, right)

def Nodes(+slots: Nat, ns: List<&2, R.Node>) -> Data:
  match ns:
    case Nil{}:
      Unit
    case Con{h, t}:
      +Sigma<Groups(slots, h), _ => Nodes(slots, t)>

def seq(xs: List<&2, R.Node>, +acc: R.Node, +slots: Nat, nodes: Nodes(slots, xs), keep: Groups(slots, acc)) ->
    Groups(slots, R.seq.go(xs, acc)):
  match xs:
    case Nil{}:
      keep
    case Con{+h, t}:
      (one, tail) = nodes
      seq(t, R.cat(h, acc), slots, tail, cat.right(h, acc, slots, one, keep))

def alt(xs: List<&2, R.Node>, +acc: R.Node, +slots: Nat, nodes: Nodes(slots, xs), keep: Groups(slots, acc)) ->
    Groups(slots, R.alt.go(xs, acc)):
  match xs:
    case Nil{}:
      keep
    case Con{h, t}:
      (one, tail) = nodes
      alt(t, R.NAlt{h, acc}, slots, tail, (one, keep))

def copies(k: Nat, +h: R.Node, +acc: R.Node, +slots: Nat, +item: Groups(slots, h), keep: Groups(slots, acc)) ->
    Groups(slots, R.rep.copies(k, h, acc)):
  match k:
    case 0n:
      keep
    case 1n+p:
      copies(p, h, R.cat(h, acc), slots, item, cat.right(h, acc, slots, item, keep))

def optional(k: Nat, +g: Bool, +h: R.Node, +slots: Nat, +item: Groups(slots, h)) ->
    Groups(slots, R.rep.opt(k, g, h)):
  match k:
    case 0n:
      Unit{}
    case 1n+ +p:
      cat.right(h, R.rep.opt(p, g, h), slots, item, optional(p, g, h, slots, item))

def infinity(k: Nat, +g: Bool, +h: R.Node, +slots: Nat, +item: Groups(slots, h)) ->
    Groups(slots, R.rep.inf(k, g, h)):
  match k:
    case 0n:
      item
    case 1n+p:
      copies(p, h, R.NPlus{g, h}, slots, item, item)

def repeat(max: Maybe<&2, U32>, +min: U32, +g: Bool, +h: R.Node, +slots: Nat, +item: Groups(slots, h)) ->
    Groups(slots, R.rep.fin(max, min, g, h)):
  match max:
    case None{}:
      infinity(U32.to_nat(min), g, h, slots, item)
    case Some{+m}:
      +k = U32.to_nat((m - min : U32))
      copies(U32.to_nat(min), h, R.rep.opt(k, g, h), slots, item, optional(k, g, h, slots, item))

def group.widen(+i: U32, +before: Nat, +after: Nat, +order: N.le(before, after), valid: Group(before, i)) -> Group(after, i):
  (s, e) = valid
  (N.lt_of_lt_of_le(U32.to_nat((2 * i : U32)), before, after, s, order),
    N.lt_of_lt_of_le(U32.to_nat((2 * i + 1 : U32)), before, after, e, order))

def widen(n: R.Node, +before: Nat, +after: Nat, +order: N.le(before, after), valid: Groups(before, n)) -> Groups(after, n):
  match n:
    case R.NEmpty{}:
      Unit{}
    case R.NSet{_, _}:
      Unit{}
    case R.NAssert{_}:
      Unit{}
    case R.NCat{a, b}:
      (x, y) = valid
      (widen(a, before, after, order, x), widen(b, before, after, order, y))
    case R.NAlt{a, b}:
      (x, y) = valid
      (widen(a, before, after, order, x), widen(b, before, after, order, y))
    case R.NPlus{_, a}:
      widen(a, before, after, order, valid)
    case R.NQuest{_, a}:
      widen(a, before, after, order, valid)
    case R.NGroup{i, a}:
      (idx, body) = valid
      (group.widen(i, before, after, order, idx), widen(a, before, after, order, body))

def nodes.widen(xs: List<&2, R.Node>, +before: Nat, +after: Nat, +order: N.le(before, after), valid: Nodes(before, xs)) -> Nodes(after, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{h, t}:
      (one, rest) = valid
      (widen(h, before, after, order, one), nodes.widen(t, before, after, order, rest))

def Tag(+slots: Nat, cap: Maybe<&2, U32>) -> Data:
  match cap:
    case None{}:
      Unit
    case Some{i}:
      Group(slots, i)

def tag.widen(cap: Maybe<&2, U32>, +before: Nat, +after: Nat, order: N.le(before, after), valid: Tag(before, cap)) -> Tag(after, cap):
  match cap:
    case None{}:
      Unit{}
    case Some{i}:
      group.widen(i, before, after, order, valid)

def Stack(+slots: Nat, frames: List<&2, R.Frame>) -> Data:
  match frames:
    case Nil{}:
      Unit
    case Con{R.Frame{cap, alts, cur}, up}:
      +Sigma<Tag(slots, cap), _ => +Sigma<Nodes(slots, alts), _ => +Sigma<Nodes(slots, cur), _ => Stack(slots, up)>>>

def stack.widen(xs: List<&2, R.Frame>, +before: Nat, +after: Nat, +order: N.le(before, after), valid: Stack(before, xs)) -> Stack(after, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{R.Frame{cap, alts, cur}, t}:
      (one, (a, (b, rest))) = valid
      (tag.widen(cap, before, after, order, one),
        (nodes.widen(alts, before, after, order, a), (nodes.widen(cur, before, after, order, b), stack.widen(t, before, after, order, rest))))

def slots(n: U32) -> Nat:
  U32.to_nat((2 * n : U32))

def Ready(st: R.Ps) -> Data:
  match st:
    case R.PsFail{}:
      Unit
    case R.Ps{+n, _, stack, alts, cur}:
      +Sigma<N.lt(1n, slots(n)), _ => +Sigma<Stack(slots(n), stack), _ => +Sigma<Nodes(slots(n), alts), _ => Nodes(slots(n), cur)>>>

def Open(cap: Bool, +n: U32) -> Data:
  match cap:
    case False{}:
      Unit
    case True{}:
      +Sigma<N.le(slots(n), slots((n + 1 : U32))), _ => Group(slots((n + 1 : U32)), n)>

def open.step(cap: Bool, +n: U32, +stack: List<&2, R.Frame>, +alts: List<&2, R.Node>, +cur: List<&2, R.Node>, +full: N.lt(1n, slots(n)),
    frames: Stack(slots(n), stack), as: Nodes(slots(n), alts), cs: Nodes(slots(n), cur),
    bound: Open(cap, n)) ->
    Ready(R.parse.open(cap, n, stack, alts, cur)):
  match cap:
    case False{}:
      (full, ((Unit{}, (as, (cs, frames))), (Unit{}, Unit{})))
    case True{}:
      (+order, idx) = bound
      +a = slots(n)
      +b = slots((n + 1 : U32))
      (N.lt_of_lt_of_le(1n, a, b, full, order),
        ((idx, (nodes.widen(alts, a, b, order, as), (nodes.widen(cur, a, b, order, cs), stack.widen(stack, a, b, order, frames)))),
          (Unit{}, Unit{})))

def group(cap: Maybe<&2, U32>, +n: R.Node, +bound: Nat, tag: Tag(bound, cap), body: Groups(bound, n)) -> Groups(bound, R.group(cap, n)):
  match cap:
    case None{}:
      body
    case Some{_}:
      (tag, body)

def close.step(stack: List<&2, R.Frame>, +n: U32, +alts: List<&2, R.Node>, +cur: List<&2, R.Node>, full: N.lt(1n, slots(n)),
    frames: Stack(slots(n), stack), as: Nodes(slots(n), alts), cs: Nodes(slots(n), cur)) ->
    Ready(R.parse.close(stack, n, alts, cur)):
  match stack:
    case Nil{}:
      Unit{}
    case Con{R.Frame{+cap, _, _}, _}:
      (one, (outer, (line, up))) = frames
      +s = slots(n)
      +left = R.seq(cur)
      (full, (up, (outer, (group(cap, R.alt.go(alts, left), s, one, alt(alts, left, s, as, seq(cur, R.NEmpty{}, s, cs, Unit{}))), line))))

def rep.step(ok: Bool, cur: List<&2, R.Node>, +min: U32, +max: Maybe<&2, U32>, +g: Bool, +n: U32,
    +stack: List<&2, R.Frame>, +alts: List<&2, R.Node>, full: N.lt(1n, slots(n)), frames: Stack(slots(n), stack),
    as: Nodes(slots(n), alts), cs: Nodes(slots(n), cur)) -> Ready(R.parse.rep(ok, cur, min, max, g, n, stack, alts)):
  match ok cur:
    case False{} _:
      Unit{}
    case True{} Nil{}:
      Unit{}
    case True{} Con{h, _}:
      (one, tail) = cs
      (full, (frames, (as, (repeat(max, min, g, h, slots(n), one), tail))))

def Token(tok: R.Tok, +n: U32) -> Data:
  match tok:
    case R.TAtom{a}:
      Groups(slots(n), a)
    case R.TOpen{cap}:
      Open(cap, n)
    case R.TRep{_, _, _}:
      Unit
    case R.TClose{}:
      Unit
    case R.TBar{}:
      Unit

def tok.step(tok: R.Tok, +n: U32, +rep: Bool, +stack: List<&2, R.Frame>, +alts: List<&2, R.Node>, +cur: List<&2, R.Node>,
    full: N.lt(1n, slots(n)), frames: Stack(slots(n), stack), as: Nodes(slots(n), alts), cs: Nodes(slots(n), cur),
    token: Token(tok, n)) -> Ready(R.parse.tok(tok, n, rep, stack, alts, cur)):
  match tok:
    case R.TAtom{_}:
      (full, (frames, (as, (token, cs))))
    case R.TOpen{cap}:
      open.step(cap, n, stack, alts, cur, full, frames, as, cs, token)
    case R.TRep{+min, +max, g}:
      rep.step(Bool.and(Bool.not(rep), R.rep.ok(min, max)), cur, min, max, g, n, stack, alts, full, frames, as, cs)
    case R.TClose{}:
      close.step(stack, n, alts, cur, full, frames, as, cs)
    case R.TBar{}:
      (full, (frames, ((seq(cur, R.NEmpty{}, slots(n), cs, Unit{}), as), Unit{})))

def Step(st: R.Ps, +tok: R.Tok) -> Data:
  match st:
    case R.PsFail{}:
      Unit
    case R.Ps{n, _, _, _, _}:
      Token(tok, n)

def step(st: R.Ps, +tok: R.Tok, valid: Ready(st), one: Step(st, tok)) -> Ready(R.parse.step(st, tok)):
  match st:
    case R.PsFail{}:
      Unit{}
    case R.Ps{n, rep, stack, alts, cur}:
      (full, (frames, (a, b))) = valid
      tok.step(tok, n, rep, stack, alts, cur, full, frames, a, b, one)

def Steps(ts: List<&2, R.Tok>, +st: R.Ps) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+h, t}:
      +Sigma<Step(st, h), _ => Steps(t, R.parse.step(st, h))>

def parse(ts: List<&2, R.Tok>, +st: R.Ps, valid: Ready(st), steps: Steps(ts, st)) -> Ready(R.parse(ts, st)):
  match ts:
    case Nil{}:
      valid
    case Con{+h, tail}:
      (one, rest) = steps
      parse(tail, R.parse.step(st, h), step(st, h, valid, one), rest)

def Compiled(m: Maybe<&2, R.Regex>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{r}:
      Code(r)

def finish(st: R.Ps, valid: Ready(st)) -> Compiled(R.compile.fin(st)):
  match st:
    case R.PsFail{}:
      Unit{}
    case R.Ps{+n, _, stack, +alts, +cur}:
      match stack:
        case Nil{}:
          (full, (_, (a, b))) = valid
          +line = R.seq(cur)
          +s = slots(n)
          build(R.alt.go(alts, line), n, alt(alts, line, s, a, seq(cur, R.NEmpty{}, s, b, Unit{})), full)
        case Con{_, _}:
          Unit{}

def initial() -> R.Ps:
  R.Ps{1, False{}, Nil{}, Nil{}, Nil{}}

def Tokens(m: Maybe<&2, List<&2, R.Tok>>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{ts}:
      Steps(ts, initial())

def compile.parse(ts: Maybe<&2, List<&2, R.Tok>>, steps: Tokens(ts)) -> Compiled(R.compile.parse(ts)):
  match ts:
    case None{}:
      Unit{}
    case Some{+t}:
      finish(R.parse(t, initial()), parse(t, initial(), ({==}, (Unit{}, (Unit{}, Unit{}))), steps))

def twice(+n: Nat) -> {Nat.mul(2n, n) == Nat.double(n) : Nat}:
  %N.double_eq_add_sym(n) : {Nat.add(n, Nat.add(n, 0n)) == _ : Nat}
  Equal.cong(Nat, Nat, k => Nat.add(n, k), Nat.add(n, 0n), n, N.add_zero(n))

def slots.double(+n: U32, +limit: Nat, e: {limit == L.pow2(32n) : Nat}, h: N.lt(Nat.double(U32.to_nat(n)), limit)) ->
    {slots(n) == Nat.double(U32.to_nat(n)) : Nat}:
  +k = U32.to_nat(n)
  +p = Nat.mul(2n, k)
  +q = Nat.double(k)
  Equal.trans(Nat, slots(n), p, q, Word.mul.bounded(2, n, limit, e, (%Equal.sym(Nat, p, q, twice(k)) : N.lt(_, limit); h)), twice(k))

def SlotStep(+a: Nat, +b: Nat, +end: Nat) -> Data:
  +Sigma<N.le(a, b), _ => +Sigma<N.lt(a, b), _ => N.lt(end, b)>>

def inc.bounded(+n: U32, +wide: Nat, eq: {wide == L.pow2(32n) : Nat}, fit: N.lt(1n+U32.to_nat(n), wide)) ->
    {U32.to_nat((n + 1 : U32)) == 1n+U32.to_nat(n) : Nat}:
  Packed.add_one_nat(n, (%eq : N.lt(1n+U32.to_nat(n), _); fit))

def open.bound(cap: Bool, +n: U32, +wide: Nat, +eq: {wide == L.pow2(32n) : Nat},
    +live: N.lt(Nat.double(1n+U32.to_nat(n)), wide)) -> Open(cap, n):
  match cap:
    case False{}:
      Unit{}
    case True{}:
      +k = U32.to_nat(n)
      +m = (n + 1 : U32)
      +a = Nat.double(k)
      +b = Nat.double(1n+k)
      +lt = N.lt_trans(a, b, wide, N.double_lt_double(k, 1n+k, N.lt_succ_self(k)), live)
      +inc = inc.bounded(n, wide, eq, N.lt_of_le_of_lt(1n+k, b, wide, P.le_double(1n+k), live))
      +new = Equal.trans(Nat, slots(m), Nat.double(U32.to_nat(m)), b,
        slots.double(m, wide, eq, (%Equal.sym(Nat, U32.to_nat(m), 1n+k, inc) : N.lt(Nat.double(_), wide); live)),
        Equal.cong(Nat, Nat, Nat.double, U32.to_nat(m), 1n+k, inc))
      +old = slots.double(n, wide, eq, lt)
      end : N.lt(1n+slots(n), wide) = (%Equal.sym(Nat, slots(n), a, old) : N.lt(1n+_, wide); N.lt_trans(1n+a, b, wide, N.lt_succ_self(1n+a), live))
      +last = inc.bounded((2 * n : U32), wide, eq, end)
      %Equal.sym(Nat, slots(m), b, new) : SlotStep(slots(n), _, U32.to_nat((2 * n + 1 : U32)))
      %Equal.sym(Nat, slots(n), a, old) : SlotStep(_, b, U32.to_nat((2 * n + 1 : U32)))
      %Equal.sym(Nat, U32.to_nat((2 * n + 1 : U32)), 1n+slots(n), last) : SlotStep(a, b, _)
      %Equal.sym(Nat, slots(n), a, old) : SlotStep(a, b, 1n+_)
      (N.le_of_lt(a, b, N.double_lt_double(k, 1n+k, N.lt_succ_self(k))),
        (N.double_lt_double(k, 1n+k, N.lt_succ_self(k)), N.lt_succ_self(1n+a)))

def Atom(tok: R.Tok) -> Data:
  match tok:
    case R.TAtom{a}:
      Groups(0n, a)
    case R.TOpen{_}:
      Unit
    case R.TRep{_, _, _}:
      Unit
    case R.TClose{}:
      Unit
    case R.TBar{}:
      Unit

def Atoms(ts: List<&2, R.Tok>) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{h, t}:
      +Sigma<Atom(h), _ => Atoms(t)>

def token.bound(tok: R.Tok, +n: U32, +half: Nat, eq: {Nat.double(half) == L.pow2(32n) : Nat},
    room: N.lt(1n+U32.to_nat(n), half), a: Atom(tok)) -> Token(tok, n):
  match tok:
    case R.TAtom{node}:
      widen(node, 0n, slots(n), N.zero_le(slots(n)), a)
    case R.TOpen{cap}:
      open.bound(cap, n, Nat.double(half), eq, N.double_lt_double(1n+U32.to_nat(n), half, room))
    case R.TRep{_, _, _}:
      Unit{}
    case R.TClose{}:
      Unit{}
    case R.TBar{}:
      Unit{}

def Credit(st: R.Ps, +remaining: Nat, +half: Nat) -> Data:
  match st:
    case R.PsFail{}:
      Unit
    case R.Ps{n, _, _, _, _}:
      N.lt(Nat.add(remaining, U32.to_nat(n)), half)

def rep.credit(ok: Bool, cur: List<&2, R.Node>, +min: U32, +max: Maybe<&2, U32>, +g: Bool, +n: U32, +stack: List<&2, R.Frame>,
    +alts: List<&2, R.Node>, +k: Nat, +half: Nat, room: N.lt(Nat.add(k, U32.to_nat(n)), half)) ->
    Credit(R.parse.rep(ok, cur, min, max, g, n, stack, alts), k, half):
  match ok cur:
    case True{} Con{_, _}:
      room
    case True{} Nil{}:
      Unit{}
    case False{} _:
      Unit{}

def close.credit(stack: List<&2, R.Frame>, +n: U32, +alts: List<&2, R.Node>, +cur: List<&2, R.Node>, +k: Nat, +half: Nat,
    room: N.lt(Nat.add(k, U32.to_nat(n)), half)) -> Credit(R.parse.close(stack, n, alts, cur), k, half):
  match stack:
    case Nil{}:
      Unit{}
    case Con{R.Frame{_, _, _}, _}:
      room

def smaller(+n: U32, +k: Nat, +half: Nat, room: N.lt(Nat.add(1n+k, U32.to_nat(n)), half)) ->
    N.lt(Nat.add(k, U32.to_nat(n)), half):
  +a = Nat.add(k, U32.to_nat(n))
  N.lt_trans(a, 1n+a, half, N.lt_succ_self(a),
    (%N.succ_add(k, U32.to_nat(n)) : N.lt(_, half); room))

def enough(+n: U32, +k: Nat, +half: Nat, room: N.lt(Nat.add(1n+k, U32.to_nat(n)), half)) -> N.lt(1n+U32.to_nat(n), half):
  +a = U32.to_nat(n)
  N.lt_of_le_of_lt(1n+a, Nat.add(1n+k, a), half,
    (%Equal.sym(Nat, Nat.add(1n+k, a), 1n+Nat.add(k, a), N.succ_add(k, a)) : N.le(1n+a, _);
      N.succ_le_succ(a, Nat.add(k, a), N.le_add_left(a, k))), room)

def open.credit(cap: Bool, +n: U32, +stack: List<&2, R.Frame>, +alts: List<&2, R.Node>, +cur: List<&2, R.Node>, +k: Nat, +half: Nat,
    eq: {Nat.double(half) == L.pow2(32n) : Nat}, +room: N.lt(Nat.add(1n+k, U32.to_nat(n)), half)) ->
    Credit(R.parse.open(cap, n, stack, alts, cur), k, half):
  match cap:
    case False{}:
      smaller(n, k, half, room)
    case True{}:
      +a = U32.to_nat(n)
      +wide = Nat.double(half)
      +inc = inc.bounded(n, wide, eq, N.lt_of_le_of_lt(1n+a, Nat.double(1n+a), wide, P.le_double(1n+a),
        N.double_lt_double(1n+a, half, enough(n, k, half, room))))
      %Equal.sym(Nat, U32.to_nat((n + 1 : U32)), 1n+a, inc) : N.lt(Nat.add(k, _), half)
      %Equal.sym(Nat, Nat.add(k, 1n+a), Nat.add(1n+k, a),
          Equal.trans(Nat, Nat.add(k, 1n+a), 1n+Nat.add(k, a), Nat.add(1n+k, a),
            N.add_succ(k, a), Equal.sym(Nat, Nat.add(1n+k, a), 1n+Nat.add(k, a), N.succ_add(k, a)))) : N.lt(_, half)
      room

def tok.credit(tok: R.Tok, +n: U32, +rep: Bool, +stack: List<&2, R.Frame>, +alts: List<&2, R.Node>, +cur: List<&2, R.Node>,
    +k: Nat, +half: Nat, eq: {Nat.double(half) == L.pow2(32n) : Nat}, room: N.lt(Nat.add(1n+k, U32.to_nat(n)), half)) ->
    Credit(R.parse.tok(tok, n, rep, stack, alts, cur), k, half):
  match tok:
    case R.TAtom{_}:
      smaller(n, k, half, room)
    case R.TOpen{cap}:
      open.credit(cap, n, stack, alts, cur, k, half, eq, room)
    case R.TRep{+min, +max, g}:
      rep.credit(Bool.and(Bool.not(rep), R.rep.ok(min, max)), cur, min, max, g, n, stack, alts, k, half, smaller(n, k, half, room))
    case R.TClose{}:
      close.credit(stack, n, alts, cur, k, half, smaller(n, k, half, room))
    case R.TBar{}:
      smaller(n, k, half, room)

def Advance(+st: R.Ps, +tok: R.Tok, +k: Nat, +half: Nat) -> Data:
  +Sigma<Step(st, tok), _ => Credit(R.parse.step(st, tok), k, half)>

def advance(st: R.Ps, +tok: R.Tok, +k: Nat, +half: Nat, +eq: {Nat.double(half) == L.pow2(32n) : Nat},
    +room: Credit(st, 1n+k, half), a: Atom(tok)) -> Advance(st, tok, k, half):
  match st:
    case R.PsFail{}:
      (Unit{}, Unit{})
    case R.Ps{+n, rep, stack, alts, cur}:
      (token.bound(tok, n, half, eq, enough(n, k, half, room), a), tok.credit(tok, n, rep, stack, alts, cur, k, half, eq, room))

def advance.step(+st: R.Ps, +tok: R.Tok, +k: Nat, +half: Nat, result: Advance(st, tok, k, half)) -> Step(st, tok):
  (one, _) = result
  one

def advance.credit(+st: R.Ps, +tok: R.Tok, +k: Nat, +half: Nat, result: Advance(st, tok, k, half)) -> Credit(R.parse.step(st, tok), k, half):
  (_, credit) = result
  credit

def steps(ts: List<&2, R.Tok>, +st: R.Ps, +half: Nat, +eq: {Nat.double(half) == L.pow2(32n) : Nat},
    room: Credit(st, List.length(&2, R.Tok, ts), half), atoms: Atoms(ts)) -> Steps(ts, st):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+h, +t}:
      (a, b) = atoms
      +k = List.length(&2, R.Tok, t)
      +next = advance(st, h, k, half, eq, room, a)
      (advance.step(st, h, k, half, next), steps(t, R.parse.step(st, h), half, eq, advance.credit(st, h, k, half, next), b))

def Bounded(ts: Maybe<&2, List<&2, R.Tok>>, +half: Nat) -> Data:
  match ts:
    case None{}:
      Unit
    case Some{t}:
      +Sigma<Credit(initial(), List.length(&2, R.Tok, t), half), _ => Atoms(t)>

def compile.bounded(ts: Maybe<&2, List<&2, R.Tok>>, +half: Nat, eq: {Nat.double(half) == L.pow2(32n) : Nat},
    bound: Bounded(ts, half)) -> Compiled(R.compile.parse(ts)):
  match ts:
    case None{}:
      Unit{}
    case Some{+t}:
      (room, atoms) = bound
      compile.parse(Some{t}, steps(t, initial(), half, eq, room, atoms))
