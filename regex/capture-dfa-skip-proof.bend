import Base
import ./regex.bend as R
import ./dfa-search-proof.bend as Search
import ./capture-dfa-reset-proof.bend as Reset
import ./capture-dfa-advance-proof.bend as Advance
import ./dfa-byte-skip-proof.bend as Skip
import ./byte-pike-run-proof.bend as Input

# The normalized DFA previous character can stand for the actual scalar
# even when replay carries captures rather than a Boolean verdict.
def prev.word(word: Bool) -> +Sigma<
    {Maybe.is_none(&2, Char, R.dk.prev(Bool.pick(U32, word, 2, 1))) == False{} : Bool}, _ =>
    {R.word(R.dk.prev(Bool.pick(U32, word, 2, 1))) == word : Bool}>:
  match word:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})

def prev.after(wb: Bool, +c: U32) -> Search.SameContext(wb, R.dk.prev(R.dk.of(wb, c)), Some{Chr{c}}):
  match wb:
    case True{}:
      prev.word(R.is_word(c))
    case False{}:
      {==}

def normalize(+prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +init: List<&2, Maybe<&2, U32>>, +s: String, +p: U32,
    +prev: Maybe<&2, Char>, +other: Maybe<&2, Char>, +xs: List<&2, R.Th>, tags: Search.ContextTags(wb, prog),
    ctx: Search.SameContext(wb, prev, other)) ->
    {Advance.answer(Advance.Engine{prog, fuel, wb, init}, Advance.At{s, p, prev, xs}) ==
      Advance.answer(Advance.Engine{prog, fuel, wb, init}, Advance.At{s, p, other, xs}) : Advance.Answer()}:
  +next = String.get(s, 0n)
  +cl = {R.Cl{R.seed(None{}, xs, init), R.TTip{}, Nil{}} : R.Cl}
  +left = Search.closed(prog, fuel, p, prev, next, xs, init)
  +right = Search.closed(prog, fuel, p, other, next, xs, init)
  Equal.cong(List<&2, R.Th>, Advance.Answer(), ts => R.run(1n+String.length(s), s, prog, fuel, init, None{}, None{}, None{}, False{}, p,
      R.Vm{ts, None{}}), left, right,
    Search.close.with(fuel, wb, prog, p, prev, other, next, next, cl, tags, ctx, Reset.refl(wb, next)))

def engine(e: Skip.Engine, init: List<&2, Maybe<&2, U32>>) -> Advance.Engine:
  Skip.Engine{prog, fuel, wb, _, _} = e
  Advance.Engine{prog, fuel, wb, init}

def answer(+e: Skip.Engine, pos: Skip.Place, init: List<&2, Maybe<&2, U32>>) -> Advance.Answer():
  Skip.Place{s, p, _, +k} = pos
  Advance.answer(engine(e, init), Advance.At{s, p, R.dk.prev(k), Nil{}})

def Tags(e: Skip.Engine) -> Data:
  Skip.Engine{prog, _, wb, _, _} = e
  Search.ContextTags(wb, prog)

def dead.step(e: Skip.Engine, +c: U32, +s: String, +p: U32, +i: U32, +k: U32, +j: U32, +init: List<&2, Maybe<&2, U32>>,
    +tags: Tags(e), +dead: Skip.Dead(c, k, e)) ->
    {answer(e, Skip.Place{SCon{Chr{c}, s}, p, i, k}, init) ==
      answer(e, Skip.Place{s, (p + 1 : U32), j, R.dk.of(Skip.word.boundaries(e), c)}, init) : Advance.Answer()}:
  Skip.Engine{+prog, +fuel, +wb, +table, +sets} = e
  +eng = {Advance.Engine{prog, fuel, wb, init} : Advance.Engine}
  +dt = R.dfa.go(prog, fuel, R.dk.key(k, Nil{}), Some{Chr{c}})
  +j2 = (p + 1 : U32)
  +prev = R.dk.prev(k)
  +prev2 = R.dk.prev(R.dk.of(wb, c))
  +old = Advance.answer(eng, Advance.At{SCon{Chr{c}, s}, p, prev, Nil{}})
  +actual = Advance.answer(eng, Advance.At{s, j2, Some{Chr{c}}, Nil{}})
  +normalized = Advance.answer(eng, Advance.At{s, j2, prev2, Nil{}})
  +same = normalize(prog, fuel, wb, init, s, j2, prev2, Some{Chr{c}}, Nil{}, tags, prev.after(wb, c))
  Equal.trans(Advance.Answer(), old, actual, normalized,
    Reset.retired(prog, fuel, wb, k, p, prev, c, s, Nil{}, init, tags, Reset.refl(wb, prev),
      Equal.cong(R.Dt, Bool, R.dt.hit, dt, R.Dt{Nil{}, False{}}, dead),
      Equal.cong(R.Dt, List<&2, U32>, R.dt.pcs, dt, R.Dt{Nil{}, False{}}, dead)),
    Equal.sym(Advance.Answer(), normalized, actual, same))

# The path is constructed by the real packed ASCII and wide skip rounds.
def dead.path(+e: Skip.Engine, -a: Skip.Place, -b: Skip.Place, path: Skip.DeadPath<e, a, b>, +init: List<&2, Maybe<&2, U32>>,
    +tags: Tags(e)) -> {answer(e, a, init) == answer(e, b, init) : Advance.Answer()}:
  match path:
    case Skip.DeadStep{+c, +s, +p, +i, +k, +j, head, tail, dead}:
      +start = {Skip.Place{SCon{Chr{c}, s}, p, i, k} : Skip.Place}
      +end = {Skip.Place{s, (p + 1 : U32), j, R.dk.of(Skip.word.boundaries(e), c)} : Skip.Place}
      Equal.trans(Advance.Answer(), answer(e, a, init), answer(e, start, init), answer(e, b, init),
        Equal.cong(Skip.Place, Advance.Answer(), x => answer(e, x, init), a, start, head),
        Equal.trans(Advance.Answer(), answer(e, start, init), answer(e, end, init), answer(e, b, init),
          dead.step(e, c, s, p, i, k, j, init, tags, dead),
          Equal.cong(Skip.Place, Advance.Answer(), x => answer(e, x, init), end, b, Equal.sym(Skip.Place, b, end, tail))))
    case Skip.DeadJoin{+mid, first, rest}:
      Equal.trans(Advance.Answer(), answer(e, a, init), answer(e, mid, init), answer(e, b, init),
        dead.path(e, a, mid, first, init, tags), dead.path(e, mid, b, rest, init, tags))

def fresh(+e: Skip.Engine, pos: Skip.Place, prev: Maybe<&2, Char>, init: List<&2, Maybe<&2, U32>>) -> Advance.Answer():
  Skip.Place{s, p, _, _} = pos
  Advance.answer(engine(e, init), Advance.At{s, p, prev, Nil{}})

def at.kind(pos: Skip.Place) -> U32:
  Skip.Place{_, _, _, k} = pos
  k

def at.context(e: Skip.Engine, +pos: Skip.Place, +prev: Maybe<&2, Char>, +init: List<&2, Maybe<&2, U32>>, tags: Tags(e),
    ctx: Search.SameContext(Skip.word.boundaries(e), R.dk.prev(at.kind(pos)), prev)) ->
    {answer(e, pos, init) == fresh(e, pos, prev, init) : Advance.Answer()}:
  Skip.Engine{prog, fuel, wb, _, _} = e
  Skip.Place{s, p, _, +k} = pos
  normalize(prog, fuel, wb, init, s, p, R.dk.prev(k), prev, Nil{}, tags, ctx)

def at.after(+e: Skip.Engine, +pos: Skip.Place, +last: U32, +init: List<&2, Maybe<&2, U32>>, tags: Tags(e),
    kind: {at.kind(pos) == R.dk.of(Skip.word.boundaries(e), last) : U32}) ->
    {answer(e, pos, init) == fresh(e, pos, Some{Chr{last}}, init) : Advance.Answer()}:
  at.context(e, pos, Some{Chr{last}}, init, tags,
    (%Equal.sym(U32, at.kind(pos), R.dk.of(Skip.word.boundaries(e), last), kind) :
      Search.SameContext(Skip.word.boundaries(e), R.dk.prev(_), Some{Chr{last}}); prev.after(Skip.word.boundaries(e), last)))

# When DbSkipped replaces the saved restart, replay may use the actual last
# scalar from its cursor certificate. No Boolean-to-capture inference is used.
def crossed(+src: Input.Source, +e: Skip.Engine, +a: Skip.Place, b: Skip.Place, +prev: Maybe<&2, Char>, +last: U32,
    +init: List<&2, Maybe<&2, U32>>, +tags: Tags(e), ctx: Search.SameContext(Skip.word.boundaries(e), R.dk.prev(at.kind(a)), prev),
    witness: Skip.Witness(Skip.Crossed{last}, src, e, a, b)) ->
    {fresh(e, a, prev, init) == fresh(e, b, Some{Chr{last}}, init) : Advance.Answer()}:
  Skip.Place{+s, +p, +i, +k} = b
  (_, (_, (kind, path))) = witness
  +dst = {Skip.Place{s, p, i, k} : Skip.Place}
  Equal.trans(Advance.Answer(), fresh(e, a, prev, init), answer(e, a, init), fresh(e, dst, Some{Chr{last}}, init),
    Equal.sym(Advance.Answer(), answer(e, a, init), fresh(e, a, prev, init), at.context(e, a, prev, init, tags, ctx)),
    Equal.trans(Advance.Answer(), answer(e, a, init), answer(e, dst, init), fresh(e, dst, Some{Chr{last}}, init),
      dead.path(e, a, dst, path, init, tags), at.after(e, dst, last, init, tags, kind)))
