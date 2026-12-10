import Base
import ./regex.bend as R
import ./byte-pike-run-proof.bend as Input
import ./capture-cache-table-proof.bend as Cache
import ./capture-code-proof.bend as Code
import ./capture-idle-cache-proof.bend as Idle
import ./capture-loop-entry-proof.bend as Entry
import ./capture-loop-induct-proof.bend as Induct
import ./capture-live-same-proof.bend as Live
import ./capture-live-warm-proof.bend as Warm
import ./capture-cold-round-proof.bend as Cold
import ./capture-loop-live-step-proof.bend as Step
import ./capture-loop-proof.bend as Run
import ./capture-loop-start-proof.bend as Start
import ./capture-idle-step-proof.bend as Loop
import ./capture-spin-refine-proof.bend as Refine
import ./dfa-plain-trace-proof.bend as Tags
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cfuel(re: R.Regex) -> Nat:
  R.Regex{_, f, _, _, _, _, _, _, _, _, _, _, _} = re
  f

def fixed(src: Input.Source, re: R.Regex, +init: List<&2, Maybe<&2, U32>>, +any: Bool) -> Loop.Fixed:
  R.Regex{prog, fuel, slots, start, lead, _, asc, _, _, _, _, _, _} = re
  Entry.start.fixed(src, Cache.Machine{prog, fuel, slots, any}, init, start, lead, asc)

def compile.code(+pat: String, +re: R.Regex, +half: Nat, power: {Nat.double(half) == L.pow2(32n) : Nat},
    made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, sized: Code.Bounded(R.lex.tokens(pat), half)) -> Code.Code(re):
  %made : Code.Compiled(_)
  Code.compile.bounded(R.lex.tokens(pat), half, power, sized)

def max.word(+n: Nat) -> {1n+Word.to_nat(n, Word.not(n, Word.zero(n))) == L.pow2(n) : Nat}:
  +v = Word.to_nat(n, Word.not(n, Word.zero(n)))
  %N.add_zero(v) : {1n+_ == L.pow2(n) : Nat}
  %L.word_zero_nat(n) :
    {1n+Nat.add(v, _) == L.pow2(n) : Nat}
  L.word_not_nat(n, Word.zero(n))

def upper(+a: Nat, +b: Nat, eq: {a == b : Nat}) -> N.le(a, b):
  %eq : N.le(a, _)
  N.le_refl(a)

def top() -> N.le(L.pow2(32n), 1n+U32.to_nat(R.seed.id())):
  +word = Word.not(32n, Word.zero(32n))
  same : {U32{word} == R.seed.id() : U32} = {==}
  wordValue : {Word.to_nat(32n, word) == U32.to_nat(R.seed.id()) : Nat} =
    Equal.trans(Nat, Word.to_nat(32n, word), U32.to_nat(U32{word}), U32.to_nat(R.seed.id()),
      L.u32_to_nat_word(word), Equal.cong(U32, Nat, U32.to_nat, U32{word}, R.seed.id(), same))
  %wordValue : N.le(L.pow2(32n), 1n+_)
  upper(L.pow2(32n), 1n+Word.to_nat(32n, word), Equal.sym(Nat, 1n+Word.to_nat(32n, word), L.pow2(32n), max.word(32n)))

def cap.word(small: Bool, wide: Bool) -> {U32.is_le(Start.capacity(small, wide), R.seed.id()) == True{} : Bool}:
  match small wide:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def dimensions(+fix: Loop.Fixed, +tab: Nat, +lim: Nat, +last: U32,
    limit: {lim == L.pow2(31n) : Nat}, sentinel: {last == R.seed.id() : U32},
    bounds: Input.Bound(Loop.source(fix)), sized: N.lt(Cold.fuel(Live.Engine(fix)), lim),
    first: Idle.FirstSet(Warm.start(fix), Warm.program(fix), Cold.fuel(Live.Engine(fix))),
    code: Refine.Code(Live.Engine(fix)), tags: Refine.Tags(Live.Engine(fix)),
    max: {U32.is_le(Live.CacheCap(fix), last) == True{} : Bool},
    dims: Start.Layout(Live.Depth(fix), tab, Live.CacheCap(fix))) -> Step.Bounds<fix, lim, last>:
  (_, (dep, (fit, _))) = dims
  Step.Bounds{bounds, dep, fit, max, sentinel, limit, sized, first, code, tags}

def agree(+f: Nat, src: Input.Source, re: R.Regex, +pat: String, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    +lim: Nat, +last: U32, limit: {lim == L.pow2(31n) : Nat}, sentinel: {last == R.seed.id() : U32},
    top: N.le(L.pow2(32n), 1n+U32.to_nat(last)), bounds: Input.Bound(Loop.source(fixed(src, re, init, any))), sized: N.lt(cfuel(re), lim),
    code: Code.Code(re), tags: Tags.PlainTags(re), plain: {Tags.plain(re) == True{} : Bool},
    +made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>},
    max: {U32.is_le(Start.capacity(U32.is_lt(Input.source.len(src), 4096), Nat.is_ge(cfuel(re), 300n)), last) == True{} : Bool}) ->
    Induct.Goal(f, fixed(src, re, init, any)):
  Input.Source{+whole, +len, +limit32} = src
  R.Regex{+prog, +fuel, +slots, +start, +lead, +bits, +asc, +ok, +must, +rev, +need, +needb, +gate} = re
  +x = {Input.Source{whole, len, limit32} : Input.Source}
  +r = {R.Regex{prog, fuel, slots, start, lead, bits, asc, ok, must, rev, need, needb, gate} : R.Regex}
  +k = fixed(x, r, init, any)
  +first : Idle.FirstSet(start, prog, fuel) = (%made : Idle.CompiledFirst(_); Idle.compile.first(pat))
  coherent : Input.Coherent(Loop.runner(k)) = (%made : Input.Compiled(_, init, any); Input.compile.parse(R.lex.tokens(pat), init, any))
  +small = U32.is_lt(len, 4096)
  +wide = Nat.is_ge(fuel, 300n)
  max0 : {U32.is_le(Live.CacheCap(k), last) == True{} : Bool} = max
  bounded : Input.Bound(Loop.source(k)) = bounds
  sized0 : N.lt(Cold.fuel(Live.Engine(k)), lim) = sized
  first0 : Idle.FirstSet(Warm.start(k), Warm.program(k), Cold.fuel(Live.Engine(k))) = first
  code0 : Refine.Code(Live.Engine(k)) = code
  tag0 : Refine.Tags(Live.Engine(k)) = tags(plain)
  dims0 : Start.Layout(Live.Depth(k), Start.table.depth(small, wide), Live.CacheCap(k)) = Start.layout(small, wide)
  Run.run(f, k, lim, last, pat, r,
    dimensions(k, Start.table.depth(small, wide), lim, last, limit, sentinel, bounded, sized0, first0, code0, tag0, max0, dims0),
    Run.Compiled{made, {==}, coherent}, top)

def compiled(+f: Nat, +src: Input.Source, +re: R.Regex, +pat: String, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    +lim: Nat, limit: {lim == L.pow2(31n) : Nat}, bounds: Input.Bound(Loop.source(fixed(src, re, init, any))),
    sized: N.lt(cfuel(re), lim), code: Code.Code(re), plain: {Tags.plain(re) == True{} : Bool},
    +made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}) ->
    Induct.Goal(f, fixed(src, re, init, any)):
  tags : Tags.PlainTags(re) = (%made : Tags.CompiledTags(_); Tags.compile.tags(pat))
  agree(f, src, re, pat, init, any, lim, R.seed.id(), limit, {==}, top(), bounds, sized, code, tags, plain, made,
    cap.word(U32.is_lt(Input.source.len(src), 4096), Nat.is_ge(cfuel(re), 300n)))

# Repack the bound without normalizing its 2^32 limit (bendlang/bend#1071).
def input.bound(src: Input.Source, re: R.Regex, +init: List<&2, Maybe<&2, U32>>, +any: Bool, b: Input.Bound(src)) ->
    Input.Bound(Loop.source(fixed(src, re, init, any))):
  Input.Source{_, _, _} = src
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  (fit, (bytes, (code, (len, packed)))) = b
  (fit, (bytes, (code, (len, packed))))
