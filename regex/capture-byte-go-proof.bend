import Base
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Packed
import ./byte-pike-run-proof.bend as Input
import ./byte-pike-restart-proof.bend as Restart
import ./capture-byte-restart-proof.bend as Cached
import ./capture-cache-table-proof.bend as Cache
import ./capture-code-proof.bend as Code
import ./capture-idle-cache-proof.bend as Idle
import ./capture-idle-step-proof.bend as Loop
import ./capture-loop-compiled-proof.bend as Compile
import ./capture-proof.bend as Cap
import ./pike-skip-proof.bend as Pike
import ./dfa-plain-trace-proof.bend as Tags
import ../encoding/utf8-spec.bend as S
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def use(+src: Input.Source, +re: R.Regex) -> Bool:
  Tags.plain(re) && (U32.is_le(4096, Input.source.len(src)) || Bool.not(Nat.is_ge(Compile.cfuel(re), 300n)))

def enabled(plain: Bool, +guard: Bool, on: {(plain && guard) == True{} : Bool}) -> {plain == True{} : Bool}:
  match plain:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, B.false_ne_true()(on))

def actual(on: Bool, +src: Input.Source, re: R.Regex, +i: U32, +init: List<&2, Maybe<&2, U32>>, +any: Bool) -> Input.Answer():
  R.Regex{prog, fuel, slots, start, _, _, asc, _, _, _, _, _, _} = re
  R.exec.bytes.go.if(on, Input.source.len(src), i, T.reify(U32, Packed.tree(Input.source.whole(src))), prog, fuel,
    Cap.offsets(Input.source.whole(src), init), start, asc, any, slots)

def canonical(+src: Input.Source, +re: R.Regex, +init: List<&2, Maybe<&2, U32>>, +any: Bool) -> Input.Answer():
  Input.output(Input.source.whole(src), Input.entry.plain(src, Pike.runner(re, init, any)))

def begin.case(on: Bool, src: Input.Source, re: R.Regex, +pat: String, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    +lim: Nat, +limit: {lim == L.pow2(31n) : Nat}, +sized: N.lt(Compile.cfuel(re), lim), code: Code.Code(re),
    +compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, +valid: S.scalars(Input.source.whole(src)),
    +input: Input.Bound(src), indexed: Input.Bound(Loop.source(Compile.fixed(src, re, init, any))), onEq: {use(src, re) == on : Bool}) ->
    {actual(on, src, re, 0, init, any) == canonical(src, re, init, any) : Input.Answer()}:
  match on src re:
    case False{} Input.Source{+whole, +len, +max} R.Regex{+prog, +fuel, +slots, +start, +lead, +bits, +asc, +plain, +must, +rev, +need, +needb, +gate}:
      +x = {Input.Source{whole, len, max} : Input.Source}
      +r = {R.Regex{prog, fuel, slots, start, lead, bits, asc, plain, must, rev, need, needb, gate} : R.Regex}
      +runner = Pike.runner(r, init, any)
      Input.entry.run(x, runner, input, valid, Input.input.ready(x, input, valid),
        Input.compiled.loop(Input.entry.fuel(len), x, pat, r, init, any, input, compiled),
        Pike.seed.for(pat, r, 0, None{}, String.get(whole, 0n), init, any, compiled))
    case True{} Input.Source{+whole, +len, +max} R.Regex{+prog, +fuel, +slots, +start, +lead, +bits, +asc, +plain, +must, +rev, +need, +needb, +gate}:
      +x = {Input.Source{whole, len, max} : Input.Source}
      +r = {R.Regex{prog, fuel, slots, start, lead, bits, asc, plain, must, rev, need, needb, gate} : R.Regex}
      +e = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
      first : Idle.FirstSet(start, prog, fuel) = (%compiled : Idle.CompiledFirst(_); Idle.compile.first(pat))
      enabledCache = enabled(plain, U32.is_le(4096, len) || Bool.not(Nat.is_ge(fuel, 300n)), onEq)
      Cached.begin(x, e, init, start, lead, asc, lim, limit, sized, first, input, valid,
        Pike.seed.for(pat, r, 0, None{}, String.get(whole, 0n), init, any, compiled),
        Compile.compiled(Restart.rounds(len, 0), x, r, pat, init, any, lim, limit, indexed, sized, code, enabledCache, compiled))

def begin(+src: Input.Source, +re: R.Regex, +pat: String, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    +lim: Nat, limit: {lim == L.pow2(31n) : Nat}, sized: N.lt(Compile.cfuel(re), lim), code: Code.Code(re),
    compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, valid: S.scalars(Input.source.whole(src)),
    +input: Input.Bound(src)) ->
    {actual(use(src, re), src, re, 0, init, any) == canonical(src, re, init, any) : Input.Answer()}:
  begin.case(use(src, re), src, re, pat, init, any, lim, limit, sized, code, compiled, valid, input,
    Compile.input.bound(src, re, init, any, input), {==})

def suffix(+src: Input.Source, +re: R.Regex, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    +s: String, +p: U32, +c: U32) -> Input.Answer():
  Input.output(Input.source.whole(src), Restart.model(s, p, c, Pike.runner(re, init, any)))

def after.case(on: Bool, src: Input.Source, re: R.Regex, +pat: String, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    +s: String, +p: U32, +i: U32, +c: U32,
    +lim: Nat, +limit: {lim == L.pow2(31n) : Nat}, +sized: N.lt(Compile.cfuel(re), lim), code: Code.Code(re),
    +compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, +valid: S.scalars(s),
    +input: Input.Bound(src), indexed: Input.Bound(Loop.source(Compile.fixed(src, re, init, any))),
    at: Packed.Position(Input.source.whole(src), s, p, i, c), onEq: {use(src, re) == on : Bool}) ->
    {actual(on, src, re, i, init, any) == suffix(src, re, init, any, s, p, c) : Input.Answer()}:
  match on src re:
    case False{} Input.Source{+whole, +len, +max} R.Regex{+prog, +fuel, +slots, +start, +lead, +bits, +asc, +plain, +must, +rev, +need, +needb, +gate}:
      +x = {Input.Source{whole, len, max} : Input.Source}
      +r = {R.Regex{prog, fuel, slots, start, lead, bits, asc, plain, must, rev, need, needb, gate} : R.Regex}
      Restart.after(x, s, p, i, c, pat, r, init, any, input, valid, at, compiled)
    case True{} Input.Source{+whole, +len, +max} R.Regex{+prog, +fuel, +slots, +start, +lead, +bits, +asc, +plain, +must, +rev, +need, +needb, +gate}:
      +x = {Input.Source{whole, len, max} : Input.Source}
      +r = {R.Regex{prog, fuel, slots, start, lead, bits, asc, plain, must, rev, need, needb, gate} : R.Regex}
      +e = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
      first : Idle.FirstSet(start, prog, fuel) = (%compiled : Idle.CompiledFirst(_); Idle.compile.first(pat))
      enabledCache = enabled(plain, U32.is_le(4096, len) || Bool.not(Nat.is_ge(fuel, 300n)), onEq)
      Cached.after(x, e, init, start, lead, asc, s, p, i, c, lim, limit, sized, first, input, valid, at,
        Pike.seed.for(pat, r, p, Some{Chr{c}}, String.get(s, 0n), init, any, compiled),
        Compile.compiled(Restart.rounds(len, i), x, r, pat, init, any, lim, limit, indexed, sized, code, enabledCache, compiled))

def after(+src: Input.Source, +re: R.Regex, +pat: String, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    +s: String, +p: U32, +i: U32, +c: U32,
    +lim: Nat, limit: {lim == L.pow2(31n) : Nat}, sized: N.lt(Compile.cfuel(re), lim), code: Code.Code(re),
    compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, valid: S.scalars(s),
    +input: Input.Bound(src),
    at: Packed.Position(Input.source.whole(src), s, p, i, c)) ->
    {actual(use(src, re), src, re, i, init, any) == suffix(src, re, init, any, s, p, c) : Input.Answer()}:
  after.case(use(src, re), src, re, pat, init, any, s, p, i, c, lim, limit, sized, code, compiled, valid, input,
    Compile.input.bound(src, re, init, any, input), at, {==})

def go(+src: Input.Source, re: R.Regex, +i: U32, +init: List<&2, Maybe<&2, U32>>, +any: Bool) -> Input.Answer():
  R.Regex{prog, fuel, slots, start, _, _, asc, plain, _, _, _, _, _} = re
  R.exec.bytes.go(plain, Input.source.len(src), i, T.reify(U32, Packed.tree(Input.source.whole(src))), prog, fuel,
    Cap.offsets(Input.source.whole(src), init), start, asc, any, slots)

def choice(+src: Input.Source, re: R.Regex, +i: U32, +init: List<&2, Maybe<&2, U32>>, +any: Bool) ->
    {go(src, re, i, init, any) == actual(use(src, re), src, re, i, init, any) : Input.Answer()}:
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  {==}
