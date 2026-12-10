import Base
import ./regex.bend as R
import ./bit-compile-proof.bend as Compiled
import ./bit-dfa-context-proof.bend as Dfa
import ./bit-idle-proof.bend as Idle
import ./bit-run-proof.bend as Run
import ./bit-start-proof.bend as Packed
import ./closure-coverage-proof.bend as C
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-plain-trace-proof.bend as Plain
import ./dfa-search-proof.bend as Search
import ./emit-target-proof.bend as Target
import ./lead-table-proof.bend as Word
import ./literal-suffix-proof.bend as Suffix
import ./pike-restart-proof.bend as Pike
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Quiet(zero: Bool, +xs: List<&2, R.Inst>) -> Data:
  match zero:
    case True{}:
      Unit
    case False{}:
      {False{} == Idle.hitn(xs) : Bool}

def fresh(zero: Bool, +xs: List<&2, R.Inst>, +p: U32, +s: String, +start: Maybe<&2, List<&2, R.Inst>>, +code: C.Code(C.Context{xs, None{}, None{}}),
    zero.pc: Target.At(Dfa.size(xs), 0), tags: Search.TagsWith(2n, Dfa.program(xs)), origin: Run.Origin(xs, start),
    exact: {U32.is_eq(p, 0) == zero : Bool}, quiet: Quiet(zero, xs)) ->
    {R.bits.is_match(Packed.bits(xs), start, p, s) == Trace.trace(s, R.dk.key(Bool.pick(U32, zero, 0, 1), Nil{}), Dfa.program(xs), Dfa.fuel(xs), False{}) : Bool}:
  match zero:
    case True{}:
      %Equal.sym(U32, p, 0, Word.word.eq(p, 0, exact)) :
        {R.bits.is_match(Packed.bits(xs), start, _, s) == Trace.trace(s, R.dk.key(0, Nil{}), Dfa.program(xs), Dfa.fuel(xs), False{}) : Bool}
      Packed.begin(xs, start, s, code, zero.pc, tags, origin)
    case False{}:
      Packed.restart(xs, start, p, s, code, zero.pc, tags, quiet, origin, exact)

def quiet(zero: Bool, +xs: List<&2, R.Inst>, no: {False{} == Idle.hitn(xs) : Bool}) -> Quiet(zero, xs):
  match zero:
    case True{}:
      Unit{}
    case False{}:
      no

def trace(+r: String, +p: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +plain: Bool) -> Bool:
  Trace.trace(r, R.dk.key(Pike.id(p), Nil{}), prog, fuel, Bool.not(plain))

def TraceOK(+prog: R.Trie<R.Inst>, +fuel: Nat, +plain: Bool, +xs: List<&2, R.Inst>) -> Data:
  +Sigma<{prog == Dfa.program(xs) : R.Trie<R.Inst>}, _ => +Sigma<{fuel == Dfa.fuel(xs) : Nat}, _ => {plain == True{} : Bool}>>

def fuel.of(re: R.Regex) -> Nat:
  R.Regex{_, fuel, _, _, _, _, _, _, _, _, _, _, _} = re
  fuel

def start.of(re: R.Regex) -> Maybe<&2, List<&2, R.Inst>>:
  R.Regex{_, _, _, start, _, _, _, _, _, _, _, _, _} = re
  start

def origin(+re: R.Regex, +xs: List<&2, R.Inst>, cert: TraceOK(Search.program(re), fuel.of(re), Plain.plain(re), xs)) ->
    {Run.origin.of(re) == (Dfa.program(xs), (Dfa.fuel(xs), start.of(re))) : R.Trie<R.Inst> & Nat & Maybe<&2, List<&2, R.Inst>>}:
  R.Regex{+prog, +fuel, _, +start, _, _, _, _, _, _, _, _, _} = re
  (sameProgram, (sameFuel, _)) = cert
  %sameProgram : {Run.origin.of(re) == (_, (Dfa.fuel(xs), start)) : R.Trie<R.Inst> & Nat & Maybe<&2, List<&2, R.Inst>>}
  %sameFuel : {Run.origin.of(re) == (prog, (_, start)) : R.Trie<R.Inst> & Nat & Maybe<&2, List<&2, R.Inst>>}
  {==}

def trace.eq(+r: String, +p: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +plain: Bool,
    +xs: List<&2, R.Inst>, cert: TraceOK(prog, fuel, plain, xs)) ->
    {trace(r, p, Dfa.program(xs), Dfa.fuel(xs), True{}) == trace(r, p, prog, fuel, plain) : Bool}:
  (pw, (fw, ow)) = cert
  %pw : {trace(r, p, _, Dfa.fuel(xs), True{}) == trace(r, p, prog, fuel, plain) : Bool}
  %fw : {trace(r, p, prog, _, True{}) == trace(r, p, prog, fuel, plain) : Bool}
  %ow : {trace(r, p, prog, fuel, _) == trace(r, p, prog, fuel, plain) : Bool}
  {==}

def PackedAt(+r: String, +p: U32, +re: R.Regex, +b: R.Bits) -> Data:
  R.Regex{prog, fuel, _, start, _, _, _, plain, _, _, _, _, _} = re
  {R.bits.is_match(b, start, p, r) == trace(r, p, prog, fuel, plain) : Bool}
def packed.at(+r: String, +p: U32, +re: R.Regex, +pat: String, +b: R.Bits, +xs: List<&2, R.Inst>,
    code: C.Code(C.Context{xs, None{}, None{}}), zero: Target.At(Dfa.size(xs), 0), tags: Search.TagsWith(2n, Dfa.program(xs)),
    +cert: TraceOK(Search.program(re), fuel.of(re), Plain.plain(re), xs),
    eq: {b == Packed.bits(xs) : R.Bits}, +compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>},
    safe: Quiet(U32.is_eq(p, 0), xs)) -> PackedAt(r, p, re, b):
  R.Regex{+prog, +fuel, _, +start, _, _, _, +plain, _, _, _, _, _} = re
  %Equal.sym(R.Bits, b, Packed.bits(xs), eq) : {R.bits.is_match(_, start, p, r) == trace(r, p, prog, fuel, plain) : Bool}
  Equal.trans(Bool, R.bits.is_match(Packed.bits(xs), start, p, r), trace(r, p, Dfa.program(xs), Dfa.fuel(xs), True{}), trace(r, p, prog, fuel, plain),
    fresh(U32.is_eq(p, 0), xs, p, r, start, code, zero, tags, (pat, (re, (compiled, origin(re, xs, cert)))), {==}, safe), trace.eq(r, p, prog, fuel, plain, xs, cert))

def TraceAt(+re: R.Regex, +p: U32, +r: String) -> Bool:
  trace(r, p, Search.program(re), fuel.of(re), Plain.plain(re))

def exec.at(re: R.Regex, +p: U32, +r: String, +s: String) -> Bool:
  R.Regex{prog, fuel, slots, start, lead, _, asc, plain, _, _, _, _, _} = re
  Search.accepted(R.exec.at(p, r, s, True{}, prog, fuel, slots, start, lead, asc, plain))

def vm.at(+pat: String, +re: R.Regex, +p: U32, +r: String, +s: String, +limit: Nat, fit: N.lt(String.length(s), limit), lim: {limit == L.pow2(32n) : Nat},
    bound: N.le(U32.to_nat(p), String.length(s)), +tail: {r == R.str.drop(U32.to_nat(p), s) : String},
    compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, plain: {Plain.plain(re) == True{} : Bool}) ->
    {exec.at(re, p, r, s) == TraceAt(re, p, r) : Bool}:
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  Pike.aligned(re, p, r, s, R.str.drop(U32.to_nat(p), s), tail, Pike.at(pat, re, p, s, limit, fit, lim, bound, compiled, plain))

def Config(+re: R.Regex, +b: R.Bits, +xs: List<&2, R.Inst>) -> Data:
  +Sigma<C.Code(C.Context{xs, None{}, None{}}), _ => +Sigma<Target.At(Dfa.size(xs), 0), _ => +Sigma<Search.TagsWith(2n, Dfa.program(xs)), _ =>
    +Sigma<TraceOK(Search.program(re), fuel.of(re), Plain.plain(re), xs), _ => {b == Packed.bits(xs) : R.Bits}>>>>

def at(+pat: String, +re: R.Regex, +b: R.Bits, +xs: List<&2, R.Inst>, +p: U32, +r: String, +s: String, +limit: Nat, fit: N.lt(String.length(s), limit),
    lim: {limit == L.pow2(32n) : Nat}, bound: N.le(U32.to_nat(p), String.length(s)), tail: {r == R.str.drop(U32.to_nat(p), s) : String},
    +compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, config: Config(re, b, xs), quiet: Quiet(U32.is_eq(p, 0), xs)) ->
    {R.bits.is_match(b, start.of(re), p, r) == exec.at(re, p, r, s) : Bool}:
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  (code, (zero, (tags, ((+pw, (+fw, +ow)), eq)))) = config
  +trace = TraceAt(re, p, r)
  +exec = exec.at(re, p, r, s)
  Equal.trans(Bool, R.bits.is_match(b, start.of(re), p, r), trace, exec, packed.at(r, p, re, pat, b, xs, code, zero, tags, (pw, (fw, ow)), eq, compiled, quiet),
    Equal.sym(Bool, exec, trace, vm.at(pat, re, p, r, s, limit, fit, lim, bound, tail, compiled, ow)))

def exec.need(re: R.Regex, m: Maybe<&2, R.Need>, +s: String) -> Bool:
  R.Regex{prog, fuel, slots, start, lead, _, asc, plain, _, _, _, _, _} = re
  Search.accepted(R.exec.need(m, s, True{}, prog, fuel, slots, start, lead, asc, plain))

def exec.lit(re: R.Regex, found: Bool, +r: String, +s: String) -> Bool:
  R.Regex{prog, fuel, slots, start, lead, _, asc, plain, _, _, _, _, _} = re
  Search.accepted(R.exec.lit(found, r, s, True{}, prog, fuel, slots, start, lead, asc, plain))

def lit.use(+pat: String, +re: R.Regex, +b: R.Bits, +xs: List<&2, R.Inst>, +r: String, +s: String, +limit: Nat,
    fit: N.lt(String.length(s), limit), lim: {limit == L.pow2(32n) : Nat}, aligned: Suffix.Index(s, r),
    compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, config: Config(re, b, xs), silent: {False{} == Idle.hitn(xs) : Bool}) ->
    {R.bits.lit(True{}, r, s, b, start.of(re)) == exec.lit(re, True{}, r, s) : Bool}:
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  (bound, exact) = aligned
  +p = Suffix.index(s, r)
  at(pat, re, b, xs, p, r, s, limit, fit, lim, bound, exact, compiled, config, quiet(U32.is_eq(p, 0), xs, silent))

def lit(found: Bool, +pat: String, +re: R.Regex, +b: R.Bits, +xs: List<&2, R.Inst>, +r: String, +s: String, +limit: Nat, +fit: N.lt(String.length(s), limit),
    +lim: {limit == L.pow2(32n) : Nat}, suffix: Suffix.Suffix(r, s), compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>},
    config: Config(re, b, xs), silent: {False{} == Idle.hitn(xs) : Bool}) ->
    {R.bits.lit(found, r, s, b, start.of(re)) == exec.lit(re, found, r, s) : Bool}:
  match found:
    case False{}:
      R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
      {==}
    case True{}:
      lit.use(pat, re, b, xs, r, s, limit, fit, lim, Suffix.indexed(s, r, limit, fit, lim, suffix), compiled, config, silent)

def NeedQuiet(m: Maybe<&2, R.Need>, +xs: List<&2, R.Inst>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{_}:
      {False{} == Idle.hitn(xs) : Bool}

def need(m: Maybe<&2, R.Need>, +pat: String, +re: R.Regex, +b: R.Bits, +xs: List<&2, R.Inst>, +s: String, +limit: Nat,
    fit: N.lt(String.length(s), limit), lim: {limit == L.pow2(32n) : Nat}, compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>},
    config: Config(re, b, xs), silent: NeedQuiet(m, xs)) ->
    {R.bits.need(m, s, b, start.of(re)) == exec.need(re, m, s) : Bool}:
  match m:
    case None{}:
      R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
      at(pat, re, b, xs, 0, s, s, limit, fit, lim, N.zero_le(String.length(s)), {==}, compiled, config, Unit{})
    case Some{R.Need{+ls, _}}:
      R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
      +r = R.lits.find.start(s, ls)
      lit(Nat.is_ge(String.length(r), 1n), pat, re, b, xs, r, s, limit, fit, lim, Suffix.start(s, ls), compiled, config, silent)

def chosen(m: Maybe<&2, R.Need>, +xs: List<&2, R.Inst>, no: {False{} == Idle.hitn(xs) : Bool}) -> NeedQuiet(m, xs):
  match m:
    case None{}:
      Unit{}
    case Some{_}:
      no

def safe.gate(gate: Bool, +m: Maybe<&2, R.Need>, +b: R.Bits, +xs: List<&2, R.Inst>, code: C.Code(C.Context{xs, None{}, None{}}),
    zero: Target.At(Dfa.size(xs), 0), tags: Search.TagsWith(2n, Dfa.program(xs)), eq: {b == Packed.bits(xs) : R.Bits},
    safe: {(gate && Compiled.hit0(b)) == False{} : Bool}) -> NeedQuiet(R.need.used(m, gate), xs):
  match gate:
    case False{}:
      Unit{}
    case True{}:
      chosen(m, xs, Packed.silent(Idle.hitn(xs), xs, code, zero, tags, {==},
        (%eq : {Compiled.hit0(_) == False{} : Bool}; safe)))

def Agreement(+re: R.Regex, +s: String) -> Type:
  {R.is_match.bits(re, s) == None{} : Maybe<&2, Bool>} |
    {R.is_match.bits(re, s) == Some{R.is_match.vm(re, s)} : Maybe<&2, Bool>}

def use(+re: R.Regex, +pat: String, +s: String, +limit: Nat, fit: N.lt(String.length(s), limit), lim: {limit == L.pow2(32n) : Nat},
    compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, cert: Compiled.Ready(re)) -> Agreement(re, s):
  R.Regex{+prog, +fuel, _, +start, _, +packed, _, +plain, _, _, +m, _, +gate} = re
  match packed:
    case None{}:
      Inl{{==}}
    case Some{+bits}:
      (+xs, (+code, (+zero, (+tags, (pw, (fw, (ow, (+eq, safe)))))))) = cert
      +chosen = R.need.used(m, gate)
      +want = R.bits.need(chosen, s, bits, start)
      +vm = exec.need(re, chosen, s)
      Inr{Equal.cong(Bool, Maybe<&2, Bool>, x => Some{x}, want, vm,
        need(chosen, pat, re, bits, xs, s, limit, fit, lim, compiled, (code, (zero, (tags, ((pw, (fw, ow)), eq)))),
          safe.gate(gate, m, bits, xs, code, zero, tags, eq, safe)))}

def agree(+pat: String, +re: R.Regex, +s: String, +limit: Nat, fit: N.lt(String.length(s), limit), lim: {limit == L.pow2(32n) : Nat},
    +compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}) -> Agreement(re, s):
  use(re, pat, s, limit, fit, lim, compiled, (%compiled : Compiled.Compiled(_); Compiled.compile(pat)))
