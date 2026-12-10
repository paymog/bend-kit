import Base
import ./regex.bend as R
import ./dfa-first-proof.bend as First
import ./dfa-search-proof.bend as Search
import ./utf8-run-proof.bend as Utf8
import ./dfa-skip-proof.bend as Skip
import ./lead-sets-proof.bend as Lead
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as N
import ./dfa-skip-cursor-proof.bend as Shift
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./dfa-cursor-proof.bend as Cursor
import bend-mathlib@0.8.0.0/bool.bend as B
import ./dfa-plain-trace-proof.bend as Replay

# Defer the early return until after the scan so a dead nonempty frontier and
# an empty frontier take the same semantic step.
def plain.best(f: Nat, s: String, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    +pos: U32, caps: List<&2, Maybe<&2, U32>>) ->
    {R.run(1n+f, s, prog, fuel, init, None{}, None{}, None{}, any, pos, R.Vm{Nil{}, Some{caps}}) == Some{caps} : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  match s:
    case SNil{}:
      {==}
    case SCon{_, _}:
      {==}

def plain.step(+f: Nat, +s: String, +x: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +any: Bool, +pos: U32, st: R.Vm) ->
    {R.run(2n+f, SCon{Chr{x}, s}, prog, fuel, init, None{}, None{}, None{}, any, pos, st) ==
      R.run(1n+f, s, prog, fuel, init, None{}, None{}, None{}, any, (pos + 1 : U32),
        R.run.close(First.scan.vm(st, prog, Some{Chr{x}}, any), prog, fuel, init, None{}, (pos + 1 : U32), Some{Chr{x}}, String.get(s, 0n))) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  match st:
    case R.Vm{Nil{}, None{}}:
      +p = (pos + 1 : U32)
      %Equal.sym(U32, (p + 0 : U32), p, Utf8.add.zero(p)) :
        {R.run(1n+f, s, prog, fuel, init, None{}, None{}, None{}, any, _,
          R.run.close(R.Sc{Nil{}, None{}, False{}}, prog, fuel, init, None{}, _, Some{Chr{x}}, String.get(s, 0n))) ==
        R.run(1n+f, s, prog, fuel, init, None{}, None{}, None{}, any, p,
          R.run.close(R.Sc{Nil{}, None{}, False{}}, prog, fuel, init, None{}, p, Some{Chr{x}}, String.get(s, 0n))) : Maybe<&2, List<&2, Maybe<&2, U32>>>}
      {==}
    case R.Vm{Nil{}, Some{+caps}}:
      +p = (pos + 1 : U32)
      +next = String.get(s, 0n)
      +xs = R.close(fuel, prog, p, Some{Chr{x}}, next, R.Cl{Nil{}, R.TTip{}, Nil{}})
      %Equal.sym(List<&2, R.Th>, xs, Nil{}, Search.close.empty(fuel, prog, p, Some{Chr{x}}, next)) :
        {Some{caps} == R.run(1n+f, s, prog, fuel, init, None{}, None{}, None{}, any, p, R.Vm{_, Some{caps}}) : Maybe<&2, List<&2, Maybe<&2, U32>>>}
      Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, R.run(1n+f, s, prog, fuel, init, None{}, None{}, None{}, any, p, R.Vm{Nil{}, Some{caps}}),
        Some{caps}, plain.best(f, s, prog, fuel, init, any, p, caps))
    case R.Vm{Con{_, _}, _}:
      {==}

def seeded(+start: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>,
    +next: Maybe<&2, Char>, +init: List<&2, Maybe<&2, U32>>) -> R.Vm:
  R.run.close(R.Sc{Nil{}, None{}, False{}}, prog, fuel, init, start, pos, prev, next)

def SeedAgrees(+start: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    +any: Bool, +init: List<&2, Maybe<&2, U32>>) -> Data:
  {First.scan.vm(seeded(start, prog, fuel, pos, prev, next, init), prog, next, any) ==
    First.scan.vm(seeded(None{}, prog, fuel, pos, prev, next, init), prog, next, any) : R.Sc}

def scan.close(sc: R.Sc, +start: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    +any: Bool, +init: List<&2, Maybe<&2, U32>>, agree: SeedAgrees(start, prog, fuel, pos, prev, next, any, init)) ->
    {First.scan.vm(R.run.close(sc, prog, fuel, init, start, pos, prev, next), prog, next, any) ==
      First.scan.vm(R.run.close(sc, prog, fuel, init, None{}, pos, prev, next), prog, next, any) : R.Sc}:
  match sc:
    case R.Sc{Nil{}, None{}, _}:
      agree
    case R.Sc{Nil{}, Some{_}, _}:
      {==}
    case R.Sc{Con{_, _}, _, _}:
      {==}

def plain.seed(+s: String, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +any: Bool, +pos: U32, +prev: Maybe<&2, Char>) ->
    Maybe<&2, List<&2, Maybe<&2, U32>>>:
  R.run(1n+String.length(s), s, prog, fuel, init, None{}, None{}, None{}, any, pos, seeded(None{}, prog, fuel, pos, prev, String.get(s, 0n), init))

def plain.seed.dead(+s: String, +x: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +any: Bool, +pos: U32, +prev: Maybe<&2, Char>,
    dead: First.NoScan(prog, fuel, pos, prev, Some{Chr{x}}, any, init)) ->
    {plain.seed(SCon{Chr{x}, s}, prog, fuel, init, any, pos, prev) == plain.seed(s, prog, fuel, init, any, (pos + 1 : U32), Some{Chr{x}}) :
      Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  +p = (pos + 1 : U32)
  +vm = seeded(None{}, prog, fuel, pos, prev, Some{Chr{x}}, init)
  %Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, plain.seed(SCon{Chr{x}, s}, prog, fuel, init, any, pos, prev),
    R.run(1n+String.length(s), s, prog, fuel, init, None{}, None{}, None{}, any, p,
      R.run.close(First.scan.vm(vm, prog, Some{Chr{x}}, any), prog, fuel, init, None{}, p, Some{Chr{x}}, String.get(s, 0n))),
    plain.step(String.length(s), s, x, prog, fuel, init, any, pos, vm)) :
    {_ == plain.seed(s, prog, fuel, init, any, p, Some{Chr{x}}) : Maybe<&2, List<&2, Maybe<&2, U32>>>}
  %Equal.sym(R.Sc, First.scan.vm(vm, prog, Some{Chr{x}}, any), R.Sc{Nil{}, None{}, False{}}, dead) :
    {R.run(1n+String.length(s), s, prog, fuel, init, None{}, None{}, None{}, any, p,
      R.run.close(_, prog, fuel, init, None{}, p, Some{Chr{x}}, String.get(s, 0n))) ==
      plain.seed(s, prog, fuel, init, any, p, Some{Chr{x}}) : Maybe<&2, List<&2, Maybe<&2, U32>>>}
  {==}

type Engine is Data:
  Engine{prog: R.Trie<R.Inst>, fuel: Nat, init: List<&2, Maybe<&2, U32>>, any: Bool}

def plain.at(+s: String, +pos: U32, +q: U32, e: Engine) -> Maybe<&2, List<&2, Maybe<&2, U32>>>:
  Engine{prog, fuel, init, any} = e
  plain.seed(s, prog, fuel, init, any, pos, Some{Chr{q}})

def Dead(+x: U32, +pos: U32, +q: U32, e: Engine) -> Data:
  Engine{prog, fuel, init, any} = e
  First.NoScan(prog, fuel, pos, Some{Chr{q}}, Some{Chr{x}}, any, init)

def Guard(hit: Bool, +x: U32, +pos: U32, +q: U32, +e: Engine) -> Data:
  match hit:
    case True{}:
      Unit
    case False{}:
      Dead(x, pos, q, e)

def SafeScan(s: String, +m: R.Asc, +sets: List<&2, R.Inst>, +pos: U32, +q: U32, +e: Engine) -> Data:
  match s:
    case SNil{}:
      Unit
    case SCon{Chr{+x}, t}:
      +Sigma<Guard(R.lead.has(x, m, sets), x, pos, q, e), _ => SafeScan(t, m, sets, (pos + 1 : U32), x, e)>

def Passage(+pass: R.Pass, +s: String, +n: U32, +pos: U32, +q: U32, +e: Engine) -> Data:
  +Sigma<Nat, k => +Sigma<N.le(k, String.length(s)), _ =>
  +Sigma<{R.Pass.n(pass) == Packed.advance(k, n) : U32}, _ =>
  +Sigma<{R.Pass.prev(pass) == Skip.last(k, s, q) : U32}, _ =>
    {plain.at(s, pos, q, e) == plain.at(R.str.drop(k, s), Packed.advance(k, pos), Skip.last(k, s, q), e) :
      Maybe<&2, List<&2, Maybe<&2, U32>>>}>>>>

def stay(+s: String, +n: U32, +pos: U32, +q: U32, +e: Engine) -> Passage(R.Pass{n, q}, s, n, pos, q, e):
  (0n, (N.zero_le(String.length(s)), ({==}, ({==}, {==}))))

def pass.nil(hit: Bool, +m: R.Asc, +sets: List<&2, R.Inst>, +n: U32, +pos: U32, +q: U32, +e: Engine) ->
    Passage(R.skip.str(SNil{}, hit, m, sets, n, q), SNil{}, n, pos, q, e):
  match hit:
    case True{}:
      stay(SNil{}, n, pos, q, e)
    case False{}:
      stay(SNil{}, n, pos, q, e)

def pass.dead(+s: String, +x: U32, +pos: U32, +q: U32, +e: Engine, d: Dead(x, pos, q, e)) ->
    {plain.at(SCon{Chr{x}, s}, pos, q, e) == plain.at(s, (pos + 1 : U32), x, e) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  Engine{prog, fuel, init, any} = e
  plain.seed.dead(s, x, prog, fuel, init, any, pos, Some{Chr{q}}, d)

def pass.cons(+pass: R.Pass, +s: String, +x: U32, +n: U32, +pos: U32, +q: U32, +e: Engine, dead: Dead(x, pos, q, e),
    rest: Passage(pass, s, (n + 1 : U32), (pos + 1 : U32), x, e)) ->
    Passage(pass, SCon{Chr{x}, s}, n, pos, q, e):
  (+k, (bound, (count, (last, agree)))) = rest
  +mid = plain.at(s, (pos + 1 : U32), x, e)
  +dst = plain.at(R.str.drop(k, s), Packed.advance(k, (pos + 1 : U32)), Skip.last(k, s, x), e)
  (1n+k, (bound, (count, (last, Equal.trans(Maybe<&2, List<&2, Maybe<&2, U32>>>, plain.at(SCon{Chr{x}, s}, pos, q, e), mid, dst,
    pass.dead(s, x, pos, q, e, dead), agree)))))

def pass.str(+s: String, hit: Bool, +m: R.Asc, +sets: List<&2, R.Inst>, +n: U32, +pos: U32, +q: U32, +e: Engine,
    now: {R.head.in(s, m, sets) == hit : Bool}, safe: SafeScan(s, m, sets, pos, q, e)) ->
    Passage(R.skip.str(s, hit, m, sets, n, q), s, n, pos, q, e):
  match s:
    case SNil{}:
      pass.nil(hit, m, sets, n, pos, q, e)
    case SCon{Chr{+x}, +t}:
      match hit:
        case True{}:
          stay(SCon{Chr{x}, t}, n, pos, q, e)
        case False{}:
          (head, tail) = safe
          +h = R.head.in(t, m, sets)
          +n2 = (n + 1 : U32)
          dead : Dead(x, pos, q, e) = (%now : Guard(_, x, pos, q, e); head)
          pass.cons(R.skip.str(t, h, m, sets, n2, x), t, x, n, pos, q, e, dead,
            pass.str(t, h, m, sets, n2, (pos + 1 : U32), x, e, {==}, tail))

def SafeLead(lead: Maybe<&2, List<&2, R.Inst>>, asc: Maybe<&2, R.Asc>, +s: String, +pos: U32, +q: U32, +e: Engine) -> Data:
  match lead asc:
    case Some{sets} Some{m}:
      SafeScan(s, m, sets, pos, q, e)
    case _ _:
      Unit

def pass.lead(lead: Maybe<&2, List<&2, R.Inst>>, asc: Maybe<&2, R.Asc>, +s: String, +pos: U32, +q: U32, +e: Engine,
    safe: SafeLead(lead, asc, s, pos, q, e)) -> Passage(R.skip.lead(lead, asc, s, Chr{q}), s, 0, pos, q, e):
  match lead asc:
    case Some{+sets} Some{+m}:
      pass.str(s, R.head.in(s, m, sets), m, sets, 0, pos, q, e, {==}, safe)
    case None{} _:
      stay(s, 0, pos, q, e)
    case Some{_} None{}:
      stay(s, 0, pos, q, e)

def lead.guard(flag: Bool, +x: U32, +sets: List<&2, R.Inst>, +pos: U32, +q: U32,
    exact: {R.lead.has(x, R.sets.asc(sets, R.Asc{0, 0, 0, 0}), sets) == flag : Bool},
    +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    cover: First.RootCover(Some{sets}, prog, Some{Chr{x}})) -> Guard(flag, x, pos, q, Engine{prog, fuel, init, any}):
  match flag:
    case True{}:
      Unit{}
    case False{}:
      +test = R.lead.has(x, R.sets.asc(sets, R.Asc{0, 0, 0, 0}), sets)
      miss = Equal.trans(Bool, R.starts(sets, x), test, False{},
        Equal.sym(Bool, test, R.starts(sets, x), Lead.membership(x, sets)), exact)
      First.scan.from(prog, fuel, pos, Some{Chr{q}}, Some{Chr{x}}, any, init, cover(miss))

def lead.prepend(lead: Maybe<&2, List<&2, R.Inst>>, +s: String, +x: U32, +pos: U32, +q: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    cover: First.RootCover(lead, prog, Some{Chr{x}}), tail: SafeLead(lead, R.asc(lead), s, (pos + 1 : U32), x, Engine{prog, fuel, init, any})) ->
    SafeLead(lead, R.asc(lead), SCon{Chr{x}, s}, pos, q, Engine{prog, fuel, init, any}):
  match lead:
    case None{}:
      Unit{}
    case Some{+sets}:
      +m = R.sets.asc(sets, R.Asc{0, 0, 0, 0})
      (lead.guard(R.lead.has(x, m, sets), x, sets, pos, q, {==}, prog, fuel, init, any, cover), tail)

def Built(re: R.Regex, +s: String, +pos: U32, +q: U32, +init: List<&2, Maybe<&2, U32>>, +any: Bool) -> Data:
  R.Regex{prog, fuel, _, _, +lead, _, _, _, _, _, _, _, _} = re
  SafeLead(lead, R.asc(lead), s, pos, q, Engine{prog, fuel, init, any})

def lead.empty(re: R.Regex, +pos: U32, +q: U32, +init: List<&2, Maybe<&2, U32>>, +any: Bool) -> Built(re, SNil{}, pos, q, init, any):
  R.Regex{_, _, _, _, lead, _, _, _, _, _, _, _, _} = re
  match lead:
    case None{}:
      Unit{}
    case Some{_}:
      Unit{}

def lead.extend(re: R.Regex, +s: String, +x: U32, +pos: U32, +q: U32, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    cover: First.Covered(Some{re}, False{}, Some{Chr{x}}), rest: Built(re, s, (pos + 1 : U32), x, init, any)) ->
    Built(re, SCon{Chr{x}, s}, pos, q, init, any):
  R.Regex{prog, fuel, _, _, lead, _, _, _, _, _, _, _, _} = re
  lead.prepend(lead, s, x, pos, q, prog, fuel, init, any, cover, rest)

def lead.build(s: String, +node: R.Node, +groups: U32, +pos: U32, +q: U32, +init: List<&2, Maybe<&2, U32>>, +any: Bool) ->
    Built(R.build(node, groups), s, pos, q, init, any):
  match s:
    case SNil{}:
      lead.empty(R.build(node, groups), pos, q, init, any)
    case SCon{Chr{+x}, +t}:
      lead.extend(R.build(node, groups), t, x, pos, q, init, any, First.build.cover(False{}, node, groups, Some{Chr{x}}),
        lead.build(t, node, groups, (pos + 1 : U32), x, init, any))

def Compiled(re: Maybe<&2, R.Regex>, +s: String, +pos: U32, +q: U32, +init: List<&2, Maybe<&2, U32>>, +any: Bool) -> Data:
  match re:
    case None{}:
      Unit
    case Some{R.Regex{prog, fuel, _, _, lead, _, asc, _, _, _, _, _, _}}:
      SafeLead(lead, asc, s, pos, q, Engine{prog, fuel, init, any})

def compile.fin(st: R.Ps, +s: String, +pos: U32, +q: U32, +init: List<&2, Maybe<&2, U32>>, +any: Bool) ->
    Compiled(R.compile.fin(st), s, pos, q, init, any):
  match st:
    case R.PsFail{}:
      Unit{}
    case R.Ps{n, _, stack, alts, cur}:
      match stack:
        case Nil{}:
          lead.build(s, R.alt.go(alts, R.seq(cur)), n, pos, q, init, any)
        case Con{_, _}:
          Unit{}

def compile.parse(ts: Maybe<&2, List<&2, R.Tok>>, +s: String, +pos: U32, +q: U32, +init: List<&2, Maybe<&2, U32>>, +any: Bool) ->
    Compiled(R.compile.parse(ts), s, pos, q, init, any):
  match ts:
    case None{}:
      Unit{}
    case Some{toks}:
      compile.fin(R.parse(toks, R.Ps{1, False{}, Nil{}, Nil{}, Nil{}}), s, pos, q, init, any)

def compile.lead(pat: String, +s: String, +pos: U32, +q: U32, +init: List<&2, Maybe<&2, U32>>, +any: Bool) ->
    Compiled(R.compile(pat), s, pos, q, init, any):
  compile.parse(R.lex.tokens(pat), s, pos, q, init, any)

def Passed(+pass: R.Pass, +s: String, +pos: U32, +q: U32, +e: Engine) -> Data:
  +n = R.Pass.n(pass)
  {plain.at(s, pos, q, e) == plain.at(R.str.drop(U32.to_nat(n), s), (pos + n : U32), R.Pass.prev(pass), e) :
    Maybe<&2, List<&2, Maybe<&2, U32>>>}

def passed(+pass: R.Pass, +s: String, +pos: U32, +q: U32, +e: Engine, +limit: Nat, +le: N.le(limit, L.pow2(32n)),
    +fit: N.lt(Nat.add(String.length(s), U32.to_nat(pos)), limit), proof: Passage(pass, s, 0, pos, q, e)) ->
    Passed(pass, s, pos, q, e):
  (+k, (+bound, (count, (last, answer)))) = proof
  +n = R.Pass.n(pass)
  +p = U32.to_nat(pos)
  +len = String.length(s)
  +exact = Shift.count.exact(pos, n, k, len, limit, le, fit, bound, count)
  +word = Shift.word.advance(pos, n, k, len, limit, le, fit, bound, exact)
  +fits = N.lt_of_le_of_lt(Nat.add(k, p), Nat.add(len, p), limit, N.add_le_add_right(k, len, p, bound), fit)
  +step = Packed.advance_equal((pos + n : U32), pos, k, limit,
    Equal.trans(Nat, U32.to_nat((pos + n : U32)), Nat.add(p, k), Nat.add(k, p), word, N.add_comm(p, k)), fits, le)
  %Equal.sym(Nat, U32.to_nat(n), k, exact) :
    {plain.at(s, pos, q, e) == plain.at(R.str.drop(_, s), (pos + n : U32), R.Pass.prev(pass), e) : Maybe<&2, List<&2, Maybe<&2, U32>>>}
  %Equal.sym(U32, (pos + n : U32), Packed.advance(k, pos), step) :
    {plain.at(s, pos, q, e) == plain.at(R.str.drop(k, s), _, R.Pass.prev(pass), e) : Maybe<&2, List<&2, Maybe<&2, U32>>>}
  %Equal.sym(U32, R.Pass.prev(pass), Skip.last(k, s, q), last) :
    {plain.at(s, pos, q, e) == plain.at(R.str.drop(k, s), Packed.advance(k, pos), _, e) : Maybe<&2, List<&2, Maybe<&2, U32>>>}
  answer

def drop.bound(k: Nat, +s: String) -> N.le(String.length(R.str.drop(k, s)), String.length(s)):
  match k:
    case 0n:
      N.le_refl(String.length(s))
    case 1n+ +j:
      match s:
        case SNil{}:
          {==}
        case SCon{_, +t}:
          N.le_trans(String.length(R.str.drop(j, t)), String.length(t), 1n+String.length(t),
            drop.bound(j, t), N.le_of_lt(String.length(t), 1n+String.length(t), N.lt_succ_self(String.length(t))))

def pass.fit(+pass: R.Pass, +s: String, +p: U32, +q: U32, +e: Engine, +limit: Nat, +le: N.le(limit, L.pow2(32n)),
    +fit: N.lt(Nat.add(String.length(s), U32.to_nat(p)), limit), proof: Passage(pass, s, 0, p, q, e)) ->
    N.lt(Nat.add(String.length(R.str.drop(U32.to_nat(R.Pass.n(pass)), s)), U32.to_nat((p + R.Pass.n(pass) : U32))), limit):
  (+k, (+bound, (count, _))) = proof
  +n = R.Pass.n(pass)
  +i = U32.to_nat(p)
  +exact = Shift.count.exact(p, n, k, String.length(s), limit, le, fit, bound, count)
  +word = Shift.word.advance(p, n, k, String.length(s), limit, le, fit, bound, exact)
  %Equal.sym(Nat, U32.to_nat((p + n : U32)), Nat.add(i, k), word) :
    N.lt(Nat.add(String.length(R.str.drop(U32.to_nat(n), s)), _), limit)
  %Equal.sym(Nat, U32.to_nat(n), k, exact) : N.lt(Nat.add(String.length(R.str.drop(_, s)), Nat.add(i, k)), limit)
  +len = String.length(R.str.drop(k, s))
  %Equal.sym(Nat, Nat.add(i, k), Nat.add(k, i), N.add_comm(i, k)) : N.lt(Nat.add(len, _), limit)
  %N.add_assoc(len, k, i) : N.lt(_, limit)
  %Equal.sym(Nat, Nat.add(len, k), String.length(s), Shift.drop.length(k, s, bound)) : N.lt(Nat.add(_, i), limit)
  fit

type Runner is Data:
  Runner{engine: Engine, start: Maybe<&2, List<&2, R.Inst>>, lead: Maybe<&2, List<&2, R.Inst>>, asc: Maybe<&2, R.Asc>}

def runner(re: R.Regex, +init: List<&2, Maybe<&2, U32>>, +any: Bool) -> Runner:
  R.Regex{prog, fuel, _, start, lead, _, asc, _, _, _, _, _, _} = re
  Runner{Engine{prog, fuel, init, any}, start, lead, asc}

def observed(st: R.Vm, r: Runner, c: Maybe<&2, Char>) -> R.Sc:
  Runner{Engine{prog, _, _, any}, _, _, _} = r
  First.scan.vm(st, prog, c, any)

def opt(+f: Nat, +s: String, r: Runner, +p: U32, st: R.Vm) -> Maybe<&2, List<&2, Maybe<&2, U32>>>:
  Runner{Engine{prog, fuel, init, any}, start, lead, asc} = r
  R.run(f, s, prog, fuel, init, start, lead, asc, any, p, st)

def ref(+s: String, r: Runner, +p: U32, st: R.Vm) -> Maybe<&2, List<&2, Maybe<&2, U32>>>:
  Runner{Engine{prog, fuel, init, any}, _, _, _} = r
  R.run(1n+String.length(s), s, prog, fuel, init, None{}, None{}, None{}, any, p, st)

def SeedOK(r: Runner, +p: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) -> Data:
  Runner{Engine{prog, fuel, init, any}, start, _, _} = r
  SeedAgrees(start, prog, fuel, p, prev, next, any, init)

def seed.ok(re: R.Regex, +p: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    safety: First.StartScan(Some{re}, p, prev, next, any, init)) -> SeedOK(runner(re, init, any), p, prev, next):
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  safety

def seed.for(+pat: String, +re: R.Regex, +p: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    proved: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}) -> SeedOK(runner(re, init, any), p, prev, next):
  seed.ok(re, p, prev, next, init, any, (%proved : First.StartScan(_, p, prev, next, any, init); First.compile.seed(pat, p, prev, next, any, init)))

def LeadOK(r: Runner, +s: String, +p: U32, +q: U32) -> Data:
  Runner{e, _, lead, asc} = r
  SafeLead(lead, asc, s, p, q, e)

def lead.ok(re: R.Regex, +s: String, +p: U32, +q: U32, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    safety: Compiled(Some{re}, s, p, q, init, any)) -> LeadOK(runner(re, init, any), s, p, q):
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  safety

def lead.for(+pat: String, +re: R.Regex, +s: String, +p: U32, +q: U32, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    proved: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}) -> LeadOK(runner(re, init, any), s, p, q):
  lead.ok(re, s, p, q, init, any, (%proved : Compiled(_, s, p, q, init, any); compile.lead(pat, s, p, q, init, any)))

def Goal(+f: Nat, +r: Runner, +limit: Nat) -> Type:
  @+s:String -> @+p:U32 -> @+a:R.Vm -> @+b:R.Vm -> N.le(1n+String.length(s), f) ->
    N.lt(Nat.add(String.length(s), U32.to_nat(p)), limit) ->
    {observed(a, r, String.get(s, 0n)) == observed(b, r, String.get(s, 0n)) : R.Sc} ->
    {opt(f, s, r, p, a) == ref(s, r, p, b) : Maybe<&2, List<&2, Maybe<&2, U32>>>}

def next.vm(start: Maybe<&2, List<&2, R.Inst>>, sc: R.Sc, e: Engine, +p: U32, +x: U32, +s: String) -> R.Vm:
  Engine{prog, fuel, init, _} = e
  R.run.close(sc, prog, fuel, init, start, p, Some{Chr{x}}, String.get(s, 0n))

def ref.next(+s: String, +x: U32, +e: Engine, +start: Maybe<&2, List<&2, R.Inst>>, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +p: U32, +b: R.Vm,
    +sc: R.Sc, eq: {sc == observed(b, Runner{e, start, lead, asc}, Some{Chr{x}}) : R.Sc}) ->
    {ref(SCon{Chr{x}, s}, Runner{e, start, lead, asc}, p, b) ==
      ref(s, Runner{e, start, lead, asc}, (p + 1 : U32), next.vm(None{}, sc, e, (p + 1 : U32), x, s)) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  Engine{+prog, +fuel, +init, +any} = e
  +p2 = (p + 1 : U32)
  %Equal.sym(R.Sc, sc, First.scan.vm(b, prog, Some{Chr{x}}, any), eq) :
    {R.run(2n+String.length(s), SCon{Chr{x}, s}, prog, fuel, init, None{}, None{}, None{}, any, p, b) ==
      R.run(1n+String.length(s), s, prog, fuel, init, None{}, None{}, None{}, any, p2,
        R.run.close(_, prog, fuel, init, None{}, p2, Some{Chr{x}}, String.get(s, 0n))) : Maybe<&2, List<&2, Maybe<&2, U32>>>}
  plain.step(String.length(s), s, x, prog, fuel, init, any, p, b)

def ref.saved(+s: String, +x: U32, +e: Engine, +start: Maybe<&2, List<&2, R.Inst>>, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +p: U32, +b: R.Vm,
    +caps: List<&2, Maybe<&2, U32>>, eq: {R.Sc{Nil{}, Some{caps}, False{}} == observed(b, Runner{e, start, lead, asc}, Some{Chr{x}}) : R.Sc}) ->
    {Some{caps} == ref(SCon{Chr{x}, s}, Runner{e, start, lead, asc}, p, b) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  Engine{+prog, +fuel, +init, +any} = e
  +p2 = (p + 1 : U32)
  +sc : R.Sc = R.Sc{Nil{}, Some{caps}, False{}}
  +r : Runner = Runner{e, start, lead, asc}
  +orig = ref(SCon{Chr{x}, s}, r, p, b)
  +next = ref(s, r, p2, next.vm(None{}, sc, e, p2, x, s))
  %Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, orig, next, ref.next(s, x, e, start, lead, asc, p, b, sc, eq)) :
    {Some{caps} == _ : Maybe<&2, List<&2, Maybe<&2, U32>>>}
  +c = String.get(s, 0n)
  %Equal.sym(List<&2, R.Th>, R.close(fuel, prog, p2, Some{Chr{x}}, c, R.Cl{Nil{}, R.TTip{}, Nil{}}), Nil{}, Search.close.empty(fuel, prog, p2, Some{Chr{x}}, c)) :
    {Some{caps} == R.run(1n+String.length(s), s, prog, fuel, init, None{}, None{}, None{}, any, p2, R.Vm{_, Some{caps}}) :
      Maybe<&2, List<&2, Maybe<&2, U32>>>}
  Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, ref(s, r, p2, R.Vm{Nil{}, Some{caps}}), Some{caps},
    plain.best(String.length(s), s, prog, fuel, init, any, p2, caps))

def idle.next.opt(+f: Nat, +s: String, +p: U32, +x: U32, r: Runner) -> Maybe<&2, List<&2, Maybe<&2, U32>>>:
  Runner{Engine{+prog, +fuel, +init, any}, +start, +lead, +asc} = r
  +pass = R.skip.lead(lead, asc, s, Chr{x})
  +tail = R.str.drop(U32.to_nat(R.Pass.n(pass)), s)
  +p2 = (p + R.Pass.n(pass) : U32)
  +before : Maybe<&2, Char> = Some{Chr{R.Pass.prev(pass)}}
  R.run(f, tail, prog, fuel, init, start, lead, asc, any, p2, seeded(start, prog, fuel, p2, before, String.get(tail, 0n), init))

def idle.next(+f: Nat, +s: String, +p: U32, +x: U32, +e: Engine, +start: Maybe<&2, List<&2, R.Inst>>,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +limit: Nat, +le: N.le(limit, L.pow2(32n)),
    below: Goal(f, Runner{e, start, lead, asc}, limit),
    safe: SafeLead(lead, asc, s, p, x, e), enough: N.le(1n+String.length(s), f), +fit: N.lt(Nat.add(String.length(s), U32.to_nat(p)), limit),
    seed: @pos:U32 -> @prev:Maybe<&2, Char> -> @next:Maybe<&2, Char> -> SeedOK(Runner{e, start, lead, asc}, pos, prev, next)) ->
    {idle.next.opt(f, s, p, x, Runner{e, start, lead, asc}) == plain.at(s, p, x, e) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  Engine{+prog, +fuel, +init, +any} = e
  +pass = R.skip.lead(lead, asc, s, Chr{x})
  +n = R.Pass.n(pass)
  +tail = R.str.drop(U32.to_nat(n), s)
  +p2 = (p + n : U32)
  +prev : Maybe<&2, Char> = Some{Chr{R.Pass.prev(pass)}}
  +c = String.get(tail, 0n)
  +cert = pass.lead(lead, asc, s, p, x, e, safe)
  %Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, plain.at(s, p, x, e), plain.at(tail, p2, R.Pass.prev(pass), e),
    passed(pass, s, p, x, e, limit, le, fit, cert)) :
    {idle.next.opt(f, s, p, x, Runner{e, start, lead, asc}) == _ : Maybe<&2, List<&2, Maybe<&2, U32>>>}
  +smaller = N.succ_le_succ(String.length(tail), String.length(s), drop.bound(U32.to_nat(n), s))
  below(tail, p2, seeded(start, prog, fuel, p2, prev, c, init), seeded(None{}, prog, fuel, p2, prev, c, init),
    N.le_trans(1n+String.length(tail), 1n+String.length(s), f, smaller, enough), pass.fit(pass, s, p, x, e, limit, le, fit, cert), seed(p2, prev, c))

def eof(+f: Nat, r: Runner, +p: U32, a: R.Vm, b: R.Vm, eq: {observed(a, r, None{}) == observed(b, r, None{}) : R.Sc}) ->
    {opt(1n+f, SNil{}, r, p, a) == ref(SNil{}, r, p, b) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  Runner{Engine{+prog, _, _, +any}, _, _, _} = r
  R.Vm{+at, +am} = a
  R.Vm{+bt, +bm} = b
  Equal.cong(R.Sc, Maybe<&2, List<&2, Maybe<&2, U32>>>, R.run.end,
    R.scan(at, prog, None{}, any, R.Sc{Nil{}, am, False{}}), R.scan(bt, prog, None{}, any, R.Sc{Nil{}, bm, False{}}), eq)

def round(+f: Nat, +s: String, +x: U32, +p: U32, +r: Runner, +limit: Nat, +le: N.le(limit, L.pow2(32n)), a: R.Vm, +b: R.Vm,
    below: Goal(f, r, limit), enough: N.le(1n+String.length(s), f), fit: N.lt(1n+Nat.add(String.length(s), U32.to_nat(p)), limit),
    eq: {observed(a, r, Some{Chr{x}}) == observed(b, r, Some{Chr{x}}) : R.Sc},
    seed: @pos:U32 -> @prev:Maybe<&2, Char> -> @next:Maybe<&2, Char> -> SeedOK(r, pos, prev, next),
    safe: LeadOK(r, s, (p + 1 : U32), x)) ->
    {opt(1n+f, SCon{Chr{x}, s}, r, p, a) == ref(SCon{Chr{x}, s}, r, p, b) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  Runner{+e, +start, +lead, +asc} = r
  Engine{+prog, +fuel, +init, +any} = e
  match a:
    case R.Vm{Nil{}, Some{caps}}:
      ref.saved(s, x, e, start, lead, asc, p, b, caps, eq)
    case R.Vm{Nil{}, None{}}:
      +p2 = (p + 1 : U32)
      +old = ref(SCon{Chr{x}, s}, Runner{e, start, lead, asc}, p, b)
      +plain = plain.at(s, p2, x, e)
      %Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, old, plain, ref.next(s, x, e, start, lead, asc, p, b, R.Sc{Nil{}, None{}, False{}}, eq)) :
        {idle.next.opt(f, s, p2, x, Runner{e, start, lead, asc}) == _ : Maybe<&2, List<&2, Maybe<&2, U32>>>}
      idle.next(f, s, p2, x, e, start, lead, asc, limit, le, below, safe, enough, Cursor.tail.fit(p, s, limit, le, fit), seed)
    case R.Vm{Con{+h, +t}, +best}:
      +p2 = (p + 1 : U32)
      +c = String.get(s, 0n)
      +sc = First.scan.vm(R.Vm{Con{h, t}, best}, prog, Some{Chr{x}}, any)
      +old = ref(SCon{Chr{x}, s}, Runner{e, start, lead, asc}, p, b)
      +next = ref(s, Runner{e, start, lead, asc}, p2, next.vm(None{}, sc, e, p2, x, s))
      %Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, old, next, ref.next(s, x, e, start, lead, asc, p, b, sc, eq)) :
        {opt(f, s, Runner{e, start, lead, asc}, p2, next.vm(start, sc, e, p2, x, s)) == _ : Maybe<&2, List<&2, Maybe<&2, U32>>>}
      below(s, p2, next.vm(start, sc, e, p2, x, s), next.vm(None{}, sc, e, p2, x, s), enough,
        Cursor.tail.fit(p, s, limit, le, fit), scan.close(sc, start, prog, fuel, p2, Some{Chr{x}}, c, any, init, seed(p2, Some{Chr{x}}, c)))

def step(+f: Nat, +r: Runner, +limit: Nat, le: N.le(limit, L.pow2(32n)), below: Goal(f, r, limit),
    seed: @pos:U32 -> @prev:Maybe<&2, Char> -> @next:Maybe<&2, Char> -> SeedOK(r, pos, prev, next),
    lead: @s:String -> @p:U32 -> @q:U32 -> LeadOK(r, s, p, q),
    +s: String, +p: U32, +a: R.Vm, +b: R.Vm, enough: N.le(1n+String.length(s), 1n+f), fit: N.lt(Nat.add(String.length(s), U32.to_nat(p)), limit),
    eq: {observed(a, r, String.get(s, 0n)) == observed(b, r, String.get(s, 0n)) : R.Sc}) ->
    {opt(1n+f, s, r, p, a) == ref(s, r, p, b) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  match s:
    case SNil{}:
      eof(f, r, p, a, b, eq)
    case SCon{Chr{+x}, +t}:
      round(f, t, x, p, r, limit, le, a, b, below, enough, fit, eq, seed, lead(t, (p + 1 : U32), x))

def loop(+f: Nat, +pat: String, +re: R.Regex, +init: List<&2, Maybe<&2, U32>>, +any: Bool, +limit: Nat,
    +le: N.le(limit, L.pow2(32n)), +proved: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}) -> Goal(f, runner(re, init, any), limit):
  match f:
    case 0n:
      +s => +p => +a => +b => enough => fit => eq =>
        Empty.absurd({opt(0n, s, runner(re, init, any), p, a) == ref(s, runner(re, init, any), p, b) :
          Maybe<&2, List<&2, Maybe<&2, U32>>>}, B.false_ne_true()(enough))
    case 1n+g:
      step(g, runner(re, init, any), limit, le, loop(g, pat, re, init, any, limit, le, proved),
        p => prev => next => seed.for(pat, re, p, prev, next, init, any, proved),
        s => p => q => lead.for(pat, re, s, p, q, init, any, proved))

def exec.fuel(+s: String, +p: U32, fit: N.lt(String.length(s), L.pow2(32n)), bound: N.le(U32.to_nat(p), String.length(s))) ->
    {Nat.add(U32.to_nat((U32.from_nat(String.length(s)) - p : U32)), 1n) == 1n+String.length(R.str.drop(U32.to_nat(p), s)) : Nat}:
  +len = String.length(R.str.drop(U32.to_nat(p), s))
  %Equal.sym(Nat, U32.to_nat((U32.from_nat(String.length(s)) - p : U32)), len, Replay.replay.length(s, p, fit, bound)) :
    {Nat.add(_, 1n) == 1n+len : Nat}
  %Equal.sym(Nat, Nat.add(len, 1n), 1n+Nat.add(len, 0n), N.add_succ(len, 0n)) : {_ == 1n+len : Nat}
  %Equal.sym(Nat, Nat.add(len, 0n), len, N.add_zero(len)) : {1n+_ == 1n+len : Nat}
  {==}

def Exec(re: R.Regex, +s: String, +p: U32, +init: List<&2, Maybe<&2, U32>>, +any: Bool) -> Data:
  R.Regex{+prog, +fuel, _, start, lead, _, asc, _, _, _, _, _, _} = re
  +len = U32.from_nat(String.length(s))
  {R.exec.pike(s, p, len, prog, fuel, init, start, lead, asc, any) == R.exec.pike(s, p, len, prog, fuel, init, None{}, None{}, None{}, any) :
    Maybe<&2, List<&2, Maybe<&2, U32>>>}

def exec.with(+pat: String, +re: R.Regex, +s: String, +p: U32, +init: List<&2, Maybe<&2, U32>>, +any: Bool, +limit: Nat,
    le: N.le(limit, L.pow2(32n)), fit: N.lt(String.length(s), limit), bound: N.le(U32.to_nat(p), String.length(s)),
    +proved: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>},
    fuel.eq: {Nat.add(U32.to_nat((U32.from_nat(String.length(s)) - p : U32)), 1n) == 1n+String.length(R.str.drop(U32.to_nat(p), s)) : Nat}) ->
    Exec(re, s, p, init, any):
  R.Regex{+prog, +fuel, _, +start, +lead, _, +asc, _, _, _, _, _, _} = re
  +tail = R.str.drop(U32.to_nat(p), s)
  +prev = R.str.prev.if(U32.is_eq(p, 0), p, s)
  +next = String.get(tail, 0n)
  +native = Nat.add(U32.to_nat((U32.from_nat(String.length(s)) - p : U32)), 1n)
  +wanted : Nat = 1n+String.length(tail)
  +machine = runner(re, init, any)
  +a = seeded(start, prog, fuel, p, prev, next, init)
  +b = seeded(None{}, prog, fuel, p, prev, next, init)
  +size : N.lt(Nat.add(String.length(tail), U32.to_nat(p)), limit) = (
    %Equal.sym(Nat, Nat.add(String.length(tail), U32.to_nat(p)), String.length(s), Shift.drop.length(U32.to_nat(p), s, bound)) :
      N.lt(_, limit)
    fit)
  %Equal.sym(Nat, native, wanted, fuel.eq) :
    {opt(_, tail, machine, p, a) == R.run(_, tail, prog, fuel, init, None{}, None{}, None{}, any, p, b) :
      Maybe<&2, List<&2, Maybe<&2, U32>>>}
  loop(wanted, pat, re, init, any, limit, le, proved, tail, p, a, b,
    N.le_refl(wanted), size, seed.for(pat, re, p, prev, next, init, any, proved))

# Both idle-skip mechanisms preserve the shipped Pike search, even when the
# caller asks for captures and restarts at a nonzero position.
def exec(+pat: String, +re: R.Regex, +s: String, +p: U32, +init: List<&2, Maybe<&2, U32>>, +any: Bool, +limit: Nat,
    +lim: {limit == L.pow2(32n) : Nat}, +fit: N.lt(String.length(s), limit), +bound: N.le(U32.to_nat(p), String.length(s)),
    proved: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}) -> Exec(re, s, p, init, any):
  le : N.le(limit, L.pow2(32n)) = (%lim : N.le(limit, _); N.le_refl(limit))
  exec.with(pat, re, s, p, init, any, limit, le, fit, bound, proved,
    exec.fuel(s, p, (%lim : N.lt(String.length(s), _); fit), bound))
