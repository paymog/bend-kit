import Base
import ./regex.bend as R
import ./pike-source-proof.bend as Origin
import ./pike-compiled-entry-proof.bend as Entry
import ./pike-ast-invert-proof.bend as Invert
import ./pike-skip-proof.bend as Pike
import ./pike-literal-witness-proof.bend as Literal
import ./pike-required-witness-proof.bend as Required
import ./literal-derivation-proof.bend as Mode
import ./capture-str-restart-proof.bend as Restart
import ./capture-dfa-advance-proof.bend as A
import ./capture-loop-compiled-proof.bend as Loop
import ./byte-reverse-compile-proof.bend as Parse
import ./dfa-plain-trace-proof.bend as Plain
import ./emit-width-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N

def size(+n: R.Node, +groups: U32, +limit: Nat, fit: N.le(Loop.cfuel(R.build(n, groups)), limit)) ->
    N.le(W.length(Plain.insts(n)), limit):
  +k = W.length(Plain.insts(n))
  +ops = Nat.mul(3n, k)
  +fuel = Nat.add(ops, 2n)
  +room = N.le_trans(k, ops, fuel, N.le_add_right(k, Nat.mul(2n, k)), N.le_add_right(ops, 2n))
  N.le_trans(k, fuel, limit, room, fit)

def finish(+re: R.Regex, +s: String) -> A.Answer():
  Restart.finish(s, 0, Restart.engine(re), Restart.init(re))

def seed.same(+prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +s: String, +wb: Bool) ->
    {A.answer(A.Engine{prog, fuel, wb, init}, A.At{s, 0, None{}, Nil{}}) == Pike.plain.seed(s, prog, fuel, init, False{}, 0, None{}) : A.Answer()}:
  +next = String.get(s, 0n)
  +runner : Pike.Runner = Pike.Runner{Pike.Engine{prog, fuel, init, False{}}, None{}, None{}, None{}}
  %A.close.next(Nil{}, prog, fuel, init, 0, None{}, next) :
    {Pike.ref(s, runner, 0, _) == Pike.plain.seed(s, prog, fuel, init, False{}, 0, None{}) : A.Answer()}
  {==}

def seed(re: R.Regex, +s: String) -> A.Answer():
  R.Regex{prog, fuel, +slots, _, _, _, _, _, _, _, _, _, _} = re
  Pike.plain.seed(s, prog, fuel, List.replicate(Maybe<&2, U32>, slots, None{}), False{}, 0, None{})

def finish.seed(re: R.Regex, +s: String) -> {finish(re, s) == seed(re, s) : A.Answer()}:
  R.Regex{+prog, +fuel, +slots, _, _, _, _, +plain, _, _, _, _, _} = re
  seed.same(prog, fuel, List.replicate(Maybe<&2, U32>, slots, None{}), s, Bool.not(plain))

def Witnesses(+world: Origin.Source, +n: R.Node, +bytes: Bool, +init: List<&2, Maybe<&2, U32>>, +out: A.Answer()) -> Data:
  +Sigma<Literal.Routed(world, n, bytes, init, out), _ => Required.Routed(world, n, init, out)>

def built(+n: R.Node, +groups: U32, +bytes: Bool, +s: String, +limit: Nat, +cap: Invert.Capacity<limit>,
    fit: N.le(Loop.cfuel(R.build(n, groups)), limit), valid: Mode.Valid(bytes, s)) ->
    Witnesses(Origin.Source{s, 0, None{}}, n, bytes, Restart.init(R.build(n, groups)), finish(R.build(n, groups), s)):
  +re = R.build(n, groups)
  +init = Restart.init(re)
  +fuel = Loop.cfuel(re)
  +insts = size(n, groups, limit, fit)
  +world : Origin.Source = Origin.Source{s, 0, None{}}
  %Equal.sym(A.Answer(), finish(re, s), seed(re, s), finish.seed(re, s)) : Witnesses(world, n, bytes, init, _)
  (Literal.canonical(n, bytes, s, init, fuel, 0, None{}, False{}, limit, cap, insts, valid), Required.canonical(n, s, init, fuel, 0, None{}, False{}, limit, cap, insts))

def Compiled(re: R.Regex, +bytes: Bool, +s: String) -> Data:
  +Sigma<R.Node, n => +Sigma<U32, groups => +Sigma<{R.build(n, groups) == re : R.Regex}, _ =>
    +Sigma<Parse.Produced(Parse.reverse(re), n), _ => Witnesses(Origin.Source{s, 0, None{}}, n, bytes, Restart.init(re), finish(re, s))>>>>

def compile.node(+re: R.Regex, +bytes: Bool, +s: String, +limit: Nat, cap: Invert.Capacity<limit>, fit: N.le(Loop.cfuel(re), limit),
    valid: Mode.Valid(bytes, s), cert: Parse.Compiled(Some{re})) -> Compiled(re, bytes, s):
  (+n, (+groups, (+same, rev))) = cert
  +r = R.build(n, groups)
  (n, (groups, (same, (rev, (
    %same : Witnesses(Origin.Source{s, 0, None{}}, n, bytes, Restart.init(_), finish(_, s))
    built(n, groups, bytes, s, limit, cap, (%Equal.sym(R.Regex, r, re, same) : N.le(Loop.cfuel(_), limit); fit), valid))))))

def compile.got(m: Maybe<&2, R.Regex>, +re: R.Regex, +bytes: Bool, +s: String, +limit: Nat, cap: Invert.Capacity<limit>,
    fit: N.le(Loop.cfuel(re), limit), valid: Mode.Valid(bytes, s),
    eq: {m == Some{re} : Maybe<&2, R.Regex>}, found: Parse.Compiled(m)) -> Compiled(re, bytes, s):
  compile.node(re, bytes, s, limit, cap, fit, valid, (%eq : Parse.Compiled(_); found))

def compile(+pat: String, +re: R.Regex, +bytes: Bool, +s: String, +limit: Nat, cap: Invert.Capacity<limit>,
    fit: N.le(Loop.cfuel(re), limit), valid: Mode.Valid(bytes, s), eq: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}) ->
    Compiled(re, bytes, s):
  compile.got(R.compile(pat), re, bytes, s, limit, cap, fit, valid, eq, Parse.compile(pat))
