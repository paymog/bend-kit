import Base
import ./regex.bend as R
import ./emit-width-proof.bend as Width
import ./emit-target-proof.bend as Target
import ./bit-dfa-context-proof.bend as Dfa
import ./bit-start-proof.bend as Start
import ./dfa-search-proof.bend as Search
import ./dfa-plain-trace-proof.bend as Plain
import ./closure-coverage-proof.bend as Closure
import bend-mathlib@0.8.0.0/nat.bend as N

# Unlike the public program, the reverse prefix has no capture save slots.
def code(n: R.Node) -> List<&2, R.Inst>:
  R.emit(R.reverse.node(n), 0, [R.IMatch{}])

def length(+n: R.Node) -> {Width.length(code(n)) == 1n+Width.width(R.reverse.node(n)) : Nat}:
  +r = R.reverse.node(n)
  +w = Width.width(r)
  Equal.trans(Nat, Width.length(code(n)), Nat.add(w, 1n), 1n+w, Width.emit(r, 0, [R.IMatch{}]), Width.add.one(w))

def targets(+n: R.Node, fit: N.le(Width.length(code(n)), 32n)) -> Target.Program(code(n), 0n, Width.length(code(n))):
  +w = Width.width(R.reverse.node(n))
  +eq = length(n)
  %Equal.sym(Nat, Width.length(code(n)), 1n+w, eq) : Target.Program(code(n), 0n, _)
  Target.emit(R.reverse.node(n), 0, 0n, [R.IMatch{}], 1n+w, {==}, N.lt_succ_self(w), (%eq : N.le(_, 32n); fit), (Unit{}, Unit{}))

def Ready(b: Maybe<&2, R.Bits>, +n: R.Node) -> Data:
  match b:
    case None{}:
      Unit
    case Some{bits}:
      +xs = code(n)
      +Sigma<Closure.Code(Closure.Context{xs, None{}, None{}}), _ =>
        +Sigma<Target.At(Width.length(xs), 0), _ =>
          +Sigma<Search.TagsWith(2n, Dfa.program(xs)), _ => {bits == Start.bits(xs) : R.Bits}>>>

def eligible(fit: Bool, plain: Bool, +n: R.Node, +size: {Nat.is_le(Width.length(code(n)), 32n) == fit : Bool},
    tags: {R.bits.plain(code(n)) == plain : Bool}) ->
    Ready(R.bits.if(fit && plain, Dfa.fuel(code(n)), code(n), _ => Dfa.program(code(n))), n):
  match fit plain:
    case False{} _:
      Unit{}
    case True{} False{}:
      Unit{}
    case True{} True{}:
      +xs = code(n)
      +w = Width.width(R.reverse.node(n))
      +seed : Target.At(Width.length(xs), 0) = (
        %Equal.sym(Nat, Width.length(xs), 1n+w, length(n)) : N.lt(0n, _)
        N.lt_succ_of_le(0n, w, N.zero_le(w)))
      ((size, targets(n, size)), (seed, (Search.from.tags(xs, 2n, 0, R.TTip{}, Unit{}, Plain.list.tags(xs, tags)), {==})))

def Available(m: Maybe<&2, R.Node>, b: Maybe<&2, R.Bits>) -> Data:
  match m:
    case None{}:
      {b == None{} : Maybe<&2, R.Bits>}
    case Some{n}:
      Ready(b, n)

def build(m: Maybe<&2, R.Node>) -> Available(m, R.rev.build(m)):
  match m:
    case None{}:
      {==}
    case Some{+n}:
      +xs = code(n)
      eligible(Nat.is_le(Width.length(xs), 32n), R.bits.plain(xs), n, {==}, {==})

def Produced(b: Maybe<&2, R.Bits>, +n: R.Node) -> Data:
  match b:
    case None{}:
      Unit
    case Some{bits}:
      +Sigma<{R.reverse.ok(n) == True{} : Bool}, _ =>
        +Sigma<R.Node, prefix => +Sigma<{R.required.prefix(n) == Some{prefix} : Maybe<&2, R.Node>}, _ => Ready(Some{bits}, prefix)>>>

def present(b: Maybe<&2, R.Bits>, +n: R.Node, +prefix: R.Node, ok: {R.reverse.ok(n) == True{} : Bool},
    eq: {R.required.prefix(n) == Some{prefix} : Maybe<&2, R.Node>},
    ready: Ready(b, prefix)) -> Produced(b, n):
  match b:
    case None{}:
      Unit{}
    case Some{_}:
      (ok, (prefix, (eq, ready)))

def prefix(m: Maybe<&2, R.Node>, +n: R.Node, ok: {R.reverse.ok(n) == True{} : Bool},
    eq: {R.required.prefix(n) == m : Maybe<&2, R.Node>}) -> Produced(R.rev.build(m), n):
  match m:
    case None{}:
      Unit{}
    case Some{+p}:
      present(R.rev.build(Some{p}), n, p, ok, eq, build(Some{p}))

def enabled(ok: Bool, +n: R.Node, eq: {R.reverse.ok(n) == ok : Bool}) -> Produced(R.rev.if(ok, n), n):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      prefix(R.required.prefix(n), n, eq, {==})

def reverse(re: R.Regex) -> Maybe<&2, R.Bits>:
  R.Regex{_, _, _, _, _, _, _, _, _, bits, _, _, _} = re
  bits

def Compiled(m: Maybe<&2, R.Regex>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+re}:
      +Sigma<R.Node, n => +Sigma<U32, slots => +Sigma<{R.build(n, slots) == re : R.Regex}, _ => Produced(reverse(re), n)>>>

def finish(st: R.Ps) -> Compiled(R.compile.fin(st)):
  match st:
    case R.PsFail{}:
      Unit{}
    case R.Ps{+slots, _, stack, alts, cur}:
      match stack:
        case Nil{}:
          +n = R.alt.go(alts, R.seq(cur))
          (n, (slots, ({==}, enabled(R.reverse.ok(n), n, {==}))))
        case Con{_, _}:
          Unit{}

def tokens(m: Maybe<&2, List<&2, R.Tok>>) -> Compiled(R.compile.parse(m)):
  match m:
    case None{}:
      Unit{}
    case Some{ts}:
      finish(R.parse(ts, R.Ps{1, False{}, Nil{}, Nil{}, Nil{}}))

def compile(pat: String) -> Compiled(R.compile(pat)):
  tokens(R.lex.tokens(pat))
