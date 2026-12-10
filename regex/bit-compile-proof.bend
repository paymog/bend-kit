import Base
import ./regex.bend as R
import ./bit-step-proof.bend as Rows
import ./dfa-search-proof.bend as Search
import ./dfa-plain-trace-proof.bend as Plain
import ./emit-target-proof.bend as Targets
import ./bit-dfa-context-proof.bend as Dfa
import ./bit-start-proof.bend as Start
import ./closure-coverage-proof.bend as C
import bend-mathlib@0.8.0.0/nat.bend as N

def hit0(b: R.Bits) -> Bool:
  R.Bits{_, _, h, _, _, _} = b
  h

def gate.no(enabled: Bool, b: R.Bits) -> {(R.need.gate.bits(enabled, Some{b}) && hit0(b)) == False{} : Bool}:
  match enabled b:
    case False{} R.Bits{_, _, _, _, _, _}:
      {==}
    case True{} R.Bits{_, _, False{}, _, _, _}:
      {==}
    case True{} R.Bits{_, _, True{}, _, _, _}:
      {==}

# The table is only available for an instruction list that fits a word and
# whose compiled trie contains no assertions that inspect adjacent scalars.
def Available(b: Maybe<&2, R.Bits>, +prog: R.Trie<R.Inst>, +fuel: Nat, +plain: Bool, +gate: Bool) -> Data:
  match b:
    case None{}:
      Unit
    case Some{+bits}:
      +Sigma<List<&2, R.Inst>, xs => +Sigma<C.Code(C.Context{xs, None{}, None{}}), _ =>
        +Sigma<Targets.At(Dfa.size(xs), 0), _ => +Sigma<Search.TagsWith(2n, Dfa.program(xs)), _ =>
          +Sigma<{prog == Dfa.program(xs) : R.Trie<R.Inst>}, _ => +Sigma<{fuel == Dfa.fuel(xs) : Nat}, _ =>
            +Sigma<{plain == True{} : Bool}, _ => +Sigma<{bits == Start.bits(xs) : R.Bits}, _ =>
              {(gate && hit0(bits)) == False{} : Bool}>>>>>>>>

def eligible(fit: Bool, plain: Bool, +node: R.Node,
    +bound: {Nat.is_le(List.length(&2, R.Inst, Plain.insts(node)), 32n) == fit : Bool},
    supported: {R.bits.plain(Plain.insts(node)) == plain : Bool}) ->
    Available(R.bits.if(fit && plain, Dfa.fuel(Plain.insts(node)), Plain.insts(node), _ => Dfa.program(Plain.insts(node))),
      Dfa.program(Plain.insts(node)), Dfa.fuel(Plain.insts(node)), plain,
      R.need.gate.bits(R.need.gate(R.need.of(node, False{}), plain), R.bits.if(fit && plain, Dfa.fuel(Plain.insts(node)), Plain.insts(node), _ => Dfa.program(Plain.insts(node))))):
  match fit plain:
    case False{} _:
      Unit{}
    case True{} False{}:
      Unit{}
    case True{} True{}:
      +xs = Plain.insts(node)
      (xs, ((bound, Targets.built(node, bound)), ({==}, (Search.from.tags(xs, 2n, 0, R.TTip{}, Unit{}, Plain.list.tags(xs, supported)), ({==}, ({==}, ({==}, ({==},
        gate.no(R.need.gate(R.need.of(node, False{}), True{}), Start.bits(xs))))))))))

def Ready(re: R.Regex) -> Data:
  R.Regex{prog, fuel, _, _, _, b, _, plain, _, _, _, _, gate} = re
  Available(b, prog, fuel, plain, gate)

def build(+node: R.Node, +slots: U32) -> Ready(R.build(node, slots)):
  +xs = Plain.insts(node)
  +n = List.length(&2, R.Inst, xs)
  eligible(Nat.is_le(n, 32n), R.bits.plain(xs), node, {==}, {==})

def Compiled(m: Maybe<&2, R.Regex>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{re}:
      Ready(re)

def finish(st: R.Ps) -> Compiled(R.compile.fin(st)):
  match st:
    case R.PsFail{}:
      Unit{}
    case R.Ps{n, _, stack, alts, cur}:
      match stack:
        case Nil{}:
          build(R.alt.go(alts, R.seq(cur)), n)
        case Con{_, _}:
          Unit{}

def parse(tokens: Maybe<&2, List<&2, R.Tok>>) -> Compiled(R.compile.parse(tokens)):
  match tokens:
    case None{}:
      Unit{}
    case Some{ts}:
      finish(R.parse(ts, R.Ps{1, False{}, Nil{}, Nil{}, Nil{}}))

def compile(pat: String) -> Compiled(R.compile(pat)):
  parse(R.lex.tokens(pat))

def rows(b: R.Bits) -> List<&2, R.Bit>:
  R.Bits{r, _, _, _, _, _} = b
  r

def Transition(+prog: R.Trie<R.Inst>, +fuel: Nat, b: Maybe<&2, R.Bits>, +cur: U32, +c: U32, +acc: R.Bs) -> Data:
  match b:
    case None{}:
      Unit
    case Some{+bits}:
      +Sigma<List<&2, R.Inst>, xs =>
        +Sigma<{prog == Dfa.program(xs) : R.Trie<R.Inst>}, _ =>
          {R.bits.step(rows(bits), cur, c, acc) == Rows.step(Rows.generated(xs, fuel, prog, 0), cur, c, acc) : R.Bs}>>

def transition(+b: Maybe<&2, R.Bits>, +prog: R.Trie<R.Inst>, +fuel: Nat, +plain: Bool, +gate: Bool, +cur: U32, +c: U32, +acc: R.Bs,
    fact: Available(b, prog, fuel, plain, gate)) -> Transition(prog, fuel, b, cur, c, acc):
  match b:
    case None{}:
      Unit{}
    case Some{+bits}:
      (+xs, ((fit, _), (_, (_, (+origin, (sameFuel, (_, (sameBits, _)))))))) = fact
      +expected = R.bits.sets(xs, Dfa.fuel(xs), Dfa.program(xs), 0)
      eq = Equal.cong(R.Bits, List<&2, R.Bit>, rows, bits, Start.bits(xs), sameBits)
      (xs, (origin, (
        %Equal.sym(List<&2, R.Bit>, rows(bits), expected, eq) :
          {R.bits.step(_, cur, c, acc) == Rows.step(Rows.generated(xs, fuel, prog, 0), cur, c, acc) : R.Bs}
        %sameFuel : {R.bits.step(R.bits.sets(xs, _, Dfa.program(xs), 0), cur, c, acc) == Rows.step(Rows.generated(xs, fuel, prog, 0), cur, c, acc) : R.Bs}
        %origin : {R.bits.step(R.bits.sets(xs, fuel, _, 0), cur, c, acc) == Rows.step(Rows.generated(xs, fuel, prog, 0), cur, c, acc) : R.Bs}
        Rows.generated.step(xs, prog, fuel, cur, c, acc, fit))))

def Generated(re: R.Regex, +cur: U32, +c: U32, +acc: R.Bs) -> Data:
  R.Regex{prog, fuel, _, _, _, b, _, _, _, _, _, _, _} = re
  Transition(prog, fuel, b, cur, c, acc)

def generated.ready(re: R.Regex, +cur: U32, +c: U32, +acc: R.Bs, ready: Ready(re)) -> Generated(re, cur, c, acc):
  R.Regex{prog, fuel, _, _, _, b, _, plain, _, _, _, _, gate} = re
  transition(b, prog, fuel, plain, gate, cur, c, acc, ready)

def generated(+pat: String, +re: R.Regex, +cur: U32, +c: U32, +acc: R.Bs,
    ok: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}) -> Generated(re, cur, c, acc):
  generated.ready(re, cur, c, acc, (%ok : Compiled(_); compile(pat)))
