import Base
import ./regex.bend as R
import ./pike-path-proof.bend as P
import ./pike-source-proof.bend as Origin
import ./literal-candidate-proof.bend as Need
import ./literal-spell-proof.bend as Spell
import ./capture-str-literal-proof.bend as Route
import ./dfa-plain-trace-proof.bend as Plain
import ../bytes/append-proof.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../bytes/canonical-model.bend as B
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-mathlib@0.8.0.0/bool.bend as BoolProof
import bend-mathlib@0.8.0.0/nat.bend as N

def zero.offset(+ls: Need.Lits(), +s: String, lit: Need.Located(ls, Some{0}, s)) -> Need.Hit(ls, s):
  (+pre, (+rest, (eq, (bound, hit)))) = lit
  +n = String.length(pre)
  +zero = N.le_antisymm(0n, n, N.zero_le(n), bound)
  %Equal.sym(String, s, pre ++ rest, eq) : Need.Hit(ls, _)
  %Equal.sym(String, pre, SNil{}, Spell.nonempty(pre, zero)) : Need.Hit(ls, _ ++ rest)
  hit

def drop(pre: String, +s: String) -> {R.str.drop(String.length(pre), pre ++ s) == s : String}:
  match pre:
    case SNil{}:
      {==}
    case SCon{_, tail}:
      drop(tail, s)

def inside(s: String, +pre: String, +whole: String, +set: Spell.Sets(), +rest: Spell.Literal(),
    split: {whole == pre ++ s : String}, held: Spell.Starts(set <> rest, s)) -> N.lt(String.length(pre), String.length(whole)):
  match s:
    case SNil{}:
      Empty.absurd(N.lt(String.length(pre), String.length(whole)), Spell.impossible(set, rest, held))
    case SCon{+c, +tail}:
      +a = String.length(pre)
      +b = String.length(SCon{c, tail})
      +same = S.length_append(pre, SCon{c, tail})
      %Equal.sym(String, whole, pre ++ SCon{c, tail}, split) : N.lt(a, String.length(_))
      %Equal.sym(Nat, String.length(pre ++ SCon{c, tail}), Nat.add(a, b), same) : N.lt(a, _)
      %Equal.sym(Nat, Nat.add(a, b), 1n+Nat.add(a, String.length(tail)), N.add_succ(a, String.length(tail))) : N.lt(a, _)
      N.lt_succ_of_le(a, Nat.add(a, String.length(tail)), N.le_add_right(a, String.length(tail)))

def position(+pre: String, +p: U32, +whole: String, +limit: Nat, lim: {limit == L.pow2(32n) : Nat},
    +fit: N.lt(String.length(whole), limit), before: N.lt(String.length(pre), String.length(whole)),
    exact: {p == S.advance(String.length(pre), 0) : U32}) -> {U32.to_nat(p) == String.length(pre) : Nat}:
  +n = String.length(pre)
  +m = String.length(whole)
  +cap = Route.limit.le(limit, L.pow2(32n), lim)
  +room = N.lt_trans(n, m, limit, before, fit)
  %Equal.sym(U32, p, S.advance(n, 0), exact) : {U32.to_nat(_) == n : Nat}
  %Equal.sym(Nat, U32.to_nat(S.advance(n, 0)), Nat.add(n, 0n), S.advance_nat(n, 0, limit, cap,
    (%Equal.sym(Nat, Nat.add(n, 0n), n, N.add_zero(n)) : N.lt(_, limit); room))) : {_ == n : Nat}
  N.add_zero(n)

type Limit<-limit: Nat> is Data:
  Limit{word: {limit == L.pow2(32n) : Nat}}

def word(+limit: Nat, proof: Limit<limit>) -> {limit == L.pow2(32n) : Nat}:
  Limit{eq} = proof
  eq

def suffix(+pre: String, +s: String, +whole: String, +p: U32,
    index: {U32.to_nat(p) == String.length(pre) : Nat}, split: {whole == pre ++ s : String}) -> {s == R.str.drop(U32.to_nat(p), whole) : String}:
  %Equal.sym(Nat, U32.to_nat(p), String.length(pre), index) : {s == R.str.drop(_, whole) : String}
  %Equal.sym(String, whole, pre ++ s, split) : {s == R.str.drop(String.length(pre), _) : String}
  Equal.sym(String, R.str.drop(String.length(pre), pre ++ s), s, drop(pre, s))

def got(+pat: String, +re: R.Regex, +whole: String, +s: String, +ls: Need.Lits(), +pre: String, +p: U32, +limit: Nat,
    +lim: Limit<limit>, +fit: N.lt(String.length(whole), limit), +split: {whole == pre ++ s : String},
    exact: {p == S.advance(String.length(pre), 0) : U32}, made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>},
    plain: {Plain.plain(re) == True{} : Bool}, hit: Need.Hit(ls, s)) -> Route.Routed<re, whole, ls, Some{0}, U32.to_nat(p)>:
  (+i, (+set, (+tail, (at, +spells)))) = hit
  +before = inside(s, pre, whole, set, tail, split, spells)
  +index = position(pre, p, whole, limit, word(limit, lim), fit, before, exact)
  +under : N.lt(U32.to_nat(p), String.length(whole)) = (%Equal.sym(Nat, U32.to_nat(p), String.length(pre), index) : N.lt(_, String.length(whole)); before)
  Route.witnessed(pat, re, whole, s, ls, Some{0}, set, tail, i, p, limit, word(limit, lim), fit, under, made, plain, suffix(pre, s, whole, p, index, split), spells, at)

def Routed(+re: R.Regex, +s: String, +ls: Need.Lits(), start: P.At) -> Data:
  P.At{p, _, _} = start
  Route.Routed<re, s, ls, Some{0}, U32.to_nat(p)>

def at(+pat: String, +re: R.Regex, +s: String, +ls: Need.Lits(), start: P.At, +limit: Nat,
    +lim: {limit == L.pow2(32n) : Nat}, fit: N.lt(String.length(s), limit),
    made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, plain: {Plain.plain(re) == True{} : Bool},
    root: P.Root(Origin.Source{s, 0, None{}}, start), lit: Need.Located(ls, Some{0}, P.text(start))) -> Routed(re, s, ls, start):
  P.At{+p, _, +rest} = start
  (+pre, (split, (exact, _))) = root
  got(pat, re, s, rest, ls, pre, p, limit, Limit{lim}, fit, split, exact, made, plain, zero.offset(ls, rest, lit))

def bits.gate(enabled: Bool, +bits: Maybe<&2, R.Bits>, yes: {R.need.gate.bits(enabled, bits) == True{} : Bool}) ->
    {enabled == True{} : Bool}:
  match enabled bits:
    case False{} None{}:
      yes
    case False{} Some{_}:
      yes
    case True{} _:
      {==}

def zero.far(far: Maybe<&2, U32>, yes: {R.need.zero(far) == True{} : Bool}) -> {far == Some{0} : Maybe<&2, U32>}:
  match far:
    case None{}:
      Empty.absurd({None{} == Some{0} : Maybe<&2, U32>}, BoolProof.false_ne_true()(yes))
    case Some{+d}:
      Equal.cong(U32, Maybe<&2, U32>, n => Some{n}, d, 0, Word.eq.word(d, 0, yes))

def Gate(+need: Maybe<&2, R.Need>, +plain: Bool) -> Data:
  +Sigma<Need.Lits(), ls => +Sigma<{need == Some{R.Need{ls, Some{0}}} : Maybe<&2, R.Need>}, _ => {plain == True{} : Bool}>>

def gate(need: Maybe<&2, R.Need>, +plain: Bool, +enabled: {R.need.gate(need, plain) == True{} : Bool}) -> Gate(need, plain):
  match need:
    case None{}:
      Empty.absurd(Gate(None{}, plain), BoolProof.false_ne_true()(enabled))
    case Some{R.Need{+ls, +far}}:
      +test = R.need.zero(far)
      +eq = zero.far(far, B.and_left(test, plain, enabled))
      (ls, (Equal.cong(Maybe<&2, U32>, Maybe<&2, R.Need>, f => Some{R.Need{ls, f}}, far, Some{0}, eq),
        B.and_right(test, plain, enabled)))

def bit.engine(re: R.Regex) -> Maybe<&2, R.Bits>:
  R.Regex{_, _, _, _, _, bits, _, _, _, _, _, _, _} = re
  bits

def enabled(re: R.Regex) -> Bool:
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, g} = re
  g

def selected(+n: R.Node, +groups: U32, yes: {enabled(R.build(n, groups)) == True{} : Bool}) ->
    Gate(R.need.of(n, False{}), Plain.plain(R.build(n, groups))):
  +m = R.need.of(n, False{})
  +plain = Plain.plain(R.build(n, groups))
  gate(m, plain, bits.gate(R.need.gate(m, plain), bit.engine(R.build(n, groups)), yes))
