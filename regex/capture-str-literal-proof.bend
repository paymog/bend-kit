import Base
import ./regex.bend as R
import ./capture-dfa-advance-proof.bend as A
import ./capture-str-restart-proof.bend as Capture
import ./dfa-plain-trace-proof.bend as Plain
import ./dfa-cursor-proof.bend as Cursor
import ./pike-restart-proof.bend as Restart
import ./literal-suffix-proof.bend as Suffix
import ./literal-skip-proof.bend as Skip
import ./string-anchor-check-proof.bend as Anchors
import ./string-anchor-witness-proof.bend as Witness
import ./byte-anchor-witness-proof.bend as Listed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Use exactly the engine and argument order of the public capture entry point.
def route(re: R.Regex, m: Maybe<&2, R.Need>, s: String) -> A.Answer():
  R.Regex{prog, fuel, slots, start, lead, _, asc, plain, _, _, _, _, _} = re
  R.exec.need(m, s, False{}, prog, fuel, slots, start, lead, asc, plain)

def lit(re: R.Regex, found: Bool, r: String, s: String) -> A.Answer():
  R.Regex{prog, fuel, slots, start, lead, _, asc, plain, _, _, _, _, _} = re
  R.exec.lit(found, r, s, False{}, prog, fuel, slots, start, lead, asc, plain)

def suffix.align(+re: R.Regex, +r: String, +s: String, +p: U32, e: {r == R.str.drop(U32.to_nat(p), s) : String},
    index: {Suffix.index(s, r) == p : U32}) -> {lit(re, True{}, r, s) == Capture.exec.at(re, p, s) : A.Answer()}:
  R.Regex{+prog, +fuel, +slots, +start, +lead, _, +asc, +plain, _, _, _, _, _} = re
  %Equal.sym(U32, Suffix.index(s, r), p, index) :
    {R.exec.at(_, r, s, False{}, prog, fuel, slots, start, lead, asc, plain) == R.exec.at(p, R.str.drop(U32.to_nat(p), s), s, False{}, prog, fuel, slots, start, lead, asc, plain) : A.Answer()}
  %e :
    {R.exec.at(p, r, s, False{}, prog, fuel, slots, start, lead, asc, plain) == R.exec.at(p, _, s, False{}, prog, fuel, slots, start, lead, asc, plain) : A.Answer()}
  {==}

def cursor.used(+re: R.Regex, +p: U32, +s: String, bound: N.le(U32.to_nat(p), String.length(s)), plain: {Plain.plain(re) == True{} : Bool}) ->
    {Cursor.at(U32.to_nat(p), Cursor.At{s, 0}, Capture.wb(re)) == Cursor.At{R.str.drop(U32.to_nat(p), s), Restart.id(p)} : Cursor.Cursor}:
  R.Regex{_, _, _, _, _, _, _, +ok, _, _, _, _, _} = re
  %Equal.sym(Bool, ok, True{}, plain) :
    {Cursor.at(U32.to_nat(p), Cursor.At{s, 0}, Bool.not(_)) == Cursor.At{R.str.drop(U32.to_nat(p), s), Restart.id(p)} : Cursor.Cursor}
  Restart.cursor(p, s, bound)

def after(+pat: String, +re: R.Regex, +r: String, +s: String, +limit: Nat, +lim: {limit == L.pow2(32n) : Nat},
    fit: N.lt(String.length(s), limit), made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, plain: {Plain.plain(re) == True{} : Bool},
    indexed: Suffix.Index(s, r)) ->
    {lit(re, True{}, r, s) == Capture.finish(s, Suffix.index(s, r), Capture.engine(re), Capture.init(re)) : A.Answer()}:
  (+bound, exact) = indexed
  +p = Suffix.index(s, r)
  %Equal.sym(A.Answer(), lit(re, True{}, r, s), Capture.exec.at(re, p, s), suffix.align(re, r, s, p, exact, {==})) :
    {_ == Capture.finish(s, p, Capture.engine(re), Capture.init(re)) : A.Answer()}
  Capture.at.compiled(pat, re, p, s, limit, lim, fit, bound, made, cursor.used(re, p, s, bound, plain))

def ge.zero(n: Nat) -> {Nat.is_ge(n, 0n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def nonempty(r: String, +k: Nat, +len: Nat, count: {Nat.add(String.length(r), k) == len : Nat},
    earlier: N.lt(k, len)) -> {Nat.is_ge(String.length(r), 1n) == True{} : Bool}:
  match r:
    case SNil{}:
      Empty.absurd({False{} == True{} : Bool}, N.lt_irrefl(k)((%Equal.sym(Nat, k, len, count) : N.lt(k, _); earlier)))
    case SCon{_, t}:
      ge.zero(String.length(t))

def lit.route(+re: R.Regex, +s: String, +ls: Anchors.Lits(), +far: Maybe<&2, U32>,
    found: {Nat.is_ge(String.length(R.lits.find.start(s, ls)), 1n) == True{} : Bool}) ->
    {route(re, Some{R.Need{ls, far}}, s) == lit(re, True{}, R.lits.find.start(s, ls), s) : A.Answer()}:
  R.Regex{+prog, +fuel, +slots, +start, +lead, _, +asc, +plain, _, _, _, _, _} = re
  +r = R.lits.find.start(s, ls)
  %Equal.sym(Bool, Nat.is_ge(String.length(r), 1n), True{}, found) :
    {R.exec.lit(_, r, s, False{}, prog, fuel, slots, start, lead, asc, plain) == R.exec.lit(True{}, r, s, False{}, prog, fuel, slots, start, lead, asc, plain) : A.Answer()}
  {==}

type Routed<-re: R.Regex, -s: String, -ls: Anchors.Lits(), -far: Maybe<&2, U32>, -base: Nat> is Data:
  Routed{before: N.le(U32.to_nat(Suffix.index(s, R.lits.find.start(s, ls))), base),
    answer: {route(re, Some{R.Need{ls, far}}, s) ==
      Capture.finish(s, Suffix.index(s, R.lits.find.start(s, ls)), Capture.engine(re), Capture.init(re)) : A.Answer()}}

def restart(+pat: String, +re: R.Regex, +s: String, +ls: Anchors.Lits(), +far: Maybe<&2, U32>, +base: Nat, +limit: Nat,
    +lim: {limit == L.pow2(32n) : Nat}, +fit: N.lt(String.length(s), limit), +base.in: N.lt(base, String.length(s)),
    made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, plain: {Plain.plain(re) == True{} : Bool},
    scanned: Skip.Before(R.lits.find.start(s, ls), s, base)) -> Routed<re, s, ls, far, base>:
  (+k, (+early, +exact)) = scanned
  +r = R.lits.find.start(s, ls)
  +len = String.length(s)
  +p = Suffix.index(s, r)
  +n = U32.to_nat(p)
  +inside = N.lt_of_le_of_lt(k, base, len, early, base.in)
  +bound = N.le_of_lt(k, len, inside)
  +count = Suffix.length.align(s, r, k, bound, exact)
  +offset = Suffix.word(len, String.length(r), k, limit, count, fit, lim)
  before : N.le(n, base) = (%Equal.sym(Nat, n, k, offset) : N.le(_, base); early)
  indexed : Suffix.Index(s, r) = Suffix.relocate(s, r, n, k, offset, (bound, exact))
  found : {Nat.is_ge(String.length(r), 1n) == True{} : Bool} = nonempty(r, k, len, count, inside)
  +g = Capture.finish(s, p, Capture.engine(re), Capture.init(re))
  answer : {route(re, Some{R.Need{ls, far}}, s) == g : A.Answer()} = (
    %Equal.sym(A.Answer(), route(re, Some{R.Need{ls, far}}, s), lit(re, True{}, r, s), lit.route(re, s, ls, far, found)) :
      {_ == g : A.Answer()}
    after(pat, re, r, s, limit, lim, fit, made, plain, indexed))
  Routed{before, answer}

def limit.le(+limit: Nat, +top: Nat, eq: {limit == top : Nat}) -> N.le(limit, top):
  %Equal.sym(Nat, limit, top, eq) : N.le(_, top)
  N.le_refl(top)

# A literal at the current match start certifies the real routed execution
# as canonical Pike from a scalar suffix at or before that start.
def witnessed(+pat: String, +re: R.Regex, +whole: String, +s: String, +ls: Anchors.Lits(), +far: Maybe<&2, U32>,
    +set: List<&2, U32>, +rest: Witness.Literal(), +n: Nat, +base: U32, +limit: Nat,
    +lim: {limit == L.pow2(32n) : Nat}, +fit: N.lt(String.length(whole), limit), +inside: N.lt(U32.to_nat(base), String.length(whole)),
    made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, plain: {Plain.plain(re) == True{} : Bool},
    source: {s == R.str.drop(U32.to_nat(base), whole) : String},
    spells: {R.lit.at(set <> rest, s) == True{} : Bool}, member: Listed.Listed(ls, n, set <> rest)) ->
    Routed<re, whole, ls, far, U32.to_nat(base)>:
  +p = U32.to_nat(base)
  +len = String.length(whole)
  top : N.le(limit, L.pow2(32n)) = limit.le(limit, L.pow2(32n), lim)
  bound : N.le(p, len) = N.le_of_lt(p, len, inside)
  scanned : Skip.Before(R.lits.find.start(whole, ls), whole, p) =
    Anchors.witnessed(whole, s, set, rest, ls, n, base, limit, top, fit, bound, source, spells, member)
  restart(pat, re, whole, ls, far, p, limit, lim, fit, inside, made, plain, scanned)
