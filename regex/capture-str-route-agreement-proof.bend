import Base
import ./regex.bend as R
import ./capture-str-restart-proof.bend as Text
import ./capture-str-literal-proof.bend as Route
import ./capture-str-witness-proof.bend as Witness
import ./capture-scalar-replay-proof.bend as Scalar
import ./capture-engine-agreement-proof.bend as Engine
import ./literal-suffix-proof.bend as Suffix
import ./literal-candidate-proof.bend as Need
import ./pike-literal-witness-proof.bend as Literal
import ./pike-ast-invert-proof.bend as Invert
import ./pike-ast-compiled-proof.bend as Compile
import ./pike-path-proof.bend as P
import ./pike-path-forward-proof.bend as F
import ./pike-replay-proof.bend as Replay
import ./pike-first-root-proof.bend as First
import ./pike-root-restart-proof.bend as Root
import ./dfa-plain-trace-proof.bend as Plain
import ./closure-coverage-proof.bend as C
import ./emit-width-proof.bend as W
import ../bytes/append-proof.bend as Pack
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def answer(+n: R.Node, +groups: U32, s: String) -> Replay.Answer():
  Replay.rooted(s, Plain.insts(n), 0, None{}, Text.init(R.build(n, groups)))

def known.at(+n: R.Node, +groups: U32, +s: String, +r: String, +j: Nat, +limit: Nat, top: Witness.Limit<limit>,
    fit: N.lt(String.length(s), limit), code: C.Bounded<Plain.insts(n)>, bound: Suffix.Index(s, r), early: N.le(U32.to_nat(Suffix.index(s, r)), j),
    dead: First.Dead(j, s, Plain.insts(n), None{}, code)) ->
    {Text.finish(s, Suffix.index(s, r), Text.engine(R.build(n, groups)), Text.init(R.build(n, groups))) == answer(n, groups, s) : Replay.Answer()}:
  (inside, _) = bound
  Scalar.earlier(n, groups, s, Suffix.index(s, r), j, limit, top, fit, code, inside, early, dead)

def absent.replay(+n: R.Node, +groups: U32, +s: String, +r: String, +limit: Nat, top: Witness.Limit<limit>, fit: N.lt(String.length(s), limit),
    code: C.Bounded<Plain.insts(n)>, bound: Suffix.Index(s, r), miss: First.Dead(1n+String.length(s), s, Plain.insts(n), None{}, code)) ->
    {Text.finish(s, Suffix.index(s, r), Text.engine(R.build(n, groups)), Text.init(R.build(n, groups))) == answer(n, groups, s) : Replay.Answer()}:
  (+inside, _) = bound
  +j : Nat = 1n+String.length(s)
  Scalar.earlier(n, groups, s, Suffix.index(s, r), j, limit, top, fit, code, inside,
    N.le_trans(U32.to_nat(Suffix.index(s, r)), String.length(s), j, inside, N.le_succ(String.length(s))), miss)

def lit.same(re: R.Regex, +s: String, +ls: Need.Lits()) ->
    {Route.route(re, Some{R.Need{ls, Some{0}}}, s) == Route.lit(re, Nat.is_ge(String.length(R.lits.find.start(s, ls)), 1n), R.lits.find.start(s, ls), s) : Replay.Answer()}:
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  {==}

def absent.route(found: Bool, +n: R.Node, +groups: U32, +pat: String, +s: String, +r: String, +limit: Nat,
    +cap: Witness.Limit<limit>, +fit: N.lt(String.length(s), limit), made: {R.compile(pat) == Some{R.build(n, groups)} : Maybe<&2, R.Regex>},
    plain: {Plain.plain(R.build(n, groups)) == True{} : Bool}, +code: C.Bounded<Plain.insts(n)>, +bound: Suffix.Index(s, r),
    miss: First.Dead(1n+String.length(s), s, Plain.insts(n), None{}, code)) ->
    {Route.lit(R.build(n, groups), found, r, s) == answer(n, groups, s) : Replay.Answer()}:
  match found:
    case False{}:
      Equal.sym(Replay.Answer(), answer(n, groups, s), None{}, Root.rejects(s, Plain.insts(n), 0, None{}, Text.init(R.build(n, groups)), code, Root.zero(n), miss))
    case True{}:
      +re = R.build(n, groups)
      +p = Suffix.index(s, r)
      Equal.trans(Replay.Answer(), Route.lit(re, True{}, r, s), Text.finish(s, p, Text.engine(re), Text.init(re)), answer(n, groups, s),
        Route.after(pat, re, r, s, limit, Witness.word(limit, cap), fit, made, plain, bound),
        absent.replay(n, groups, s, r, limit, cap, fit, code, bound, miss))

def known.replay(+n: R.Node, +groups: U32, +s: String, +ls: Need.Lits(), +j: Nat, +limit: Nat,
    +cap: Witness.Limit<limit>, +fit: N.lt(String.length(s), limit), +code: C.Bounded<Plain.insts(n)>,
    seen: Route.Routed<R.build(n, groups), s, ls, Some{0}, j>, dead: First.Dead(j, s, Plain.insts(n), None{}, code)) ->
    {Route.route(R.build(n, groups), Some{R.Need{ls, Some{0}}}, s) == answer(n, groups, s) : Replay.Answer()}:
  Route.Routed{early, same} = seen
  +re = R.build(n, groups)
  +r = R.lits.find.start(s, ls)
  +p = Suffix.index(s, r)
  +indexed = Suffix.indexed(s, r, limit, fit, Witness.word(limit, cap), Suffix.start(s, ls))
  Equal.trans(Replay.Answer(), Route.route(re, Some{R.Need{ls, Some{0}}}, s), Text.finish(s, p, Text.engine(re), Text.init(re)), answer(n, groups, s),
    same, known.at(n, groups, s, r, j, limit, cap, fit, code, indexed, early, dead))

def position(+pre: String, +tail: String, +s: String, +limit: Nat, top: {limit == L.pow2(32n) : Nat},
    fit: N.lt(String.length(s), limit), split: {s == pre ++ tail : String}) -> {U32.to_nat(Pack.advance(String.length(pre), 0)) == String.length(pre) : Nat}:
  +n = String.length(pre)
  +room = N.lt_of_le_of_lt(n, String.length(pre ++ tail), limit, Scalar.within(pre, tail), (%split : N.lt(String.length(_), limit); fit))
  Equal.trans(Nat, U32.to_nat(Pack.advance(n, 0)), Nat.add(n, 0n), n,
    Pack.advance_nat(n, 0, limit, Route.limit.le(limit, L.pow2(32n), top), (%Equal.sym(Nat, Nat.add(n, 0n), n, N.add_zero(n)) : N.lt(_, limit); room)),
    N.add_zero(n))

def known.literal(+n: R.Node, +groups: U32, +pat: String, +s: String, +pre: String, +tail: String, +ls: Need.Lits(), +limit: Nat,
    +top: {limit == L.pow2(32n) : Nat}, +fit: N.lt(String.length(s), limit), +made: {R.compile(pat) == Some{R.build(n, groups)} : Maybe<&2, R.Regex>},
    plain: {Plain.plain(R.build(n, groups)) == True{} : Bool}, +code: C.Bounded<Plain.insts(n)>, +split: {s == pre ++ tail : String},
    dead: First.Dead(String.length(pre), s, Plain.insts(n), None{}, code), lit: Need.Located(ls, Some{0}, tail)) ->
    {Route.route(R.build(n, groups), Some{R.Need{ls, Some{0}}}, s) == answer(n, groups, s) : Replay.Answer()}:
  +re = R.build(n, groups)
  +npre = String.length(pre)
  +p = Pack.advance(npre, 0)
  +ctx : P.At = P.At{p, Replay.last(pre, None{}), tail}
  +rooted = Root.placed(s, pre, tail, 0, None{}, split)
  +eq = position(pre, tail, s, limit, top, fit, split)
  known.replay(n, groups, s, ls, npre, limit, Witness.Limit{top}, fit, code,
    (%eq : Route.Routed<re, s, ls, Some{0}, _>; Witness.at(pat, re, s, ls, ctx, limit, top, fit, made, plain, rooted, lit)), dead)

def anchored(+n: R.Node, +groups: U32, +pat: String, +s: String, +pre: String, +tail: String, +ls: Need.Lits(), +limit: Nat,
    +top: {limit == L.pow2(32n) : Nat}, fit: N.lt(String.length(s), limit), made: {R.compile(pat) == Some{R.build(n, groups)} : Maybe<&2, R.Regex>},
    plain: {Plain.plain(R.build(n, groups)) == True{} : Bool}, code: C.Bounded<Plain.insts(n)>, split: {s == pre ++ tail : String},
    dead: First.Dead(String.length(pre), s, Plain.insts(n), None{}, code), eq: {R.need.of(n, False{}) == Some{R.Need{ls, Some{0}}} : Maybe<&2, R.Need>},
    accepted: +Sigma<F.Point, dst => Compile.Match(n, F.Point{P.At{Pack.advance(String.length(pre), 0), Replay.last(pre, None{}), tail}, 0, Text.init(R.build(n, groups))}, dst)>) ->
    {Route.route(R.build(n, groups), Some{R.Need{ls, Some{0}}}, s) == answer(n, groups, s) : Replay.Answer()}:
  (+dst, proof) = accepted
  +src : F.Point = F.Point{P.At{Pack.advance(String.length(pre), 0), Replay.last(pre, None{}), tail}, 0, Text.init(R.build(n, groups))}
  known.literal(n, groups, pat, s, pre, tail, ls, limit, top, fit, made, plain, code, split, dead,
    (%eq : Need.Holds(_, tail); Literal.at(False{}, n, src, dst, Unit{}, proof)))

def selected(+n: R.Node, +groups: U32, +pat: String, +s: String, +ls: Need.Lits(), +limit: Nat,
    +room: Witness.Limit<limit>, +fit: N.lt(String.length(s), limit), made: {R.compile(pat) == Some{R.build(n, groups)} : Maybe<&2, R.Regex>},
    plain: {Plain.plain(R.build(n, groups)) == True{} : Bool}, +code: C.Bounded<Plain.insts(n)>,
    eq: {R.need.of(n, False{}) == Some{R.Need{ls, Some{0}}} : Maybe<&2, R.Need>},
    prog: +Sigma<Nat, max => +Sigma<Invert.Capacity<max>, _ => N.le(W.length(Plain.insts(n)), max)>>,
    roots: First.First<s, Plain.insts(n), None{}, code>) ->
    {Route.route(R.build(n, groups), Some{R.Need{ls, Some{0}}}, s) == answer(n, groups, s) : Replay.Answer()}:
  (+max, (cap, fitcode)) = prog
  match roots:
    case First.Absent{miss}:
      +r = R.lits.find.start(s, ls)
      +found = Nat.is_ge(String.length(r), 1n)
      Equal.trans(Replay.Answer(), Route.route(R.build(n, groups), Some{R.Need{ls, Some{0}}}, s), Route.lit(R.build(n, groups), found, r, s),
        answer(n, groups, s), lit.same(R.build(n, groups), s, ls),
        absent.route(found, n, groups, pat, s, r, limit, room, fit, made, plain, code,
          Suffix.indexed(s, r, limit, fit, Witness.word(limit, room), Suffix.start(s, ls)), miss))
    case First.Found{+pre, +tail, split, dead, root}:
      anchored(n, groups, pat, s, pre, tail, ls, limit, Witness.word(limit, room), fit, made, plain, code, split, dead, eq,
        Root.derives(n, tail, Pack.advance(String.length(pre), 0), Replay.last(pre, None{}), Text.init(R.build(n, groups)), max, cap, fitcode, code, root))

def used(re: R.Regex) -> Maybe<&2, R.Need>:
  R.Regex{_, _, _, _, _, _, _, _, _, _, m, _, flag} = re
  R.need.used(m, flag)

def exec(re: R.Regex, +s: String) -> {R.exec(re, s, False{}) == Route.route(re, used(re), s) : Replay.Answer()}:
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  {==}

def used.none(re: R.Regex, off: {Witness.enabled(re) == False{} : Bool}) -> {used(re) == None{} : Maybe<&2, R.Need>}:
  R.Regex{_, _, _, _, _, _, _, _, _, _, +m, _, +flag} = re
  %Equal.sym(Bool, flag, False{}, off) : {R.need.used(m, _) == None{} : Maybe<&2, R.Need>}
  {==}

def supplied(re: R.Regex) -> Maybe<&2, R.Need>:
  R.Regex{_, _, _, _, _, _, _, _, _, _, m, _, _} = re
  m

def used.some(re: R.Regex, on: {Witness.enabled(re) == True{} : Bool}) ->
    {used(re) == supplied(re) : Maybe<&2, R.Need>}:
  R.Regex{_, _, _, _, _, _, _, _, _, _, +m, _, +flag} = re
  %Equal.sym(Bool, flag, True{}, on) : {R.need.used(m, _) == m : Maybe<&2, R.Need>}
  {==}

def no.prefilter(re: R.Regex, +s: String) -> {Route.route(re, None{}, s) == Text.exec.at(re, 0, s) : Replay.Answer()}:
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  {==}

def beginning(+n: R.Node, +groups: U32, +pat: String, +s: String, +limit: Nat, +room: Witness.Limit<limit>,
    +fit: N.lt(String.length(s), limit), made: {R.compile(pat) == Some{R.build(n, groups)} : Maybe<&2, R.Regex>}) ->
    {Text.exec.at(R.build(n, groups), 0, s) == answer(n, groups, s) : Replay.Answer()}:
  +re = R.build(n, groups)
  Equal.trans(Replay.Answer(), Text.exec.at(re, 0, s), Text.finish(s, 0, Text.engine(re), Text.init(re)), answer(n, groups, s),
    Engine.begin(pat, re, s, limit, Witness.word(limit, room), fit, made), Scalar.at.limited(n, groups, SNil{}, s, 0, limit, room, fit, {==}))

def active(+n: R.Node, +groups: U32, +pat: String, +s: String, +limit: Nat, room: Witness.Limit<limit>,
    fit: N.lt(String.length(s), limit), made: {R.compile(pat) == Some{R.build(n, groups)} : Maybe<&2, R.Regex>}, +code: C.Bounded<Plain.insts(n)>,
    prog: +Sigma<Nat, max => +Sigma<Invert.Capacity<max>, _ => N.le(W.length(Plain.insts(n)), max)>>,
    route: Witness.Gate(R.need.of(n, False{}), Plain.plain(R.build(n, groups)))) ->
    {Route.route(R.build(n, groups), R.need.of(n, False{}), s) == answer(n, groups, s) : Replay.Answer()}:
  (+ls, (+eq, plain)) = route
  %Equal.sym(Maybe<&2, R.Need>, R.need.of(n, False{}), Some{R.Need{ls, Some{0}}}, eq) : {Route.route(R.build(n, groups), _, s) == answer(n, groups, s) : Replay.Answer()}
  selected(n, groups, pat, s, ls, limit, room, fit, made, plain, code, eq, prog, First.first(s, Plain.insts(n), None{}, code))

def gate(flag: Bool, +n: R.Node, +groups: U32, +pat: String, +s: String, +limit: Nat, room: Witness.Limit<limit>,
    fit: N.lt(String.length(s), limit), made: {R.compile(pat) == Some{R.build(n, groups)} : Maybe<&2, R.Regex>}, code: C.Bounded<Plain.insts(n)>,
    prog: +Sigma<Nat, max => +Sigma<Invert.Capacity<max>, _ => N.le(W.length(Plain.insts(n)), max)>>,
    +same: {Witness.enabled(R.build(n, groups)) == flag : Bool}) ->
    {Route.route(R.build(n, groups), used(R.build(n, groups)), s) == answer(n, groups, s) : Replay.Answer()}:
  match flag:
    case False{}:
      +re = R.build(n, groups)
      %Equal.sym(Maybe<&2, R.Need>, used(re), None{}, used.none(re, same)) : {Route.route(re, _, s) == answer(n, groups, s) : Replay.Answer()}
      Equal.trans(Replay.Answer(), Route.route(re, None{}, s), Text.exec.at(re, 0, s), answer(n, groups, s),
        no.prefilter(re, s), beginning(n, groups, pat, s, limit, room, fit, made))
    case True{}:
      +re = R.build(n, groups)
      %Equal.sym(Maybe<&2, R.Need>, used(re), R.need.of(n, False{}), used.some(re, same)) : {Route.route(re, _, s) == answer(n, groups, s) : Replay.Answer()}
      active(n, groups, pat, s, limit, room, fit, made, code, prog, Witness.selected(n, groups, same))

def built(+n: R.Node, +groups: U32, +pat: String, +s: String, +limit: Nat, top: {limit == L.pow2(32n) : Nat}, fit: N.lt(String.length(s), limit),
    made: {R.compile(pat) == Some{R.build(n, groups)} : Maybe<&2, R.Regex>}, code: C.Bounded<Plain.insts(n)>,
    prog: +Sigma<Nat, max => +Sigma<Invert.Capacity<max>, _ => N.le(W.length(Plain.insts(n)), max)>>) ->
    {R.exec(R.build(n, groups), s, False{}) == answer(n, groups, s) : Replay.Answer()}:
  +re = R.build(n, groups)
  Equal.trans(Replay.Answer(), R.exec(re, s, False{}), Route.route(re, used(re), s), answer(n, groups, s),
    exec(re, s), gate(Witness.enabled(re), n, groups, pat, s, limit, Witness.Limit{top}, fit, made, code, prog, {==}))
