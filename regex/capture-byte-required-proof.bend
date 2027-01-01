import Base
import ./regex.bend as R
import ./capture-dfa-advance-proof.bend as A
import ./byte-required-find-proof.bend as Find
import ./byte-reverse-frame-proof.bend as Frame
import ./byte-reverse-witness-proof.bend as Reverse
import ./byte-reverse-origin-proof.bend as Origin
import ./byte-reverse-trail-proof.bend as Trail
import ../bytes/hub-proof.bend as Hub
import ../bytes/find-proof.bend as Block
import ../lemmas/array.bend as T
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def Answer() -> Type:
  Bytes.Bytes & A.Answer()

def init(+slots: Nat) -> List<&2, Maybe<&2, U32>>:
  List.replicate(Maybe<&2, U32>, slots, None{})

def run(re: R.Regex, b: Bytes.Bytes) -> Answer():
  R.Regex{prog, fuel, +slots, start, lead, _, asc, plain, _, _, _, _, _} = re
  R.exec.bytes.run(b, plain, prog, fuel, init(slots), start, asc, lead, False{}, slots)

def at(re: R.Regex, b: Bytes.Bytes, +i: U32) -> Answer():
  R.Regex{prog, fuel, +slots, start, _, _, asc, plain, _, _, _, _, _} = re
  R.exec.bytes.at(b, i, plain, prog, fuel, init(slots), start, asc, False{}, slots)

def must(re: R.Regex, b: Bytes.Bytes, rev: Maybe<&2, R.Bits>, +c: U32) -> Answer():
  R.Regex{prog, fuel, +slots, start, lead, _, asc, plain, _, _, _, _, _} = re
  R.exec.bytes.must(Some{c}, rev, b, plain, prog, fuel, init(slots), start, asc, lead, False{}, slots)

def confirm(re: R.Regex, r: R.RevFound) -> Answer():
  R.Regex{prog, fuel, +slots, start, lead, _, asc, plain, _, _, _, _, _} = re
  R.rev.confirm(r, plain, prog, fuel, init(slots), start, asc, lead, False{}, slots)

def pick.with(re: R.Regex, +c: U32, +bits: R.Bits, -got: Bytes.Bytes & Maybe<&2, U32>) -> Type:
  R.Regex{prog, fuel, +slots, start, lead, _, asc, plain, _, _, _, _, _} = re
  {R.exec.bytes.reverse(got, bits, Find.needle(c), plain, prog, fuel, init(slots), start, asc, lead, False{}, slots) ==
    R.rev.confirm(R.rev.candidates(16n, R.rev.seek(got, None{}), Find.needle(c), bits), plain, prog, fuel, init(slots), start, asc, lead, False{}, slots) : Answer()}

def pick.result(re: R.Regex, +c: U32, bits: R.Bits, got: Bytes.Bytes & Maybe<&2, U32>) -> pick.with(re, c, bits, got):
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  (_, _) = got
  {==}

def pick(+re: R.Regex, b: Bytes.Bytes, +c: U32, bits: R.Bits) ->
    {must(re, b, Some{bits}, c) == confirm(re, R.rev.candidates(16n, R.rev.seek(Bytes.find(b, Find.needle(c)), None{}), Find.needle(c), bits)) : Answer()}:
  R.Regex{prog, fuel, slots, start, lead, b0, asc, plain, m, rv, ns, nb, gate} = re
  pick.result(R.Regex{prog, fuel, slots, start, lead, b0, asc, plain, m, rv, ns, nb, gate}, c, bits, Bytes.find(b, Find.needle(c)))

def direct(re: R.Regex, +t: T.Tree<U32>, +len: U32, +c: U32, +w: U32,
    found: Find.Found<t, len, c, 0, w>) ->
    {must(re, Bytes.Bytes{len, T.reify(U32, t)}, None{}, c) == run(re, Bytes.Bytes{len, T.reify(U32, t)}) : Answer()}:
  R.Regex{+prog, +fuel, +slots, +start, +lead, _, +asc, +plain, _, _, _, _, _} = re
  Find.Found{+i, eq, _, _} = found
  -b : Bytes.Bytes = Bytes.Bytes{len, T.reify(U32, t)}
  %Block.from_zero(len, t, Find.needle(c)) :
    {R.exec.bytes.candidate(_, plain, prog, fuel, init(slots), start, asc, lead, False{}, slots) ==
      R.exec.bytes.run(b, plain, prog, fuel, init(slots), start, asc, lead, False{}, slots) : Answer()}
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find.from(b, Find.needle(c), 0), (b, Some{i}), eq) :
    {R.exec.bytes.candidate(_, plain, prog, fuel, init(slots), start, asc, lead, False{}, slots) ==
      R.exec.bytes.run(b, plain, prog, fuel, init(slots), start, asc, lead, False{}, slots) : Answer()}
  {==}

def round(b: Bytes.Bytes, +i: U32) -> Bytes.Bytes & Maybe<&2, U32>:
  Bytes.Bytes{len, a} = b
  R.need.fromb.k(Some{i}, a, len)

def inside(b: Bytes.Bytes, +i: U32) -> Data:
  Bytes.Bytes{len, _} = b
  N.lt(U32.to_nat(i), U32.to_nat(len))

def origin.inside(+t: T.Tree<U32>, +len: U32, +i: U32, h: Origin.Origin(Some{i}, t, len)) ->
    N.lt(U32.to_nat(i), U32.to_nat(len)):
  (in_range, _) = h
  in_range

type Checked<-re: R.Regex, -b: Bytes.Bytes, -out: Answer(), -bound: U32> is Data:
  Whole{eq: {out == run(re, b) : Answer()}}
  At{index: U32, early: N.le(U32.to_nat(index), U32.to_nat(bound)),
    in_range: inside(b, index),
    boundary: {round(b, index) == (b, Some{index}) : Bytes.Bytes & Maybe<&2, U32>},
    eq: {out == at(re, b, index) : Answer()}}

def confirmed(re: R.Regex, +t: T.Tree<U32>, +len: U32, hit: Maybe<&2, U32>, safe: Bool, +bound: U32,
    early: Reverse.SafeBest((hit, safe), bound), +origin: Origin.Origin(hit, t, len)) ->
    Checked<re, Bytes.Bytes{len, T.reify(U32, t)}, confirm(re, R.RevFound{Bytes.Bytes{len, T.reify(U32, t)}, hit, safe}), bound>:
  match re hit safe:
    case R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} _ False{}:
      Whole{{==}}
    case R.Regex{+prog, +fuel, +slots, +start, +lead, +bits, +asc, +plain, +must, +rev, +need, +needb, +gate} None{} True{}:
      +r : R.Regex = R.Regex{prog, fuel, slots, start, lead, bits, asc, plain, must, rev, need, needb, gate}
      -b : Bytes.Bytes = Bytes.Bytes{len, T.reify(U32, t)}
      Empty.absurd(Checked<r, b, confirm(r, R.RevFound{b, None{}, True{}}), bound>, early)
    case R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} Some{+i} True{}:
      At{i, early, origin.inside(t, len, i, origin), Origin.boundary(t, len, i, origin), {==}}

def origin.start(+t: T.Tree<U32>, +len: U32, +c: U32, +bits: R.Bits) ->
    Origin.observed(R.rev.candidates(16n, R.rev.seek(Bytes.find(Bytes.Bytes{len, T.reify(U32, t)}, Find.needle(c)), None{}), Find.needle(c), bits), t, len):
  %Block.from_zero(len, t, Find.needle(c)) : Origin.observed(R.rev.candidates(16n, R.rev.seek(_, None{}), Find.needle(c), bits), t, len)
  Origin.packed(16n, t, len, c, 0, bits)

def selected(+re: R.Regex, +t: T.Tree<U32>, +len: U32, +c: U32, +bits: R.Bits, +bound: U32,
    got: Reverse.Packed<R.rev.candidates(16n, R.rev.seek(Bytes.find(Bytes.Bytes{len, T.reify(U32, t)}, Find.needle(c)), None{}), Find.needle(c), bits),
      t, len, bound>) ->
    Checked<re, Bytes.Bytes{len, T.reify(U32, t)}, must(re, Bytes.Bytes{len, T.reify(U32, t)}, Some{bits}, c), bound>:
  Reverse.Packed{+hit, +safe, +eq, early} = got
  -b : Bytes.Bytes = Bytes.Bytes{len, T.reify(U32, t)}
  -out = R.rev.candidates(16n, R.rev.seek(Bytes.find(b, Find.needle(c)), None{}), Find.needle(c), bits)
  local : Origin.Origin(hit, t, len) = (%eq : Origin.observed(_, t, len); origin.start(t, len, c, bits))
  %Equal.sym(Answer(), must(re, b, Some{bits}, c), confirm(re, out), pick(re, Bytes.Bytes{len, T.reify(U32, t)}, c, bits)) :
    Checked<re, b, _, bound>
  %Equal.sym(R.RevFound, out, R.RevFound{b, hit, safe}, eq) :
    Checked<re, b, confirm(re, _), bound>
  confirmed(re, t, len, hit, safe, bound, early, local)

def Witness(reverse: Maybe<&2, R.Bits>, +t: T.Tree<U32>, +w: U32, +bound: U32) -> Data:
  match reverse:
    case None{}:
      Unit
    case Some{bits}:
      Reverse.at.witness(Frame.run.model(t, (w + 1 : U32), bits), bound)

def route(reverse: Maybe<&2, R.Bits>, +re: R.Regex, +t: T.Tree<U32>, +len: U32, +c: U32, +w: U32, +bound: U32,
    inside: N.lt(U32.to_nat(w), U32.to_nat(len)), seen: {Hub.find_match(Find.needle(c), t, w) == True{} : Bool},
    proof: Witness(reverse, t, w, bound)) ->
    Checked<re, Bytes.Bytes{len, T.reify(U32, t)}, must(re, Bytes.Bytes{len, T.reify(U32, t)}, reverse, c), bound>:
  match reverse:
    case None{}:
      +hit = Find.from.model(t, len, c, 0, w, N.zero_le(U32.to_nat(w)), inside, seen)
      Whole{direct(re, t, len, c, w, Find.found(t, len, c, 0, w, hit))}
    case Some{+bits}:
      selected(re, t, len, c, bits, bound,
        (%Block.from_zero(len, t, Find.needle(c)) : Reverse.Packed<R.rev.candidates(16n, R.rev.seek(_, None{}), Find.needle(c), bits), t, len, bound>;
          Reverse.packed(16n, t, len, c, 0, w, bits, bound, inside, seen, N.zero_le(U32.to_nat(w)), proof)))

def reversed(+re: R.Regex, +t: T.Tree<U32>, +len: U32, +c: U32, +w: U32, +bits: R.Bits, +bound: U32,
    inside: N.lt(U32.to_nat(w), U32.to_nat(len)), seen: {Hub.find_match(Find.needle(c), t, w) == True{} : Bool},
    trail: Trail.Search(t, (w + 1 : U32), bits, bound)) ->
    Checked<re, Bytes.Bytes{len, T.reify(U32, t)}, must(re, Bytes.Bytes{len, T.reify(U32, t)}, Some{bits}, c), bound>:
  route(Some{bits}, re, t, len, c, w, bound, inside, seen, Trail.run(t, (w + 1 : U32), bits, bound, trail))

type Observed<-re: R.Regex, -b: Bytes.Bytes, -out: Answer()> is Data:
  Rejected{eq: {out == (b, None{}) : Answer()}}
  Begin{eq: {out == run(re, b) : Answer()}}
  Restart{index: U32, in_range: inside(b, index),
    boundary: {round(b, index) == (b, Some{index}) : Bytes.Bytes & Maybe<&2, U32>},
    eq: {out == at(re, b, index) : Answer()}}

def confirmed.result(re: R.Regex, +t: T.Tree<U32>, +len: U32, hit: Maybe<&2, U32>, safe: Bool, +origin: Origin.Origin(hit, t, len)) ->
    Observed<re, Bytes.Bytes{len, T.reify(U32, t)}, confirm(re, R.RevFound{Bytes.Bytes{len, T.reify(U32, t)}, hit, safe})>:
  match re hit safe:
    case R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} _ False{}:
      Begin{{==}}
    case R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} None{} True{}:
      Rejected{{==}}
    case R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} Some{+i} True{}:
      Restart{i, origin.inside(t, len, i, origin), Origin.boundary(t, len, i, origin), {==}}

def reverse.result(+re: R.Regex, +t: T.Tree<U32>, +len: U32, rs: Maybe<&2, U32> & Bool, origin: Origin.observed(Frame.found(t, len, rs), t, len)) ->
    Observed<re, Bytes.Bytes{len, T.reify(U32, t)}, confirm(re, Frame.found(t, len, rs))>:
  (hit, safe) = rs
  confirmed.result(re, t, len, hit, safe, origin)

def observe.reverse(+re: R.Regex, +t: T.Tree<U32>, +len: U32, +c: U32, +bits: R.Bits) ->
    Observed<re, Bytes.Bytes{len, T.reify(U32, t)}, must(re, Bytes.Bytes{len, T.reify(U32, t)}, Some{bits}, c)>:
  b : Bytes.Bytes = Bytes.Bytes{len, T.reify(U32, t)}
  +s = Find.needle(c)
  -raw = R.rev.candidates(16n, R.rev.seek(Bytes.find(b, s), None{}), s, bits)
  rs = Frame.candidates(16n, t, len, Frame.Seek{Hub.find_from_tree(len, t, s, 0), None{}}, s, bits)
  +same : {R.rev.candidates(16n, R.rev.seek(Bytes.find(Bytes.Bytes{len, T.reify(U32, t)}, s), None{}), s, bits) == Frame.found(t, len, rs) : R.RevFound} =
    (%Block.from_zero(len, t, s) : {R.rev.candidates(16n, R.rev.seek(_, None{}), s, bits) == Frame.found(t, len, rs) : R.RevFound}; Reverse.exact(16n, t, len, c, 0, bits))
  %Equal.sym(Answer(), must(re, b, Some{bits}, c), confirm(re, raw), pick(re, b, c, bits)) :
    Observed<re, b, _>
  %Equal.sym(R.RevFound, raw, Frame.found(t, len, rs), same) : Observed<re, b, confirm(re, _)>
  reverse.result(re, t, len, rs,
    (%same : Origin.observed(_, t, len); origin.start(t, len, c, bits)))

def candidate(re: R.Regex, r: Bytes.Bytes & Maybe<&2, U32>) -> Answer():
  R.Regex{prog, fuel, +slots, start, lead, _, asc, plain, _, _, _, _, _} = re
  R.exec.bytes.candidate(r, plain, prog, fuel, init(slots), start, asc, lead, False{}, slots)

def candidate.result(re: R.Regex, hit: Maybe<&2, U32>, -b: Bytes.Bytes) -> Observed<re, b, candidate(re, (b, hit))>:
  match re hit:
    case R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} None{}:
      Rejected{{==}}
    case R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} Some{_}:
      Begin{{==}}

def candidate.must(re: R.Regex, b: Bytes.Bytes, +c: U32) ->
    {must(re, b, None{}, c) == candidate(re, Bytes.find(b, Find.needle(c))) : Answer()}:
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  {==}

def observe.direct(+re: R.Regex, +t: T.Tree<U32>, +len: U32, +c: U32) ->
    Observed<re, Bytes.Bytes{len, T.reify(U32, t)}, must(re, Bytes.Bytes{len, T.reify(U32, t)}, None{}, c)>:
  b : Bytes.Bytes = Bytes.Bytes{len, T.reify(U32, t)}
  +s = Find.needle(c)
  +hit = Hub.find_from_tree(len, t, s, 0)
  %Equal.sym(Answer(), must(re, b, None{}, c), candidate(re, Bytes.find(b, s)), candidate.must(re, b, c)) : Observed<re, b, _>
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find(b, s), (b, hit), Block.find_bridge(len, t, s)) :
    Observed<re, b, candidate(re, _)>
  candidate.result(re, hit, b)

def observe(reverse: Maybe<&2, R.Bits>, +re: R.Regex, +t: T.Tree<U32>, +len: U32, +c: U32) ->
    Observed<re, Bytes.Bytes{len, T.reify(U32, t)}, must(re, Bytes.Bytes{len, T.reify(U32, t)}, reverse, c)>:
  match reverse:
    case None{}:
      observe.direct(re, t, len, c)
    case Some{+bits}:
      observe.reverse(re, t, len, c, bits)

def from(re: R.Regex, b: Bytes.Bytes, +i: U32) -> Answer():
  R.Regex{prog, fuel, +slots, start, lead, _, asc, plain, _, _, _, _, _} = re
  R.exec.bytes.from(b, i, plain, prog, fuel, init(slots), start, asc, lead, False{}, slots)

def fields(re: R.Regex) -> Maybe<&2, U32> & Maybe<&2, R.Bits>:
  R.Regex{_, _, _, _, _, _, _, _, c, bits, _, _, _} = re
  (c, bits)

def choose.maybe(re: R.Regex, b: Bytes.Bytes, m: Maybe<&2, U32>, rev: Maybe<&2, R.Bits>) -> Answer():
  R.Regex{prog, fuel, +slots, start, lead, _, asc, plain, _, _, _, _, _} = re
  R.exec.bytes.must(m, rev, b, plain, prog, fuel, init(slots), start, asc, lead, False{}, slots)

def choose(re: R.Regex, b: Bytes.Bytes, m: Maybe<&2, U32> & Maybe<&2, R.Bits>) -> Answer():
  (c, rev) = m
  choose.maybe(re, b, c, rev)

def actual.must(+re: R.Regex, b: Bytes.Bytes) -> Answer():
  choose(re, b, fields(re))

def choose.none(re: R.Regex, b: Bytes.Bytes, +rev: Maybe<&2, R.Bits>) -> {choose.maybe(re, b, None{}, rev) == run(re, b) : Answer()}:
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  {==}

def choose.some(re: R.Regex, b: Bytes.Bytes, +c: U32, +rev: Maybe<&2, R.Bits>) -> {choose.maybe(re, b, Some{c}, rev) == must(re, b, rev, c) : Answer()}:
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  {==}

def pick.need(re: R.Regex, r: Bytes.Bytes & Maybe<&2, U32>) -> Answer():
  R.Regex{prog, fuel, +slots, start, lead, _, asc, plain, m, rev, _, _, _} = re
  R.exec.bytes.need(r, m, rev, plain, prog, fuel, init(slots), start, asc, lead, False{}, slots)

def byte.need(re: R.Regex) -> Maybe<&2, R.Need>:
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, n, _} = re
  n

def exec(re: R.Regex, b: Bytes.Bytes) ->
    {R.exec.bytes(re, b, False{}) == pick.need(re, R.need.atb(byte.need(re), b)) : Answer()}:
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  {==}

def pick.none(re: R.Regex, b: Bytes.Bytes) -> {pick.need(re, (b, None{})) == (b, None{}) : Answer()}:
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  {==}

def pick.zero(zero: Bool, -b: Bytes.Bytes, +i: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +slots: Nat,
    +start: Maybe<&2, List<&2, R.Inst>>, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>,
    +plain: Bool, +m: Maybe<&2, U32>, +rev: Maybe<&2, R.Bits>) ->
    {R.exec.bytes.zero(zero, i, m, rev, b, plain, prog, fuel, init(slots), start, asc, lead, False{}, slots) ==
      Bool.pick(Answer(), zero, R.exec.bytes.must(m, rev, b, plain, prog, fuel, init(slots), start, asc, lead, False{}, slots),
        R.exec.bytes.from(b, i, plain, prog, fuel, init(slots), start, asc, lead, False{}, slots)) : Answer()}:
  match zero:
    case True{}:
      {==}
    case False{}:
      {==}

def pick.some(re: R.Regex, b: Bytes.Bytes, +i: U32) ->
    {pick.need(re, (b, Some{i})) ==
      Bool.pick(Answer(), U32.is_eq(i, 0), actual.must(re, b), from(re, b, i)) : Answer()}:
  R.Regex{+prog, +fuel, +slots, +start, +lead, +bits, +asc, +plain, +m, +rev, +n, +nb, +gate} = re
  pick.zero(U32.is_eq(i, 0), b, i, prog, fuel, slots, start, lead, asc, plain, m, rev)
