import Base
import ./regex.bend as R
import ./capture-dfa-advance-proof.bend as A
import ./byte-required-find-proof.bend as Find
import ./byte-reverse-frame-proof.bend as Frame
import ./byte-reverse-witness-proof.bend as Reverse
import ./byte-reverse-origin-proof.bend as Origin
import ./byte-reverse-trail-proof.bend as Trail
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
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
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find(b, Find.needle(c)), (b, Some{i}), eq) :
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

def selected(+re: R.Regex, +t: T.Tree<U32>, +len: U32, +c: U32, +bits: R.Bits, +bound: U32,
    got: Reverse.Packed<R.rev.candidates(16n, R.rev.seek(Bytes.find(Bytes.Bytes{len, T.reify(U32, t)}, Find.needle(c)), None{}), Find.needle(c), bits),
      t, len, bound>) ->
    Checked<re, Bytes.Bytes{len, T.reify(U32, t)}, must(re, Bytes.Bytes{len, T.reify(U32, t)}, Some{bits}, c), bound>:
  Reverse.Packed{+hit, +safe, +eq, early} = got
  -b : Bytes.Bytes = Bytes.Bytes{len, T.reify(U32, t)}
  -out = R.rev.candidates(16n, R.rev.seek(Bytes.find(b, Find.needle(c)), None{}), Find.needle(c), bits)
  local : Origin.Origin(hit, t, len) = (%eq : Origin.observed(_, t, len); Origin.packed(16n, t, len, c, 0, bits))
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
      selected(re, t, len, c, bits, bound, Reverse.packed(16n, t, len, c, 0, w, bits, bound, inside, seen, N.zero_le(U32.to_nat(w)), proof))

def reversed(+re: R.Regex, +t: T.Tree<U32>, +len: U32, +c: U32, +w: U32, +bits: R.Bits, +bound: U32,
    inside: N.lt(U32.to_nat(w), U32.to_nat(len)), seen: {Hub.find_match(Find.needle(c), t, w) == True{} : Bool},
    trail: Trail.Search(t, (w + 1 : U32), bits, bound)) ->
    Checked<re, Bytes.Bytes{len, T.reify(U32, t)}, must(re, Bytes.Bytes{len, T.reify(U32, t)}, Some{bits}, c), bound>:
  route(Some{bits}, re, t, len, c, w, bound, inside, seen, Trail.run(t, (w + 1 : U32), bits, bound, trail))
