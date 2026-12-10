import Base
import ./regex.bend as R
import ./byte-literal-proof.bend as Search
import ./byte-anchor-loop-proof.bend as Scan
import ./byte-boundary-partition-proof.bend as Boundary
import ./byte-mask-proof.bend as Mask
import ./utf8-aligned-proof.bend as Align
import ../encoding/encoding.bend as E
import ../encoding/utf8-arithmetic-proof.bend as A
import ../encoding/utf8-spec.bend as S
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def restart(far: Maybe<&2, U32>, +k: U32) -> U32:
  match far:
    case None{}:
      0
    case Some{+d}:
      Bool.pick(U32, U32.is_le(d, k), (k - d : U32), 0)

def start.eq(+far: Maybe<&2, U32>, +k: U32) -> {R.need.from(Some{k}, far) == Some{restart(far, k)} : Maybe<&2, U32>}:
  match far:
    case None{}:
      {==}
    case Some{_}:
      {==}

def start.within(fits: Bool, +d: U32, +k: U32, e: {U32.is_le(d, k) == fits : Bool}) ->
    N.le(U32.to_nat(Bool.pick(U32, fits, (k - d : U32), 0)), U32.to_nat(k)):
  match fits:
    case False{}:
      N.zero_le(U32.to_nat(k))
    case True{}:
      %Equal.sym(Nat, U32.to_nat((k - d : U32)), Nat.sub(U32.to_nat(k), U32.to_nat(d)), L.u32_sub_nat(k, d, A.le.nat(d, k, e))) :
        N.le(_, U32.to_nat(k))
      N.sub_le(U32.to_nat(k), U32.to_nat(d))

def start.before(far: Maybe<&2, U32>, +k: U32) -> N.le(U32.to_nat(restart(far, k)), U32.to_nat(k)):
  match far:
    case None{}:
      N.zero_le(U32.to_nat(k))
    case Some{+d}:
      start.within(U32.is_le(d, k), d, k, {==})

def PackedResult() -> Type:
  Bytes.Bytes & Maybe<&2, U32>

def literal.frame(+t: T.Tree<U32>, +len: U32, +far: Maybe<&2, U32>, +k: U32, -got: Search.Find(),
    e: {got == (T.reify(U32, t), Some{k}) : Search.Find()}) ->
    {R.need.fromb(got, far, len) == R.need.fromb.k(Some{restart(far, k)}, T.reify(U32, t), len) : PackedResult()}:
  %Equal.sym(Search.Find(), got, (T.reify(U32, t), Some{k}), e) :
    {R.need.fromb(_, far, len) == R.need.fromb.k(Some{restart(far, k)}, T.reify(U32, t), len) : PackedResult()}
  %Equal.sym(Maybe<&2, U32>, R.need.from(Some{k}, far), Some{restart(far, k)}, start.eq(far, k)) :
    {R.need.fromb.k(_, T.reify(U32, t), len) == R.need.fromb.k(Some{restart(far, k)}, T.reify(U32, t), len) : PackedResult()}
  {==}

def Route(+need: R.Need, b: Bytes.Bytes) -> PackedResult():
  R.need.atb(Some{need}, b)

type Routed<-whole: String, -need: R.Need, -witness: U32> is Data:
  Routed{pre: String, suffix: String, split: {whole == pre ++ suffix : String},
    before: N.le(U32.to_nat(Align.byte.pos(pre)), U32.to_nat(witness)),
    ran: {Route(need, E.utf8.encode(whole)) == (E.utf8.encode(whole), Some{Align.byte.pos(pre)}) : PackedResult()}}

def use.round(+whole: String, +need: R.Need, +witness: U32, +cut: U32,
    bridge: {Route(need, E.utf8.encode(whole)) == R.need.fromb.k(Some{cut}, T.reify(U32, Packed.from_string(S.encode(whole))), Local.count(S.encode(whole), 0)) : PackedResult()},
    early: N.le(U32.to_nat(cut), U32.to_nat(witness)), got: Boundary.Rounded<whole, cut>) -> Routed<whole, need, witness>:
  Boundary.Rounded{+pre, suf, split, before, ran} = got
  +i = Align.byte.pos(pre)
  Routed{pre, suf, split, N.le_trans(U32.to_nat(i), U32.to_nat(cut), U32.to_nat(witness), before, early),
    Equal.trans(PackedResult(), Route(need, E.utf8.encode(whole)),
      R.need.fromb.k(Some{cut}, T.reify(U32, Packed.from_string(S.encode(whole))), Local.count(S.encode(whole), 0)),
      (E.utf8.encode(whole), Some{i}), bridge, ran)}

def packed.route(+need: R.Need, -b: Bytes.Bytes, +len: U32, -a: Array<U32>,
    same: {b == Bytes.Bytes{len, a} : Bytes.Bytes}) -> {Route(need, b) == Route(need, Bytes.Bytes{len, a}) : PackedResult()}:
  Equal.cong(Bytes.Bytes, PackedResult(), x => Route(need, x), b, Bytes.Bytes{len, a}, same)

def Lits() -> Data:
  List<&2, Search.Literal()>

def anchors(ls: Lits()) -> List<&2, R.Anc>:
  R.lits.ancs(ls, True{})

def retreat(+ls: Lits(), f: Maybe<&2, U32>) -> Maybe<&2, U32>:
  R.mx.add(Some{R.ancs.big(anchors(ls), 0)}, f)

def encode.hit(+whole: String, +ls: Lits(), +f: Maybe<&2, U32>, +witness: U32, +limit: Nat,
    +fit: N.le(limit, L.pow2(32n)), +bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    valid: S.scalars(whole), inside: N.lt(U32.to_nat(witness), String.length(S.encode(whole))),
    hit: Scan.Answer<Packed.from_string(S.encode(whole)), witness,
      R.bfind.start(T.reify(U32, Packed.from_string(S.encode(whole))), Local.count(S.encode(whole), 0), anchors(ls))>) ->
    Routed<whole, R.Need{ls, f}, witness>:
  Scan.FoundAt{+got, ran, came} = hit
  +t = Packed.from_string(S.encode(whole))
  +len = Local.count(S.encode(whole), 0)
  -a = T.reify(U32, t)
  +far = retreat(ls, f)
  +cut = restart(far, got)
  +early = N.le_trans(U32.to_nat(cut), U32.to_nat(got), U32.to_nat(witness), start.before(far, got), came)
  +within = N.lt_of_le_of_lt(U32.to_nat(cut), U32.to_nat(witness), String.length(S.encode(whole)), early, inside)
  +need : R.Need = R.Need{ls, f}
  -buf : Bytes.Bytes = E.utf8.encode(whole)
  bridge = Equal.trans(PackedResult(), Route(need, buf), Route(need, Bytes.Bytes{len, a}), R.need.fromb.k(Some{cut}, a, len),
    packed.route(need, buf, len, a, Align.packed.source(whole, limit, fit, bound)),
    literal.frame(t, len, far, got, R.bfind.start(a, len, anchors(ls)), ran))
  use.round(whole, need, witness, cut, bridge, early, Boundary.rounded(whole, cut, limit, fit, bound, within, valid))

def bounded(+whole: String, +ls: Lits(), +witness: U32, +member_at: Nat, +limit: Nat, +len: U32,
    +fit: N.le(limit, L.pow2(32n)), bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    +e: {U32.to_nat(len) == String.length(S.encode(whole)) : Nat},
    inside: N.lt(U32.to_nat(witness), String.length(S.encode(whole))),
    member: Mask.At(R.ancs.sets(anchors(ls), Nil{}), member_at, Packed.peek(Packed.from_string(S.encode(whole)), witness)),
    found: {Search.any(anchors(ls), Packed.from_string(S.encode(whole)), len, witness, False{}) == True{} : Bool}) ->
    Scan.Answer<Packed.from_string(S.encode(whole)), witness,
      R.bfind.start(T.reify(U32, Packed.from_string(S.encode(whole))), len, anchors(ls))>:
  +t = Packed.from_string(S.encode(whole))
  pad : N.lt(Nat.add(U32.to_nat(len), 3n), limit) = (%Equal.sym(Nat, U32.to_nat(len), String.length(S.encode(whole)), e) : N.lt(Nat.add(_, 3n), limit); bound)
  at : N.lt(U32.to_nat(witness), U32.to_nat(len)) = (%Equal.sym(Nat, U32.to_nat(len), String.length(S.encode(whole)), e) : N.lt(U32.to_nat(witness), _); inside)
  Scan.start.at(t, len, anchors(ls), witness, member_at, limit, fit, pad, at, member, found)

# The shipped router retains the original encoding and starts at a scalar
# boundary no later than a witnessed anchor in the generated scan.
def witnessed(+whole: String, +ls: Lits(), +far: Maybe<&2, U32>, +witness: U32, +member_at: Nat, +limit: Nat,
    +fit: N.le(limit, L.pow2(32n)), +bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    valid: S.scalars(whole), +inside: N.lt(U32.to_nat(witness), String.length(S.encode(whole))),
    member: Mask.At(R.ancs.sets(anchors(ls), Nil{}), member_at, Packed.peek(Packed.from_string(S.encode(whole)), witness)),
    found: {Search.any(anchors(ls), Packed.from_string(S.encode(whole)), Local.count(S.encode(whole), 0), witness, False{}) == True{} : Bool}) ->
    Routed<whole, R.Need{ls, far}, witness>:
  +enc = S.encode(whole)
  +len = Local.count(enc, 0)
  encode.hit(whole, ls, far, witness, limit, fit, bound, valid, inside,
    bounded(whole, ls, witness, member_at, limit, len, fit, bound, Packed.canonical_length(enc, limit, bound, fit), inside, member, found))
