import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ./protobuf.bend as P
import ./state-view-proof.bend as S
import ./field-wire-proof.bend as Field
import ./decode-ledger-proof.bend as Ledger
import ./decode-headroom-proof.bend as Room
import ./decode-accepted-proof.bend as Accept
import ./decode-wire-proof.bend as Wire
import ./roundtrip-proof.bend as Roundtrip
import ./varint-wire-capacity-proof.bend as Cap

def Normalized(+cap: U32, +d: Nat, r: Result<&2, &1, P.Error, List<&1, P.Field>>) -> Type:
  match r:
    case Fail{e}: Unit
    case Done{fs}:
      {Roundtrip.recover(fs, cap, d) == Done{fs} : Result<&2, &1, P.Error, List<&1, P.Field>>}

def normalized_fields(+cap: U32, +d: Nat, +n: U32, +bound: Nat, -fs: List<&1, P.Field>, +v: List<&2, S.FieldView>,
    wide: N.le(bound, L.pow2(32n)), room: N.lt(Nat.add(U32.to_nat(n), 3n), bound), fit: N.le(U32.to_nat(n), Cap.cap_at(cap)),
    eq: {S.reify(v) == fs : List<&1, P.Field>}, valid: Field.Valid(v, d), +sized: N.le(Ledger.size(v), U32.to_nat(n))) ->
    Roundtrip.Representable(fs, cap, d):
  +k = Ledger.size(v)
  +lim = U32.to_nat(n)
  enough : Roundtrip.Fits(v, cap) = N.le_trans(k, lim, Cap.cap_at(cap), sized, fit)
  margin : N.lt(Nat.add(k, 3n), bound) =
    N.lt_of_le_of_lt(Nat.add(k, 3n), Nat.add(lim, 3n), bound, N.add_le_add_right(k, lim, 3n, sized), room)
  (v, (bound, (eq, (valid, (enough, (margin, wide))))))

def accepted(+cap: U32, +d: Nat, +n: U32, +bound: Nat,
    wide: N.le(bound, L.pow2(32n)), room: N.lt(Nat.add(U32.to_nat(n), 3n), bound), fit: N.le(U32.to_nat(n), Cap.cap_at(cap)),
    r: Result<&2, &1, P.Error, List<&1, P.Field>>, h: Accept.Accepted(d, n, r)) -> Normalized(cap, d, r):
  match r:
    case Fail{e}: Unit{}
    case Done{fs}:
      (+v, (eq, (valid, sized))) = h
      Roundtrip.roundtrip(fs, cap, d, normalized_fields(cap, d, n, bound, fs, v, wide, room, fit, eq, valid, sized))

def at_limit(ok: Bool, +n: U32, +t: Tree.Tree<U32>, +cap: U32, +d: Nat, +m: U32, +pad: U32,
    +cap_room: {U32.is_le(2147483647, U32.sub(m, pad)) == True{} : Bool}, +pad_room: {U32.is_le(pad, m) == True{} : Bool}, +ep: {U32.to_nat(pad) == 4n : Nat},
    e: {U32.is_le(n, U32.min(cap, 2147483647)) == ok : Bool}) ->
    Normalized(cap, d, P.decode.limit(ok, B.Bytes{n, Tree.reify(U32, t)}, n, d)):
  match ok:
    case False{}: Unit{}
    case True{}:
      +lim = U32.min(cap, 2147483647)
      +bound = U32.to_nat(m)
      +fit : N.le(U32.to_nat(n), Cap.cap_at(cap)) =
        (%Equal.sym(Bool, Nat.is_le(U32.to_nat(n), U32.to_nat(lim)), U32.is_le(n, lim), L.u32_le_nat_sym(n, lim)) : {_ == True{} : Bool}; e)
      +max = Wire.le_max(n, cap, 2147483647, fit)
      +room = Room.slack(n, m, pad, ep, Room.fits(n, 2147483647, m, pad, cap_room, pad_room, max))
      +wide = Room.wide(m)
      accepted(cap, d, n, bound, wide, room, fit,
        P.decode.go(1n+U32.to_nat(n), P.decode.state(B.Cursor.new(B.Bytes{n, Tree.reify(U32, t)}), d, Nil{}, Nil{})), Accept.start(d, n, t, bound, wide, room))

def buffer(+n: U32, -buf: Array<U32>, +cap: U32, +d: Nat, input: Tree.Snapshot(U32, buf)) -> Normalized(cap, d, P.decode(B.Bytes{n, buf}, cap, d)):
  match input:
    case Tuple{+t, Tuple{eq, original}}:
      %eq : Normalized(cap, d, P.decode(B.Bytes{n, _}, cap, d))
      at_limit(U32.is_le(n, U32.min(cap, 2147483647)), n, t, cap, d, 4294967295, 4, {==}, {==}, {==}, {==})

def decode(b: B.Bytes, +cap: U32, +d: Nat) -> Normalized(cap, d, P.decode(b, cap, d)):
  B.Bytes{+n, buf} = b
  buffer(n, buf, cap, d, Tree.snapshot(U32, buf))

def proof(-b: B.Bytes, +cap: U32, +d: Nat, -fs: List<&1, P.Field>,
    parsed: {P.decode(b, cap, d) == Done{fs} : Result<&2, &1, P.Error, List<&1, P.Field>>},
    h: Normalized(cap, d, P.decode(b, cap, d))) ->
    {Roundtrip.recover(fs, cap, d) == Done{fs} : Result<&2, &1, P.Error, List<&1, P.Field>>}:
  %parsed : Normalized(cap, d, _)
  h

def normalize(b: B.Bytes, +cap: U32, +d: Nat, -fs: List<&1, P.Field>,
    parsed: {P.decode(b, cap, d) == Done{fs} : Result<&2, &1, P.Error, List<&1, P.Field>>}) ->
    {Roundtrip.recover(fs, cap, d) == Done{fs} : Result<&2, &1, P.Error, List<&1, P.Field>>}:
  proof(b, cap, d, fs, parsed, decode(b, cap, d))
