import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ./pure.bend as J
import ./wire-replay-proof.bend as WireReplay
import ./wire-step-proof.bend as WireStep
import ./wire-model.bend as WireModel
import ./wire-proof.bend as Wire
import ./wire-prefix-model.bend as Prefix
import ./wire-prefix-replay-proof.bend as PrefixReplay
import ./wire-prefix-bytes-proof.bend as PrefixBytes
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../bytes/bytes.bend as Local

# The wire lift groups little-endian header octets into the symbolic model's
# fields. Replay agrees on every payload application, the tail, and the cursor.

def cat(xs: List<&2, U32>, ys: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, xs, ys)

# Every payload in rs is at most max octets long.
def fit(+max: U32, rs: List<&2, List<&2, U32>>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{p, t}:
      Bool.and(Nat.is_le(List.length(&2, U32, p), U32.to_nat(max)), fit(max, t))

def records(r: J.Recovery<&2, List<&2, U32>, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  J.Recovery{rs, t, s} = r
  rs

def rest(r: J.Recovery<&2, List<&2, U32>, List<&2, U32>>) -> List<&2, U32>:
  J.Recovery{rs, t, s} = r
  s

# Each record of rs after its header in hs, one after another.
def weave(rs: List<&2, List<&2, U32>>, hs: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match rs hs:
    case Nil{} u:
      Nil{}
    case Con{p, t} Nil{}:
      cat(p, weave(t, Nil{}))
    case Con{p, t} Con{h, u}:
      cat(h, cat(p, weave(t, u)))

def Rec() -> Type:
  J.Recovery<&2, List<&2, U32>, List<&2, U32>>

def folded(~A: Type, ~step: A -> WireStep.Octets() -> A, r: Rec(), acc: A) -> J.Replay<A, WireStep.Octets()>:
  J.Recovery{rs, tail, rest} = r
  J.Replay{List.foldl(~&2, ~WireStep.Octets(), ~A, ~step, rs, acc), tail, rest}

def replays(~A: Type, ~step: A -> WireStep.Octets() -> A, +max: U32, +len: U32, -buf: Array<U32>, -acc: A) -> Type:
  +n = J.fuel(len)
  -xs = WireModel.lift(n, Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf})))
  {WireReplay.bytes_observation(A, J.replay.bytes(~A, ~WireReplay.byte_step(~A, ~step), max, Bytes.Bytes{len, buf}, acc)) ==
   WireReplay.list_observation(A, U32.to_nat(len), folded(~A, ~step, J.list.recover(n, max, xs), acc)) : WireReplay.Observation<A>}

# A complete log emitted by the shipped writer replays all records in order.
law roundtrip:
  for ~A: Type
  for ~step: A -> Prefix.Octets() -> A
  for +max: U32
  for +len: U32
  for buf: Array<U32>
  for rs: List<&1, Bytes.Bytes>
  for +limit: Nat
  for canonical: {Local.canonical(Local.Bytes{len, buf}) == True{} : Bool}
  for bound: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit)
  for fits: MNat.le(limit, L.pow2(32n))
  for valid: Prefix.valid(rs, limit)
  for sizes: PrefixReplay.Fits(max, Prefix.payloads(rs))
  for size: {WireModel.len(Prefix.written(rs)) == U32.to_nat(len) : Nat}
  for same: {Prefix.written(rs) == Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf})) : Prefix.Octets()}
  for -acc: A
  PrefixBytes.roundtrips(~A, ~step, max, len, buf, rs, acc)

# Every byte cut of a writer-produced log replays exactly its complete frames.
# The tail is Torn inside a frame and Clean at a frame boundary, including zero.
law torn:
  for ~A: Type
  for ~step: A -> Prefix.Octets() -> A
  for +max: U32
  for +len: U32
  for buf: Array<U32>
  for rs: List<&1, Bytes.Bytes>
  for +limit: Nat
  for canonical: {Local.canonical(Local.Bytes{len, buf}) == True{} : Bool}
  for bound: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit)
  for fits: MNat.le(limit, L.pow2(32n))
  for valid: Prefix.valid(rs, limit)
  for sizes: PrefixReplay.Fits(max, Prefix.payloads(rs))
  for cut: MNat.le(U32.to_nat(len), WireModel.len(Prefix.written(rs)))
  for part: {WireModel.take(Prefix.written(rs), U32.to_nat(len)) == Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf})) : Prefix.Octets()}
  for -acc: A
  PrefixBytes.refines(~A, ~step, max, len, buf, rs, acc)

# On arbitrary canonical input, replay folds exactly the recovered records in
# order, then reports the same tail and committed offset as recovery.
law replay:
  for ~A: Type
  for ~step: A -> WireStep.Octets() -> A
  for +max: U32
  for +len: U32
  for buf: Array<U32>
  for canonical: {Local.canonical(Local.Bytes{len, buf}) == True{} : Bool}
  for +limit: Nat
  for bound: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit)
  for fits: MNat.le(limit, L.pow2(32n))
  for -acc: A
  replays(~A, ~step, max, len, buf, acc)

# The shipped Bytes reader and list model agree on the committed prefix.
law replay_bytes:
  for ~A: Type
  for ~step: A -> WireStep.Octets() -> A
  for +max: U32
  for +len: U32
  for buf: Array<U32>
  for valid: {Local.canonical(Local.Bytes{len, buf}) == True{} : Bool}
  for +limit: Nat
  for bound: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit)
  for fits: MNat.le(limit, L.pow2(32n))
  for -acc: A
  WireReplay.agrees(~A, ~step, max, len, buf, acc)

# The remaining laws specify the symbolic frames and parser. n is the budget.

# A whole frame whose payload d fails the checksum written for p stops recovery as corrupt,
# whatever follows it. A torn-looking tail after it does not hide it.
law bad_sum:
  for n: Nat
  for +max: U32
  for +rs: List<&2, List<&2, U32>>
  for +p: List<&2, U32>
  for +d: List<&2, U32>
  for +more: List<&2, U32>
  for fits: {fit(max, rs) == True{} : Bool}
  for enough: MNat.le(List.length(&2, List<&2, U32>, rs), n)
  for small: MNat.le(List.length(&2, U32, p), U32.to_nat(max))
  for same: {List.length(&2, U32, d) == List.length(&2, U32, p) : Nat}
  for differ: {U32.is_eq(J.list.crc(d), J.list.crc(p)) == False{} : Bool}
  {J.list.recover(n, max, cat(J.list.log(rs), cat(J.list.head(U32.from_nat(List.length(&2, U32, p)), J.list.crc(p)), cat(d, more)))) == J.Recovery{rs, J.Corrupt{"checksum mismatch"}, cat(J.list.head(U32.from_nat(List.length(&2, U32, p)), J.list.crc(p)), cat(d, more))} : Rec()}

# Length fields that disagree stop recovery as corrupt, whatever follows them.
law bad_len:
  for n: Nat
  for +max: U32
  for +rs: List<&2, List<&2, U32>>
  for +x: U32
  for +y: U32
  for +more: List<&2, U32>
  for fits: {fit(max, rs) == True{} : Bool}
  for enough: MNat.le(List.length(&2, List<&2, U32>, rs), n)
  for differ: {U32.is_eq(y, U32.not(x)) == False{} : Bool}
  {J.list.recover(n, max, cat(J.list.log(rs), cat([x, 0, 0, 0, y, 0, 0, 0], more))) == J.Recovery{rs, J.Corrupt{"length check mismatch"}, cat([x, 0, 0, 0, y, 0, 0, 0], more)} : Rec()}

# A header that claims more than max octets stops recovery as corrupt, whatever follows it.
law over_max:
  for n: Nat
  for +max: U32
  for +rs: List<&2, List<&2, U32>>
  for +x: U32
  for +z: U32
  for +more: List<&2, U32>
  for fits: {fit(max, rs) == True{} : Bool}
  for enough: MNat.le(List.length(&2, List<&2, U32>, rs), n)
  for big: {U32.is_gt(x, max) == True{} : Bool}
  {J.list.recover(n, max, cat(J.list.log(rs), cat(J.list.head(x, z), more))) == J.Recovery{rs, J.Corrupt{"length over max"}, cat(J.list.head(x, z), more)} : Rec()}

# Recovery keeps order and invents nothing: the input is each recovered record after a
# header, in order, then rest. This holds for every input, valid or not.
law slices:
  for n: Nat
  for +max: U32
  for +xs: List<&2, U32>
  exs hs: List<&2, List<&2, U32>>
  {cat(weave(records(J.list.recover(n, max, xs)), hs), rest(J.list.recover(n, max, xs))) == xs : List<&2, U32>}
