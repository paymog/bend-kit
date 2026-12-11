import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/search-proof.bend as Search
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-search-extend-proof.bend as Find
import ./packed-search-resume-proof.bend as Resume
import ./packed-shift-hit-proof.bend as Packed
import ./search-shift-proof.bend as Shift
import ./held-search-proof.bend as Held
import ./keep-proof.bend as Keep
import ./drop-size-proof.bend as Size
import ./packed-drop-append-proof.bend as Drop
import ./parser-step-proof.bend as Step

def observe(+a: Bytes.View, +b: Bytes.View, h: {Bytes.wire(a) == Bytes.wire(b) : B.Bytes}) ->
    {Bytes.observe(a) == Bytes.observe(b) : String}:
  %Step.observe(a) : {_ == Bytes.observe(b) : String}
  %Step.observe(b) : {B.to_string(Bytes.wire(a)) == _ : String}
  Equal.cong(B.Bytes, String, B.to_string, Bytes.wire(a), Bytes.wire(b), h)

def Synced(+v: Bytes.View, +d: String, +p: U32) -> Type:
  {Search.seek(Bytes.observe(v), d, 0n) == Shift.shifted(U32.to_nat(p), Search.seek(Bytes.observe(Slice.drop(v, p)), d, 0n)) : Maybe<&2, Nat>}

def held_text(+v: Bytes.View, +d: String, +p: U32,
    +hit: {Search.seek(Bytes.observe(v), d, 0n) == Some{U32.to_nat(p)} : Maybe<&2, Nat>}, info: Slice.DropFacts(v, p)) -> Synced(v, d, p):
  (text, valid) = info
  +s = Bytes.observe(v)
  +k = U32.to_nat(p)
  +r = Bytes.observe(Slice.drop(v, p))
  %Equal.sym(String, r, String.drop(s, k), text) :
    {Search.seek(s, d, 0n) == Shift.shifted(k, Search.seek(_, d, 0n)) : Maybe<&2, Nat>}
  %Equal.sym(Maybe<&2, Nat>, Search.seek(String.drop(s, k), d, 0n), Some{0n}, Held.dropped(d, s, k, hit)) :
    {Search.seek(s, d, 0n) == Shift.shifted(k, _) : Maybe<&2, Nat>}
  %Equal.sym(Nat, Nat.add(k, 0n), k, N.add_zero(k)) : {Search.seek(s, d, 0n) == Some{_} : Maybe<&2, Nat>}
  hit

def missed(+a: Bytes.View, +b: Bytes.View, +d: String, +k: U32, +bound: Nat, +ca: Bytes.Canonical(a), +cb: Bytes.Canonical(b),
    +wide: N.le(bound, L.pow2(32n)), +room: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound),
    width: {String.length(d) == 1n+U32.to_nat(k) : Nat}, absent: {Search.seek(Bytes.observe(a), d, 0n) == None{} : Maybe<&2, Nat>}) ->
    Synced(Bytes.append(a, b), d, Keep.cut(a, k)):
  +v = Bytes.append(a, b)
  +p = Keep.cut(a, k)
  +r = Slice.drop(v, p)
  +q = Slice.drop(a, p)
  +t = Bytes.append(q, b)
  wire : {Bytes.wire(r) == Bytes.wire(t) : B.Bytes} = (
    %Bytes.bridge(q, b) : {Bytes.wire(r) == _ : B.Bytes}
    Drop.append(a, b, p, bound, wide, ca, cb, room, Keep.cut_le(a, k)))
  %Equal.sym(String, Bytes.observe(r), Bytes.observe(t), observe(r, t, wire)) :
    {Search.seek(Bytes.observe(v), d, 0n) == Shift.shifted(U32.to_nat(p), Search.seek(_, d, 0n)) : Maybe<&2, Nat>}
  Resume.resume(a, b, d, k, bound, ca, cb, wide, room, absent, width)

def relation(+v: Bytes.View, +d: String, +p: U32, +bound: Nat, +cv: Bytes.Canonical(v), +fv: Bytes.room(Bytes.count(v), bound),
    +wide: N.le(bound, L.pow2(32n)), nf: N.lt(String.length(d), bound),
    aligned: Synced(v, d, p), info: Slice.DropFacts(v, p)) -> Packed.Shifted<v, Slice.drop(v, p), p, d>:
  (text, valid) = info
  Packed.bridge(v, Slice.drop(v, p), p, d, bound, cv, valid, fv, Size.room(v, p, bound, fv), wide, nf, aligned)

def aligned(+v: Bytes.View, +d: String, +p: U32, +bound: Nat, +cv: Bytes.Canonical(v), +fv: Bytes.room(Bytes.count(v), bound),
    +wide: N.le(bound, L.pow2(32n)), nf: N.lt(String.length(d), bound), same: Synced(v, d, p)) -> Packed.Shifted<v, Slice.drop(v, p), p, d>:
  relation(v, d, p, bound, cv, fv, wide, nf, same, Slice.drop_facts(v, p, bound, cv, fv, wide))
