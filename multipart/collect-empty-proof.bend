import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as StringProof
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./collect-frame-proof.bend as Empty

def append(+v: Bytes.View, +bound: Nat, +valid: Bytes.Canonical(v), +fit: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)),
    h: Bytes.Facts(v, Slice.packed(""))) -> {B.append(Bytes.wire(v), B.new(0)) == Bytes.wire(v) : B.Bytes}:
  (len, (text, clean)) = h
  +empty = Slice.packed("")
  +a = Bytes.append(v, empty)
  +n = Bytes.count(v)
  +s = Bytes.observe(v)
  %Equal.sym(B.Bytes, B.new(0), Bytes.wire(empty), Empty.empty_bytes()) : {B.append(Bytes.wire(v), _) == Bytes.wire(v) : B.Bytes}
  %Equal.sym(B.Bytes, B.append(Bytes.wire(v), Bytes.wire(empty)), Bytes.wire(a), Bytes.bridge(v, empty)) : {_ == Bytes.wire(v) : B.Bytes}
  Bytes.ext(a, v, clean, valid, bound,
    (%Equal.sym(Nat, Bytes.count(a), Nat.add(n, 0n), len) : Bytes.room(_, bound); %Equal.sym(Nat, Nat.add(n, 0n), n, N.add_zero(n)) : Bytes.room(_, bound); fit), fit, wide,
    Equal.trans(String, Bytes.observe(a), s ++ "", s, text, StringProof.append_nil(s)))

def right_unit(+v: Bytes.View, +bound: Nat, +valid: Bytes.Canonical(v), +fit: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n))) ->
    {B.append(Bytes.wire(v), B.new(0)) == Bytes.wire(v) : B.Bytes}:
  append(v, bound, valid, fit, wide, Bytes.facts(v, Slice.packed(""), bound, valid, Empty.empty_clean(),
    (%Equal.sym(Nat, Nat.add(Bytes.count(v), 0n), Bytes.count(v), N.add_zero(Bytes.count(v))) : Bytes.room(_, bound); fit), wide))

def after_emit(flag: Bool, +p: Bytes.View, +body: Bytes.View, +n: String, +f: Maybe<&2, String>, +c: Maybe<&2, String>,
    -ps: List<&1, Mp.Part>, -out: List<&1, Mp.Item>, +bound: Nat, hp: Bytes.Canonical(p), hb: Bytes.Canonical(body),
    fp: Bytes.room(Bytes.count(p), bound), fb: Bytes.room(Bytes.count(body), bound), +wide: N.le(bound, L.pow2(32n)),
    e: {U32.is_eq(Slice.width_of(p), 0) == flag : Bool}) ->
    {Mp.collect(Mp.emit(flag, Bytes.wire(p), out), Con{Mp.Part{n, f, c, Bytes.wire(body)}, ps}) ==
      Mp.collect(out, Mp.collect.add(Con{Mp.Part{n, f, c, Bytes.wire(body)}, ps}, Bytes.wire(p))) : List<&1, Mp.Part>}:
  match flag:
    case False{}: {==}
    case True{}:
      %Empty.same_empty(p, bound, hp, fp, wide, e) :
        {Mp.collect(out, Con{Mp.Part{n, f, c, Bytes.wire(body)}, ps}) == Mp.collect(out, Con{Mp.Part{n, f, c, B.append(Bytes.wire(body), _)}, ps}) : List<&1, Mp.Part>}
      %Equal.sym(B.Bytes, B.append(Bytes.wire(body), B.new(0)), Bytes.wire(body), right_unit(body, bound, hb, fb, wide)) :
        {Mp.collect(out, Con{Mp.Part{n, f, c, Bytes.wire(body)}, ps}) == Mp.collect(out, Con{Mp.Part{n, f, c, _}, ps}) : List<&1, Mp.Part>}
      {==}
