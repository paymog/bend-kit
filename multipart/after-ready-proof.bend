import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as StringProof
import ../bytes/search-proof.bend as Search
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-search-extend-proof.bend as Find
import ./packed-suffix-extend-proof.bend as Suffix
import ./suffix-ready-proof.bend as Ready
import ./header-text-proof.bend as Text
import ./boundary-frame-proof.bend as Mark
import ./search-frame-proof.bend as Frame
import ./decode-start-proof.bend as Word

def room_two(+pad: String, +tail: String) -> N.le(2n, String.length(pad ++ ("\r\n" ++ tail))):
  +q = "\r\n" ++ tail
  %Equal.sym(Nat, String.length(pad ++ q), Nat.add(String.length(pad), String.length(q)), StringProof.length_append(pad, q)) : N.le(2n, _)
  N.le_trans(2n, String.length(q), Nat.add(String.length(pad), String.length(q)), N.succ_le_succ(1n, String.length(SCon{Chr{10}, tail}),
    N.succ_le_succ(0n, String.length(tail), N.zero_le(String.length(tail)))), N.le_add_left(String.length(q), String.length(pad)))

def miss_dash(pad: String, +tail: String, h: Text.NoByte(pad, 45)) -> {Search.window("--", pad ++ ("\r\n" ++ tail), 0n) == False{} : Bool}:
  match pad h:
    case SNil{} Unit{}: {==}
    case SCon{Chr{+c}, +rest} Tuple{ne, rem}:
      %Equal.sym(Bool, U32.is_eq(c, 45), False{}, ne) :
        {Bool.and(_, Search.window("-", SCon{Chr{c}, rest ++ ("\r\n" ++ tail)}, 1n)) == False{} : Bool}
      {==}

def open_dash(+v: Bytes.View, +pad: String, +tail: String, +bound: Nat, +valid: Bytes.Canonical(v), +fit: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)),
    +text: {Bytes.observe(v) == pad ++ ("\r\n" ++ tail) : String}, clean: Text.NoByte(pad, 45)) ->
    {B.starts_with(Bytes.wire(v), "--") == (Bytes.wire(v), False{}) : B.Bytes & Bool}:
  +s = Bytes.observe(v)
  +span : N.le(2n, Bytes.count(v)) = (
    %Bytes.visible_length(v, bound, valid, fit, wide) : N.le(2n, _)
    %Equal.sym(String, s, pad ++ ("\r\n" ++ tail), text) : N.le(2n, String.length(_))
    room_two(pad, tail))
  %Equal.sym(B.Bytes & Bool, B.starts_with(Bytes.wire(v), "--"), (Bytes.wire(v), Search.window("--", s, 0n)),
    Find.starts(v, "--", bound, valid, fit, wide, Mark.prefix_bound(v, bound, span, fit), span)) : {_ == (Bytes.wire(v), False{}) : B.Bytes & Bool}
  %Equal.sym(String, s, pad ++ ("\r\n" ++ tail), text) : {(Bytes.wire(v), Search.window("--", _, 0n)) == (Bytes.wire(v), False{}) : B.Bytes & Bool}
  %Equal.sym(Bool, Search.window("--", pad ++ ("\r\n" ++ tail), 0n), False{}, miss_dash(pad, tail, clean)) :
    {(Bytes.wire(v), _) == (Bytes.wire(v), False{}) : B.Bytes & Bool}
  {==}

def index(+v: Bytes.View, +pad: String, +tail: String, +bound: Nat, +valid: Bytes.Canonical(v), +fit: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)),
    nf: N.lt(2n, bound), +text: {Bytes.observe(v) == pad ++ ("\r\n" ++ tail) : String}, clean: Text.NoByte(pad, 13)) ->
    {B.find(Bytes.wire(v), "\r\n") == (Bytes.wire(v), Some{B.count(pad, 0)}) : B.Bytes & Maybe<&2, U32>}:
  +q = "\r\n" ++ tail
  +p = String.length(pad)
  +s = Bytes.observe(v)
  +k = B.count(pad, 0)
  +span : N.le(p, Bytes.count(v)) = (
    %Bytes.visible_length(v, bound, valid, fit, wide) : N.le(p, _)
    %Equal.sym(String, s, pad ++ q, text) : N.le(p, String.length(_))
    %Equal.sym(Nat, String.length(pad ++ q), Nat.add(p, String.length(q)), StringProof.length_append(pad, q)) : N.le(p, _)
    N.le_add_right(p, String.length(q)))
  len = Word.count(pad, bound, wide, N.lt_of_le_of_lt(p, Nat.add(Bytes.count(v), 3n), bound,
    N.le_trans(p, Bytes.count(v), Nat.add(Bytes.count(v), 3n), span, N.le_add_right(Bytes.count(v), 3n)), fit))
  Find.hit(v, "\r\n", k, bound, valid, fit, wide, nf,
    (%Equal.sym(Nat, U32.to_nat(k), p, len) : {Search.seek(s, "\r\n", 0n) == Some{_} : Maybe<&2, Nat>}
    %Equal.sym(String, s, pad ++ q, text) : {Search.seek(_, "\r\n", 0n) == Some{p} : Maybe<&2, Nat>}
    Frame.first_match(pad, q, "\r\n", room_two("", tail), Frame.absent_head(pad, q, 13, "\n", clean), {==})))

type Boundary<-v: Bytes.View> is Type:
  CloseMarker{dash: {B.starts_with(Bytes.wire(v), "--") == (Bytes.wire(v), True{}) : B.Bytes & Bool}, span: N.le(2n, Bytes.count(v))}
  OpenMarker{+i: U32, no_dash: {B.starts_with(Bytes.wire(v), "--") == (Bytes.wire(v), False{}) : B.Bytes & Bool},
    line: {B.find(Bytes.wire(v), "\r\n") == (Bytes.wire(v), Some{i}) : B.Bytes & Maybe<&2, U32>}}

def marker(+v: Bytes.View, +bound: Nat, +valid: Bytes.Canonical(v), +fit: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)),
    nf: N.lt(2n, bound), h: Ready.Ready<Bytes.observe(v), True{}>) -> Boundary<v>:
  match h:
    case Ready.Closing{+tail, +eq, initial}:
      CloseMarker{Mark.marker_dash(v, tail, bound, valid, fit, wide, eq),
        Mark.has_two(v, "--", tail, Bytes.visible_length(v, bound, valid, fit, wide), {==}, eq)}
    case Ready.Opening{+pad, +tail, +eq, cr, dash}:
      OpenMarker{B.count(pad, 0), open_dash(v, pad, tail, bound, valid, fit, wide, eq, dash), index(v, pad, tail, bound, valid, fit, wide, nf, eq, cr)}

def after_tail(+v: Bytes.View, +i: U32, +dlen: U32, +bound: Nat, +room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    nf: N.lt(2n, bound), h: {Suffix.kind(v, i, dlen) == 0 : U32}, info: Slice.DropFacts(v, U32.add(i, dlen))) ->
    Boundary<Slice.drop(v, U32.add(i, dlen))>:
  (eq, valid) = info
  +j = U32.add(i, dlen)
  +tail = Slice.drop(v, j)
  suffix : Ready.Ready<Bytes.observe(tail), True{}> = (
    %Equal.sym(String, Bytes.observe(tail), String.drop(Bytes.observe(v), U32.to_nat(j)), eq) : Ready.Ready<_, True{}>
    Ready.whole(String.drop(Bytes.observe(v), U32.to_nat(j)), h))
  marker(tail, bound, valid, Bytes.room_le(Bytes.count(tail), Bytes.count(v), bound, Slice.size_le(v, j, 4294967295), room), wide, nf, suffix)

def reached(+v: Bytes.View, +i: U32, +dlen: U32, +bound: Nat, valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)),
    nf: N.lt(2n, bound), h: {Suffix.kind(v, i, dlen) == 0 : U32}) -> Boundary<Slice.drop(v, U32.add(i, dlen))>:
  after_tail(v, i, dlen, bound, room, wide, nf, h, Slice.drop_facts(v, U32.add(i, dlen), bound, valid, room, wide))
