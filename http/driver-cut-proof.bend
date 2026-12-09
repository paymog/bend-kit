import Base
import ./pure.bend as Http
import ./head-resume-proof.bend as Head
import ./head-append-proof.bend as Append
import ./head-cut-proof.bend as Cut
import ./head-hit-proof.bend as Hit
import ./packed-chunk-proof.bend as Bulk
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../bytes/lane-proof.bend as Lane
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def head_text(+n: U32, +t: Tree.Tree<U32>, +w: U32) -> String:
  Bytes.to_string(Bulk.slice(n, t, 0, w))

def tail_text(+n: U32, +t: Tree.Tree<U32>, +w: U32) -> String:
  Lane.drop_s(U32.to_nat(w), Bytes.to_string(Head.Buf(n, t)))

def response(+n: U32, +t: Tree.Tree<U32>, +w: U32, +head: Bool, +k: U32, +limit: Nat,
    canon: Head.Canon(n, t), size: Head.Bounded(n, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    within: MNat.le(U32.to_nat(w), U32.to_nat(n))) ->
    {Http.hs.split(head, k, w, n, Bytes.slice(Head.Buf(n, t), 0, w)) ==
      Http.hs.parsed(head, k, Bytes.from_string(tail_text(n, t, w)), Http.parse.res.of(Http.split_at_blank(head_text(n, t, w)), False{}, True{})) : Http.Hs}:
  -src = Head.Buf(n, t)
  -hb = Bulk.slice(n, t, 0, w)
  -rest = Bulk.slice(n, t, w, U32.sub(n, w))
  -parse = Http.parse.res.of(Http.split_at_blank(head_text(n, t, w)), False{}, True{})
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(src, 0, w), (src, hb), Hub.slice_bridge(n, t, 0, w)) :
    {Http.hs.split(head, k, w, n, _) == Http.hs.parsed(head, k, Bytes.from_string(tail_text(n, t, w)), parse) : Http.Hs}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(src, w, U32.sub(n, w)), (src, rest), Hub.slice_bridge(n, t, w, U32.sub(n, w))) :
    {Http.hs.parsed(head, k, Http.bytes.snd(_), parse) == Http.hs.parsed(head, k, Bytes.from_string(tail_text(n, t, w)), parse) : Http.Hs}
  Equal.cong(Bytes.Bytes, Http.Hs, b => Http.hs.parsed(head, k, b, parse), rest, Bytes.from_string(tail_text(n, t, w)),
    Cut.tail_repack(n, t, w, limit, canon, size, fits, within))

def request(+n: U32, +t: Tree.Tree<U32>, +w: U32, +max: Nat, +limit: Nat,
    canon: Head.Canon(n, t), size: Head.Bounded(n, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    within: MNat.le(U32.to_nat(w), U32.to_nat(n))) ->
    {Http.sv.split(max, w, n, Bytes.slice(Head.Buf(n, t), 0, w)) ==
      Http.sv.parsed(max, Http.req.v11(head_text(n, t, w)), Bytes.from_string(tail_text(n, t, w)), Http.parse.got(head_text(n, t, w))) : Http.Turn}:
  -src = Head.Buf(n, t)
  -hb = Bulk.slice(n, t, 0, w)
  -rest = Bulk.slice(n, t, w, U32.sub(n, w))
  +txt = head_text(n, t, w)
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(src, 0, w), (src, hb), Hub.slice_bridge(n, t, 0, w)) :
    {Http.sv.split(max, w, n, _) == Http.sv.parsed(max, Http.req.v11(txt), Bytes.from_string(tail_text(n, t, w)), Http.parse.got(txt)) : Http.Turn}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(src, w, U32.sub(n, w)), (src, rest), Hub.slice_bridge(n, t, w, U32.sub(n, w))) :
    {Http.sv.parsed(max, Http.req.v11(txt), Http.bytes.snd(_), Http.parse.got(txt)) ==
      Http.sv.parsed(max, Http.req.v11(txt), Bytes.from_string(tail_text(n, t, w)), Http.parse.got(txt)) : Http.Turn}
  Equal.cong(Bytes.Bytes, Http.Turn, b => Http.sv.parsed(max, Http.req.v11(txt), b, Http.parse.got(txt)), rest, Bytes.from_string(tail_text(n, t, w)),
    Cut.tail_repack(n, t, w, limit, canon, size, fits, within))

def response_hit(+n: U32, +t: Tree.Tree<U32>, +i: U32, +head: Bool, +k: U32, +limit: Nat,
    +canon: Head.Canon(n, t), +size: Head.Bounded(n, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit),
    +hit: {Bytes.find.from(Head.Buf(n, t), Http.head.blank(), 0) == (Head.Buf(n, t), Some{i}) : Bytes.Bytes & Maybe<&2, U32>}) ->
    {Http.hs.step(head, Http.HsSeek{Head.Buf(n, t), 0, k}) ==
      Http.hs.parsed(head, k, Bytes.from_string(tail_text(n, t, U32.add(i, 4))),
        Http.parse.res.of(Http.split_at_blank(head_text(n, t, U32.add(i, 4))), False{}, True{})) : Http.Hs}:
  +w = U32.add(i, 4)
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find.from(Head.Buf(n, t), Http.head.blank(), 0), (Head.Buf(n, t), Some{i}), hit) :
    {Http.hs.seek(head, k, n, _) == Http.hs.parsed(head, k, Bytes.from_string(tail_text(n, t, w)),
      Http.parse.res.of(Http.split_at_blank(head_text(n, t, w)), False{}, True{})) : Http.Hs}
  response(n, t, w, head, k, limit, canon, size, fits, Cut.cut_width(n, t, i, limit, canon, size, fits, room, hit))

def request_hit(+n: U32, +t: Tree.Tree<U32>, +i: U32, +max: Nat, +cap: U32, +limit: Nat,
    +canon: Head.Canon(n, t), +size: Head.Bounded(n, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit), small: {U32.is_lt(cap, U32.add(i, 4)) == False{} : Bool},
    +hit: {Bytes.find.from(Head.Buf(n, t), Http.head.blank(), 0) == (Head.Buf(n, t), Some{i}) : Bytes.Bytes & Maybe<&2, U32>}) ->
    {Http.sv.head.at(max, cap, 0, Head.Buf(n, t)) ==
      Http.sv.parsed(max, Http.req.v11(head_text(n, t, U32.add(i, 4))),
        Bytes.from_string(tail_text(n, t, U32.add(i, 4))), Http.parse.got(head_text(n, t, U32.add(i, 4)))) : Http.Turn}:
  +w = U32.add(i, 4)
  +txt = head_text(n, t, w)
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find.from(Head.Buf(n, t), Http.head.blank(), 0), (Head.Buf(n, t), Some{i}), hit) :
    {Http.sv.seek(max, cap, n, _) == Http.sv.parsed(max, Http.req.v11(txt), Bytes.from_string(tail_text(n, t, w)), Http.parse.got(txt)) : Http.Turn}
  %Equal.sym(Bool, U32.is_lt(cap, w), False{}, small) :
    {Http.sv.hit.some(_, max, w, n, Head.Buf(n, t)) == Http.sv.parsed(max, Http.req.v11(txt), Bytes.from_string(tail_text(n, t, w)), Http.parse.got(txt)) : Http.Turn}
  request(n, t, w, max, limit, canon, size, fits, Cut.cut_width(n, t, i, limit, canon, size, fits, room, hit))

def tail_join(+a: U32, +x: Tree.Tree<U32>, +b: U32, +y: Tree.Tree<U32>, +w: U32, +limit: Nat,
    +canon: Head.Canon(a, x), +size: Head.Bounded(a, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    within: MNat.le(U32.to_nat(w), U32.to_nat(a)),
    text: {Bytes.to_string(Head.Buf(U32.add(a, b), Packed.append(a, x, b, y))) ==
      Bytes.to_string(Head.Buf(a, x)) ++ Bytes.to_string(Head.Buf(b, y)) : String}) ->
    {tail_text(U32.add(a, b), Packed.append(a, x, b, y), w) == tail_text(a, x, w) ++ Bytes.to_string(Head.Buf(b, y)) : String}:
  +prefix = Bytes.to_string(Head.Buf(a, x))
  +suffix = Bytes.to_string(Head.Buf(b, y))
  +both = Bytes.to_string(Head.Buf(U32.add(a, b), Packed.append(a, x, b, y)))
  +k = U32.to_nat(w)
  %Equal.sym(String, both, prefix ++ suffix, text) :
    {Lane.drop_s(k, _) == Lane.drop_s(k, prefix) ++ suffix : String}
  Cut.drop_prefix(prefix, suffix, k, (%Equal.sym(Nat, String.length(prefix), U32.to_nat(a),
    Append.linked_length(a, x, canon, limit, size, fits)) : MNat.le(k, _); within))

def response_append_of(+a: U32, +x: Tree.Tree<U32>, +b: U32, +y: Tree.Tree<U32>, +i: U32, +head: Bool, +k: U32, +limit: Nat,
    +ca: Head.Canon(a, x), +s1: Head.Bounded(a, limit), +s2: Head.Bounded(U32.add(a, b), limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)), +room: MNat.lt(String.length(Http.head.blank()), limit),
    +in_old: MNat.le(U32.to_nat(U32.add(i, 4)), U32.to_nat(a)),
    hit: {Bytes.find.from(Head.Buf(U32.add(a, b), Packed.append(a, x, b, y)), Http.head.blank(), 0) ==
      (Head.Buf(U32.add(a, b), Packed.append(a, x, b, y)), Some{i}) : Bytes.Bytes & Maybe<&2, U32>},
    facts: Append.ResumeFacts(a, x, b, y)) ->
    {Http.hs.step(head, Http.HsSeek{Head.Buf(U32.add(a, b), Packed.append(a, x, b, y)), 0, k}) ==
      Http.hs.parsed(head, k, Bytes.from_string(tail_text(a, x, U32.add(i, 4)) ++ Bytes.to_string(Head.Buf(b, y))),
        Http.parse.res.of(Http.split_at_blank(head_text(a, x, U32.add(i, 4))), False{}, True{})) : Http.Hs}:
  (+canon, +text) = facts
  +w = U32.add(i, 4)
  +n = U32.add(a, b)
  +t = Packed.append(a, x, b, y)
  +tail = Bytes.to_string(Head.Buf(b, y))
  +old = head_text(a, x, w)
  +new = head_text(n, t, w)
  +r = tail_text(n, t, w)
  +rr = tail_text(a, x, w) ++ tail
  %Equal.sym(Http.Hs, Http.hs.step(head, Http.HsSeek{Head.Buf(n, t), 0, k}),
      Http.hs.parsed(head, k, Bytes.from_string(r), Http.parse.res.of(Http.split_at_blank(new), False{}, True{})),
      response_hit(n, t, i, head, k, limit, canon, s2, fits, room, hit)) :
    {_ == Http.hs.parsed(head, k, Bytes.from_string(rr), Http.parse.res.of(Http.split_at_blank(old), False{}, True{})) : Http.Hs}
  %Equal.sym(String, new, old, Cut.head_same(a, x, n, t, tail, w, limit, ca, canon, s1, s2, fits, in_old, text)) :
    {Http.hs.parsed(head, k, Bytes.from_string(r), Http.parse.res.of(Http.split_at_blank(_), False{}, True{})) ==
      Http.hs.parsed(head, k, Bytes.from_string(rr), Http.parse.res.of(Http.split_at_blank(old), False{}, True{})) : Http.Hs}
  Equal.cong(String, Http.Hs, s => Http.hs.parsed(head, k, Bytes.from_string(s), Http.parse.res.of(Http.split_at_blank(old), False{}, True{})),
    r, rr, tail_join(a, x, b, y, w, limit, ca, s1, fits, in_old, text))

def response_append(+a: U32, +x: Tree.Tree<U32>, +b: U32, +y: Tree.Tree<U32>, +i: U32, +head: Bool, +k: U32, +limit: Nat,
    +ca: Head.Canon(a, x), +cb: Head.Canon(b, y), +sum: Append.SumBound(a, b, limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)), +room: MNat.lt(String.length(Http.head.blank()), limit),
    +hit: {Bytes.find.from(Head.Buf(a, x), Http.head.blank(), 0) == (Head.Buf(a, x), Some{i}) : Bytes.Bytes & Maybe<&2, U32>}) ->
    {Http.hs.step(head, Http.HsSeek{Bytes.append(Head.Buf(a, x), Head.Buf(b, y)), 0, k}) ==
      Http.hs.parsed(head, k, Bytes.from_string(tail_text(a, x, U32.add(i, 4)) ++ Bytes.to_string(Head.Buf(b, y))),
        Http.parse.res.of(Http.split_at_blank(head_text(a, x, U32.add(i, 4))), False{}, True{})) : Http.Hs}:
  +n = U32.add(a, b)
  +t = Packed.append(a, x, b, y)
  +bridged = Hub.append_bridge(a, x, b, y)
  +s1 = Append.left_bound(a, b, limit, sum)
  +s2 = Append.sum_bound(a, b, limit, sum, fits)
  +whole : {Bytes.find.from(Head.Buf(n, t), Http.head.blank(), 0) == (Head.Buf(n, t), Some{i}) : Bytes.Bytes & Maybe<&2, U32>} = (
    %bridged : {Bytes.find.from(_, Http.head.blank(), 0) == (_, Some{i}) : Bytes.Bytes & Maybe<&2, U32>}
    Hit.after_append(a, x, b, y, i, limit, ca, cb, sum, fits, room, hit))
  %Equal.sym(Bytes.Bytes, Bytes.append(Head.Buf(a, x), Head.Buf(b, y)), Head.Buf(n, t), bridged) :
    {Http.hs.step(head, Http.HsSeek{_, 0, k}) ==
      Http.hs.parsed(head, k, Bytes.from_string(tail_text(a, x, U32.add(i, 4)) ++ Bytes.to_string(Head.Buf(b, y))),
        Http.parse.res.of(Http.split_at_blank(head_text(a, x, U32.add(i, 4))), False{}, True{})) : Http.Hs}
  response_append_of(a, x, b, y, i, head, k, limit, ca, s1, s2, fits, room,
    Cut.cut_width(a, x, i, limit, ca, s1, fits, room, hit), whole, Append.facts(a, x, b, y, limit, ca, cb, sum, fits))

def request_append_of(+a: U32, +x: Tree.Tree<U32>, +b: U32, +y: Tree.Tree<U32>, +i: U32, +max: Nat, +cap: U32, +limit: Nat,
    +ca: Head.Canon(a, x), +s1: Head.Bounded(a, limit), +s2: Head.Bounded(U32.add(a, b), limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)), room: MNat.lt(String.length(Http.head.blank()), limit),
    +in_old: MNat.le(U32.to_nat(U32.add(i, 4)), U32.to_nat(a)), small: {U32.is_lt(cap, U32.add(i, 4)) == False{} : Bool},
    hit: {Bytes.find.from(Head.Buf(U32.add(a, b), Packed.append(a, x, b, y)), Http.head.blank(), 0) ==
      (Head.Buf(U32.add(a, b), Packed.append(a, x, b, y)), Some{i}) : Bytes.Bytes & Maybe<&2, U32>},
    facts: Append.ResumeFacts(a, x, b, y)) ->
    {Http.sv.head.at(max, cap, 0, Head.Buf(U32.add(a, b), Packed.append(a, x, b, y))) ==
      Http.sv.parsed(max, Http.req.v11(head_text(a, x, U32.add(i, 4))),
        Bytes.from_string(tail_text(a, x, U32.add(i, 4)) ++ Bytes.to_string(Head.Buf(b, y))), Http.parse.got(head_text(a, x, U32.add(i, 4)))) : Http.Turn}:
  (+canon, +text) = facts
  +w = U32.add(i, 4)
  +n = U32.add(a, b)
  +t = Packed.append(a, x, b, y)
  +tail = Bytes.to_string(Head.Buf(b, y))
  +old = head_text(a, x, w)
  +new = head_text(n, t, w)
  +r = tail_text(n, t, w)
  +rr = tail_text(a, x, w) ++ tail
  %Equal.sym(Http.Turn, Http.sv.head.at(max, cap, 0, Head.Buf(n, t)),
      Http.sv.parsed(max, Http.req.v11(new), Bytes.from_string(r), Http.parse.got(new)),
      request_hit(n, t, i, max, cap, limit, canon, s2, fits, room, small, hit)) :
    {_ == Http.sv.parsed(max, Http.req.v11(old), Bytes.from_string(rr), Http.parse.got(old)) : Http.Turn}
  %Equal.sym(String, new, old, Cut.head_same(a, x, n, t, tail, w, limit, ca, canon, s1, s2, fits, in_old, text)) :
    {Http.sv.parsed(max, Http.req.v11(_), Bytes.from_string(r), Http.parse.got(_)) ==
      Http.sv.parsed(max, Http.req.v11(old), Bytes.from_string(rr), Http.parse.got(old)) : Http.Turn}
  Equal.cong(String, Http.Turn, s => Http.sv.parsed(max, Http.req.v11(old), Bytes.from_string(s), Http.parse.got(old)),
    r, rr, tail_join(a, x, b, y, w, limit, ca, s1, fits, in_old, text))

def request_append(+a: U32, +x: Tree.Tree<U32>, +b: U32, +y: Tree.Tree<U32>, +i: U32, +max: Nat, +cap: U32, +limit: Nat,
    +ca: Head.Canon(a, x), +cb: Head.Canon(b, y), +sum: Append.SumBound(a, b, limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)), +room: MNat.lt(String.length(Http.head.blank()), limit),
    small: {U32.is_lt(cap, U32.add(i, 4)) == False{} : Bool},
    +hit: {Bytes.find.from(Head.Buf(a, x), Http.head.blank(), 0) == (Head.Buf(a, x), Some{i}) : Bytes.Bytes & Maybe<&2, U32>}) ->
    {Http.sv.head.at(max, cap, 0, Bytes.append(Head.Buf(a, x), Head.Buf(b, y))) ==
      Http.sv.parsed(max, Http.req.v11(head_text(a, x, U32.add(i, 4))),
        Bytes.from_string(tail_text(a, x, U32.add(i, 4)) ++ Bytes.to_string(Head.Buf(b, y))), Http.parse.got(head_text(a, x, U32.add(i, 4)))) : Http.Turn}:
  +n = U32.add(a, b)
  +t = Packed.append(a, x, b, y)
  +bridged = Hub.append_bridge(a, x, b, y)
  +s1 = Append.left_bound(a, b, limit, sum)
  +s2 = Append.sum_bound(a, b, limit, sum, fits)
  +whole : {Bytes.find.from(Head.Buf(n, t), Http.head.blank(), 0) == (Head.Buf(n, t), Some{i}) : Bytes.Bytes & Maybe<&2, U32>} = (
    %bridged : {Bytes.find.from(_, Http.head.blank(), 0) == (_, Some{i}) : Bytes.Bytes & Maybe<&2, U32>}
    Hit.after_append(a, x, b, y, i, limit, ca, cb, sum, fits, room, hit))
  %Equal.sym(Bytes.Bytes, Bytes.append(Head.Buf(a, x), Head.Buf(b, y)), Head.Buf(n, t), bridged) :
    {Http.sv.head.at(max, cap, 0, _) ==
      Http.sv.parsed(max, Http.req.v11(head_text(a, x, U32.add(i, 4))),
        Bytes.from_string(tail_text(a, x, U32.add(i, 4)) ++ Bytes.to_string(Head.Buf(b, y))), Http.parse.got(head_text(a, x, U32.add(i, 4)))) : Http.Turn}
  request_append_of(a, x, b, y, i, max, cap, limit, ca, s1, s2, fits, room,
    Cut.cut_width(a, x, i, limit, ca, s1, fits, room, hit), small, whole, Append.facts(a, x, b, y, limit, ca, cb, sum, fits))
