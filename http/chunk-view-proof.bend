# Observe just the decoder state, decoded body, and unconsumed wire octets.
import Base
import ./pure.bend as Http
import ./packed-chunk-proof.bend as Bulk
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../bytes/search-proof.bend as Search
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/slice-proof.bend as Slice
import ../bytes/lane-proof.bend as Lane
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def body_rev(parts: List<&1, Bytes.Bytes>) -> String:
  match parts:
    case Nil{}:
      ""
    case Con{piece, old}:
      String.reverse.go(Bytes.to_string(piece), body_rev(old))

def view_of(st: Http.Dc, acc: String, rest: String) -> Http.Dco:
  match st:
    case Http.DcBad{}:
      Http.Dco{Http.DcBad{}, acc, ""}
    case other:
      Http.Dco{other, acc, rest}

def view(c: Http.Ck) -> Http.Dco:
  Http.Ck{st, parts, rest} = c
  view_of(st, body_rev(parts), Bytes.to_string(rest))

def visible_eq(+len: U32, +t: Tree.Tree<U32>,
    +canonical: {Local.canonical(Local.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat,
    +size: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.to_string(Bulk.buf(len, t)) == Search.visible(len, t) : String}:
  +d = Local.depth(Local.words(len))
  +check = Model.and_right(U32.is_le(len, 4294967292), Local.canonical.go(d, Tree.reify(U32, t), len), canonical)
  Equal.trans(String, Bytes.to_string(Bulk.buf(len, t)), Packed.to_string(len, t), Search.visible(len, t),
    Hub.to_string.tree(len, t), Reverse.to_string_take(d, t, len, Reverse.shape_of_canon(d, t, len, check),
      Reverse.depth_of(len, limit, size, fits), Reverse.cap_of(len, limit, size, fits), Lemmas.u32_to_nat_lt(len)))

def window(+len: U32, +t: Tree.Tree<U32>, +i: U32, +m: U32,
    +canonical: {Local.canonical(Local.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat,
    +size: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.to_string(Bulk.slice(len, t, i, m)) == Model.take_s(U32.to_nat(m), Lane.drop_s(U32.to_nat(i), Search.visible(len, t))) : String}:
  +s = Search.visible(len, t)
  +in = U32.to_nat(i)
  +mn = U32.to_nat(m)
  +v = Bytes.to_string(Bulk.buf(len, t))
  %visible_eq(len, t, canonical, limit, size, fits) :
    {Bytes.to_string(Bulk.slice(len, t, i, m)) == Model.take_s(mn, Lane.drop_s(in, _)) : String}
  Equal.trans(String, Bytes.to_string(Bulk.slice(len, t, i, m)), String.take(String.drop(v, in), mn), Model.take_s(mn, Lane.drop_s(in, v)),
    Hub.slice.string(len, t, i, m, canonical, limit, size, fits), Slice.window_bridge(v, in, mn))

def suffix(+len: U32, +t: Tree.Tree<U32>, +i: U32) -> String:
  Lane.drop_s(U32.to_nat(i), Search.visible(len, t))

def pending(+len: U32, +t: Tree.Tree<U32>, +i: U32, st: Http.Dc, parts: List<&1, Bytes.Bytes>) -> Http.Dco:
  Http.dc.feed(suffix(len, t, i), st, body_rev(parts))

def tail_len(+len: U32, +i: U32, +s: String, el: {String.length(s) == U32.to_nat(len) : Nat},
    h: MNat.le(U32.to_nat(i), U32.to_nat(len))) ->
    {String.length(Lane.drop_s(U32.to_nat(i), s)) == U32.to_nat(U32.sub(len, i)) : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.sub(len, i)), Nat.sub(U32.to_nat(len), U32.to_nat(i)), Lemmas.u32_sub_nat(len, i, h)) :
    {String.length(Lane.drop_s(U32.to_nat(i), s)) == _ : Nat}
  %el : {String.length(Lane.drop_s(U32.to_nat(i), s)) == Nat.sub(_, U32.to_nat(i)) : Nat}
  Model.length_drop(U32.to_nat(i), s)

def tail_slice(+len: U32, +t: Tree.Tree<U32>, +i: U32,
    +canonical: {Local.canonical(Local.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat,
    +size: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    h: MNat.le(U32.to_nat(i), U32.to_nat(len))) ->
    {Bytes.to_string(Bulk.slice(len, t, i, U32.sub(len, i))) == suffix(len, t, i) : String}:
  +d = Local.depth(Local.words(len))
  +check = Model.and_right(U32.is_le(len, 4294967292), Local.canonical.go(d, Tree.reify(U32, t), len), canonical)
  +s = Search.visible(len, t)
  +p = suffix(len, t, i)
  +m = U32.sub(len, i)
  +el = Search.visible_len(len, t, Reverse.shape_of_canon(d, t, len, check), limit, size, fits)
  %Equal.sym(String, Bytes.to_string(Bulk.slice(len, t, i, m)), Model.take_s(U32.to_nat(m), p), window(len, t, i, m, canonical, limit, size, fits)) : {_ == p : String}
  %tail_len(len, i, s, el, h) : {Model.take_s(_, p) == p : String}
  Model.take_past(String.length(p), p, MNat.le_refl(String.length(p)))

def view_finish(+len: U32, +t: Tree.Tree<U32>, +i: U32, +st: Http.Dc, -parts: List<&1, Bytes.Bytes>,
    canonical: {Local.canonical(Local.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat,
    size: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    h: MNat.le(U32.to_nat(i), U32.to_nat(len))) ->
    {view(Bulk.finish(len, t, i, st, parts)) == view_of(st, body_rev(parts), suffix(len, t, i)) : Http.Dco}:
  Equal.cong(String, Http.Dco, s => view_of(st, body_rev(parts), s), Bytes.to_string(Bulk.slice(len, t, i, U32.sub(len, i))),
    suffix(len, t, i), tail_slice(len, t, i, canonical, limit, size, fits, h))

def feed_empty(+st: Http.Dc, -acc: String) ->
    {view_of(st, acc, "") == Http.dc.feed("", st, acc) : Http.Dco}:
  match st:
    case Http.DcBad{}:
      {==}
    case Http.DcDone{}:
      {==}
    case Http.DcData{k}:
      {==}
    case Http.DcSize{a, b}:
      {==}
    case Http.DcExt{n}:
      {==}
    case Http.DcSizeLf{n}:
      {==}
    case Http.DcDataCr{}:
      {==}
    case Http.DcDataLf{}:
      {==}
    case Http.DcTr{j}:
      {==}

def feed_done(+st: Http.Dc, +s: String, -acc: String, stop: {Http.dc.live(st) == False{} : Bool}) ->
    {view_of(st, acc, s) == Http.dc.feed(s, st, acc) : Http.Dco}:
  match st s:
    case _ SNil{}:
      feed_empty(st, acc)
    case Http.DcBad{} SCon{h, t}:
      {==}
    case Http.DcDone{} SCon{h, t}:
      {==}
    case Http.DcData{k} SCon{h, t}:
      Empty.absurd({view_of(st, acc, s) == Http.dc.feed(s, st, acc) : Http.Dco}, MBool.true_ne_false()(stop))
    case Http.DcSize{a, b} SCon{h, t}:
      Empty.absurd({view_of(st, acc, s) == Http.dc.feed(s, st, acc) : Http.Dco}, MBool.true_ne_false()(stop))
    case Http.DcExt{n} SCon{h, t}:
      Empty.absurd({view_of(st, acc, s) == Http.dc.feed(s, st, acc) : Http.Dco}, MBool.true_ne_false()(stop))
    case Http.DcSizeLf{n} SCon{h, t}:
      Empty.absurd({view_of(st, acc, s) == Http.dc.feed(s, st, acc) : Http.Dco}, MBool.true_ne_false()(stop))
    case Http.DcDataCr{} SCon{h, t}:
      Empty.absurd({view_of(st, acc, s) == Http.dc.feed(s, st, acc) : Http.Dco}, MBool.true_ne_false()(stop))
    case Http.DcDataLf{} SCon{h, t}:
      Empty.absurd({view_of(st, acc, s) == Http.dc.feed(s, st, acc) : Http.Dco}, MBool.true_ne_false()(stop))
    case Http.DcTr{j} SCon{h, t}:
      Empty.absurd({view_of(st, acc, s) == Http.dc.feed(s, st, acc) : Http.Dco}, MBool.true_ne_false()(stop))

def no_bytes(+len: U32, +t: Tree.Tree<U32>, +i: U32,
    +canonical: {Local.canonical(Local.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat,
    +size: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    stop: MNat.le(U32.to_nat(len), U32.to_nat(i))) ->
    {suffix(len, t, i) == "" : String}:
  +d = Local.depth(Local.words(len))
  +check = Model.and_right(U32.is_le(len, 4294967292), Local.canonical.go(d, Tree.reify(U32, t), len), canonical)
  +s = Search.visible(len, t)
  +el = Search.visible_len(len, t, Reverse.shape_of_canon(d, t, len, check), limit, size, fits)
  Lane.drop_past(U32.to_nat(i), s, (%Equal.sym(Nat, String.length(s), U32.to_nat(len), el) : MNat.le(_, U32.to_nat(i)); stop))

def stop_empty(+st: Http.Dc, +s: String, -acc: String, e: {s == "" : String}) ->
    {view_of(st, acc, s) == Http.dc.feed(s, st, acc) : Http.Dco}:
  %Equal.sym(String, s, SNil{}, e) : {view_of(st, acc, _) == Http.dc.feed(_, st, acc) : Http.Dco}
  feed_empty(st, acc)

def inside_len(+len: U32, +t: Tree.Tree<U32>,
    canonical: {Local.canonical(Local.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat,
    size: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {String.length(Search.visible(len, t)) == U32.to_nat(len) : Nat}:
  +d = Local.depth(Local.words(len))
  +check = Model.and_right(U32.is_le(len, 4294967292), Local.canonical.go(d, Tree.reify(U32, t), len), canonical)
  Search.visible_len(len, t, Reverse.shape_of_canon(d, t, len, check), limit, size, fits)
