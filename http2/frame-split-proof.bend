import Base
import ./http2.bend as H
import ./frame-header-proof.bend as Head
import ./frame-bytes-proof.bend as Wire
import ./frame-window-proof.bend as Window
import ./frame-parse-proof.bend as Parse
import ./frame-consume-proof.bend as Consume
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def complete(+max: U32, +len: U32, +kind: U32, +flags: U32, +id: U32,
    +a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, +lim: Nat,
    +ca: Wire.Canon(a, t), cb: Wire.Canon(b, u), +cn: Wire.Canon(U32.add(a, b), Packed.append(a, t, b, u)),
    +ha: Wire.Bounded(a, lim), +sum: Window.SumBound(a, b, lim), +hu: MNat.le(lim, Lemmas.pow2(32n)),
    +txt: {Wire.text(U32.add(a, b), Packed.append(a, t, b, u)) == Wire.text(a, t) ++ Wire.text(b, u) : String},
    +fit: MNat.le(9n+U32.to_nat(len), U32.to_nat(a))) ->
    {H.parse.payload(max, len, kind, flags, id, Head.buf(U32.add(a, b), Packed.append(a, t, b, u))) ==
      Consume.advance(H.parse.payload(max, len, kind, flags, id, Head.buf(a, t)), Head.buf(b, u), H.parse.payload(max, len, kind, flags, id, Head.buf(U32.add(a, b), Packed.append(a, t, b, u)))) : H.Decode}:
  +n = U32.add(a, b)
  +p = Packed.append(a, t, b, u)
  +i = U32.add(len, 9)
  +fit2 = MNat.le_trans(9n+U32.to_nat(len), U32.to_nat(a), U32.to_nat(n), fit, Window.left_le(a, b, lim, sum, hu))
  +off : MNat.le(U32.to_nat(i), U32.to_nat(a)) = (
    %Equal.sym(Nat, U32.to_nat(i), 9n+U32.to_nat(len), Consume.offset(a, len, fit)) : MNat.le(_, U32.to_nat(a))
    fit)
  -pa = Window.part(a, t, 9, len)
  -pn = Window.part(n, p, 9, len)
  -ra = Window.suffix(a, t, i)
  -rn = Window.suffix(n, p, i)
  -check = H.inspect(max, kind, flags, id, pa)
  -more = Head.buf(b, u)
  -full = H.parse.payload(max, len, kind, flags, id, Head.buf(n, p))
  %Equal.sym(H.Decode, full, Consume.finish(H.inspect(max, kind, flags, id, pn), rn), Consume.consume(max, len, kind, flags, id, n, p, fit2)) :
    {_ == Consume.advance(H.parse.payload(max, len, kind, flags, id, Head.buf(a, t)), more, full) : H.Decode}
  %Equal.sym(H.Decode, H.parse.payload(max, len, kind, flags, id, Head.buf(a, t)), Consume.finish(check, ra), Consume.consume(max, len, kind, flags, id, a, t, fit)) :
    {Consume.finish(H.inspect(max, kind, flags, id, pn), rn) == Consume.advance(_, more, full) : H.Decode}
  %Equal.sym(Bytes.Bytes, pn, pa, Window.window_left(a, t, n, p, Wire.text(b, u), 9, len, lim, ca, cn, ha, Window.append_bound(a, b, lim, sum, hu), hu, txt, fit)) :
    {Consume.finish(H.inspect(max, kind, flags, id, _), rn) == Consume.advance(Consume.finish(check, ra), more, full) : H.Decode}
  %Equal.sym(Bytes.Bytes, rn, Bytes.append(ra, more), Window.suffix_left(a, t, b, u, i, lim, ca, cb, cn, ha, sum, hu, txt, off)) :
    {Consume.finish(check, _) == Consume.advance(Consume.finish(check, ra), more, full) : H.Decode}
  Consume.finish_extend(H.inspect(max, kind, flags, id, Window.part(a, t, 9, len)), ra, more, full)

def within(ready: Bool, +max: U32, +len: U32, +kind: U32, +flags: U32, +id: U32,
    +a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, +lim: Nat,
    ca: Wire.Canon(a, t), cb: Wire.Canon(b, u), cn: Wire.Canon(U32.add(a, b), Packed.append(a, t, b, u)),
    ha: Wire.Bounded(a, lim), +sum: Window.SumBound(a, b, lim), +hu: MNat.le(lim, Lemmas.pow2(32n)),
    txt: {Wire.text(U32.add(a, b), Packed.append(a, t, b, u)) == Wire.text(a, t) ++ Wire.text(b, u) : String},
    +room: MNat.le(9n, U32.to_nat(a)), test: {U32.is_le(len, U32.sub(a, 9)) == ready : Bool}) ->
    {H.parse.size(False{}, max, len, kind, flags, id, Head.buf(U32.add(a, b), Packed.append(a, t, b, u))) ==
      Consume.advance(H.parse.full(ready, max, len, kind, flags, id, Head.buf(a, t)), Head.buf(b, u), H.parse.size(False{}, max, len, kind, flags, id, Head.buf(U32.add(a, b), Packed.append(a, t, b, u)))) : H.Decode}:
  match ready:
    case False{}:
      {==}
    case True{}:
      +n = U32.add(a, b)
      +p = Packed.append(a, t, b, u)
      +l = Nat.add(9n, U32.to_nat(len))
      +ale : MNat.le(U32.to_nat(a), U32.to_nat(n)) = Window.left_le(a, b, lim, sum, hu)
      +fit : MNat.le(l, U32.to_nat(a)) = Equal.trans(Bool, Nat.is_le(l, U32.to_nat(a)), U32.is_le(len, U32.sub(a, 9)), True{},
        Equal.sym(Bool, U32.is_le(len, U32.sub(a, 9)), Nat.is_le(l, U32.to_nat(a)), Consume.enough(a, len, room)), test)
      +fit2 = MNat.le_trans(l, U32.to_nat(a), U32.to_nat(n), fit, ale)
      +r2 = MNat.le_trans(9n, U32.to_nat(a), U32.to_nat(n), room, ale)
      +test2 = Equal.trans(Bool, U32.is_le(len, U32.sub(n, 9)), Nat.is_le(l, U32.to_nat(n)), True{}, Consume.enough(n, len, r2), fit2)
      -d = H.parse.payload(max, len, kind, flags, id, Head.buf(a, t))
      %Equal.sym(Bool, U32.is_le(len, U32.sub(n, 9)), True{}, test2) :
        {H.parse.full(_, max, len, kind, flags, id, Head.buf(n, p)) == Consume.advance(d, Head.buf(b, u), H.parse.full(_, max, len, kind, flags, id, Head.buf(n, p))) : H.Decode}
      complete(max, len, kind, flags, id, a, t, b, u, lim, ca, cb, cn, ha, sum, hu, txt, fit)

def after_header(big: Bool, +max: U32, +len: U32, +kind: U32, +flags: U32, +id: U32,
    +a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, +lim: Nat,
    ca: Wire.Canon(a, t), cb: Wire.Canon(b, u), cn: Wire.Canon(U32.add(a, b), Packed.append(a, t, b, u)),
    ha: Wire.Bounded(a, lim), sum: Window.SumBound(a, b, lim), hu: MNat.le(lim, Lemmas.pow2(32n)),
    txt: {Wire.text(U32.add(a, b), Packed.append(a, t, b, u)) == Wire.text(a, t) ++ Wire.text(b, u) : String}, room: MNat.le(9n, U32.to_nat(a))) ->
    {H.parse.size(big, max, len, kind, flags, id, Head.buf(U32.add(a, b), Packed.append(a, t, b, u))) ==
      Consume.advance(H.parse.size(big, max, len, kind, flags, id, Head.buf(a, t)), Head.buf(b, u), H.parse.size(big, max, len, kind, flags, id, Head.buf(U32.add(a, b), Packed.append(a, t, b, u)))) : H.Decode}:
  match big:
    case True{}:
      {==}
    case False{}:
      within(U32.is_le(len, U32.sub(a, 9)), max, len, kind, flags, id, a, t, b, u, lim, ca, cb, cn, ha, sum, hu, txt, room, {==})

def split_long(+max: U32, +a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, +lim: Nat,
    +ca: Wire.Canon(a, t), cb: Wire.Canon(b, u), +ha: Wire.Bounded(a, lim), +sum: Window.SumBound(a, b, lim), +hu: MNat.le(lim, Lemmas.pow2(32n)),
    +room: MNat.le(9n, U32.to_nat(a)), facts: Window.AppendFacts(a, t, b, u)) ->
    {H.parse(max, Head.buf(U32.add(a, b), Packed.append(a, t, b, u))) ==
      Consume.advance(H.parse(max, Head.buf(a, t)), Head.buf(b, u), H.parse(max, Head.buf(U32.add(a, b), Packed.append(a, t, b, u)))) : H.Decode}:
  (+txt, +cn) = facts
  +n = U32.add(a, b)
  +p = Packed.append(a, t, b, u)
  +s = Wire.text(a, t)
  +r = Wire.text(b, u)
  +size = Wire.text(n, p)
  +l = Wire.scan(3n, s, 0n, 0)
  +k = Model.byte_at(s, 3n)
  +f = Model.byte_at(s, 4n)
  +id = U32.and(Wire.scan(4n, s, 5n, 0), 2147483647)
  -pbuf = Head.buf(a, t)
  -tbuf = Head.buf(b, u)
  -full = Head.buf(n, p)
  +room2 = MNat.le_trans(9n, U32.to_nat(a), U32.to_nat(n), room, Window.left_le(a, b, lim, sum, hu))
  +sroom : MNat.le(9n, String.length(s)) = (
    %Equal.sym(Nat, String.length(s), U32.to_nat(a), Wire.length(a, t, lim, ca, ha, hu)) : MNat.le(9n, _)
    room)
  %Equal.sym(H.Decode, H.parse(max, pbuf), Parse.dispatch(max, s, pbuf), Parse.header(max, a, t, lim, ca, ha, hu, room)) :
    {H.parse(max, full) == Consume.advance(_, tbuf, H.parse(max, full)) : H.Decode}
  %Equal.sym(H.Decode, H.parse(max, full), Parse.dispatch(max, size, full), Parse.header(max, n, p, lim, cn, Window.append_bound(a, b, lim, sum, hu), hu, room2)) :
    {_ == Consume.advance(Parse.dispatch(max, s, pbuf), tbuf, _) : H.Decode}
  %Equal.sym(String, size, s ++ r, txt) :
    {Parse.dispatch(max, _, full) == Consume.advance(Parse.dispatch(max, s, pbuf), tbuf, Parse.dispatch(max, _, full)) : H.Decode}
  %Equal.sym(H.Decode, Parse.dispatch(max, s ++ r, full), Parse.dispatch(max, s, full), Parse.dispatch_prefix(max, s, r, full, sroom)) :
    {_ == Consume.advance(Parse.dispatch(max, s, pbuf), tbuf, _) : H.Decode}
  after_header(U32.is_gt(l, max), max, l, k, f, id, a, t, b, u, lim, ca, cb, cn, ha, sum, hu, txt, room)

def split_if(short: Bool, +max: U32, +a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, +lim: Nat,
    +ca: Wire.Canon(a, t), +cb: Wire.Canon(b, u), +sum: Window.SumBound(a, b, lim), +hu: MNat.le(lim, Lemmas.pow2(32n)), test: {Nat.is_lt(U32.to_nat(a), 9n) == short : Bool}) ->
    {H.parse(max, Bytes.append(Head.buf(a, t), Head.buf(b, u))) ==
      Consume.advance(H.parse(max, Head.buf(a, t)), Head.buf(b, u), H.parse(max, Bytes.append(Head.buf(a, t), Head.buf(b, u)))) : H.Decode}:
  match short:
    case True{}:
      %Equal.sym(H.Decode, H.parse(max, Head.buf(a, t)), H.Need{Head.buf(a, t)}, Head.short(max, a, Tree.reify(U32, t), test)) :
        {H.parse(max, Bytes.append(Head.buf(a, t), Head.buf(b, u))) ==
          Consume.advance(_, Head.buf(b, u), H.parse(max, Bytes.append(Head.buf(a, t), Head.buf(b, u)))) : H.Decode}
      {==}
    case False{}:
      -dst = Head.buf(U32.add(a, b), Packed.append(a, t, b, u))
      +left = Window.left_le(a, b, lim, sum, hu)
      +ha = Window.shrink(a, U32.add(a, b), lim, left, Window.append_bound(a, b, lim, sum, hu))
      %Equal.sym(Bytes.Bytes, Bytes.append(Head.buf(a, t), Head.buf(b, u)), dst, Hub.append_bridge(a, t, b, u)) :
        {H.parse(max, _) == Consume.advance(H.parse(max, Head.buf(a, t)), Head.buf(b, u), H.parse(max, _)) : H.Decode}
      split_long(max, a, t, b, u, lim, ca, cb, ha, sum, hu, MNat.le_of_not_lt(U32.to_nat(a), 9n, test), Window.append_facts(a, t, b, u, lim, ca, cb, sum, hu))

def Split(+max: U32, -p: Bytes.Bytes, -s: Bytes.Bytes) -> Type:
  {H.parse(max, Bytes.append(p, s)) ==
    Consume.advance(H.parse(max, p), s, H.parse(max, Bytes.append(p, s))) : H.Decode}

def snapshot(+max: U32, +a: U32, -xa: Array<U32>, +b: U32, -xb: Array<U32>, +lim: Nat,
    ca: {Wire.canonical(Bytes.Bytes{a, xa}) == True{} : Bool}, cb: {Wire.canonical(Bytes.Bytes{b, xb}) == True{} : Bool},
    h: Window.SumBound(a, b, lim), u: MNat.le(lim, Lemmas.pow2(32n)), sa: Tree.Snapshot(U32, xa), sb: Tree.Snapshot(U32, xb)) ->
    Split(max, Bytes.Bytes{a, xa}, Bytes.Bytes{b, xb}):
  match sa sb:
    case Tuple{+t, Tuple{+et, _}} Tuple{+v, Tuple{+ev, _}}:
      c1 : Wire.Canon(a, t) = (
        %Equal.sym(Array<U32>, Tree.reify(U32, t), xa, et) : {Wire.canonical(Bytes.Bytes{a, _}) == True{} : Bool}
        ca)
      c2 : Wire.Canon(b, v) = (
        %Equal.sym(Array<U32>, Tree.reify(U32, v), xb, ev) : {Wire.canonical(Bytes.Bytes{b, _}) == True{} : Bool}
        cb)
      %et : Split(max, Bytes.Bytes{a, _}, Bytes.Bytes{b, xb})
      %ev : Split(max, Head.buf(a, t), Bytes.Bytes{b, _})
      split_if(Nat.is_lt(U32.to_nat(a), 9n), max, a, t, b, v, lim, c1, c2, h, u, {==})

def split(+max: U32, prefix: Bytes.Bytes, suffix: Bytes.Bytes, +lim: Nat,
    ca: {Wire.canonical(prefix) == True{} : Bool}, cb: {Wire.canonical(suffix) == True{} : Bool},
    h: Window.SumBound(Wire.size(prefix), Wire.size(suffix), lim), u: MNat.le(lim, Lemmas.pow2(32n))) -> Split(max, prefix, suffix):
  match prefix suffix:
    case Bytes.Bytes{+a, xa} Bytes.Bytes{+b, xb}:
      snapshot(max, a, xa, b, xb, lim, ca, cb, h, u, Tree.snapshot(U32, xa), Tree.snapshot(U32, xb))
