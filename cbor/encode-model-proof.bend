import Base
import ./cbor.bend as Cbor
import ./model.bend as Model
import ./head-model.bend as H
import ./value-model.bend as V
import ./writer-proof.bend as Writer
import ./grow-proof.bend as Grow
import ./text-proof.bend as TP
import ./plan-proof.bend as P
import ../bytes/bytes.bend as LocalBytes
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def leaf.hd(hd: Bool, -r: Nat & Maybe<&1, Cbor.Plan>, +xs: List<&2, U32>, a: P.PW(r, 0n, xs)) -> P.PW(r, P.cnt(hd, 0n), xs):
  match hd:
    case True{}:
      a
    case False{}:
      a

# The model encoding
# ------------------

def mlen(m: V.MV) -> Nat:
  match m:
    case V.MA{ts}:
      List.length(&2, V.MV, ts)
    case V.MO{ts}:
      List.length(&2, V.ME, ts)
    case _:
      0n

# The raw octets the encoder writes for m; hd is False for a container's tail.
def menc(+m: V.MV, hd: Bool) -> List<&2, U32>:
  match m:
    case V.MU{v}:
      H.uraw(0, v)
    case V.MN{v}:
      H.uraw(1, v)
    case V.MB{xs}:
      List.append(&2, U32, H.hraw(2, P.blen(xs)), xs)
    case V.MT{xs}:
      List.append(&2, U32, H.hraw(3, P.blen(xs)), xs)
    case V.MA{Nil{}}:
      P.mhead(hd, 4, 0n, Nil{})
    case V.MA{h <> t}:
      P.mhead(hd, 4, 1n+mlen(V.MA{t}), List.append(&2, U32, menc(h, True{}), menc(V.MA{t}, False{})))
    case V.MO{Nil{}}:
      P.mhead(hd, 5, 0n, Nil{})
    case V.MO{V.ME{k, x} <> t}:
      P.mhead(hd, 5, 1n+mlen(V.MO{t}), List.append(&2, U32, List.append(&2, U32, menc(k, True{}), menc(x, True{})), menc(V.MO{t}, False{})))
    case V.MG{n, x}:
      List.append(&2, U32, H.uraw(6, n), menc(x, True{}))
    case V.MS{s}:
      H.sraw(s)
    case V.MF{f}:
      H.fraw(f)

# Every payload fits a U32 length.
def small(m: V.MV, +limit: Nat) -> Data:
  match m:
    case V.MB{xs}:
      P.Fits(xs, limit)
    case V.MT{xs}:
      P.Fits(xs, limit)
    case V.MA{Nil{}}:
      Unit
    case V.MA{h <> t}:
      Sigma<&2, &2, small(h, limit), x => small(V.MA{t}, limit)>
    case V.MO{Nil{}}:
      Unit
    case V.MO{V.ME{k, x} <> t}:
      Sigma<&2, &2, small(k, limit), a => Sigma<&2, &2, small(x, limit), b => small(V.MO{t}, limit)>>
    case V.MG{n, x}:
      small(x, limit)
    case _:
      Unit

def text.pw(+xs: List<&2, U32>, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), octs: Model.octets(xs), okt: {V.snd(Cbor.text.check(Model.pack(xs))) == True{} : Bool}, fit: P.Fits(xs, limit)) ->
  P.PW((0n, Cbor.plan.text(Cbor.text.check(Model.pack(xs)))), 0n, List.append(&2, U32, H.hraw(3, P.blen(xs)), xs)):
  -E = List.append(&2, U32, H.hraw(3, P.blen(xs)), xs)
  -M = Maybe<&1, Cbor.Plan>
  (Cbor.PString{3, Model.pack(xs)}, (Equal.cong(M, Nat & M, m => (0n, m), Some{Cbor.PString{3, Model.pack(xs)}}, Cbor.plan.text(Cbor.text.check(Model.pack(xs))), TP.text.plan(xs, okt)), o => P.str.feed(3, xs, o, limit, hu, fit, octs)))

def simple.pw(+s: Cbor.Simple, ok: V.simple.ok(s)) -> P.PW((0n, Cbor.plan.simple(s)), 0n, H.sraw(s)):
  match s:
    case Cbor.Other{+v}:
      %Equal.sym(Bool, Cbor.simple.ok(v), True{}, ok) : P.PW((0n, Cbor.plan.when(_, Cbor.PSimple{Cbor.Other{v}})), 0n, H.sraw(Cbor.Other{v}))
      P.leaf((0n, Some{Cbor.PSimple{Cbor.Other{v}}}), Cbor.PSimple{Cbor.Other{v}}, H.sraw(Cbor.Other{v}), {==}, o => P.simple.feed(Cbor.Other{v}, o))
    case Cbor.SFalse{}:
      P.leaf((0n, Some{Cbor.PSimple{Cbor.SFalse{}}}), Cbor.PSimple{Cbor.SFalse{}}, H.sraw(Cbor.SFalse{}), {==}, o => {==})
    case Cbor.STrue{}:
      P.leaf((0n, Some{Cbor.PSimple{Cbor.STrue{}}}), Cbor.PSimple{Cbor.STrue{}}, H.sraw(Cbor.STrue{}), {==}, o => {==})
    case Cbor.SNull{}:
      P.leaf((0n, Some{Cbor.PSimple{Cbor.SNull{}}}), Cbor.PSimple{Cbor.SNull{}}, H.sraw(Cbor.SNull{}), {==}, o => {==})
    case Cbor.SUndefined{}:
      P.leaf((0n, Some{Cbor.PSimple{Cbor.SUndefined{}}}), Cbor.PSimple{Cbor.SUndefined{}}, H.sraw(Cbor.SUndefined{}), {==}, o => {==})

def float.pw(+f: Cbor.Float, ok: V.float.ok(f)) -> P.PW((0n, Cbor.plan.float(f)), 0n, H.fraw(f)):
  match f:
    case Cbor.Half{+b}:
      %Equal.sym(Bool, U32.is_eq(U32.shrn(b, 16n), 0), True{}, ok) : P.PW((0n, Cbor.plan.when(_, Cbor.PFloat{Cbor.Half{b}})), 0n, H.fraw(Cbor.Half{b}))
      P.leaf((0n, Some{Cbor.PFloat{Cbor.Half{b}}}), Cbor.PFloat{Cbor.Half{b}}, H.fraw(Cbor.Half{b}), {==}, o => P.float.feed(Cbor.Half{b}, o))
    case Cbor.Single{+b}:
      P.leaf((0n, Some{Cbor.PFloat{Cbor.Single{b}}}), Cbor.PFloat{Cbor.Single{b}}, H.fraw(Cbor.Single{b}), {==}, o => P.float.feed(Cbor.Single{b}, o))
    case Cbor.Double{+b}:
      P.leaf((0n, Some{Cbor.PFloat{Cbor.Double{b}}}), Cbor.PFloat{Cbor.Double{b}}, H.fraw(Cbor.Double{b}), {==}, o => P.float.feed(Cbor.Double{b}, o))

def arr.tail(+t: List<&2, V.MV>, +n: Nat, +x: List<&2, U32>, a: P.PW(Cbor.plan(V.reify(V.MA{t}), False{}), n, x)) -> P.PW(Cbor.plan(Cbor.Arr{V.vals(t)}, False{}), n, x):
  %V.reify.arr(t) : P.PW(Cbor.plan(_, False{}), n, x)
  a

def obj.tail(+t: List<&2, V.ME>, +n: Nat, +x: List<&2, U32>, a: P.PW(Cbor.plan(V.reify(V.MO{t}), False{}), n, x)) -> P.PW(Cbor.plan(Cbor.Obj{V.pairs(t)}, False{}), n, x):
  %V.reify.obj(t) : P.PW(Cbor.plan(_, False{}), n, x)
  a

def case.u(+v: Cbor.W64, hd: Bool) -> P.PW(Cbor.plan(V.reify(V.MU{v}), hd), P.cnt(hd, mlen(V.MU{v})), menc(V.MU{v}, hd)):
  leaf.hd(hd, (0n, Some{Cbor.PHead{0, v}}), H.uraw(0, v), P.leaf((0n, Some{Cbor.PHead{0, v}}), Cbor.PHead{0, v}, H.uraw(0, v), {==}, P.head.writes(0, v)))

def case.n(+v: Cbor.W64, hd: Bool) -> P.PW(Cbor.plan(V.reify(V.MN{v}), hd), P.cnt(hd, mlen(V.MN{v})), menc(V.MN{v}, hd)):
  leaf.hd(hd, (0n, Some{Cbor.PHead{1, v}}), H.uraw(1, v), P.leaf((0n, Some{Cbor.PHead{1, v}}), Cbor.PHead{1, v}, H.uraw(1, v), {==}, P.head.writes(1, v)))

def case.b(+xs: List<&2, U32>, hd: Bool, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), ok: V.ok(V.MB{xs}), sm: small(V.MB{xs}, limit)) -> P.PW(Cbor.plan(V.reify(V.MB{xs}), hd), P.cnt(hd, mlen(V.MB{xs})), menc(V.MB{xs}, hd)):
  match hd:
    case True{}:
      (Cbor.PString{2, Model.pack(xs)}, ({==}, o => P.str.feed(2, xs, o, limit, hu, sm, ok)))
    case False{}:
      (Cbor.PString{2, Model.pack(xs)}, ({==}, o => P.str.feed(2, xs, o, limit, hu, sm, ok)))

def case.t(+xs: List<&2, U32>, hd: Bool, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), ok: V.ok(V.MT{xs}), sm: small(V.MT{xs}, limit)) -> P.PW(Cbor.plan(V.reify(V.MT{xs}), hd), P.cnt(hd, mlen(V.MT{xs})), menc(V.MT{xs}, hd)):
  match hd ok:
    case True{} Tuple{octs, okt}:
      text.pw(xs, limit, hu, octs, okt, sm)
    case False{} Tuple{octs, okt}:
      text.pw(xs, limit, hu, octs, okt, sm)

def case.s(+s: Cbor.Simple, hd: Bool, ok: V.ok(V.MS{s})) -> P.PW(Cbor.plan(V.reify(V.MS{s}), hd), P.cnt(hd, mlen(V.MS{s})), menc(V.MS{s}, hd)):
  leaf.hd(hd, (0n, Cbor.plan.simple(s)), H.sraw(s), simple.pw(s, ok))

def case.f(+f: Cbor.Float, hd: Bool, ok: V.ok(V.MF{f})) -> P.PW(Cbor.plan(V.reify(V.MF{f}), hd), P.cnt(hd, mlen(V.MF{f})), menc(V.MF{f}, hd)):
  leaf.hd(hd, (0n, Cbor.plan.float(f)), H.fraw(f), float.pw(f, ok))

# The checked plan of every valid model value writes menc.
def plan.ok(+m: V.MV, hd: Bool, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), ok: V.ok(m), sm: small(m, limit)) -> P.PW(Cbor.plan(V.reify(m), hd), P.cnt(hd, mlen(m)), menc(m, hd)):
  match m:
    case V.MU{+v}:
      case.u(v, hd)
    case V.MN{+v}:
      case.n(v, hd)
    case V.MB{+xs}:
      case.b(xs, hd, limit, hu, ok, sm)
    case V.MT{+xs}:
      case.t(xs, hd, limit, hu, ok, sm)
    case V.MS{+s}:
      case.s(s, hd, ok)
    case V.MF{+f}:
      case.f(f, hd, ok)
    case V.MG{+n, +x}:
      leaf.hd(hd, Cbor.plan.tag(n, Cbor.plan(V.reify(x), True{})), List.append(&2, U32, H.uraw(6, n), menc(x, True{})), P.tag.pw(n, Cbor.plan(V.reify(x), True{}), 0n, menc(x, True{}), plan.ok(x, True{}, limit, hu, ok, sm)))
    case V.MA{items}:
      match items:
        case Nil{}:
          P.count.pw(4, hd, 0n, Cbor.PEnd{}, Nil{}, o => {==})
        case +h <> +t:
          match ok sm:
            case Tuple{okh, okt} Tuple{smh, smt}:
              %Equal.sym(Cbor.Val, V.reify(V.MA{t}), Cbor.Arr{V.vals(t)}, V.reify.arr(t)) : P.PW(Cbor.plan(V.arr.cons(V.reify(h), _), hd), P.cnt(hd, mlen(V.MA{h <> t})), menc(V.MA{h <> t}, hd))
              P.cons.pw(4, hd, Cbor.plan(V.reify(h), True{}), Cbor.plan(Cbor.Arr{V.vals(t)}, False{}), 0n, mlen(V.MA{t}), menc(h, True{}), menc(V.MA{t}, False{}),
                plan.ok(h, True{}, limit, hu, okh, smh), arr.tail(t, mlen(V.MA{t}), menc(V.MA{t}, False{}), plan.ok(V.MA{t}, False{}, limit, hu, okt, smt)))
    case V.MO{items}:
      match items:
        case Nil{}:
          P.count.pw(5, hd, 0n, Cbor.PEnd{}, Nil{}, o => {==})
        case V.ME{+k, +x} <> +t:
          match ok sm:
            case Tuple{okk, Tuple{okx, okt}} Tuple{smk, Tuple{smx, smt}}:
              %Equal.sym(Cbor.Val, V.reify(V.MO{t}), Cbor.Obj{V.pairs(t)}, V.reify.obj(t)) : P.PW(Cbor.plan(V.obj.cons(V.reify(k), V.reify(x), _), hd), P.cnt(hd, mlen(V.MO{V.ME{k, x} <> t})), menc(V.MO{V.ME{k, x} <> t}, hd))
              P.cons.pw(5, hd, Cbor.plan.entry(Cbor.plan(V.reify(k), True{}), Cbor.plan(V.reify(x), True{})), Cbor.plan(Cbor.Obj{V.pairs(t)}, False{}), 0n, mlen(V.MO{t}),
                List.append(&2, U32, menc(k, True{}), menc(x, True{})), menc(V.MO{t}, False{}),
                P.entry.pw(Cbor.plan(V.reify(k), True{}), Cbor.plan(V.reify(x), True{}), 0n, 0n, menc(k, True{}), menc(x, True{}), plan.ok(k, True{}, limit, hu, okk, smk), plan.ok(x, True{}, limit, hu, okx, smx)),
                obj.tail(t, mlen(V.MO{t}), menc(V.MO{t}, False{}), plan.ok(V.MO{t}, False{}, limit, hu, okt, smt)))

def written.some(+E: List<&2, U32>, +limit: Nat, fit: MNat.lt(Nat.add(String.length(Model.byte.text(E)), 3n), limit), hu: MNat.le(limit, Lemmas.pow2(32n))) ->
  {Some{Cbor.w.done(Writer.feed(E, Cbor.w.new()))} == Some{Model.pack(E)} : Maybe<&1, Bytes.Bytes>}:
  Equal.cong(Bytes.Bytes, Maybe<&1, Bytes.Bytes>, b => Some{b}, Cbor.w.done(Writer.feed(E, Cbor.w.new())), Model.pack(E), Grow.written(E, limit, fit, hu))

def encode.of(-r: Nat & Maybe<&1, Cbor.Plan>, +E: List<&2, U32>, +limit: Nat, a: P.PW(r, 0n, E), fit: MNat.lt(Nat.add(String.length(Model.byte.text(E)), 3n), limit), hu: MNat.le(limit, Lemmas.pow2(32n))) ->
  {Cbor.encode.checked(Cbor.planned(r)) == Some{Model.pack(E)} : Maybe<&1, Bytes.Bytes>}:
  match a:
    case Tuple{p, Tuple{e, w}}:
      %e : {Cbor.encode.checked(Cbor.planned(_)) == Some{Model.pack(E)} : Maybe<&1, Bytes.Bytes>}
      %Equal.sym(Cbor.W, Cbor.write.plan(p, Cbor.w.new()), Writer.feed(E, Cbor.w.new()), w(Cbor.w.new())) : {Some{Cbor.w.done(_)} == Some{Model.pack(E)} : Maybe<&1, Bytes.Bytes>}
      written.some(E, limit, fit, hu)

# Encoding a valid model value packs menc.
def encode.model(+m: V.MV, +limit: Nat, ok: V.ok(m), sm: small(m, limit), fit: MNat.lt(Nat.add(String.length(Model.byte.text(menc(m, True{}))), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) ->
  {Cbor.encode(V.reify(m)) == Some{Model.pack(menc(m, True{}))} : Maybe<&1, Bytes.Bytes>}:
  encode.of(Cbor.plan(V.reify(m), True{}), menc(m, True{}), limit, plan.ok(m, True{}, limit, hu, ok, sm), fit, hu)
