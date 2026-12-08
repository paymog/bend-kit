import Base
import ./cbor.bend as Cbor
import ./LAWS.bend as Laws
import ./model.bend as Model
import ./head-model.bend as H
import ./value-model.bend as V
import ./plan-proof.bend as P
import ./encode-model-proof.bend as EM
import ./walk-lemmas.bend as WL
import ./walk-proof.bend as W
import ./decode-proof.bend as D
import ./cursor-proof.bend as C
import ./writer-proof.bend as Writer
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Every valid value has a model
# -----------------------------

def Rep(-v: Cbor.Val, +limit: Nat) -> Type:
  &m: V.MV -> {V.reify(m) == v : Cbor.Val} & V.ok(m) & EM.small(m, limit)

def ArrModel(-t: List<&1, Cbor.Val>, +limit: Nat) -> Type:
  &ts: List<&2, V.MV> -> {V.reify(V.MA{ts}) == Cbor.Arr{t} : Cbor.Val} & V.ok(V.MA{ts}) & EM.small(V.MA{ts}, limit)

def ObjModel(-t: List<&1, Cbor.Val & Cbor.Val>, +limit: Nat) -> Type:
  &ts: List<&2, V.ME> -> {V.reify(V.MO{ts}) == Cbor.Obj{t} : Cbor.Val} & V.ok(V.MO{ts}) & EM.small(V.MO{ts}, limit)

def is.arr(v: Cbor.Val) -> Type:
  match v:
    case Cbor.Arr{xs}:
      Unit
    case _:
      Empty

def is.obj(v: Cbor.Val) -> Type:
  match v:
    case Cbor.Obj{xs}:
      Unit
    case _:
      Empty

def arr.clash(-x: Cbor.Val, -t: List<&1, Cbor.Val>, e: {x == Cbor.Arr{t} : Cbor.Val}) -> is.arr(x):
  %Equal.sym(Cbor.Val, x, Cbor.Arr{t}, e) : is.arr(_)
  Unit{}

def obj.clash(-x: Cbor.Val, -t: List<&1, Cbor.Val & Cbor.Val>, e: {x == Cbor.Obj{t} : Cbor.Val}) -> is.obj(x):
  %Equal.sym(Cbor.Val, x, Cbor.Obj{t}, e) : is.obj(_)
  Unit{}

def as.array(+m: V.MV, -t: List<&1, Cbor.Val>, e: {V.reify(m) == Cbor.Arr{t} : Cbor.Val}, ok: V.ok(m), +limit: Nat, sm: EM.small(m, limit)) -> ArrModel(t, limit):
  match m:
    case V.MA{+ts}:
      (ts, (e, (ok, sm)))
    case V.MO{+ts}:
      Empty.absurd(ArrModel(t, limit), arr.clash(Cbor.Obj{V.pairs(ts)}, t, Equal.trans(Cbor.Val, Cbor.Obj{V.pairs(ts)}, V.reify(V.MO{ts}), Cbor.Arr{t}, Equal.sym(Cbor.Val, V.reify(V.MO{ts}), Cbor.Obj{V.pairs(ts)}, V.reify.obj(ts)), e)))
    case V.MU{+x}:
      Empty.absurd(ArrModel(t, limit), arr.clash(Cbor.UInt{x}, t, e))
    case V.MN{+x}:
      Empty.absurd(ArrModel(t, limit), arr.clash(Cbor.NInt{x}, t, e))
    case V.MB{+x}:
      Empty.absurd(ArrModel(t, limit), arr.clash(Cbor.BStr{Model.pack(x)}, t, e))
    case V.MT{+x}:
      Empty.absurd(ArrModel(t, limit), arr.clash(Cbor.TStr{Model.pack(x)}, t, e))
    case V.MG{+n, +x}:
      Empty.absurd(ArrModel(t, limit), arr.clash(Cbor.Tag{n, V.reify(x)}, t, e))
    case V.MS{+x}:
      Empty.absurd(ArrModel(t, limit), arr.clash(Cbor.Sim{x}, t, e))
    case V.MF{+x}:
      Empty.absurd(ArrModel(t, limit), arr.clash(Cbor.Flt{x}, t, e))

def as.object(+m: V.MV, -t: List<&1, Cbor.Val & Cbor.Val>, e: {V.reify(m) == Cbor.Obj{t} : Cbor.Val}, ok: V.ok(m), +limit: Nat, sm: EM.small(m, limit)) -> ObjModel(t, limit):
  match m:
    case V.MO{+ts}:
      (ts, (e, (ok, sm)))
    case V.MA{+ts}:
      Empty.absurd(ObjModel(t, limit), obj.clash(Cbor.Arr{V.vals(ts)}, t, Equal.trans(Cbor.Val, Cbor.Arr{V.vals(ts)}, V.reify(V.MA{ts}), Cbor.Obj{t}, Equal.sym(Cbor.Val, V.reify(V.MA{ts}), Cbor.Arr{V.vals(ts)}, V.reify.arr(ts)), e)))
    case V.MU{+x}:
      Empty.absurd(ObjModel(t, limit), obj.clash(Cbor.UInt{x}, t, e))
    case V.MN{+x}:
      Empty.absurd(ObjModel(t, limit), obj.clash(Cbor.NInt{x}, t, e))
    case V.MB{+x}:
      Empty.absurd(ObjModel(t, limit), obj.clash(Cbor.BStr{Model.pack(x)}, t, e))
    case V.MT{+x}:
      Empty.absurd(ObjModel(t, limit), obj.clash(Cbor.TStr{Model.pack(x)}, t, e))
    case V.MG{+n, +x}:
      Empty.absurd(ObjModel(t, limit), obj.clash(Cbor.Tag{n, V.reify(x)}, t, e))
    case V.MS{+x}:
      Empty.absurd(ObjModel(t, limit), obj.clash(Cbor.Sim{x}, t, e))
    case V.MF{+x}:
      Empty.absurd(ObjModel(t, limit), obj.clash(Cbor.Flt{x}, t, e))

def fits.of(+xs: List<&2, U32>, +limit: Nat, h: MNat.lt(Nat.add(List.length(&2, U32, xs), 3n), limit)) -> P.Fits(xs, limit):
  %Equal.sym(Nat, String.length(Model.byte.text(xs)), C.len(xs), WL.text.len(xs)) : MNat.lt(Nat.add(_, 3n), limit)
  h

def utf8.snd(r: Bytes.Bytes & Bool, u: {Laws.utf8(r) == True{} : Bool}) -> {V.snd(r) == True{} : Bool}:
  match r:
    case Tuple{x, y}:
      u

def simple.ok(+s: Cbor.Simple, ok: {Laws.simple(s) == True{} : Bool}) -> V.simple.ok(s):
  match s:
    case Cbor.Other{+x}:
      ok
    case Cbor.SFalse{}:
      Unit{}
    case Cbor.STrue{}:
      Unit{}
    case Cbor.SNull{}:
      Unit{}
    case Cbor.SUndefined{}:
      Unit{}

def float.ok(+f: Cbor.Float, ok: {Laws.float(f) == True{} : Bool}) -> V.float.ok(f):
  match f:
    case Cbor.Half{+b}:
      ok
    case Cbor.Single{+b}:
      Unit{}
    case Cbor.Double{+b}:
      Unit{}

def arr.cons(+mh: V.MV, -h: Cbor.Val, -t: List<&1, Cbor.Val>, eh: {V.reify(mh) == h : Cbor.Val}, oh: V.ok(mh), +limit: Nat, sh: EM.small(mh, limit), a: ArrModel(t, limit)) -> Rep(Cbor.Arr{h <> t}, limit):
  match a:
    case Tuple{+ts, Tuple{e, Tuple{ot, st}}}:
      (V.MA{mh <> ts}, ((
        %eh : {V.arr.cons(V.reify(mh), V.reify(V.MA{ts})) == V.arr.cons(_, Cbor.Arr{t}) : Cbor.Val}
        %e : {V.arr.cons(V.reify(mh), V.reify(V.MA{ts})) == V.arr.cons(V.reify(mh), _) : Cbor.Val}
        {==}), ((oh, ot), (sh, st))))

def arr.join(-h: Cbor.Val, -t: List<&1, Cbor.Val>, +limit: Nat, rh: Rep(h, limit), rt: Rep(Cbor.Arr{t}, limit)) -> Rep(Cbor.Arr{h <> t}, limit):
  match rh rt:
    case Tuple{+mh, Tuple{eh, Tuple{oh, sh}}} Tuple{+mt, Tuple{et, Tuple{ot, st}}}:
      arr.cons(mh, h, t, eh, oh, limit, sh, as.array(mt, t, et, ot, limit, st))

def obj.cons(+mk: V.MV, +mx: V.MV, -k: Cbor.Val, -x: Cbor.Val, -t: List<&1, Cbor.Val & Cbor.Val>, ek: {V.reify(mk) == k : Cbor.Val}, ex: {V.reify(mx) == x : Cbor.Val}, ok: V.ok(mk), ox: V.ok(mx), +limit: Nat, sk: EM.small(mk, limit), sx: EM.small(mx, limit), a: ObjModel(t, limit)) -> Rep(Cbor.Obj{(k, x) <> t}, limit):
  match a:
    case Tuple{+ts, Tuple{e, Tuple{ot, st}}}:
      (V.MO{V.ME{mk, mx} <> ts}, ((
        %ek : {V.obj.cons(V.reify(mk), V.reify(mx), V.reify(V.MO{ts})) == V.obj.cons(_, x, Cbor.Obj{t}) : Cbor.Val}
        %ex : {V.obj.cons(V.reify(mk), V.reify(mx), V.reify(V.MO{ts})) == V.obj.cons(V.reify(mk), _, Cbor.Obj{t}) : Cbor.Val}
        %e : {V.obj.cons(V.reify(mk), V.reify(mx), V.reify(V.MO{ts})) == V.obj.cons(V.reify(mk), V.reify(mx), _) : Cbor.Val}
        {==}), ((ok, (ox, ot)), (sk, (sx, st)))))

def obj.join(-k: Cbor.Val, -x: Cbor.Val, -t: List<&1, Cbor.Val & Cbor.Val>, +limit: Nat, rk: Rep(k, limit), rx: Rep(x, limit), rt: Rep(Cbor.Obj{t}, limit)) -> Rep(Cbor.Obj{(k, x) <> t}, limit):
  match rk rx rt:
    case Tuple{+mk, Tuple{ek, Tuple{ok, sk}}} Tuple{+mx, Tuple{ex, Tuple{ox, sx}}} Tuple{+mt, Tuple{et, Tuple{ot, st}}}:
      obj.cons(mk, mx, k, x, t, ek, ex, ok, ox, limit, sk, sx, as.object(mt, t, et, ot, limit, st))

def tag.rep(+n: Cbor.W64, -x: Cbor.Val, +limit: Nat, r: Rep(x, limit)) -> Rep(Cbor.Tag{n, x}, limit):
  match r:
    case Tuple{+m, Tuple{e, Tuple{o, s}}}:
      (V.MG{n, m}, ((%e : {Cbor.Tag{n, V.reify(m)} == Cbor.Tag{n, _} : Cbor.Val}; {==}), (o, s)))

def bridge(v: Cbor.Val, +limit: Nat, ok: Laws.Valid(v, limit)) -> Rep(v, limit):
  match v:
    case Cbor.UInt{+x}:
      (V.MU{x}, ({==}, (Unit{}, Unit{})))
    case Cbor.NInt{+x}:
      (V.MN{x}, ({==}, (Unit{}, Unit{})))
    case Cbor.BStr{b}:
      match ok:
        case Tuple{+xs, Tuple{e, Tuple{octs, fit}}}:
          (V.MB{xs}, ((%e : {Cbor.BStr{Model.pack(xs)} == Cbor.BStr{_} : Cbor.Val}; {==}), (octs, fits.of(xs, limit, fit))))
    case Cbor.TStr{b}:
      match ok:
        case Tuple{+xs, Tuple{e, Tuple{octs, Tuple{u, fit}}}}:
          (V.MT{xs}, ((%e : {Cbor.TStr{Model.pack(xs)} == Cbor.TStr{_} : Cbor.Val}; {==}), ((octs, utf8.snd(Cbor.text.check(Model.pack(xs)), u)), fits.of(xs, limit, fit))))
    case Cbor.Sim{+s}:
      (V.MS{s}, ({==}, (simple.ok(s, ok), Unit{})))
    case Cbor.Flt{+f}:
      (V.MF{f}, ({==}, (float.ok(f, ok), Unit{})))
    case Cbor.Tag{+n, x}:
      tag.rep(n, x, limit, bridge(x, limit, ok))
    case Cbor.Arr{Nil{}}:
      (V.MA{Nil{}}, ({==}, (Unit{}, Unit{})))
    case Cbor.Arr{h <> t}:
      match ok:
        case Tuple{oh, ot}:
          arr.join(h, t, limit, bridge(h, limit, oh), bridge(Cbor.Arr{t}, limit, ot))
    case Cbor.Obj{Nil{}}:
      (V.MO{Nil{}}, ({==}, (Unit{}, Unit{})))
    case Cbor.Obj{(k, x) <> t}:
      match ok:
        case Tuple{ok2, Tuple{ox, ot}}:
          obj.join(k, x, t, limit, bridge(k, limit, ok2), bridge(x, limit, ox), bridge(Cbor.Obj{t}, limit, ot))

# The size bound covers the model encoding
# ----------------------------------------

def h16.len(fits: Bool, +M: U32, +v: U32) -> MNat.le(C.len(H.hraw.sixteen(fits, M, v)), 5n):
  match fits:
    case True{}:
      {==}
    case False{}:
      {==}

def h8.len(fits: Bool, +M: U32, +v: U32) -> MNat.le(C.len(H.hraw.eight(fits, M, v)), 5n):
  match fits:
    case True{}:
      {==}
    case False{}:
      h16.len(U32.is_eq(U32.shrn(v, 16n), 0), M, v)

def hs.len(small: Bool, +M: U32, +v: U32) -> MNat.le(C.len(H.hraw.small(small, M, v)), 5n):
  match small:
    case True{}:
      {==}
    case False{}:
      h8.len(U32.is_le(v, 255), M, v)

def hraw.len(+M: U32, +v: U32) -> MNat.le(C.len(H.hraw(M, v)), 5n):
  hs.len(U32.is_lt(v, 24), M, v)

def us.len(small: Bool, +M: U32, +hi: U32, +lo: U32) -> MNat.le(C.len(H.uraw.small(small, M, hi, lo)), 9n):
  match small:
    case True{}:
      MNat.le_trans(C.len(H.hraw(M, lo)), 5n, 9n, hraw.len(M, lo), {==})
    case False{}:
      {==}

def uraw.len(+M: U32, +v: Cbor.W64) -> MNat.le(C.len(H.uraw(M, v)), 9n):
  match v:
    case Cbor.W64{+hi, +lo}:
      us.len(U32.is_eq(hi, 0), M, hi, lo)

def sraw.len(+s: Cbor.Simple) -> MNat.le(C.len(H.sraw(s)), 9n):
  match s:
    case Cbor.Other{+x}:
      MNat.le_trans(C.len(H.hraw(7, x)), 5n, 9n, hraw.len(7, x), {==})
    case Cbor.SFalse{}:
      {==}
    case Cbor.STrue{}:
      {==}
    case Cbor.SNull{}:
      {==}
    case Cbor.SUndefined{}:
      {==}

def fraw.len(+f: Cbor.Float) -> MNat.le(C.len(H.fraw(f)), 9n):
  match f:
    case Cbor.Half{+b}:
      {==}
    case Cbor.Single{+b}:
      {==}
    case Cbor.Double{Cbor.W64{+hi, +lo}}:
      {==}

def app.le(+a: List<&2, U32>, +b: List<&2, U32>, +A: Nat, +B: Nat, ha: MNat.le(C.len(a), A), hb: MNat.le(C.len(b), B)) -> MNat.le(C.len(List.append(&2, U32, a, b)), Nat.add(A, B)):
  %Equal.sym(Nat, C.len(List.append(&2, U32, a, b)), Nat.add(C.len(a), C.len(b)), C.len.append(a, b)) : MNat.le(_, Nat.add(A, B))
  MNat.add_le_add(C.len(a), C.len(b), A, B, ha, hb)

def mhead.len(hd: Bool, +major: U32, +k: Nat, +body: List<&2, U32>, +B: Nat, h: MNat.le(C.len(body), B)) -> MNat.le(C.len(P.mhead(hd, major, k, body)), 5n+B):
  match hd:
    case True{}:
      app.le(H.hraw(major, U32.from_nat(k)), body, 5n, B, hraw.len(major, U32.from_nat(k)), h)
    case False{}:
      MNat.le_trans(C.len(body), B, 5n+B, h, MNat.le_add_left(B, 5n))

def blen.pack(+xs: List<&2, U32>, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +fit: P.Fits(xs, limit)) -> {Laws.blen(Model.pack(xs)) == C.len(xs) : Nat}:
  %Writer.canonical(Model.byte.text(xs)) : {Laws.blen(_) == C.len(xs) : Nat}
  W.cnt.len(xs, limit, hu, fit)

def str.len(+major: U32, +xs: List<&2, U32>, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +fit: P.Fits(xs, limit)) ->
  MNat.le(C.len(List.append(&2, U32, H.hraw(major, P.blen(xs)), xs)), 5n+Laws.blen(Model.pack(xs))):
  %Equal.sym(Nat, Laws.blen(Model.pack(xs)), C.len(xs), blen.pack(xs, limit, hu, fit)) : MNat.le(C.len(List.append(&2, U32, H.hraw(major, P.blen(xs)), xs)), 5n+_)
  app.le(H.hraw(major, P.blen(xs)), xs, 5n, C.len(xs), hraw.len(major, P.blen(xs)), MNat.le_refl(C.len(xs)))

# The model encoding is no longer than size says.
def msize(+m: V.MV, +hd: Bool, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), sm: EM.small(m, limit)) -> MNat.le(C.len(EM.menc(m, hd)), Laws.size(V.reify(m))):
  match m:
    case V.MU{+v}:
      uraw.len(0, v)
    case V.MN{+v}:
      uraw.len(1, v)
    case V.MB{+xs}:
      str.len(2, xs, limit, hu, sm)
    case V.MT{+xs}:
      str.len(3, xs, limit, hu, sm)
    case V.MS{+s}:
      sraw.len(s)
    case V.MF{+f}:
      fraw.len(f)
    case V.MG{+n, +x}:
      app.le(H.uraw(6, n), EM.menc(x, True{}), 9n, Laws.size(V.reify(x)), uraw.len(6, n), msize(x, True{}, limit, hu, sm))
    case V.MA{items}:
      match items:
        case Nil{}:
          mhead.len(hd, 4, 0n, Nil{}, 0n, {==})
        case +h <> +t:
          match sm:
            case Tuple{sh, st}:
              +ht = msize(V.MA{t}, False{}, limit, hu, st)
              %Equal.sym(Cbor.Val, V.reify(V.MA{h <> t}), Cbor.Arr{V.vals(h <> t)}, V.reify.arr(h <> t)) : MNat.le(C.len(EM.menc(V.MA{h <> t}, hd)), Laws.size(_))
              mhead.len(hd, 4, 1n+EM.mlen(V.MA{t}), List.append(&2, U32, EM.menc(h, True{}), EM.menc(V.MA{t}, False{})), Nat.add(Laws.size(V.reify(h)), Laws.size(Cbor.Arr{V.vals(t)})),
                app.le(EM.menc(h, True{}), EM.menc(V.MA{t}, False{}), Laws.size(V.reify(h)), Laws.size(Cbor.Arr{V.vals(t)}), msize(h, True{}, limit, hu, sh),
                  (%V.reify.arr(t) : MNat.le(C.len(EM.menc(V.MA{t}, False{})), Laws.size(_)); ht)))
    case V.MO{items}:
      match items:
        case Nil{}:
          mhead.len(hd, 5, 0n, Nil{}, 0n, {==})
        case V.ME{+k, +x} <> +t:
          match sm:
            case Tuple{sk, Tuple{sx, st}}:
              +ht = msize(V.MO{t}, False{}, limit, hu, st)
              +kx = List.append(&2, U32, EM.menc(k, True{}), EM.menc(x, True{}))
              +SK = Nat.add(Laws.size(V.reify(k)), Laws.size(V.reify(x)))
              %Equal.sym(Cbor.Val, V.reify(V.MO{V.ME{k, x} <> t}), Cbor.Obj{V.pairs(V.ME{k, x} <> t)}, V.reify.obj(V.ME{k, x} <> t)) : MNat.le(C.len(EM.menc(V.MO{V.ME{k, x} <> t}, hd)), Laws.size(_))
              mhead.len(hd, 5, 1n+EM.mlen(V.MO{t}), List.append(&2, U32, kx, EM.menc(V.MO{t}, False{})), Nat.add(SK, Laws.size(Cbor.Obj{V.pairs(t)})),
                app.le(kx, EM.menc(V.MO{t}, False{}), SK, Laws.size(Cbor.Obj{V.pairs(t)}),
                  app.le(EM.menc(k, True{}), EM.menc(x, True{}), Laws.size(V.reify(k)), Laws.size(V.reify(x)), msize(k, True{}, limit, hu, sk), msize(x, True{}, limit, hu, sx)),
                  (%V.reify.obj(t) : MNat.le(C.len(EM.menc(V.MO{t}, False{})), Laws.size(_)); ht)))

# The law
# -------

def finish.rm(+m: V.MV, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +ok: V.ok(m), +sm: EM.small(m, limit), +bm: MNat.lt(Nat.add(Laws.size(V.reify(m)), 3n), limit)) ->
  {Laws.rt(V.reify(m)) == Some{V.reify(m)} : Maybe<&1, Cbor.Val>}:
  +E = EM.menc(m, True{})
  +hs : MNat.le(C.len(E), Laws.size(V.reify(m))) = msize(m, True{}, limit, hu, sm)
  +fit : MNat.lt(Nat.add(String.length(Model.byte.text(E)), 3n), limit) = (
    %Equal.sym(Nat, String.length(Model.byte.text(E)), C.len(E), WL.text.len(E)) : MNat.lt(Nat.add(_, 3n), limit)
    MNat.lt_of_le_of_lt(Nat.add(C.len(E), 3n), Nat.add(Laws.size(V.reify(m)), 3n), limit, MNat.add_le_add_right(C.len(E), Laws.size(V.reify(m)), 3n, hs), bm))
  %Equal.sym(Maybe<&1, Bytes.Bytes>, Cbor.encode(V.reify(m)), Some{Model.pack(E)}, EM.encode.model(m, limit, ok, sm, fit, hu)) : {Laws.redec(_) == Some{V.reify(m)} : Maybe<&1, Cbor.Val>}
  D.model.decode(m, limit, ok, sm, fit, hu)

def finish.m(+m: V.MV, -v: Cbor.Val, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +ok: V.ok(m), +sm: EM.small(m, limit), e: {V.reify(m) == v : Cbor.Val}) ->
  MNat.lt(Nat.add(Laws.size(v), 3n), limit) -> {Laws.rt(v) == Some{v} : Maybe<&1, Cbor.Val>}:
  %e : MNat.lt(Nat.add(Laws.size(_), 3n), limit) -> {Laws.rt(_) == Some{_} : Maybe<&1, Cbor.Val>}
  +bm => finish.rm(m, limit, hu, ok, sm, bm)

def finish(-v: Cbor.Val, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(Nat.add(Laws.size(v), 3n), limit), r: Rep(v, limit)) -> {Laws.rt(v) == Some{v} : Maybe<&1, Cbor.Val>}:
  match r:
    case Tuple{+m, Tuple{e, Tuple{ok, sm}}}:
      finish.m(m, v, limit, hu, ok, sm, e)(bound)

def roundtrip(v: Cbor.Val, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), ok: Laws.Valid(v, limit), bound: MNat.lt(Nat.add(Laws.size(v), 3n), limit)) -> {Laws.rt(v) == Some{v} : Maybe<&1, Cbor.Val>}:
  finish(v, limit, hu, bound, bridge(v, limit, ok))
