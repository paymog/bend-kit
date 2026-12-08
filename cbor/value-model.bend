import Base
import ./cbor.bend as Cbor
import ./model.bend as Model
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# A copyable value: each byte or text string is the octet list it packs.
type MV is Data:
  MU{value: Cbor.W64}
  MN{value: Cbor.W64}
  MB{xs: List<&2, U32>}
  MT{xs: List<&2, U32>}
  MA{items: List<&2, MV>}
  MO{items: List<&2, ME>}
  MG{number: Cbor.W64, value: MV}
  MS{value: Cbor.Simple}
  MF{value: Cbor.Float}

type ME is Data:
  ME{key: MV, value: MV}

def arr.cons(h: Cbor.Val, t: Cbor.Val) -> Cbor.Val:
  match t:
    case Cbor.Arr{items}:
      Cbor.Arr{h <> items}
    case _:
      t

def obj.cons(k: Cbor.Val, x: Cbor.Val, t: Cbor.Val) -> Cbor.Val:
  match t:
    case Cbor.Obj{items}:
      Cbor.Obj{(k, x) <> items}
    case _:
      t

def reify(m: MV) -> Cbor.Val:
  match m:
    case MU{v}:
      Cbor.UInt{v}
    case MN{v}:
      Cbor.NInt{v}
    case MB{xs}:
      Cbor.BStr{Model.pack(xs)}
    case MT{xs}:
      Cbor.TStr{Model.pack(xs)}
    case MA{Nil{}}:
      Cbor.Arr{Nil{}}
    case MA{h <> t}:
      arr.cons(reify(h), reify(MA{t}))
    case MO{Nil{}}:
      Cbor.Obj{Nil{}}
    case MO{ME{k, x} <> t}:
      obj.cons(reify(k), reify(x), reify(MO{t}))
    case MG{n, x}:
      Cbor.Tag{n, reify(x)}
    case MS{s}:
      Cbor.Sim{s}
    case MF{f}:
      Cbor.Flt{f}

def vals(ts: List<&2, MV>) -> List<&1, Cbor.Val>:
  match ts:
    case Nil{}:
      Nil{}
    case h <> t:
      reify(h) <> vals(t)

def pairs(ts: List<&2, ME>) -> List<&1, Cbor.Val & Cbor.Val>:
  match ts:
    case Nil{}:
      Nil{}
    case ME{k, x} <> t:
      (reify(k), reify(x)) <> pairs(t)

def reify.arr(+ts: List<&2, MV>) -> {reify(MA{ts}) == Cbor.Arr{vals(ts)} : Cbor.Val}:
  match ts:
    case Nil{}:
      {==}
    case +h <> +t:
      %Equal.sym(Cbor.Val, reify(MA{t}), Cbor.Arr{vals(t)}, reify.arr(t)) : {arr.cons(reify(h), _) == Cbor.Arr{vals(ts)} : Cbor.Val}
      {==}

def reify.obj(+ts: List<&2, ME>) -> {reify(MO{ts}) == Cbor.Obj{pairs(ts)} : Cbor.Val}:
  match ts:
    case Nil{}:
      {==}
    case ME{+k, +x} <> +t:
      %Equal.sym(Cbor.Val, reify(MO{t}), Cbor.Obj{pairs(t)}, reify.obj(t)) : {obj.cons(reify(k), reify(x), _) == Cbor.Obj{pairs(ts)} : Cbor.Val}
      {==}

def snd(r: Bytes.Bytes & Bool) -> Bool:
  (b, ok) = r
  ok

def simple.ok(s: Cbor.Simple) -> Data:
  match s:
    case Cbor.Other{v}:
      {Cbor.simple.ok(v) == True{} : Bool}
    case _:
      Unit

def float.ok(f: Cbor.Float) -> Data:
  match f:
    case Cbor.Half{bits}:
      {U32.is_eq(U32.shrn(bits, 16n), 0) == True{} : Bool}
    case _:
      Unit

# Every nested value passes the encoder's checks, and every payload holds octets.
def ok(m: MV) -> Data:
  match m:
    case MB{xs}:
      Model.octets(xs)
    case MT{xs}:
      Sigma<&2, &2, Model.octets(xs), h => {snd(Cbor.text.check(Model.pack(xs))) == True{} : Bool}>
    case MA{Nil{}}:
      Unit
    case MA{h <> t}:
      Sigma<&2, &2, ok(h), x => ok(MA{t})>
    case MO{Nil{}}:
      Unit
    case MO{ME{k, x} <> t}:
      Sigma<&2, &2, ok(k), a => Sigma<&2, &2, ok(x), b => ok(MO{t})>>
    case MG{n, x}:
      ok(x)
    case MS{s}:
      simple.ok(s)
    case MF{f}:
      float.ok(f)
    case _:
      Unit
