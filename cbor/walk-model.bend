import Base
import ./cbor.bend as Cbor
import ./model.bend as Model
import ./head-model.bend as H
import ./value-model.bend as V
import ./plan-proof.bend as P
import ./encode-model-proof.bend as EM
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# The octets the decoder reads for m, then tail.
def ehead(hd: Bool, +major: U32, +k: Nat, +body: List<&2, U32>) -> List<&2, U32>:
  match hd:
    case True{}:
      List.append(&2, U32, H.bm(H.hraw(major, U32.from_nat(k))), body)
    case False{}:
      body

def emit(+m: V.MV, hd: Bool, +tail: List<&2, U32>) -> List<&2, U32>:
  match m:
    case V.MU{v}:
      List.append(&2, U32, H.bm(H.uraw(0, v)), tail)
    case V.MN{v}:
      List.append(&2, U32, H.bm(H.uraw(1, v)), tail)
    case V.MB{xs}:
      List.append(&2, U32, H.bm(H.hraw(2, P.blen(xs))), List.append(&2, U32, xs, tail))
    case V.MT{xs}:
      List.append(&2, U32, H.bm(H.hraw(3, P.blen(xs))), List.append(&2, U32, xs, tail))
    case V.MA{Nil{}}:
      ehead(hd, 4, 0n, tail)
    case V.MA{h <> t}:
      ehead(hd, 4, 1n+EM.mlen(V.MA{t}), emit(h, True{}, emit(V.MA{t}, False{}, tail)))
    case V.MO{Nil{}}:
      ehead(hd, 5, 0n, tail)
    case V.MO{V.ME{k, x} <> t}:
      ehead(hd, 5, 1n+EM.mlen(V.MO{t}), emit(k, True{}, emit(x, True{}, emit(V.MO{t}, False{}, tail))))
    case V.MG{n, x}:
      List.append(&2, U32, H.bm(H.uraw(6, n)), emit(x, True{}, tail))
    case V.MS{s}:
      List.append(&2, U32, H.bm(H.sraw(s)), tail)
    case V.MF{f}:
      List.append(&2, U32, H.bm(H.fraw(f)), tail)

# Lists
# -----

def app.assoc(+a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>) -> {List.append(&2, U32, List.append(&2, U32, a, b), c) == List.append(&2, U32, a, List.append(&2, U32, b, c)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case +x <> +r:
      Equal.cong(List<&2, U32>, List<&2, U32>, y => x <> y, List.append(&2, U32, List.append(&2, U32, r, b), c), List.append(&2, U32, r, List.append(&2, U32, b, c)), app.assoc(r, b, c))

def app.nil(+a: List<&2, U32>) -> {List.append(&2, U32, a, Nil{}) == a : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case +x <> +r:
      Equal.cong(List<&2, U32>, List<&2, U32>, y => x <> y, List.append(&2, U32, r, Nil{}), r, app.nil(r))

def bm.app(+a: List<&2, U32>, +b: List<&2, U32>) -> {H.bm(List.append(&2, U32, a, b)) == List.append(&2, U32, H.bm(a), H.bm(b)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case +x <> +r:
      Equal.cong(List<&2, U32>, List<&2, U32>, y => Bytes.b8(x) <> y, H.bm(List.append(&2, U32, r, b)), List.append(&2, U32, H.bm(r), H.bm(b)), bm.app(r, b))

def bm.oct(+xs: List<&2, U32>, h: Model.octets(xs)) -> {H.bm(xs) == xs : List<&2, U32>}:
  match xs h:
    case Nil{} _:
      {==}
    case +c <> +r Tuple{e, more}:
      %e : {Bytes.b8(c) <> H.bm(r) == _ <> r : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, y => Bytes.b8(c) <> y, H.bm(r), r, bm.oct(r, more))

def L() -> Type:
  List<&2, U32>

# Packing a then b, then tail.
def seq(+a: List<&2, U32>, +b: List<&2, U32>, +tail: List<&2, U32>) -> {List.append(&2, U32, H.bm(List.append(&2, U32, a, b)), tail) == List.append(&2, U32, H.bm(a), List.append(&2, U32, H.bm(b), tail)) : L}:
  %Equal.sym(L, H.bm(List.append(&2, U32, a, b)), List.append(&2, U32, H.bm(a), H.bm(b)), bm.app(a, b)) : {List.append(&2, U32, _, tail) == List.append(&2, U32, H.bm(a), List.append(&2, U32, H.bm(b), tail)) : L}
  app.assoc(H.bm(a), H.bm(b), tail)

def link(+a: List<&2, U32>, +x: List<&2, U32>, +y: List<&2, U32>, e: {x == y : L}) -> {List.append(&2, U32, a, x) == List.append(&2, U32, a, y) : L}:
  Equal.cong(L, L, z => List.append(&2, U32, a, z), x, y, e)

def ehead.eq(hd: Bool, +major: U32, +k: Nat, +body: List<&2, U32>, +tail: List<&2, U32>, +X: List<&2, U32>, e: {List.append(&2, U32, H.bm(body), tail) == X : L}) ->
  {List.append(&2, U32, H.bm(P.mhead(hd, major, k, body)), tail) == ehead(hd, major, k, X) : L}:
  match hd:
    case True{}:
      +hd = H.hraw(major, U32.from_nat(k))
      Equal.trans(L, List.append(&2, U32, H.bm(List.append(&2, U32, hd, body)), tail), List.append(&2, U32, H.bm(hd), List.append(&2, U32, H.bm(body), tail)), List.append(&2, U32, H.bm(hd), X),
        seq(hd, body, tail), link(H.bm(hd), List.append(&2, U32, H.bm(body), tail), X, e))
    case False{}:
      e

def two(+a: List<&2, U32>, +b: List<&2, U32>, +tail: List<&2, U32>, +Y: List<&2, U32>, +X: List<&2, U32>, eb: {List.append(&2, U32, H.bm(b), tail) == Y : L}, ea: {List.append(&2, U32, H.bm(a), Y) == X : L}) ->
  {List.append(&2, U32, H.bm(List.append(&2, U32, a, b)), tail) == X : L}:
  Equal.trans(L, List.append(&2, U32, H.bm(List.append(&2, U32, a, b)), tail), List.append(&2, U32, H.bm(a), List.append(&2, U32, H.bm(b), tail)), X, seq(a, b, tail),
    Equal.trans(L, List.append(&2, U32, H.bm(a), List.append(&2, U32, H.bm(b), tail)), List.append(&2, U32, H.bm(a), Y), X, link(H.bm(a), List.append(&2, U32, H.bm(b), tail), Y, eb), ea))

# Packing the encoder's octets reads as emit.
def emit.eq(+m: V.MV, hd: Bool, +tail: List<&2, U32>, ok: V.ok(m)) -> {List.append(&2, U32, H.bm(EM.menc(m, hd)), tail) == emit(m, hd, tail) : L}:
  match m:
    case V.MU{+v}:
      {==}
    case V.MN{+v}:
      {==}
    case V.MB{+xs}:
      two(H.hraw(2, P.blen(xs)), xs, tail, List.append(&2, U32, xs, tail), emit(V.MB{xs}, hd, tail), Equal.cong(L, L, z => List.append(&2, U32, z, tail), H.bm(xs), xs, bm.oct(xs, ok)), {==})
    case V.MT{+xs}:
      match ok:
        case Tuple{octs, okt}:
          two(H.hraw(3, P.blen(xs)), xs, tail, List.append(&2, U32, xs, tail), emit(V.MT{xs}, hd, tail), Equal.cong(L, L, z => List.append(&2, U32, z, tail), H.bm(xs), xs, bm.oct(xs, octs)), {==})
    case V.MS{+s}:
      {==}
    case V.MF{+f}:
      {==}
    case V.MG{+n, +x}:
      two(H.uraw(6, n), EM.menc(x, True{}), tail, emit(x, True{}, tail), emit(V.MG{n, x}, hd, tail), emit.eq(x, True{}, tail, ok), {==})
    case V.MA{items}:
      match items:
        case Nil{}:
          ehead.eq(hd, 4, 0n, Nil{}, tail, tail, {==})
        case +h <> +t:
          match ok:
            case Tuple{okh, okt}:
              +Y = emit(V.MA{t}, False{}, tail)
              ehead.eq(hd, 4, 1n+EM.mlen(V.MA{t}), List.append(&2, U32, EM.menc(h, True{}), EM.menc(V.MA{t}, False{})), tail, emit(h, True{}, Y),
                two(EM.menc(h, True{}), EM.menc(V.MA{t}, False{}), tail, Y, emit(h, True{}, Y), emit.eq(V.MA{t}, False{}, tail, okt), emit.eq(h, True{}, Y, okh)))
    case V.MO{items}:
      match items:
        case Nil{}:
          ehead.eq(hd, 5, 0n, Nil{}, tail, tail, {==})
        case V.ME{+k, +x} <> +t:
          match ok:
            case Tuple{okk, Tuple{okx, okt}}:
              +Z = emit(V.MO{t}, False{}, tail)
              +Y = emit(x, True{}, Z)
              +mk = EM.menc(k, True{})
              +mx = EM.menc(x, True{})
              +mt = EM.menc(V.MO{t}, False{})
              ehead.eq(hd, 5, 1n+EM.mlen(V.MO{t}), List.append(&2, U32, List.append(&2, U32, mk, mx), mt), tail, emit(k, True{}, Y),
                two(List.append(&2, U32, mk, mx), mt, tail, Z, emit(k, True{}, Y), emit.eq(V.MO{t}, False{}, tail, okt),
                  two(mk, mx, Z, Y, emit(k, True{}, Y), emit.eq(x, True{}, Z, okx), emit.eq(k, True{}, Y, okk))))
