import Base
import ./csv.bend as C
import ./slice-text-proof.bend as S
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Fields() -> Type:
  List<&1, Bytes.Bytes>

def extract(esc: Bool, r: Bytes.Bytes & Bytes.Bytes, acc: Fields()) -> Array<U32> & Fields():
  (Bytes.Bytes{n, buf}, b) = r
  (buf, C.field.of(esc, b) <> acc)

def cut.same(+len: U32, +n: U32, +esc: Bool, r: Array<U32> & Array<U32>, acc: Fields()) ->
  {C.cut.fin(n, esc, r, acc) == extract(esc, Bytes.slice.fin(len, n, r), acc) : Array<U32> & Fields()}:
  (a, b) = r
  {==}

def Raw(+len: U32, +t: T.Tree<U32>, +start: U32, +n: U32) -> String:
  String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, T.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(n))

def Field(+len: U32, +t: T.Tree<U32>, +start: U32, +n: U32, +esc: Bool, +field: String) -> Data:
  +Sigma<N.le(U32.to_nat(start), U32.to_nat(len)), _ =>
    +Sigma<N.le(U32.to_nat(n), U32.to_nat(U32.sub(len, start))), _ =>
      {C.field.of(esc, Bytes.from_string(Raw(len, t, start, n))) == Bytes.from_string(field) : Bytes.Bytes}>>

def read(+len: U32, +t: T.Tree<U32>, +start: U32, +n: U32, +esc: Bool, +field: String, acc: Fields(),
  canon: {Local.canonical(Local.Bytes{len, T.reify(U32, t)}) == True{} : Bool}, +limit: Nat,
  bound: N.lt(Nat.add(U32.to_nat(len), 3n), limit), fits: N.le(limit, L.pow2(32n)), cert: Field(len, t, start, n, esc, field)) ->
  {C.cut.fin(n, esc, Bytes.copy(n, T.reify(U32, t), Bytes.alloc(n), start, 0), acc) == (T.reify(U32, t), Bytes.from_string(field) <> acc) : Array<U32> & Fields()}:
  (hs, hn, dec) = cert
  -r = Bytes.copy(n, T.reify(U32, t), Bytes.alloc(n), start, 0)
  %Equal.sym(Array<U32> & Fields(), C.cut.fin(n, esc, r, acc), extract(esc, Bytes.slice.fin(len, n, r), acc),
      cut.same(len, n, esc, Bytes.copy(n, T.reify(U32, t), Bytes.alloc(n), start, 0), acc)) :
    {_ == (T.reify(U32, t), Bytes.from_string(field) <> acc) : Array<U32> & Fields()}
  %S.unclamped(len, t, start, n, hs, hn) : {extract(esc, _, acc) == (T.reify(U32, t), Bytes.from_string(field) <> acc) : Array<U32> & Fields()}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Bytes.Bytes{len, T.reify(U32, t)}, start, n),
      (Bytes.Bytes{len, T.reify(U32, t)}, Bytes.from_string(Raw(len, t, start, n))), S.exact.pair(len, t, start, n, canon, limit, bound, fits)) :
    {extract(esc, _, acc) == (T.reify(U32, t), Bytes.from_string(field) <> acc) : Array<U32> & Fields()}
  %Equal.sym(Bytes.Bytes, C.field.of(esc, Bytes.from_string(Raw(len, t, start, n))), Bytes.from_string(field), dec) :
    {(T.reify(U32, t), _ <> acc) == (T.reify(U32, t), Bytes.from_string(field) <> acc) : Array<U32> & Fields()}
  {==}
