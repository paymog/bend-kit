import Base
import ./slice-text-proof.bend as S
import ../bytes/bytes.bend as L
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as N

def Raw(+txt: String, +start: U32, +n: U32) -> String:
  String.take(String.drop(txt, U32.to_nat(start)), U32.to_nat(n))

def piece(+txt: String, +start: U32, +n: U32) -> Bytes.Bytes:
  Bytes.from_string(Raw(txt, start, n))

def inner(+txt: String, cuts: List<&2, U32>, +last: U32, +m: U32, prior: Bytes.Bytes, acc: List<&1, Bytes.Bytes>) -> List<&1, Bytes.Bytes>:
  match cuts:
    case Nil{}:
      piece(txt, 0, last) <> prior <> acc
    case Con{+j, rest}:
      inner(txt, rest, j, m, piece(txt, U32.add(j, m), U32.sub(U32.sub(last, j), m)), prior <> acc)

def pieces(+txt: String, cuts: List<&2, U32>, +len: U32, +m: U32) -> List<&1, Bytes.Bytes>:
  match cuts:
    case Nil{}:
      [Bytes.from_string(txt)]
    case Con{+j, t}:
      inner(txt, t, j, m, piece(txt, U32.add(j, m), U32.sub(U32.sub(len, j), m)), Nil{})

def Src(+len: U32, +t: T.Tree<U32>) -> Bytes.Bytes:
  Bytes.Bytes{len, T.reify(U32, t)}

def SliceEq(+len: U32, +t: T.Tree<U32>, +i: U32, +n: U32) -> Data:
  {Bytes.slice(Src(len, t), i, n) == (Src(len, t), piece(Bytes.to_string(Src(len, t)), i, n)) : Bytes.Bytes & Bytes.Bytes}

def inner.eq(+len: U32, +t: T.Tree<U32>, +cuts: List<&2, U32>, +last: U32, +m: U32, -prior: Bytes.Bytes, -acc: List<&1, Bytes.Bytes>) -> Data:
  {Bytes.split.cut(cuts, (Src(len, t), prior), last, m, acc) == inner(Bytes.to_string(Src(len, t)), cuts, last, m, prior, acc) : List<&1, Bytes.Bytes>}

def inner.done(+len: U32, +t: T.Tree<U32>, +last: U32, +m: U32, -prior: Bytes.Bytes, -acc: List<&1, Bytes.Bytes>, e: SliceEq(len, t, 0, last)) ->
  inner.eq(len, t, Nil{}, last, m, prior, acc):
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Src(len, t), 0, last), (Src(len, t), piece(Bytes.to_string(Src(len, t)), 0, last)), e) :
    {Bytes.snd(_) <> prior <> acc == piece(Bytes.to_string(Src(len, t)), 0, last) <> prior <> acc : List<&1, Bytes.Bytes>}
  {==}

def inner.step(+len: U32, +t: T.Tree<U32>, +cuts: List<&2, U32>, +last: U32, +m: U32, +j: U32, -prior: Bytes.Bytes, -acc: List<&1, Bytes.Bytes>,
  e: SliceEq(len, t, U32.add(j, m), U32.sub(U32.sub(last, j), m)),
  h: inner.eq(len, t, cuts, j, m, piece(Bytes.to_string(Src(len, t)), U32.add(j, m), U32.sub(U32.sub(last, j), m)), prior <> acc)) ->
  inner.eq(len, t, j <> cuts, last, m, prior, acc):
  +pos = U32.add(j, m)
  +size = U32.sub(U32.sub(last, j), m)
  +txt = Bytes.to_string(Src(len, t))
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Src(len, t), pos, size), (Src(len, t), piece(txt, pos, size)), e) :
    {Bytes.split.cut(cuts, _, j, m, prior <> acc) == inner(txt, cuts, j, m, piece(txt, pos, size), prior <> acc) : List<&1, Bytes.Bytes>}
  h
def Witness(+len: U32, +t: T.Tree<U32>, +cap: Nat) -> Data:
  +Sigma<Nat, limit => +Sigma<{L.canonical(L.Bytes{len, T.reify(U32, t)}) == True{} : Bool}, _ =>
    +Sigma<N.lt(Nat.add(U32.to_nat(len), 3n), limit), _ => N.le(limit, cap)>>>

def slice(+len: U32, +t: T.Tree<U32>, +i: U32, +n: U32, +cap: Nat, e: {cap == Lemmas.pow2(32n) : Nat}, witness: Witness(len, t, cap)) ->
  SliceEq(len, t, i, n):
  (limit, canonical, bound, fits) = witness
  S.exact.pair(len, t, i, n, canonical, limit, bound, (%e : N.le(limit, _); fits))

def replay(+cuts: List<&2, U32>, +len: U32, +t: T.Tree<U32>, +last: U32, +m: U32, -prior: Bytes.Bytes, -acc: List<&1, Bytes.Bytes>,
  +cap: Nat, +e: {cap == Lemmas.pow2(32n) : Nat}, +witness: Witness(len, t, cap)) ->
  inner.eq(len, t, cuts, last, m, prior, acc):
  match cuts:
    case Nil{}:
      inner.done(len, t, last, m, prior, acc, slice(len, t, 0, last, cap, e, witness))
    case Con{+j, +rest}:
      +pos = U32.add(j, m)
      +size = U32.sub(U32.sub(last, j), m)
      inner.step(len, t, rest, last, m, j, prior, acc, slice(len, t, pos, size, cap, e, witness),
        replay(rest, len, t, j, m, piece(Bytes.to_string(Src(len, t)), pos, size), prior <> acc, cap, e, witness))

def pieces.of(+cuts: List<&2, U32>, +len: U32, +t: T.Tree<U32>, +m: U32, repack: {Bytes.from_string(Bytes.to_string(Src(len, t))) == Src(len, t) : Bytes.Bytes},
  +cap: Nat, +e: {cap == Lemmas.pow2(32n) : Nat}, +witness: Witness(len, t, cap)) ->
  {Bytes.split.of(cuts, Src(len, t), len, m) == pieces(Bytes.to_string(Src(len, t)), cuts, len, m) : List<&1, Bytes.Bytes>}:
  match cuts:
    case Nil{}:
      %repack : {[_] == [Bytes.from_string(Bytes.to_string(Src(len, t)))] : List<&1, Bytes.Bytes>}
      {==}
    case Con{+j, +rest}:
      +pos = U32.add(j, m)
      +size = U32.sub(U32.sub(len, j), m)
      +txt = Bytes.to_string(Src(len, t))
      %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Src(len, t), pos, size), (Src(len, t), piece(txt, pos, size)), slice(len, t, pos, size, cap, e, witness)) :
        {Bytes.split.cut(rest, _, j, m, Nil{}) == inner(txt, rest, j, m, piece(txt, pos, size), Nil{}) : List<&1, Bytes.Bytes>}
      replay(rest, len, t, j, m, piece(txt, pos, size), Nil{}, cap, e, witness)

