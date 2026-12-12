import Base
import ./csv.bend as C
import ./roundtrip-model.bend as M
import ./span-readback-proof.bend as Span
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Layout(+len: U32, +t: T.Tree<U32>, sp: List<&2, C.Span>, rev: List<&2, String>) -> Data:
  match sp rev:
    case Nil{} Nil{}: Unit
    case Con{C.Span{+s, +e, +esc}, +rest} Con{+x, +xs}:
      +Sigma<Span.Field(len, t, s, U32.sub(e, s), esc, x), _ => Layout(len, t, rest, xs)>
    case _ _: Empty

def Witness(+len: U32, +t: T.Tree<U32>, p: C.Span, +s: String) -> Data:
  match p:
    case C.Span{+i, +j, +esc}: Span.Field(len, t, i, U32.sub(j, i), esc, s)

def push(+len: U32, +t: T.Tree<U32>, p: C.Span, +s: String, +sp: List<&2, C.Span>, +rev: List<&2, String>,
    old: Layout(len, t, sp, rev), just: Witness(len, t, p, s)) -> Layout(len, t, p <> sp, s <> rev):
  match p:
    case C.Span{+i, +j, +esc}: (just, old)

def Cut(+t: T.Tree<U32>, +sp: List<&2, C.Span>, +rev: List<&2, String>, +acc: List<&2, String>) -> Data:
  {C.cut.go(sp, (T.reify(U32, t), M.bytes.row(acc))) == (T.reify(U32, t), M.bytes.row(List.reverse.go(&2, String, rev, acc))) : Array<U32> & List<&1, Bytes.Bytes>}

def step(+len: U32, +t: T.Tree<U32>, +i: U32, +j: U32, +esc: Bool, +s: String,
    +sp: List<&2, C.Span>, +rev: List<&2, String>, +acc: List<&2, String>,
    one: {C.cut.fin(U32.sub(j, i), esc, Bytes.copy(U32.sub(j, i), T.reify(U32, t), Bytes.alloc(U32.sub(j, i)), i, 0), M.bytes.row(acc)) ==
      (T.reify(U32, t), M.bytes.row(s <> acc)) : Array<U32> & List<&1, Bytes.Bytes>},
    rest: Cut(t, sp, rev, s <> acc)) -> Cut(t, C.Span{i, j, esc} <> sp, s <> rev, acc):
  %Equal.sym(Array<U32> & List<&1, Bytes.Bytes>,
    C.cut.fin(U32.sub(j, i), esc, Bytes.copy(U32.sub(j, i), T.reify(U32, t), Bytes.alloc(U32.sub(j, i)), i, 0), M.bytes.row(acc)),
    (T.reify(U32, t), M.bytes.row(s <> acc)), one) :
    {C.cut.go(sp, _) == (T.reify(U32, t), M.bytes.row(List.reverse.go(&2, String, rev, s <> acc))) : Array<U32> & List<&1, Bytes.Bytes>}
  rest

def cut(+len: U32, +t: T.Tree<U32>, +sp: List<&2, C.Span>, +rev: List<&2, String>, +acc: List<&2, String>, +lim: Nat,
    +canon: {Local.canonical(Local.Bytes{len, T.reify(U32, t)}) == True{} : Bool}, +bound: N.lt(Nat.add(U32.to_nat(len), 3n), lim),
    +hu: N.le(lim, L.pow2(32n)), h: Layout(len, t, sp, rev)) -> Cut(t, sp, rev, acc):
  match sp rev:
    case Nil{} Nil{}: {==}
    case Con{C.Span{+i, +j, +esc}, +rest} Con{+x, +xs}:
      (head, tail) = h
      step(len, t, i, j, esc, x, rest, xs, acc, Span.read(len, t, i, U32.sub(j, i), esc, x, M.bytes.row(acc), canon, lim, bound, hu, head),
        cut(len, t, rest, xs, x <> acc, lim, canon, bound, hu, tail))
    case Nil{} Con{+x, +xs}: Empty.absurd(Cut(t, Nil{}, x <> xs, acc), h)
    case Con{+p, +ps} Nil{}: Empty.absurd(Cut(t, p <> ps, Nil{}, acc), h)
