import Base
import ./csv.bend as C
import ./field-width-proof.bend as Width
import ./field-window-proof.bend as F
import ./needs-proof.bend as Needs
import ./roundtrip-model.bend as M
import ./row-cut-proof.bend as Cut
import ./row-place-proof.bend as Place
import ./row-scan-proof.bend as Row
import ./scan-reads-proof.bend as R
import ./scan-steps-proof.bend as S
import ./wire-field-proof.bend as W
import ../bytes/append-proof.bend as P
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/list.bend as ListP

def field.tail(+s: String, +tail: String) -> N.le(String.length(tail), String.length(M.field(s, tail))):
  +q = Needs.needs(s)
  %Equal.sym(String, M.field(s, tail), W.text(q, s) ++ tail, W.append(q, s, tail)) : N.le(String.length(tail), String.length(_))
  Width.append.right(W.text(q, s), tail)

def more.tail(+xs: List<&2, String>, +tail: String) -> N.le(String.length(tail), String.length(M.fields.more(xs, tail))):
  match xs:
    case Nil{}: N.le_refl(String.length(tail))
    case Con{+x, +rest}:
      +a = M.fields.more(rest, tail)
      +b = M.field(x, a)
      N.le_trans(String.length(tail), String.length(a), 1n+String.length(b), more.tail(rest, tail),
        N.le_trans(String.length(a), String.length(b), 1n+String.length(b), field.tail(x, a), N.le_of_lt(String.length(b), 1n+String.length(b), N.lt_succ_self(String.length(b)))))

def fields.tail(+xs: List<&2, String>, +tail: String) -> N.le(String.length(tail), String.length(M.fields(xs, tail))):
  match xs:
    case Nil{}: N.le_refl(String.length(tail))
    case Con{SNil{}, Nil{}}: Width.append.right("\"\"", tail)
    case Con{SCon{c, r}, Nil{}}: field.tail(SCon{c, r}, tail)
    case Con{+x, Con{+y, +rs}}:
      +a = M.fields.more(y <> rs, tail)
      %Equal.sym(String, M.fields(x <> y <> rs, tail), M.field(x, a), M.fields.many(x, y, rs, tail)) : N.le(String.length(tail), String.length(_))
      N.le_trans(String.length(tail), String.length(a), String.length(M.field(x, a)), more.tail(y <> rs, tail), field.tail(x, a))

def active(+xs: List<&2, String>, +tail: String) -> N.lt(0n, String.length(M.fields(xs, "\r\n" ++ tail))):
  N.lt_of_lt_of_le(0n, 2n+String.length(tail), String.length(M.fields(xs, "\r\n" ++ tail)), {==}, fields.tail(xs, "\r\n" ++ tail))

def remaining(+len: U32, +i: U32, +pre: String, +source: String, +at: {U32.to_nat(i) == String.length(pre) : Nat},
    total: {U32.to_nat(len) == String.length(pre ++ source) : Nat}) ->
    {U32.to_nat(len) == Nat.add(U32.to_nat(i), String.length(source)) : Nat}:
  +n = String.length(source)
  %Equal.sym(Nat, U32.to_nat(i), String.length(pre), at) : {U32.to_nat(len) == Nat.add(_, n) : Nat}
  %P.length_append(pre, source) : {U32.to_nat(len) == _ : Nat}
  total

def starts(+len: U32, +i: U32, +count: Nat, at: {U32.to_nat(len) == Nat.add(U32.to_nat(i), count) : Nat}, h: N.lt(0n, count)) ->
    {U32.is_lt(i, len) == True{} : Bool}:
  +p = U32.to_nat(i)
  %Equal.sym(Bool, U32.is_lt(i, len), Nat.is_lt(p, U32.to_nat(len)), L.u32_is_lt_nat(i, len)) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(len), Nat.add(p, count), at) : N.lt(p, _)
  %N.add_zero(p) : N.lt(_, Nat.add(p, count))
  N.add_lt_add_left(0n, count, p, h)

def cursor(+len: U32, +t: T.Tree<U32>, +i: U32) -> C.Cur:
  C.Cur{Bytes.Bytes{len, T.reify(U32, t)}, i}

def Exact(+len: U32, +t: T.Tree<U32>, +i: U32, +j: U32, +xs: List<&2, String>) -> Data:
  {C.next(cursor(len, t, i)) == C.Row{M.bytes.row(xs), cursor(len, t, j)} : C.Next}

def next(+len: U32, +t: T.Tree<U32>, +i: U32, +j: U32, +n: Nat, +sp: List<&2, C.Span>, +xs: List<&2, String>,
    live: {U32.is_lt(i, len) == True{} : Bool}, fuel: {U32.to_nat(U32.sub(len, i)) == n : Nat},
    read: {S.run(1n+n, t, len, i, S.At{C.SStart{}, i, False{}, Nil{}}) == (T.reify(U32, t), C.SRow{sp, j}) : Array<U32> & C.Scan},
    put: {C.cut.go(sp, (T.reify(U32, t), Nil{})) == (T.reify(U32, t), M.bytes.row(xs)) : Array<U32> & List<&1, Bytes.Bytes>}) -> Exact(len, t, i, j, xs):
  %Equal.sym(Bool, U32.is_lt(i, len), True{}, live) : {C.next.if(_, len, T.reify(U32, t), i) == C.Row{M.bytes.row(xs), cursor(len, t, j)} : C.Next}
  %Equal.sym(Nat, U32.to_nat(U32.sub(len, i)), n, fuel) : {C.next.row(len, S.run(1n+_, t, len, i, S.At{C.SStart{}, i, False{}, Nil{}})) == C.Row{M.bytes.row(xs), cursor(len, t, j)} : C.Next}
  %Equal.sym(Array<U32> & C.Scan, S.run(1n+n, t, len, i, S.At{C.SStart{}, i, False{}, Nil{}}), (T.reify(U32, t), C.SRow{sp, j}), read) :
    {C.next.row(len, _) == C.Row{M.bytes.row(xs), cursor(len, t, j)} : C.Next}
  %Equal.sym(Array<U32> & List<&1, Bytes.Bytes>, C.cut.go(sp, (T.reify(U32, t), Nil{})), (T.reify(U32, t), M.bytes.row(xs)), put) :
    {C.next.fin(len, j, _) == C.Row{M.bytes.row(xs), cursor(len, t, j)} : C.Next}
  {==}

def cut(+len: U32, +t: T.Tree<U32>, +sp: List<&2, C.Span>, +xs: List<&2, String>, +lim: Nat,
    +canon: {Local.canonical(Local.Bytes{len, T.reify(U32, t)}) == True{} : Bool}, +hu: N.le(lim, L.pow2(32n)),
    +bound: N.lt(Nat.add(U32.to_nat(len), 3n), lim), h: Cut.Layout(len, t, sp, List.reverse(&2, String, xs))) ->
    {C.cut.go(sp, (T.reify(U32, t), Nil{})) == (T.reify(U32, t), M.bytes.row(xs)) : Array<U32> & List<&1, Bytes.Bytes>}:
  %ListP.reverse_reverse(&2, String, xs) : {C.cut.go(sp, (T.reify(U32, t), Nil{})) == (T.reify(U32, t), M.bytes.row(_)) : Array<U32> & List<&1, Bytes.Bytes>}
  Cut.cut(len, t, sp, List.reverse(&2, String, xs), Nil{}, lim, canon, bound, hu, h)

def Next(+len: U32, +t: T.Tree<U32>, +lim: Nat, +i: U32, +xs: List<&2, String>, +tail: String) -> Type:
  &j: U32 -> &pre: String -> Place.Place(len, t, lim, j, pre, tail) & R.Tape(t, len, j, tail) & Exact(len, t, i, j, xs)

def observed(+len: U32, +t: T.Tree<U32>, +lim: Nat, +i: U32, +xs: List<&2, String>, +tail: String,
    +canon: {Local.canonical(Local.Bytes{len, T.reify(U32, t)}) == True{} : Bool}, +hu: N.le(lim, L.pow2(32n)),
    +bound: N.lt(Nat.add(U32.to_nat(len), 3n), lim),
    +at: {U32.to_nat(len) == Nat.add(U32.to_nat(i), String.length(M.fields(xs, "\r\n" ++ tail))) : Nat},
    got: Row.Scanned(len, t, lim, i, Nil{}, M.fields(xs, "\r\n" ++ tail), tail, List.reverse(&2, String, xs))) -> Next(len, t, lim, i, xs, tail):
  (+j, +pre, +sp, after, tape, layout, scan) = got
  +n = String.length(M.fields(xs, "\r\n" ++ tail))
  (j, pre, after, tape, next(len, t, i, j, n, sp, xs,
    starts(len, i, n, at, active(xs, tail)), F.length(i, len, n, at), scan, cut(len, t, sp, xs, lim, canon, hu, bound, layout)))
