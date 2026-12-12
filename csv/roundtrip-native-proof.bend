import Base
import ./csv.bend as C
import ./cursor-iteration-proof.bend as I
import ./document-byte-proof.bend as Doc
import ./encode-rows-proof.bend as Input
import ./quote-octets-proof.bend as Oct
import ./roundtrip-input.bend as Domain
import ./roundtrip-model.bend as Model
import ../bytes/append-proof.bend as P
import ../bytes/bytes.bend as Local
import ../bytes/canonical-model.bend as M
import ../bytes/hub-proof.bend as Hub
import ../bytes/reverse-proof.bend as Rev
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def allocation(+len: U32, +top: U32, +cap: U32, +lower: N.le(3n, U32.to_nat(top)),
    +cap_eq: {U32.sub(top, 3) == cap : U32}, +fits: {U32.is_le(len, cap) == True{} : Bool}) ->
    N.lt(Nat.add(U32.to_nat(len), 3n), L.pow2(32n)):
  +n = U32.to_nat(top)
  +sub = Nat.sub(n, 3n)
  +c = U32.to_nat(cap)
  +exact : {c == sub : Nat} = (%cap_eq : {U32.to_nat(_) == sub : Nat}; L.u32_sub_nat(top, 3, lower))
  +sum : {Nat.add(c, 3n) == n : Nat} = (%Equal.sym(Nat, c, sub, exact) : {Nat.add(_, 3n) == n : Nat};
    %N.add_comm(3n, sub) : {_ == n : Nat}; N.add_sub_of_le(3n, n, lower))
  +have : N.le(U32.to_nat(len), c) = (%L.u32_is_le_nat(len, cap) : {_ == True{} : Bool}; fits)
  N.lt_of_le_of_lt(Nat.add(U32.to_nat(len), 3n), n, L.pow2(32n),
    (%sum : N.le(Nat.add(U32.to_nat(len), 3n), _); N.add_le_add_right(U32.to_nat(len), c, 3n, have)), L.u32_to_nat_lt(top))

def room(+n: U32, +t: T.Tree<U32>, +lim: Nat, +full: {L.pow2(32n) == lim : Nat},
    +c: {Local.canonical(Local.Bytes{n, T.reify(U32, t)}) == True{} : Bool}) -> N.lt(Nat.add(U32.to_nat(n), 3n), lim):
  +cap : U32 = 4294967292
  +top : U32 = 4294967295
  +fit = M.and_left(U32.is_le(n, cap), Local.canonical.go(Local.depth(Local.words(n)), T.reify(U32, t), n), c)
  +lower : N.le(3n, U32.to_nat(top)) = (%L.u32_is_le_nat(3, top) : {_ == True{} : Bool}; {==})
  %full : N.lt(Nat.add(U32.to_nat(n), 3n), _)
  allocation(n, top, cap, lower, {==}, fit)

def One(-b: Bytes.Bytes, +lim: Nat) -> Data:
  +Sigma<String, s => +Sigma<{s == Bytes.to_string(b) : String}, _ =>
    +Sigma<Oct.Octets(s), _ => +Sigma<N.lt(Nat.add(String.length(s), 3n), lim), _ => {Bytes.from_string(s) == b : Bytes.Bytes}>>>>

def packed(+n: U32, +t: T.Tree<U32>, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +full: {L.pow2(32n) == lim : Nat},
    +c: Domain.Field(Bytes.Bytes{n, T.reify(U32, t)})) -> One(Bytes.Bytes{n, T.reify(U32, t)}, lim):
  +cap = room(n, t, lim, full, c)
  +d = Local.depth(Local.words(n))
  +k = U32.to_nat(n)
  +txt = Bytes.to_string(Bytes.Bytes{n, T.reify(U32, t)})
  +s = M.take_s(k, M.bytes_of(t))
  +hl = Rev.cap_of(n, lim, cap, hu)
  +hd = Rev.depth_of(n, lim, cap, hu)
  +shape = M.and_right(U32.is_le(n, 4294967292), Local.canonical.go(d, T.reify(U32, t), n), c)
  +view : {txt == s : String} = Equal.trans(String, txt, Local.to_string(Local.Bytes{n, T.reify(U32, t)}), s, Hub.to_string.same(n, t),
    Equal.trans(String, Local.to_string(Local.Bytes{n, T.reify(U32, t)}), P.to_string(n, t), s, P.to_bridge(n, t),
      Rev.to_string_take(d, t, n, Rev.shape_of_canon(d, t, n, shape), hd, hl, L.u32_to_nat_lt(n))))
  +size = M.length_take(k, M.bytes_of(t), (%Equal.sym(Nat, String.length(M.bytes_of(t)), Nat.mul(L.pow2(d), 4n),
    M.len_bytes(d, t, Rev.shape_of_canon(d, t, n, shape))) : N.le(k, _); hl))
  (txt, {==}, (%Equal.sym(String, txt, s, view) : Oct.Octets(_); Rev.masked_prefix(k, t)),
   (%Equal.sym(String, txt, s, view) : N.lt(Nat.add(String.length(_), 3n), lim); %Equal.sym(Nat, String.length(s), k, size) : N.lt(Nat.add(_, 3n), lim); cap),
   Hub.repack(n, t, c, lim, cap, hu))

def snapped(+n: U32, -a: Array<U32>, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +full: {L.pow2(32n) == lim : Nat},
    h: Domain.Field(Bytes.Bytes{n, a}), snap: T.Snapshot(U32, a)) -> One(Bytes.Bytes{n, a}, lim):
  (+t, +eq, _) = snap
  %eq : One(Bytes.Bytes{n, _}, lim)
  packed(n, t, lim, hu, full, (%Equal.sym(Array<U32>, T.reify(U32, t), a, eq) : Domain.Field(Bytes.Bytes{n, _}); h))

def field(b: Bytes.Bytes, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +full: {L.pow2(32n) == lim : Nat}, h: Domain.Field(b)) -> One(b, lim):
  match b:
    case Bytes.Bytes{+n, a}: snapped(n, a, lim, hu, full, h, T.snapshot(U32, a))

def Fields(+lim: Nat, -rs: List<&1, Bytes.Bytes>) -> Data:
  +Sigma<List<&2, String>, fs => +Sigma<{fs == Domain.text.row(rs) : List<&2, String>}, _ =>
    +Sigma<Input.Fields(lim, fs), _ => {Model.bytes.row(fs) == rs : List<&1, Bytes.Bytes>}>>>

def field.cons(+lim: Nat, -x: Bytes.Bytes, -xs: List<&1, Bytes.Bytes>, h: One(x, lim), t: Fields(lim, xs)) -> Fields(lim, x <> xs):
  (+s, sv, oct, width, one) = h
  (+ss, tv, tail, rest) = t
  (s <> ss,
    (%sv : {s <> ss == _ <> Domain.text.row(xs) : List<&2, String>}; %tv : {s <> ss == s <> _ : List<&2, String>}; {==}),
    (oct, width, tail),
    (%Equal.sym(Bytes.Bytes, Bytes.from_string(s), x, one) : {_ <> Model.bytes.row(ss) == x <> xs : List<&1, Bytes.Bytes>};
     %Equal.sym(List<&1, Bytes.Bytes>, Model.bytes.row(ss), xs, rest) : {x <> _ == x <> xs : List<&1, Bytes.Bytes>}; {==}))

def fields(+lim: Nat, +hu: N.le(lim, L.pow2(32n)), +full: {L.pow2(32n) == lim : Nat}, xs: List<&1, Bytes.Bytes>, cs: Domain.Fields(xs)) -> Fields(lim, xs):
  match xs:
    case Nil{}: (Nil{}, {==}, Unit{}, {==})
    case Con{h, t}:
      (one, tail) = cs
      field.cons(lim, h, t, field(h, lim, hu, full, one), fields(lim, hu, full, t, tail))

def Rows(+lim: Nat, -rs: List<&1, List<&1, Bytes.Bytes>>) -> Data:
  +Sigma<List<&2, List<&2, String>>, fs => +Sigma<{fs == Domain.text(rs) : List<&2, List<&2, String>>}, _ =>
    +Sigma<Input.Rows(lim, fs), _ => {Model.bytes(fs) == rs : List<&1, List<&1, Bytes.Bytes>>}>>>

def row.cons(+lim: Nat, -r: List<&1, Bytes.Bytes>, -rs: List<&1, List<&1, Bytes.Bytes>>, h: Fields(lim, r), t: Rows(lim, rs)) -> Rows(lim, r <> rs):
  (+s, sv, row, one) = h
  (+ss, tv, rows, rest) = t
  (s <> ss,
    (%sv : {s <> ss == _ <> Domain.text(rs) : List<&2, List<&2, String>>}; %tv : {s <> ss == s <> _ : List<&2, List<&2, String>>}; {==}),
    (row, rows),
    (%Equal.sym(List<&1, Bytes.Bytes>, Model.bytes.row(s), r, one) : {_ <> Model.bytes(ss) == r <> rs : List<&1, List<&1, Bytes.Bytes>>};
     %Equal.sym(List<&1, List<&1, Bytes.Bytes>>, Model.bytes(ss), rs, rest) : {r <> _ == r <> rs : List<&1, List<&1, Bytes.Bytes>>}; {==}))

def rows(+lim: Nat, +hu: N.le(lim, L.pow2(32n)), +full: {L.pow2(32n) == lim : Nat}, rs: List<&1, List<&1, Bytes.Bytes>>, cs: Domain.Rows(rs)) -> Rows(lim, rs):
  match rs:
    case Nil{}: (Nil{}, {==}, Unit{}, {==})
    case Con{r, rest}:
      (one, tail) = cs
      row.cons(lim, r, rest, fields(lim, hu, full, r, one), rows(lim, hu, full, rest, tail))

def prove(-rs: List<&1, List<&1, Bytes.Bytes>>, +lim: Nat, +hu: N.le(lim, L.pow2(32n)),
    room: N.lt(Nat.add(String.length(Model.document(Domain.text(rs))), 3n), lim), built: Rows(lim, rs)) ->
    {C.parse(C.encode(rs)) == Done{rs} : I.Output()}:
  (+xs, view, cert, eq) = built
  %eq : {C.parse(C.encode(_)) == Done{_} : I.Output()}
  Doc.roundtrip(xs, lim, hu,
    (%Equal.sym(List<&2, List<&2, String>>, xs, Domain.text(rs), view) : N.lt(Nat.add(String.length(Model.document(_)), 3n), lim); room), cert)
