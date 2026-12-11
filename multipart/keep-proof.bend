import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/slice-proof.bend as Model
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/decimal-proof.bend as Decimal
import ../bytes/canonical-model.bend as Canon
import ../bytes/lane-proof.bend as Lane
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice

def cut(v: Bytes.View, +k: U32) -> U32:
  Bytes.View{+n, t} = v
  U32.sub(n, U32.min(k, n))

def bridge(v: Bytes.View, +k: U32) ->
    {Mp.keep(Bytes.wire(v), k) == (Bytes.wire(Slice.slice(v, 0, cut(v, k))), Bytes.wire(Slice.slice(v, cut(v, k), k))) : B.Bytes & B.Bytes}:
  Bytes.View{+n, +t} = v
  +p : Bytes.View = Bytes.View{n, t}
  +j = cut(p, k)
  +head = Slice.slice(p, 0, j)
  +tail = Slice.slice(p, j, k)
  %Equal.sym(B.Bytes & B.Bytes, B.slice(Bytes.wire(p), 0, j), (Bytes.wire(p), Bytes.wire(head)), Slice.bridge(p, 0, j)) :
    {Mp.keep.two(j, k, _) == (Bytes.wire(head), Bytes.wire(tail)) : B.Bytes & B.Bytes}
  %Equal.sym(B.Bytes & B.Bytes, B.slice(Bytes.wire(p), j, k), (Bytes.wire(p), Bytes.wire(tail)), Slice.bridge(p, j, k)) :
    {(Bytes.wire(head), B.snd(_)) == (Bytes.wire(head), Bytes.wire(tail)) : B.Bytes & B.Bytes}
  {==}

def min_pick(+a: U32, +b: U32) -> {U32.min(a, b) == Bool.pick(U32, U32.is_lt(a, b), a, b) : U32}:
  U32{+x} = a
  U32{+y} = b
  {==}

def diff(short: Bool, +n: U32, +k: U32, +e: {U32.is_lt(k, n) == short : Bool}) ->
    {Nat.sub(U32.to_nat(n), U32.to_nat(Bool.pick(U32, short, k, n))) == Nat.sub(U32.to_nat(n), U32.to_nat(k)) : Nat}:
  match short:
    case True{}: {==}
    case False{}:
      +l = U32.to_nat(n)
      +m = U32.to_nat(k)
      +ge : N.le(l, m) = N.le_of_not_lt(m, l, (%Equal.sym(Bool, Nat.is_lt(m, l), U32.is_lt(k, n), Equal.sym(Bool, U32.is_lt(k, n), Nat.is_lt(m, l), L.u32_is_lt_nat(k, n))) : {_ == False{} : Bool}; e))
      Equal.trans(Nat, Nat.sub(l, l), 0n, Nat.sub(l, m), N.sub_eq_zero_of_le(l, l, N.le_refl(l)),
        Equal.sym(Nat, Nat.sub(l, m), 0n, N.sub_eq_zero_of_le(l, m, ge)))

def count(+n: U32, +k: U32) -> {U32.to_nat(U32.sub(n, U32.min(k, n))) == Nat.sub(U32.to_nat(n), U32.to_nat(k)) : Nat}:
  +m = U32.min(k, n)
  %Equal.sym(Nat, U32.to_nat(U32.sub(n, m)), Nat.sub(U32.to_nat(n), U32.to_nat(m)), L.u32_sub_nat(n, m, Model.min_le(k, n))) :
    {_ == Nat.sub(U32.to_nat(n), U32.to_nat(k)) : Nat}
  %Equal.sym(U32, m, Bool.pick(U32, U32.is_lt(k, n), k, n), min_pick(k, n)) : {Nat.sub(U32.to_nat(n), U32.to_nat(_)) == Nat.sub(U32.to_nat(n), U32.to_nat(k)) : Nat}
  diff(U32.is_lt(k, n), n, k, {==})

def min_left_bound(short: Bool, +k: U32, +n: U32, e: {U32.is_lt(k, n) == short : Bool}) ->
    N.le(U32.to_nat(Bool.pick(U32, short, k, n)), U32.to_nat(k)):
  match short:
    case True{}: N.le_refl(U32.to_nat(k))
    case False{}:
      N.le_of_not_lt(U32.to_nat(k), U32.to_nat(n), (%L.u32_is_lt_nat(k, n) : {_ == False{} : Bool}; e))

def min_left(+k: U32, +n: U32) -> N.le(U32.to_nat(U32.min(k, n)), U32.to_nat(k)):
  %Equal.sym(U32, U32.min(k, n), Bool.pick(U32, U32.is_lt(k, n), k, n), min_pick(k, n)) : N.le(U32.to_nat(_), U32.to_nat(k))
  min_left_bound(U32.is_lt(k, n), k, n, {==})

def min_fit_case(pick: Bool, +a: U32, +b: U32, eq: {U32.is_lt(a, b) == pick : Bool}, h: N.le(U32.to_nat(a), U32.to_nat(b))) ->
    {Bool.pick(U32, pick, a, b) == a : U32}:
  match pick:
    case True{}: {==}
    case False{}:
      +x = U32.to_nat(a)
      +y = U32.to_nat(b)
      L.u32_to_nat_inj(b, a, N.le_antisymm(y, x,
        N.le_of_not_lt(x, y, (%L.u32_is_lt_nat(a, b) : {_ == False{} : Bool}; eq)), h))

def min_fit(+a: U32, +b: U32, h: N.le(U32.to_nat(a), U32.to_nat(b))) -> {U32.min(a, b) == a : U32}:
  %Equal.sym(U32, U32.min(a, b), Bool.pick(U32, U32.is_lt(a, b), a, b), min_pick(a, b)) : {_ == a : U32}
  min_fit_case(U32.is_lt(a, b), a, b, {==}, h)

def subtract_back(+n: Nat, +m: Nat, +fit: N.le(m, n)) -> {Nat.sub(n, Nat.sub(n, m)) == m : Nat}:
  +k = Nat.sub(n, m)
  +step = N.sub_add_cancel(n, m, fit)
  %Equal.sym(Nat, n, Nat.add(k, m), Equal.sym(Nat, Nat.add(k, m), n, step)) : {Nat.sub(_, k) == m : Nat}
  N.add_sub_cancel_left(k, m)

def tail_bound(+n: U32, +k: U32) -> N.le(U32.to_nat(U32.sub(n, U32.min(U32.sub(n, U32.min(k, n)), n))), U32.to_nat(k)):
  +x = U32.to_nat(n)
  +m = U32.min(k, n)
  +c = U32.sub(n, m)
  +q = U32.to_nat(m)
  +h = Model.min_le(k, n)
  +ce = L.u32_sub_nat(n, m, h)
  +base : N.le(U32.to_nat(c), x) = (%Equal.sym(Nat, U32.to_nat(c), Nat.sub(x, q), ce) : N.le(_, x); N.sub_le(x, q))
  %Equal.sym(U32, U32.min(c, n), c, min_fit(c, n, base)) : N.le(U32.to_nat(U32.sub(n, _)), U32.to_nat(k))
  %Equal.sym(Nat, U32.to_nat(U32.sub(n, c)), Nat.sub(x, U32.to_nat(c)), L.u32_sub_nat(n, c, base)) : N.le(_, U32.to_nat(k))
  %Equal.sym(Nat, U32.to_nat(c), Nat.sub(x, q), ce) : N.le(Nat.sub(x, _), U32.to_nat(k))
  %Equal.sym(Nat, Nat.sub(x, Nat.sub(x, q)), q, subtract_back(x, q, h)) : N.le(_, U32.to_nat(k))
  min_left(k, n)

def tail_eq(v: Bytes.View, +k: U32) ->
    {Slice.slice(v, cut(v, k), k) == Slice.drop(v, cut(v, k)) : Bytes.View}:
  Bytes.View{+n, +t} = v
  +j = U32.sub(n, U32.min(k, n))
  +a = Model.slice_count(j, k, n)
  +b = Model.slice_count(j, 4294967295, n)
  +at = Model.slice_start(j, n)
  +rem = U32.sub(n, at)
  +word : {U32.is_le(rem, k) == True{} : Bool} =
    (%L.u32_le_nat_sym(rem, k) : {_ == True{} : Bool}; tail_bound(n, k))
  eq : {a == b : U32} = Equal.trans(U32, a, rem, b, Slice.min_right(k, rem, word),
    Equal.sym(U32, b, rem, Slice.min_right(4294967295, rem, Decimal.u32_le_max(rem))))
  %eq : {Bytes.View{a, Packed.copy(a, t, Packed.fresh(Local.depth(Local.words(a))), at, 0)} ==
    Bytes.View{_, Packed.copy(_, t, Packed.fresh(Local.depth(Local.words(_))), at, 0)} : Bytes.View}
  {==}

def retained(+v: Bytes.View, +k: U32) ->
    {Mp.keep(Bytes.wire(v), k) == (Bytes.wire(Slice.slice(v, 0, cut(v, k))), Bytes.wire(Slice.drop(v, cut(v, k)))) : B.Bytes & B.Bytes}:
  +j = cut(v, k)
  %Equal.sym(B.Bytes & B.Bytes, Mp.keep(Bytes.wire(v), k), (Bytes.wire(Slice.slice(v, 0, j)), Bytes.wire(Slice.slice(v, j, k))), bridge(v, k)) :
    {_ == (Bytes.wire(Slice.slice(v, 0, j)), Bytes.wire(Slice.drop(v, j))) : B.Bytes & B.Bytes}
  %tail_eq(v, k) : {(Bytes.wire(Slice.slice(v, 0, j)), Bytes.wire(Slice.slice(v, j, k))) == (Bytes.wire(Slice.slice(v, 0, j)), Bytes.wire(_)) : B.Bytes & B.Bytes}
  {==}

def cut_nat(v: Bytes.View, +k: U32) -> {U32.to_nat(cut(v, k)) == Nat.sub(Bytes.count(v), U32.to_nat(k)) : Nat}:
  Bytes.View{n, t} = v
  count(n, k)

def cut_le(+v: Bytes.View, +k: U32) -> N.le(U32.to_nat(cut(v, k)), Bytes.count(v)):
  %Equal.sym(Nat, U32.to_nat(cut(v, k)), Nat.sub(Bytes.count(v), U32.to_nat(k)), cut_nat(v, k)) : N.le(_, Bytes.count(v))
  N.sub_le(Bytes.count(v), U32.to_nat(k))

def text_parts(+v: Bytes.View, +j: U32) ->
    {String.take(String.drop(Bytes.observe(v), 0n), U32.to_nat(j)) ++ String.drop(Bytes.observe(v), U32.to_nat(j)) == Bytes.observe(v) : String}:
  +s = Bytes.observe(v)
  +n = U32.to_nat(j)
  %Equal.sym(String, String.drop(s, 0n), s, Model.drop_bridge(s, 0n)) : {String.take(_, n) ++ String.drop(s, n) == s : String}
  %Equal.sym(String, String.take(s, n), Canon.take_s(n, s), Model.take_bridge(s, n)) : {_ ++ String.drop(s, n) == s : String}
  %Equal.sym(String, String.drop(s, n), Lane.drop_s(n, s), Model.drop_bridge(s, n)) : {Canon.take_s(n, s) ++ _ == s : String}
  Canon.take_drop(n, s)
