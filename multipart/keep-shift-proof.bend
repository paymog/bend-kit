import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/search-resume-proof.bend as Search
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./keep-proof.bend as Keep
import ./drop-size-proof.bend as Size

def pending(+a: Nat, +b: Nat, +k: Nat, fit: N.le(k, a)) ->
    {Nat.sub(Nat.add(a, b), Nat.sub(a, k)) == Nat.add(k, b) : Nat}:
  +p = Nat.sub(a, k)
  %N.sub_add_cancel(a, k, fit) : {Nat.sub(Nat.add(_, b), p) == Nat.add(k, b) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(p, k), b), Nat.add(p, Nat.add(k, b)), N.add_assoc(p, k, b)) : {Nat.sub(_, p) == Nat.add(k, b) : Nat}
  N.add_sub_cancel_left(p, Nat.add(k, b))

def delta_if(short: Bool, +a: Nat, +b: Nat, +k: Nat, e: {Nat.is_lt(a, k) == short : Bool}) ->
    {Nat.sub(Nat.add(a, b), k) == Nat.add(Nat.sub(a, k), Nat.sub(Nat.sub(Nat.add(a, b), Nat.sub(a, k)), k)) : Nat}:
  match short:
    case True{}:
      %Equal.sym(Nat, Nat.sub(a, k), 0n, N.sub_eq_zero_of_le(a, k, N.le_of_lt(a, k, e))) :
        {Nat.sub(Nat.add(a, b), k) == Nat.add(_, Nat.sub(Nat.sub(Nat.add(a, b), _), k)) : Nat}
      %Equal.sym(Nat, Nat.sub(Nat.add(a, b), 0n), Nat.add(a, b), N.sub_zero(Nat.add(a, b))) : {Nat.sub(Nat.add(a, b), k) == Nat.sub(_, k) : Nat}
      {==}
    case False{}:
      +fit = N.le_of_not_lt(a, k, e)
      +p = Nat.sub(a, k)
      %Equal.sym(Nat, Nat.sub(Nat.add(a, b), p), Nat.add(k, b), pending(a, b, k, fit)) :
        {Nat.sub(Nat.add(a, b), k) == Nat.add(p, Nat.sub(_, k)) : Nat}
      %Equal.sym(Nat, Nat.sub(Nat.add(k, b), k), b, N.add_sub_cancel_left(k, b)) : {Nat.sub(Nat.add(a, b), k) == Nat.add(p, _) : Nat}
      Search.appended_last(a, k, b, fit)

def shifted(+a: Bytes.View, +b: Bytes.View, +k: U32, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +room: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound),
    h: Bytes.Facts(a, b)) ->
    {U32.to_nat(Keep.cut(Bytes.append(a, b), k)) == Nat.add(U32.to_nat(Keep.cut(a, k)), U32.to_nat(Keep.cut(Slice.drop(Bytes.append(a, b), Keep.cut(a, k)), k))) : Nat}:
  (+len, (text, clean)) = h
  +v = Bytes.append(a, b)
  +j = Keep.cut(a, k)
  +r = Slice.drop(v, j)
  +n = Bytes.count(v)
  +x = Bytes.count(a)
  +y = Bytes.count(b)
  +w = U32.to_nat(k)
  +fv : Bytes.room(n, bound) = (%Equal.sym(Nat, n, Nat.add(x, y), len) : Bytes.room(_, bound); room)
  %Equal.sym(Nat, U32.to_nat(Keep.cut(v, k)), Nat.sub(n, w), Keep.cut_nat(v, k)) : {_ == Nat.add(U32.to_nat(j), U32.to_nat(Keep.cut(r, k))) : Nat}
  %Equal.sym(Nat, U32.to_nat(Keep.cut(r, k)), Nat.sub(Bytes.count(r), w), Keep.cut_nat(r, k)) : {Nat.sub(n, w) == Nat.add(U32.to_nat(j), _) : Nat}
  %Equal.sym(Nat, Bytes.count(r), Nat.sub(n, U32.to_nat(j)), Size.remaining(v, j, bound, clean, fv, wide)) :
    {Nat.sub(n, w) == Nat.add(U32.to_nat(j), Nat.sub(_, w)) : Nat}
  %Equal.sym(Nat, U32.to_nat(j), Nat.sub(x, w), Keep.cut_nat(a, k)) : {Nat.sub(n, w) == Nat.add(_, Nat.sub(Nat.sub(n, _), w)) : Nat}
  %Equal.sym(Nat, n, Nat.add(x, y), len) : {Nat.sub(_, w) == Nat.add(Nat.sub(x, w), Nat.sub(Nat.sub(_, Nat.sub(x, w)), w)) : Nat}
  delta_if(Nat.is_lt(x, w), x, y, w, {==})
