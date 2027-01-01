import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as Packed
import ./protobuf.bend as P
import ./varint-acc-proof.bend as A
import ./varint-lane-proof.bend as Lane
import ./tag-proof.bend as Tag
import ./varint-split-proof.bend as Split
import ./varint-wire-read-proof.bend as Read
import ./varint-octet-proof.bend as Octet
import ./varint-width-proof.bend as Width

def mask(+b: U32) -> U32:
  U32.and(b, 127)

def positioned(s: String, +i: Nat) -> P.Word64:
  match s:
    case SNil{}: P.Word64{0, 0}
    case SCon{Chr{b}, tail}:
      A.union(Lane.slot(i, mask(b)), positioned(tail, 1n+i))

def join(s: String) -> P.Word64:
  match s:
    case SNil{}: P.Word64{0, 0}
    case SCon{Chr{b}, tail}:
      Split.join(join(tail), mask(b))

def next_len(+i: Nat, +k: Nat) -> {Nat.add(1n+i, k) == Nat.add(i, 1n+k) : Nat}:
  %N.add_comm(i, 1n) : {Nat.add(_, k) == Nat.add(i, 1n+k) : Nat}
  N.add_assoc(i, 1n, k)

def head_bound(+i: Nat, +k: Nat, h: N.le(Nat.add(i, 1n+k), 10n)) -> N.lt(i, 10n):
  +one : N.le(1n+i, Nat.add(i, 1n+k)) = (%N.add_comm(i, 1n) : N.le(_, Nat.add(i, 1n+k)); N.add_le_add_left(1n, 1n+k, i, N.succ_le_succ(0n, k, N.zero_le(k))))
  N.lt_of_lt_of_le(i, 1n+i, 10n, N.lt_succ_self(i), N.le_trans(1n+i, Nat.add(i, 1n+k), 10n, one, h))

def small_succ(+i: Nat, +h: N.lt(i, 10n)) -> {U32.add(U32.from_nat(i), 1) == U32.from_nat(1n+i) : U32}:
  +enough : N.lt(10n, L.pow2(32n)) = L.u32_to_nat_lt(10)
  +hi = N.lt_of_lt_of_le(i, 10n, L.pow2(32n), h, N.le_of_lt(10n, L.pow2(32n), enough))
  +hs = N.lt_of_le_of_lt(1n+i, 10n, L.pow2(32n), N.succ_le_of_lt(i, 10n, h), enough)
  +i32 = U32.from_nat(i)
  +j32 = U32.from_nat(1n+i)
  +et = L.u32_to_from_nat(i, hi)
  +ej = L.u32_to_from_nat(1n+i, hs)
  +inc : N.lt(1n+U32.to_nat(i32), L.pow2(32n)) = (%Equal.sym(Nat, U32.to_nat(i32), i, et) : N.lt(1n+_, L.pow2(32n)); hs)
  L.u32_to_nat_inj(U32.add(i32, 1), j32,
    (%Equal.sym(Nat, U32.to_nat(U32.add(i32, 1)), 1n+U32.to_nat(i32), Packed.add_one_nat(i32, inc)) : {_ == U32.to_nat(j32) : Nat};
     %Equal.sym(Nat, U32.to_nat(j32), 1n+i, ej) : {1n+U32.to_nat(i32) == _ : Nat};
     Equal.cong(Nat, Nat, x => 1n+x, U32.to_nat(i32), i, et)))

def offset(s: String, +i: Nat, +acc: P.Word64, +bound: N.le(Nat.add(i, String.length(s)), 10n)) ->
    {Read.digits(s, U32.from_nat(i), acc) == A.union(acc, positioned(s, i)) : P.Word64}:
  match s:
    case SNil{}:
      Equal.sym(P.Word64, A.union(acc, P.Word64{0, 0}), acc, A.unit_right(acc))
    case SCon{Chr{+b}, +tail}:
      +d = mask(b)
      +idx = U32.from_nat(i)
      +j = U32.from_nat(1n+i)
      +n = String.length(tail)
      +limit : N.le(Nat.add(1n+i, n), 10n) = (%Equal.sym(Nat, Nat.add(1n+i, n), Nat.add(i, 1n+n), next_len(i, n)) : N.le(_, 10n); bound)
      %Equal.sym(U32, U32.add(idx, 1), j, small_succ(i, head_bound(i, n, bound))) :
        {Read.digits(tail, _, P.varint.add(idx, d, acc)) == A.union(acc, positioned(SCon{Chr{b}, tail}, i)) : P.Word64}
      %Equal.sym(P.Word64, P.varint.add(idx, d, acc), A.union(acc, Lane.slot(i, d)), Lane.add(idx, d, acc)) :
        {Read.digits(tail, j, _) == A.union(acc, positioned(SCon{Chr{b}, tail}, i)) : P.Word64}
      %A.assoc(acc, Lane.slot(i, d), positioned(tail, 1n+i)) :
        {Read.digits(tail, j, A.union(acc, Lane.slot(i, d))) == _ : P.Word64}
      offset(tail, 1n+i, A.union(acc, Lane.slot(i, d)), limit)

def shifted(s: String, +i: Nat, +bound: N.le(Nat.add(1n+i, String.length(s)), 10n)) ->
    {A.shift(positioned(s, i)) == positioned(s, 1n+i) : P.Word64}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+b}, +tail}:
      +d = mask(b)
      +n = String.length(tail)
      +old = Lane.slot(i, d)
      +new = Lane.slot(1n+i, d)
      +hw : Width.Fits(7n, d) = Tag.low_fit(d, 7, Octet.normal(b))
      +tl : N.le(Nat.add(2n+i, n), 10n) = (%Equal.sym(Nat, Nat.add(2n+i, n), Nat.add(1n+i, 1n+n), next_len(1n+i, n)) : N.le(_, 10n); bound)
      %Equal.sym(P.Word64, A.shift(A.union(old, positioned(tail, 1n+i))), A.union(A.shift(old), A.shift(positioned(tail, 1n+i))), A.shift_union(old, positioned(tail, 1n+i))) : {_ == A.union(new, positioned(tail, 2n+i)) : P.Word64}
      %Equal.sym(P.Word64, A.shift(old), new, Lane.next(i, d, hw, head_bound(1n+i, n, bound))) :
        {A.union(_, A.shift(positioned(tail, 1n+i))) == A.union(new, positioned(tail, 2n+i)) : P.Word64}
      %Equal.sym(P.Word64, A.shift(positioned(tail, 1n+i)), positioned(tail, 2n+i), shifted(tail, 1n+i, tl)) :
        {A.union(new, _) == A.union(new, positioned(tail, 2n+i)) : P.Word64}
      {==}

def at_start(s: String, +bound: N.le(String.length(s), 10n)) -> {positioned(s, 0n) == join(s) : P.Word64}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+b}, +tail}:
      +d = mask(b)
      +n = String.length(tail)
      +rest : N.le(n, 10n) = N.le_trans(n, 1n+n, 10n, N.le_of_lt(n, 1n+n, N.lt_succ_self(n)), bound)
      %Equal.sym(P.Word64, Lane.slot(0n, d), P.Word64{0, d}, Lane.at_low(0n, d)) : {A.union(_, positioned(tail, 1n)) == Split.join(join(tail), d) : P.Word64}
      %shifted(tail, 0n, bound) : {A.union(P.Word64{0, d}, _) == Split.join(join(tail), d) : P.Word64}
      %Equal.sym(P.Word64, positioned(tail, 0n), join(tail), at_start(tail, rest)) :
        {A.union(P.Word64{0, d}, A.shift(_)) == Split.join(join(tail), d) : P.Word64}
      %Equal.sym(P.Word64, Split.join(join(tail), d), A.union(A.shift(join(tail)), P.Word64{0, d}), A.join_shift(join(tail), d)) :
        {A.union(P.Word64{0, d}, A.shift(join(tail))) == _ : P.Word64}
      A.commute(P.Word64{0, d}, A.shift(join(tail)))

def read_is_join(+s: String, +h: N.le(String.length(s), 10n)) -> {Read.digits(s, 0, P.Word64{0, 0}) == join(s) : P.Word64}:
  +a = positioned(s, 0n)
  Equal.trans(P.Word64, Read.digits(s, 0, P.Word64{0, 0}), A.union(P.Word64{0, 0}, a), join(s), offset(s, 0n, P.Word64{0, 0}, h),
    Equal.trans(P.Word64, A.union(P.Word64{0, 0}, a), a, join(s), A.unit_left(a), at_start(s, h)))
