import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./field-proof.bend as F
import ./huff-prefix-width-proof.bend as Prefix
import ./huff-protected-root-fold-proof.bend as Gap
import ./huff-reserve-proof.bend as R

def below(+a: U32, +b: U32, e: {U32.is_lt(a, b) == True{} : Bool}) -> N.lt(U32.to_nat(a), U32.to_nat(b)):
  %L.u32_is_lt_nat(a, b) : {_ == True{} : Bool}
  e

def not_below(+a: U32, +b: U32, e: {U32.is_lt(a, b) == False{} : Bool}) -> N.le(U32.to_nat(b), U32.to_nat(a)):
  N.le_of_not_lt(U32.to_nat(a), U32.to_nat(b), (%L.u32_is_lt_nat(a, b) : {_ == False{} : Bool}; e))

def min_case(lt: Bool, +a: U32, +b: U32, e: {U32.is_lt(a, b) == lt : Bool}) -> N.le(U32.to_nat(Bool.pick(U32, lt, a, b)), U32.to_nat(a)):
  match lt:
    case True{}: N.le_refl(U32.to_nat(a))
    case False{}: not_below(a, b, e)

def min_left(+a: U32, +b: U32) -> N.le(U32.to_nat(U32.min(a, b)), U32.to_nat(a)):
  match a b:
    case U32{+x} U32{+y}: min_case(U32.is_lt(U32{x}, U32{y}), U32{x}, U32{y}, {==})

def fit(+v: Nat, h: N.le(v, 16n)) -> N.lt(v, 32n):
  N.lt_of_le_of_lt(v, 16n, 32n, h, {==})

def double_fit(+d: Nat, +lim: Nat, word: {L.pow2(32n) == lim : Nat}, h: N.le(d, 16n)) -> N.lt(Nat.double(L.pow2(d)), lim):
  %word : N.lt(L.pow2(1n+d), _)
  F.pow2_lt(1n+d, 32n, N.lt_of_le_of_lt(1n+d, 17n, 32n, h, {==}))

def step_room(+d: Nat, +limit: Nat, h: N.lt(Nat.double(L.pow2(d)), limit)) -> N.lt(1n+L.pow2(d), limit):
  +w = L.pow2(d)
  N.lt_of_le_of_lt(Nat.add(1n, w), Nat.add(w, w), limit, N.add_le_add_right(1n, w, w, N.succ_le_of_lt(0n, w, F.pow2_pos(d))),
    (%N.double_eq_add(w) : N.lt(_, limit); h))

def width(+root: U32, +max: U32, +le: N.le(U32.to_nat(root), U32.to_nat(max)), bound: N.lt(U32.to_nat(max), 32n)) ->
    {U32.to_nat(R.size(root, max)) == L.pow2(U32.to_nat(U32.sub(max, root))) : Nat}:
  F.shln_one_nat(U32.to_nat(U32.sub(max, root)), Gap.gap_fit(max, root, le, bound))

def capacity(+root: U32, +max: U32, le: N.le(U32.to_nat(root), U32.to_nat(max)),
    size: {U32.to_nat(R.size(root, max)) == L.pow2(U32.to_nat(U32.sub(max, root))) : Nat}) ->
    {Nat.mul(L.pow2(U32.to_nat(root)), U32.to_nat(R.size(root, max))) == L.pow2(U32.to_nat(max)) : Nat}:
  +r = U32.to_nat(root)
  +g = U32.to_nat(U32.sub(max, root))
  %Equal.sym(Nat, U32.to_nat(R.size(root, max)), L.pow2(g), size) : {Nat.mul(L.pow2(r), _) == L.pow2(U32.to_nat(max)) : Nat}
  Equal.trans(Nat, Nat.mul(L.pow2(r), L.pow2(g)), L.pow2(Nat.add(r, g)), L.pow2(U32.to_nat(max)),
    Equal.sym(Nat, L.pow2(Nat.add(r, g)), Nat.mul(L.pow2(r), L.pow2(g)), F.pow2_add(r, g)),
    Equal.cong(Nat, Nat, L.pow2, Nat.add(r, g), U32.to_nat(max), Prefix.split_width(root, max, le)))
