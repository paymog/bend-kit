import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import ./cursor-proof.bend as C
import ./varint-wire-read-proof.bend as R

def at(+n: U32, t: Tree.Tree<U32>, p: U32) -> C.PbWindow:
  C.PbWindow{n, t, p, 0, n}

def full_fits(+n: U32, +p: U32, +num: U32, h: N.le(Nat.add(U32.to_nat(p), U32.to_nat(num)), U32.to_nat(n))) ->
    {B.Cursor.fits(n, p, 0, n, num) == True{} : Bool}:
  +left : {U32.is_le(0, p) == True{} : Bool} = (%L.u32_le_nat_sym(0, p) : {_ == True{} : Bool}; N.zero_le(U32.to_nat(p)))
  +right : {U32.is_le(n, n) == True{} : Bool} = (%L.u32_le_nat_sym(n, n) : {_ == True{} : Bool}; N.le_refl(U32.to_nat(n)))
  %Equal.sym(Bool, U32.is_le(0, p), True{}, left) : {Bool.and(Bool.and(_, U32.is_le(n, n)), B.fits(n, p, num)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_le(n, n), True{}, right) : {Bool.and(_, B.fits(n, p, num)) == True{} : Bool}
  %Equal.sym(Bool, B.fits(n, p, num), Nat.is_le(Nat.add(U32.to_nat(p), U32.to_nat(num)), U32.to_nat(n)), L.u32_fits_nat(n, p, num)) : {_ == True{} : Bool}
  h

def next_byte(+n: U32, +t: Tree.Tree<U32>, +p: U32, +v: U32, +h: N.le(1n+U32.to_nat(p), U32.to_nat(n)), peek: {Packed.peek(t, p) == v : U32}) ->
    {C.u8(at(n, t, p)) == (at(n, t, U32.add(p, 1)), Some{v}) : C.PbWindow & Maybe<&2, U32>}:
  +bound : N.le(Nat.add(U32.to_nat(p), 1n), U32.to_nat(n)) = (%Equal.sym(Nat, Nat.add(U32.to_nat(p), 1n), 1n+U32.to_nat(p), N.add_comm(U32.to_nat(p), 1n)) : N.le(_, U32.to_nat(n)); h)
  +inside : {U32.is_lt(p, n) == True{} : Bool} = (%Equal.sym(Bool, U32.is_lt(p, n), Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), L.u32_is_lt_nat(p, n)) : {_ == True{} : Bool};
    N.lt_of_lt_of_le(U32.to_nat(p), 1n+U32.to_nat(p), U32.to_nat(n), N.lt_succ_self(U32.to_nat(p)), h))
  %Equal.sym(Bool, B.Cursor.fits(n, p, 0, n, 1), True{}, full_fits(n, p, 1, bound)) :
    {C.read_byte(Bool.and(_, U32.is_lt(p, n)), at(n, t, p), p, Packed.peek(t, p)) == (at(n, t, U32.add(p, 1)), Some{v}) : C.PbWindow & Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_lt(p, n), True{}, inside) :
    {C.read_byte(_, at(n, t, p), p, Packed.peek(t, p)) == (at(n, t, U32.add(p, 1)), Some{v}) : C.PbWindow & Maybe<&2, U32>}
  %peek : {(at(n, t, U32.add(p, 1)), Some{Packed.peek(t, p)}) == (at(n, t, U32.add(p, 1)), Some{_}) : C.PbWindow & Maybe<&2, U32>}
  {==}

def witness(s: String, +n: U32, +t: Tree.Tree<U32>, +p: U32,
    span: Packed.Reads(s, t, p), +bound: N.le(Nat.add(String.length(s), U32.to_nat(p)), U32.to_nat(n))) ->
    R.Reads(s, at(n, t, p), at(n, t, Packed.advance(String.length(s), p))):
  match s:
    case SNil{}: {==}
    case SCon{Chr{+v}, +tail}:
      (head, rest) = span
      +k = String.length(tail)
      +lim = U32.to_nat(n)
      +p1 = U32.add(p, 1)
      +within = N.le_trans(1n+U32.to_nat(p), 1n+Nat.add(k, U32.to_nat(p)), lim,
        N.succ_le_succ(U32.to_nat(p), Nat.add(k, U32.to_nat(p)), N.le_add_left(U32.to_nat(p), k)), bound)
      +step = Packed.add_one_nat(p, N.lt_of_le_of_lt(1n+U32.to_nat(p), lim, L.pow2(32n), within, L.u32_to_nat_lt(n)))
      +inside : N.le(Nat.add(String.length(tail), U32.to_nat(p1)), U32.to_nat(n)) =
        %Equal.sym(Nat, U32.to_nat(p1), 1n+U32.to_nat(p), step) : N.le(Nat.add(k, _), lim)
        %Equal.sym(Nat, Nat.add(k, 1n+U32.to_nat(p)), 1n+Nat.add(k, U32.to_nat(p)), N.add_succ(k, U32.to_nat(p))) : N.le(_, lim)
        bound
      (at(n, t, p1), (next_byte(n, t, p, v, within, head), witness(tail, n, t, p1, rest, inside)))

def prefix(s: String, +suffix: String, +t: Tree.Tree<U32>, +i: U32, h: Packed.Reads(s ++ suffix, t, i)) -> Packed.Reads(s, t, i):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{c}, tail}:
      (next, rest) = h
      (next, prefix(tail, suffix, t, U32.add(i, 1), rest))
