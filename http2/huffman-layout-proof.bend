import Base
import ./huffman-align-proof.bend as Align
import ./frame-bytes-proof.bend as Wire
import ../bits/field-proof.bend as Field
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def length(+bits: U32) -> U32:
  U32.add(U32.shrn(bits, 3n), Bool.pick(U32, U32.is_ne(U32.and(bits, 7), 0), 1, 0))

def Layout(+n: U32, +bits: Nat, +cap: Nat) -> Type:
  &p: Nat -> MNat.lt(p, 8n) & ({Nat.add(bits, p) == Align.whole(U32.to_nat(n)) : Nat} & Wire.Bounded(n, cap))

def whole_budget(q: Nat) -> MNat.le(5n+q, Align.whole(1n+q)):
  match q:
    case 0n: {==}
    case 1n+ +r:
      +a = Align.whole(1n+r)
      MNat.le_trans(6n+r, 1n+a, 8n+a, MNat.succ_le_succ(5n+r, a, whole_budget(r)),
        MNat.succ_le_succ(a, 7n+a, Packed.le_add_left(a, 7n)))

def quota(q: Nat, +bits: Nat, +cap: Nat, small: MNat.lt(4n, cap), tick: MNat.lt(bits, cap), room: MNat.le(Align.whole(q), bits)) ->
    MNat.lt(Nat.add(q, 4n), cap):
  match q:
    case 0n: small
    case 1n+ +r:
      %MNat.add_comm(4n, 1n+r) : MNat.lt(_, cap)
      MNat.lt_of_le_of_lt(5n+r, bits, cap, MNat.le_trans(5n+r, Align.whole(1n+r), bits, whole_budget(r), room), tick)

def rounded(+q: U32, +r: U32) -> U32:
  U32.add(q, Bool.pick(U32, U32.is_ne(r, 0), 1, 0))

def q_add_zero(+q: U32) -> {U32.to_nat(U32.add(q, 0)) == U32.to_nat(q) : Nat}:
  +n = U32.to_nat(q)
  +e : {Nat.add(n, U32.to_nat(0)) == n : Nat} =
    Equal.trans(Nat, Nat.add(n, U32.to_nat(0)), Nat.add(n, 0n), n, Equal.cong(Nat, Nat, k => Nat.add(n, k), U32.to_nat(0), 0n, {==}), MNat.add_zero(n))
  Equal.trans(Nat, U32.to_nat(U32.add(q, 0)), Nat.add(n, U32.to_nat(0)), n,
    Lemmas.u32_add_nat(q, 0, Lemmas.lt_rw(Nat.add(n, U32.to_nat(0)), n, Lemmas.pow2(32n), e, Lemmas.u32_to_nat_lt(q))), e)

def r_nonzero(+r: U32, +p: Nat, h: {U32.to_nat(r) == 1n+p : Nat}) -> {U32.is_ne(r, 0) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(r, 0), Nat.is_eq(U32.to_nat(r), 0n), Lemmas.u32_is_eq_nat(r, 0)) : {Bool.not(_) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(r), 1n+p, h) : {Bool.not(Nat.is_eq(_, 0n)) == True{} : Bool}
  {==}

def padding_small(p: Nat, hp: MNat.lt(1n+p, 8n)) -> MNat.lt(Nat.sub(8n, 1n+p), 8n):
  match p:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n+k: Empty.absurd(MNat.lt(Nat.sub(8n, 8n+k), 8n), MNat.lt_zero(k)(hp))

def exact(+q: Nat, +r: Nat, +bits: Nat, e: {Nat.add(Align.whole(q), r) == bits : Nat}, h: MNat.le(r, 8n)) ->
    {Nat.add(bits, Nat.sub(8n, r)) == Align.whole(1n+q) : Nat}:
  +m = Align.whole(q)
  +p = Nat.sub(8n, r)
  %e : {Nat.add(_, p) == 8n+m : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(m, r), p), Nat.add(m, Nat.add(r, p)), MNat.add_assoc(m, r, p)) : {_ == 8n+m : Nat}
  %Equal.sym(Nat, Nat.add(r, p), 8n, MNat.add_sub_of_le(r, 8n, h)) : {Nat.add(m, _) == 8n+m : Nat}
  MNat.add_comm(m, 8n)

def sized(+n: U32, +qn: Nat, +bits: Nat, +p: Nat, +cap: Nat, hp: MNat.lt(p, 8n),
    +size: {U32.to_nat(n) == qn : Nat}, align: {Nat.add(bits, p) == Align.whole(qn) : Nat}, safe: MNat.lt(Nat.add(qn, 3n), cap)) -> Layout(n, bits, cap):
  +wr : {Nat.add(bits, p) == Align.whole(U32.to_nat(n)) : Nat} =
    (%Equal.sym(Nat, U32.to_nat(n), qn, size) : {Nat.add(bits, p) == Align.whole(_) : Nat}; align)
  +bound : Wire.Bounded(n, cap) =
    Lemmas.lt_rw(Nat.add(U32.to_nat(n), 3n), Nat.add(qn, 3n), cap,
      Equal.cong(Nat, Nat, j => Nat.add(j, 3n), U32.to_nat(n), qn, size), safe)
  (p, (hp, (wr, bound)))

def layout(rn: Nat, +q: U32, +r: U32, +bits: Nat, +cap: Nat, er: {U32.to_nat(r) == rn : Nat}, +hr: MNat.lt(rn, 8n),
    +sum: {Nat.add(Align.whole(U32.to_nat(q)), rn) == bits : Nat}, +safe: MNat.lt(Nat.add(U32.to_nat(q), 4n), cap),
    bump: MNat.lt(1n+U32.to_nat(q), cap) -> {U32.to_nat(U32.add(q, 1)) == 1n+U32.to_nat(q) : Nat}) -> Layout(rounded(q, r), bits, cap):
  match rn:
    case 0n:
      %Equal.sym(U32, r, 0, Lemmas.u32_to_nat_inj(r, 0, er)) : Layout(rounded(q, _), bits, cap)
      +n = U32.to_nat(q)
      +w = Align.whole(n)
      +eq = Equal.trans(Nat, Nat.add(bits, 0n), bits, w, MNat.add_zero(bits),
        Equal.trans(Nat, bits, Nat.add(w, 0n), w, Equal.sym(Nat, Nat.add(w, 0n), bits, sum), MNat.add_zero(w)))
      sized(U32.add(q, 0), n, bits, 0n, cap, {==}, q_add_zero(q), eq,
        MNat.lt_of_le_of_lt(Nat.add(n, 3n), Nat.add(n, 4n), cap, MNat.add_le_add_left(3n, 4n, n, {==}), safe))
    case 1n+ +j:
      %Equal.sym(Bool, U32.is_ne(r, 0), True{}, r_nonzero(r, j, er)) : Layout(U32.add(q, Bool.pick(U32, _, 1, 0)), bits, cap)
      +n = U32.to_nat(q)
      +le = MNat.le_of_lt(1n+j, 8n, hr)
      +bound = MNat.lt_of_le_of_lt(1n+n, Nat.add(n, 4n), cap,
        (%Equal.sym(Nat, Nat.add(n, 4n), 1n+Nat.add(n, 3n), MNat.add_succ(n, 3n)) : MNat.le(1n+n, _);
          MNat.succ_le_succ(n, Nat.add(n, 3n), MNat.le_add_right(n, 3n))), safe)
      +inc = bump(bound)
      sized(U32.add(q, 1), 1n+n, bits, Nat.sub(8n, 1n+j), cap, padding_small(j, hr), inc, exact(n, 1n+j, bits, sum, le),
        (%MNat.add_succ(n, 3n) : MNat.lt(_, cap); safe))

def with_parts(+bits: U32, +q: U32, +r: U32, +cap: Nat, small: MNat.lt(4n, cap), tick: MNat.lt(U32.to_nat(bits), cap),
    bump: MNat.lt(1n+U32.to_nat(q), cap) -> {U32.to_nat(U32.add(q, 1)) == 1n+U32.to_nat(q) : Nat},
    +qe: {U32.to_nat(q) == Nat.div(U32.to_nat(bits), 8n) : Nat},
    +re: {U32.to_nat(r) == Nat.mod(U32.to_nat(bits), 8n) : Nat}) -> Layout(rounded(q, r), U32.to_nat(bits), cap):
  +bn = U32.to_nat(bits)
  +qn = U32.to_nat(q)
  +rn = U32.to_nat(r)
  +sum : {Nat.add(Align.whole(qn), rn) == bn : Nat} = (
    %Equal.sym(Nat, Align.whole(qn), Nat.mul(qn, 8n), Align.whole_mul(qn)) : {Nat.add(_, rn) == bn : Nat}
    %Equal.sym(Nat, qn, Nat.div(bn, 8n), qe) : {Nat.add(Nat.mul(_, 8n), rn) == bn : Nat}
    %Equal.sym(Nat, rn, Nat.mod(bn, 8n), re) : {Nat.add(Nat.mul(Nat.div(bn, 8n), 8n), _) == bn : Nat}
    MNat.div_mod_eq(bn, 7n))
  +room : MNat.le(Align.whole(qn), bn) = (%sum : MNat.le(Align.whole(qn), _); MNat.le_add_right(Align.whole(qn), rn))
  layout(rn, q, r, bn, cap, {==}, (%Equal.sym(Nat, rn, Nat.mod(bn, 8n), re) : MNat.lt(_, 8n); MNat.mod_lt(bn, 7n)), sum,
    quota(qn, bn, cap, small, tick, room), bump)

def of_bits(+bits: U32, +cap: Nat, small: MNat.lt(4n, cap), tick: MNat.lt(U32.to_nat(bits), cap),
    bump: MNat.lt(1n+U32.to_nat(U32.shrn(bits, 3n)), cap) ->
      {U32.to_nat(U32.add(U32.shrn(bits, 3n), 1)) == 1n+U32.to_nat(U32.shrn(bits, 3n)) : Nat}) ->
    Layout(length(bits), U32.to_nat(bits), cap):
  with_parts(bits, U32.shrn(bits, 3n), U32.and(bits, 7), cap, small, tick, bump, Field.shrn_nat(bits, 3n), Field.mask_mod(bits, 3, {==}))
