import Base
import ./huffman.bend as Huff
import ./huffman-stream-proof.bend as Stream
import ../bytes/hub-proof.bend as Hub
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def count(s: String) -> Nat:
  match s:
    case SNil{}:
      0n
    case SCon{Chr{c}, t}:
      Nat.add(U32.to_nat(Huff.width(c)), count(t))

def available(+cap: U32, +total: U32, +next: U32, h: MNat.le(Nat.add(U32.to_nat(total), U32.to_nat(next)), U32.to_nat(cap))) ->
    {U32.is_le(total, U32.sub(cap, next)) == True{} : Bool}:
  MBool.eq_true_of_and_right(U32.is_le(next, cap), U32.is_le(total, U32.sub(cap, next)),
    (%Equal.sym(Bool, Bool.and(U32.is_le(next, cap), U32.is_le(total, U32.sub(cap, next))),
        Nat.is_le(Nat.add(U32.to_nat(total), U32.to_nat(next)), U32.to_nat(cap)), Lemmas.u32_fits_nat(cap, total, next)) :
      {_ == True{} : Bool}; h))

def nonzero_at(i: Nat) -> Bool:
  U32.is_ne(Huff.width(U32.from_nat(i)), 0)

def nonzero(+c: U32, ok: MNat.lt(U32.to_nat(c), 256n)) -> {U32.is_ne(Huff.width(c), 0) == True{} : Bool}:
  +n = U32.to_nat(c)
  %Lemmas.u32_to_nat_inj(U32.from_nat(n), c, Lemmas.u32_to_from_nat(n, Lemmas.u32_to_nat_lt(c))) :
    {U32.is_ne(Huff.width(_), 0) == True{} : Bool}
  Hub.table.at(~nonzero_at, 256n, n, 0n, ok, {==})

def one(+cap: U32, +total: U32, +c: U32, ok: MNat.lt(U32.to_nat(c), 256n),
    cap_eq: {cap == 4294967295 : U32},
    fit: MNat.le(Nat.add(U32.to_nat(total), U32.to_nat(Huff.width(c))), U32.to_nat(cap))) ->
    {Huff.size.one(c, total) == Some{U32.add(total, Huff.width(c))} : Maybe<&2, U32>}:
  +w = Huff.width(c)
  %Equal.sym(Bool, U32.is_ne(w, 0), True{}, nonzero(c, ok)) :
    {Huff.size.valid(Bool.and(_, U32.is_le(total, U32.sub(4294967295, w))), total, w) == Some{U32.add(total, w)} : Maybe<&2, U32>}
  +room : {U32.is_le(total, U32.sub(4294967295, w)) == True{} : Bool} =
    (%cap_eq : {U32.is_le(total, U32.sub(_, w)) == True{} : Bool}; available(cap, total, w, fit))
  %Equal.sym(Bool, U32.is_le(total, U32.sub(4294967295, w)), True{}, room) :
    {Huff.size.valid(Bool.and(True{}, _), total, w) == Some{U32.add(total, w)} : Maybe<&2, U32>}
  {==}

def peel(+a: Nat, +b: Nat, +k: Nat, +cap: Nat, h: MNat.le(Nat.add(a, Nat.add(b, k)), cap)) ->
    MNat.le(Nat.add(a, b), cap) & MNat.le(Nat.add(Nat.add(a, b), k), cap):
  +bound : MNat.le(Nat.add(Nat.add(a, b), k), cap) =
    (%Equal.sym(Nat, Nat.add(Nat.add(a, b), k), Nat.add(a, Nat.add(b, k)), MNat.add_assoc(a, b, k)) : MNat.le(_, cap); h)
  (MNat.le_trans(Nat.add(a, b), Nat.add(Nat.add(a, b), k), cap, MNat.le_add_right(Nat.add(a, b), k), bound), bound)

def next_total(+a: U32, +b: U32, +cap: Nat, +k: Nat, cap_fit: MNat.lt(cap, Lemmas.pow2(32n)),
    both: MNat.le(Nat.add(U32.to_nat(a), U32.to_nat(b)), cap) &
      MNat.le(Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), k), cap)) ->
    {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat} &
    (MNat.le(Nat.add(U32.to_nat(a), U32.to_nat(b)), cap) &
      MNat.le(Nat.add(U32.to_nat(U32.add(a, b)), k), cap)):
  (+fits, tail) = both
  +sum = Nat.add(U32.to_nat(a), U32.to_nat(b))
  +e = Lemmas.u32_add_nat(a, b, MNat.lt_of_le_of_lt(sum, cap, Lemmas.pow2(32n), fits, cap_fit))
  (e, (fits, (%Equal.sym(Nat, U32.to_nat(U32.add(a, b)), sum, e) : MNat.le(Nat.add(_, k), cap); tail)))

def Counted(+s: String, +total: U32) -> Type:
  &out: U32 -> {Huff.size(s, total) == Some{out} : Maybe<&2, U32>} & {U32.to_nat(out) == Nat.add(U32.to_nat(total), count(s)) : Nat}

def finish(+t: String, +c: U32, +total: U32, +nt: U32,
    next_eq: {Huff.size.one(c, total) == Some{nt} : Maybe<&2, U32>},
    sum_eq: {U32.to_nat(nt) == Nat.add(U32.to_nat(total), U32.to_nat(Huff.width(c))) : Nat},
    r: Counted(t, nt)) -> Counted(SCon{Chr{c}, t}, total):
  (+out, (tail_eq, out_eq)) = r
  +a = U32.to_nat(total)
  +b = U32.to_nat(Huff.width(c))
  +k = count(t)
  (out, ((
    %Equal.sym(Maybe<&2, U32>, Huff.size.one(c, total), Some{nt}, next_eq) :
      {Maybe.bind(&2, U32, U32, _, x => Huff.size(t, x)) == Some{out} : Maybe<&2, U32>}
    tail_eq), (
    %MNat.add_assoc(a, b, k) : {U32.to_nat(out) == _ : Nat}
    %sum_eq : {U32.to_nat(out) == Nat.add(_, k) : Nat}
    out_eq)))

def Bound(+cap: Nat, +t: String, +total: U32) -> Type:
  MNat.le(Nat.add(U32.to_nat(total), count(t)), cap)

def with_head(+cap: U32, +t: String, +c: U32, +total: U32, ok: MNat.lt(U32.to_nat(c), 256n), cap_eq: {cap == 4294967295 : U32},
    facts: {U32.to_nat(U32.add(total, Huff.width(c))) == Nat.add(U32.to_nat(total), U32.to_nat(Huff.width(c))) : Nat} &
      (MNat.le(Nat.add(U32.to_nat(total), U32.to_nat(Huff.width(c))), U32.to_nat(cap)) &
      Bound(U32.to_nat(cap), t, U32.add(total, Huff.width(c)))),
    k: Bound(U32.to_nat(cap), t, U32.add(total, Huff.width(c))) -> Counted(t, U32.add(total, Huff.width(c)))) ->
    Counted(SCon{Chr{c}, t}, total):
  (sum_eq, (fit, tail_bound)) = facts
  finish(t, c, total, U32.add(total, Huff.width(c)), one(cap, total, c, ok, cap_eq, fit), sum_eq, k(tail_bound))

# Keep the cap symbolic during induction so the checker never expands 2^32-1.
def size(s: String, +total: U32, +cap: U32, ok: Stream.Octets(s), bound: Bound(U32.to_nat(cap), s, total), +cap_eq: {cap == 4294967295 : U32}) -> Counted(s, total):
  match s:
    case SNil{}:
      (total, ({==}, Equal.sym(Nat, Nat.add(U32.to_nat(total), 0n), U32.to_nat(total), MNat.add_zero(U32.to_nat(total)))))
    case SCon{Chr{+c}, +t}:
      (ok_head, ok_tail) = ok
      +w = Huff.width(c)
      +max = U32.to_nat(cap)
      +k = count(t)
      with_head(cap, t, c, total, ok_head, cap_eq,
        next_total(total, w, max, k, Lemmas.u32_to_nat_lt(cap), peel(U32.to_nat(total), U32.to_nat(w), k, max, bound)),
        tail_bound => size(t, U32.add(total, w), cap, ok_tail, tail_bound, cap_eq))
