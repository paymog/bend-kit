import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as MB
import bend-mathlib@0.8.0.0/u32.bend as U
import ./pure.bend as Stream

def pos_nonzero(n: Nat, h: N.lt(0n, n)) -> {Nat.is_eq(n, 0n) == False{} : Bool}:
  match n:
    case 0n: Equal.sym(Bool, False{}, True{}, h)
    case 1n+p: {==}

def nonzero(+v: U32, h: N.lt(0n, U32.to_nat(v))) -> {U32.is_zero(v) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(v, 0), Nat.is_eq(U32.to_nat(v), 0n), L.u32_is_eq_nat(v, 0)) : {_ == False{} : Bool}
  pos_nonzero(U32.to_nat(v), h)

def positive_min(a: Nat, b: Nat, ha: N.lt(0n, a), hb: N.lt(0n, b)) -> N.lt(0n, Nat.min(a, b)):
  match a b:
    case 0n _: ha
    case 1n+p 0n: hb
    case 1n+p 1n+q: {==}

def req_bound(+chunk: U32, +v: U32, +h: N.lt(0n, U32.to_nat(v))) -> N.le(U32.to_nat(Stream.request(chunk, v)), U32.to_nat(v)):
  +c = U32.to_nat(chunk)
  +n = U32.to_nat(v)
  %Equal.sym(Bool, U32.is_zero(v), False{}, nonzero(v, h)) : N.le(U32.to_nat(Stream.request.flags(_, chunk, v)), n)
  %Equal.sym(Nat, U32.to_nat(U32.min(chunk, v)), Nat.min(c, n), U.u32_min_to_nat(chunk, v)) : N.le(_, n)
  N.min_le_right(c, n)

def req_pos(+chunk: U32, +v: U32, hc: N.lt(0n, U32.to_nat(chunk)), +hv: N.lt(0n, U32.to_nat(v))) -> N.lt(0n, U32.to_nat(Stream.request(chunk, v))):
  +c = U32.to_nat(chunk)
  +n = U32.to_nat(v)
  %Equal.sym(Bool, U32.is_zero(v), False{}, nonzero(v, hv)) : N.lt(0n, U32.to_nat(Stream.request.flags(_, chunk, v)))
  %Equal.sym(Nat, U32.to_nat(U32.min(chunk, v)), Nat.min(c, n), U.u32_min_to_nat(chunk, v)) : N.lt(0n, _)
  positive_min(c, n, hc, hv)

def forwards(+read: U32, +cap: U32, hr: N.lt(0n, U32.to_nat(read)), hc: N.lt(0n, U32.to_nat(cap))) ->
    {Stream.read.action(read, cap) == Stream.Forward{} : Stream.ReadAction}:
  %Equal.sym(Bool, U32.is_zero(read), False{}, nonzero(read, hr)) : {Stream.read.action.flags(_, U32.is_zero(cap)) == Stream.Forward{} : Stream.ReadAction}
  %Equal.sym(Bool, U32.is_zero(cap), False{}, nonzero(cap, hc)) : {Stream.read.action.flags(False{}, _) == Stream.Forward{} : Stream.ReadAction}
  {==}

def room(+n: Nat, +lim: Nat, +eq: {L.pow2(32n) == lim : Nat}, +cap: U32, h: N.le(n, U32.to_nat(cap))) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  +m = U32.to_nat(cap)
  +fit : N.lt(m, lim) = (%eq : N.lt(m, _); L.u32_to_nat_lt(cap))
  +bound = N.lt_of_le_of_lt(n, m, lim, h, fit)
  L.u32_to_from_nat(n, (%Equal.sym(Nat, L.pow2(32n), lim, eq) : N.lt(n, _); bound))

def from_one(n: Nat, h: N.le(1n, n)) -> N.lt(0n, n):
  match n:
    case 0n: h
    case 1n+p: {==}

def valid_chunk(+c: U32, h: {Stream.chunk.valid(c) == True{} : Bool}) -> N.lt(0n, U32.to_nat(c)):
  +n = U32.to_nat(c)
  from_one(n,
    (%L.u32_ge_le(c, 1) : {_ == True{} : Bool};
      MB.eq_true_of_and_left(U32.is_ge(c, 1), U32.is_le(c, 1048576), h)))

def req_chunk(+chunk: U32, +v: U32, h: N.lt(0n, U32.to_nat(v))) -> N.le(U32.to_nat(Stream.request(chunk, v)), U32.to_nat(chunk)):
  +c = U32.to_nat(chunk)
  +n = U32.to_nat(v)
  %Equal.sym(Bool, U32.is_zero(v), False{}, nonzero(v, h)) : N.le(U32.to_nat(Stream.request.flags(_, chunk, v)), c)
  %Equal.sym(Nat, U32.to_nat(U32.min(chunk, v)), Nat.min(c, n), U.u32_min_to_nat(chunk, v)) : N.le(_, c)
  N.min_le_left(c, n)
