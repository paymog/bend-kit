import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./huff-assign-proof.bend as A
import ./huff-fill-proof.bend as Fill
import ./huff-stride-proof.bend as Stride
import ./huff-bands-proof.bend as Bands
import ./huff-index-digits-proof.bend as D
import ./huff-prefix-width-proof.bend as Prefix
import ./huff-visited-prefix-proof.bend as V
import ./huff-reverse-geometry-proof.bend as Rev
import ./huff-reverse-prefix-proof.bend as RP
import ./huff-long-index-proof.bend as Long
import ./huff-prefix-interval-proof.bend as I

def reverse_root(+root: U32, +len: U32, +code: U32, +fits: N.le(U32.to_nat(root), U32.to_nat(len)),
    +width: N.le(U32.to_nat(len), 32n), valid: N.lt(U32.to_nat(code), L.pow2(U32.to_nat(len)))) ->
    {V.normalized(False{}, root, B.prefix(False{}, root, len, code)) == D.high(code, U32.sub(len, root)) : U32}:
  +r = U32.to_nat(root)
  +n = U32.to_nat(len)
  +g = U32.to_nat(U32.sub(len, root))
  +wire = B.rev(n, code, 0)
  +fit = N.le_trans(r, n, 32n, fits, width)
  +joined = Prefix.split_width(root, len, fits)
  %Equal.sym(U32, B.rev(r, D.low(wire, root), 0), B.rev(r, wire, 0), RP.low_rev(wire, root, fit)) : {_ == D.high(code, U32.sub(len, root)) : U32}
  high : {U32.shrn(B.rev(n, wire, 0), g) == B.rev(r, wire, 0) : U32} =
    (%joined : {U32.shrn(B.rev(_, wire, 0), g) == B.rev(r, wire, 0) : U32};
      RP.high_rev(wire, r, g, (%Equal.sym(Nat, Nat.add(r, g), n, joined) : N.le(_, 32n); width)))
  %high : {_ == D.high(code, U32.sub(len, root)) : U32}
  Equal.cong(U32, U32, v => U32.shrn(v, g), B.rev(n, wire, 0), code, Rev.involution(len, code, width, valid))

def root_word(msb: Bool, +root: U32, +len: U32, +code: U32, fits: N.le(U32.to_nat(root), U32.to_nat(len)),
    width: N.le(U32.to_nat(len), 32n), valid: N.lt(U32.to_nat(code), L.pow2(U32.to_nat(len)))) ->
    {V.normalized(msb, root, B.prefix(msb, root, len, code)) == D.high(code, U32.sub(len, root)) : U32}:
  match msb:
    case False{}: reverse_root(root, len, code, fits, width, valid)
    case True{}: {==}

def shorter(+msb: Bool, +short: U32, +root: U32, +len: U32, +code: U32, fits: N.le(U32.to_nat(short), U32.to_nat(root)),
    +inside: N.le(U32.to_nat(root), U32.to_nat(len)), width: N.le(U32.to_nat(len), 32n), valid: N.lt(U32.to_nat(code), L.pow2(U32.to_nat(len)))) ->
    {V.prefix(msb, root, short, B.prefix(msb, root, len, code)) == D.high(code, U32.sub(len, short)) : U32}:
  +a = U32.to_nat(U32.sub(len, root))
  +b = U32.to_nat(U32.sub(root, short))
  %Equal.sym(U32, V.normalized(msb, root, B.prefix(msb, root, len, code)), D.high(code, U32.sub(len, root)), root_word(msb, root, len, code, inside, width, valid)) :
    {U32.shrn(_, b) == D.high(code, U32.sub(len, short)) : U32}
  %Long.widths(short, root, len, fits, inside) : {U32.shrn(U32.shrn(code, a), b) == U32.shrn(code, _) : U32}
  Equal.sym(U32, U32.shrn(code, Nat.add(a, b)), U32.shrn(U32.shrn(code, a), b), D.shr_add(a, b, code))

def inverse(msb: Bool, +short: U32, +root: U32, +code: U32, +q: U32,
    fits: N.le(U32.to_nat(short), U32.to_nat(root)), wide: N.lt(U32.to_nat(root), 32n), len_fit: N.lt(U32.to_nat(short), 32n),
    gap: N.lt(U32.to_nat(U32.sub(root, short)), 32n), valid: N.lt(U32.to_nat(code), L.pow2(U32.to_nat(short))),
    hit: Stride.Hit<A.repetitions(root, short), U32.to_nat(A.short_position(msb, root, short, code)), U32.to_nat(A.step_size(msb, short)), U32.to_nat(q)>) ->
    {V.prefix(msb, root, short, q) == code : U32}:
  match msb:
    case True{}: V.msb(root, short, code, q, fits, wide, gap, valid, hit)
    case False{}: V.lsb(root, short, code, q, fits, N.le_of_lt(U32.to_nat(root), 32n, wide), len_fit, valid, hit)

def sub_self(n: Nat) -> {Nat.sub(n, n) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: sub_self(p)

def whole(+len: U32, +v: U32) -> I.Range(U32.to_nat(U32.sub(len, len)), U32.to_nat(v), U32.to_nat(v)):
  +l = U32.to_nat(len)
  %Equal.sym(Nat, U32.to_nat(U32.sub(len, len)), Nat.sub(l, l), L.u32_sub_nat(len, len, N.le_refl(l))) : I.Range(_, U32.to_nat(v), U32.to_nat(v))
  %Equal.sym(Nat, Nat.sub(l, l), 0n, sub_self(l)) : I.Range(_, U32.to_nat(v), U32.to_nat(v))
  (N.le_refl(U32.to_nat(v)), N.lt_succ_self(U32.to_nat(v)))

def excludes(~S: Data, ~count: S -> Nat -> Nat, +state: S, +msb: Bool, +root: U32, +short: U32, +long: U32,
    +a: U32, +b: U32, +ra: Nat, +rb: Nat, +short_fits: N.le(U32.to_nat(short), U32.to_nat(root)), +longer: N.lt(U32.to_nat(root), U32.to_nat(long)),
    +long_fits: N.le(U32.to_nat(long), 32n), root_fits: N.lt(U32.to_nat(root), 32n), len_fit: N.lt(U32.to_nat(short), 32n),
    gap_fit: N.lt(U32.to_nat(U32.sub(root, short)), 32n), valid_a: N.lt(U32.to_nat(a), L.pow2(U32.to_nat(short))), valid_b: N.lt(U32.to_nat(b), L.pow2(U32.to_nat(long))),
    bound: N.lt(ra, count(state, U32.to_nat(short))), ka: {U32.to_nat(a) == Nat.add(Bands.start(~S, ~count, U32.to_nat(short), state), ra) : Nat},
    kb: {U32.to_nat(b) == Nat.add(Bands.start(~S, ~count, U32.to_nat(long), state), rb) : Nat},
    hit: Stride.Hit<A.repetitions(root, short), U32.to_nat(A.short_position(msb, root, short, a)), U32.to_nat(A.step_size(msb, short)), U32.to_nat(B.prefix(msb, root, long, b))>) -> Empty:
  +q = B.prefix(msb, root, long, b)
  +ss = U32.to_nat(short)
  +ll = U32.to_nat(long)
  +rr = U32.to_nat(root)
  +wide = N.le_of_lt(rr, ll, longer)
  field : {D.high(b, U32.sub(long, short)) == a : U32} =
    Equal.trans(U32, D.high(b, U32.sub(long, short)), V.prefix(msb, root, short, q), a,
      Equal.sym(U32, V.prefix(msb, root, short, q), D.high(b, U32.sub(long, short)), shorter(msb, short, root, long, b, short_fits, wide, long_fits, valid_b)),
      inverse(msb, short, root, a, q, short_fits, root_fits, len_fit, gap_fit, valid_a, hit))
  I.mixed(~S, ~count, state, short, long, long, U32.to_nat(a), U32.to_nat(b), ra, rb, U32.to_nat(b),
    N.lt_of_le_of_lt(ss, rr, ll, short_fits, longer), N.le_refl(ll), bound, ka, kb, I.at(b, U32.sub(long, short), a, field), whole(long, b))

def no_visit(saw: Bool, +n: Nat, +i: U32, +step: U32, +q: U32, +limit: Nat, modulus: {L.pow2(32n) == limit : Nat},
    room: N.lt(Stride.endpoint(n, U32.to_nat(i), U32.to_nat(step)), limit), eq: {Fill.visited(n, i, step, q) == saw : Bool},
    excludes: Stride.Hit<n, U32.to_nat(i), U32.to_nat(step), U32.to_nat(q)> -> Empty) -> {saw == False{} : Bool}:
  match saw:
    case False{}: {==}
    case True{}:
      +found = Stride.visited(n, i, step, q, limit, modulus, room)
      hit : {Stride.visits(n, U32.to_nat(i), U32.to_nat(step), U32.to_nat(q)) == True{} : Bool} = (%found : {_ == True{} : Bool}; eq)
      Empty.absurd({True{} == False{} : Bool}, excludes(Stride.sound(n, U32.to_nat(i), U32.to_nat(step), U32.to_nat(q), hit)))
