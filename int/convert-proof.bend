import Base
import ./int.bend as Int
import ./word-model.bend as M
import ./LAWS.bend as Laws
import ./sign-bit-proof.bend as Bits
import ./sign-proof.bend as S
import ./divs-proof.bend as D
import ./narrow-proof.bend as Nar
import ./shifts-proof.bend as Sh
import ./school-proof.bend as School
import ./halves-proof.bend as H
import ./halves-mul-proof.bend as Mul
import ./halves-ops-proof.bend as O
import ./halves-laws-proof.bend as Halves
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/u32.bend as MU32

# Negation and magnitude
# ----------------------

def neg_rank_at(s: Bool, +n: Nat, +w: Word(1n+n), +es: {Bits.top(n, w) == s : Bool}) ->
  {Laws.signed_rank(n, M.Int.neg(1n+n, w)) ==
    Nat.mod(Nat.sub(Nat.double(L.pow2(n)), Nat.add(L.scale(Bool.not(s), L.pow2(n)), Bits.low(n, w))), Nat.double(L.pow2(n))) : Nat}:
  match s:
    case False{}:
      +h = L.pow2(n)
      +l = Bits.low(n, w)
      +v = Word.to_nat(1n+n, w)
      +ev = {D.value_at(False{}, n, w, es) : {v == l : Nat}}
      Equal.trans(Nat, Laws.signed_rank(n, M.Int.neg(1n+n, w)), Nat.mod(Nat.sub(h, v), Nat.double(h)),
        Nat.mod(Nat.sub(Nat.double(h), Nat.add(h, l)), Nat.double(h)),
        D.negif_rank(True{}, n, w,
          (%Equal.sym(Nat, v, l, ev) : N.le(_, h)
            N.le_of_lt(l, h, Bits.low_lt(n, w)))),
        Equal.cong(Nat, Nat, x => Nat.mod(x, Nat.double(h)), Nat.sub(h, v), Nat.sub(Nat.double(h), Nat.add(h, l)),
          (%Equal.sym(Nat, v, l, ev) : {Nat.sub(h, _) == Nat.sub(Nat.double(h), Nat.add(h, l)) : Nat}
            %N.double_eq_add_sym(h) : {Nat.sub(h, l) == Nat.sub(_, Nat.add(h, l)) : Nat}
            Equal.sym(Nat, Nat.sub(Nat.add(h, h), Nat.add(h, l)), Nat.sub(h, l), N.add_sub_add_left(h, h, l)))))
    case True{}:
      +h = L.pow2(n)
      +l = Bits.low(n, w)
      +u = M.Int.neg(1n+n, w)
      Equal.trans(Nat, Laws.signed_rank(n, u), Nat.mod(Nat.add(h, Word.to_nat(1n+n, u)), Nat.double(h)),
        Nat.mod(Nat.sub(Nat.double(h), l), Nat.double(h)), D.rankmod(n, u),
        (%Equal.sym(Nat, Word.to_nat(1n+n, u), Nat.sub(h, l), D.neg_value(n, w, es)) :
          {Nat.mod(Nat.add(h, _), Nat.double(h)) == Nat.mod(Nat.sub(Nat.double(h), l), Nat.double(h)) : Nat}
          Equal.cong(Nat, Nat, x => Nat.mod(x, Nat.double(h)), Nat.add(h, Nat.sub(h, l)), Nat.sub(Nat.double(h), l),
            (%N.double_eq_add_sym(h) : {Nat.add(h, Nat.sub(h, l)) == Nat.sub(_, l) : Nat}
              Equal.sym(Nat, Nat.sub(Nat.add(h, h), l), Nat.add(h, Nat.sub(h, l)),
                N.add_sub_assoc(l, h, N.le_of_lt(l, h, Bits.low_lt(n, w)), h))))))

def neg_rank(+n: Nat, +w: Word(1n+n)) ->
  {Laws.signed_rank(n, M.Int.neg(1n+n, w)) == Nat.mod(Nat.sub(L.pow2(1n+n), Laws.signed_rank(n, w)), L.pow2(1n+n)) : Nat}:
  %Equal.sym(Nat, Laws.signed_rank(n, w), Nat.add(L.scale(Bool.not(Bits.top(n, w)), L.pow2(n)), Bits.low(n, w)), S.rank_split(n, w)) :
    {Laws.signed_rank(n, M.Int.neg(1n+n, w)) == Nat.mod(Nat.sub(L.pow2(1n+n), _), L.pow2(1n+n)) : Nat}
  neg_rank_at(Bits.top(n, w), n, w, {==})

def abs_rank(+n: Nat, +w: Word(1n+n)) ->
  {Laws.signed_rank(n, M.Int.abs(1n+n, w)) ==
    Nat.mod(Nat.add(L.pow2(n), Laws.mag(Laws.signed_rank(n, w), L.pow2(n))), L.pow2(1n+n)) : Nat}:
  %D.abs_value(n, w) : {Laws.signed_rank(n, M.Int.abs(1n+n, w)) == Nat.mod(Nat.add(L.pow2(n), _), L.pow2(1n+n)) : Nat}
  D.rankmod(n, M.Int.abs(1n+n, w))

# The laws hold 2^width as the variables h and m (bendlang/bend#1071).
def neg_at(+x: Nat, +z: Nat, +a: Nat, +c: Nat, +m: Nat, ex: {a == x : Nat}, ez: {c == z : Nat},
  e: {c == Nat.mod(Nat.sub(m, a), m) : Nat}) -> {z == Nat.mod(Nat.sub(m, x), m) : Nat}:
  %ez : {_ == Nat.mod(Nat.sub(m, x), m) : Nat}
  %ex : {c == Nat.mod(Nat.sub(m, _), m) : Nat}
  e

def abs_at(+x: Nat, +z: Nat, +a: Nat, +c: Nat, +h: Nat, +m: Nat, ex: {a == x : Nat}, ez: {c == z : Nat},
  e: {c == Nat.mod(Nat.add(h, Laws.mag(a, h)), m) : Nat}) -> {z == Nat.mod(Nat.add(h, Laws.mag(x, h)), m) : Nat}:
  %ez : {_ == Nat.mod(Nat.add(h, Laws.mag(x, h)), m) : Nat}
  %ex : {c == Nat.mod(Nat.add(h, Laws.mag(_, h)), m) : Nat}
  e

def rank32(+w: Word(32n), +r: U32, e: {r == U32{w} : U32}) -> {Laws.signed_rank(31n, w) == Laws.i32_rank(Int.I32{r}) : Nat}:
  %Equal.sym(U32, r, U32{w}, e) : {Laws.signed_rank(31n, w) == Laws.i32_rank(Int.I32{_}) : Nat}
  {==}

def Laws.i32_neg_int(a):
  match a:
    case Int.I32{U32{+w}}:
      +o = M.Int.neg(32n, w)
      neg_at(Laws.i32_rank(Int.I32{U32{w}}), Laws.i32_rank(Int.I32.neg(Int.I32{U32{w}})), Laws.signed_rank(31n, w), Laws.signed_rank(31n, o),
        L.pow2(32n), {==}, rank32(o, Int.S32.neg(U32{w}), D.negif32(True{}, w)), neg_rank(31n, w))

def Laws.i32_abs_int(a):
  match a:
    case Int.I32{U32{+w}}:
      +o = M.Int.abs(32n, w)
      abs_at(Laws.i32_rank(Int.I32{U32{w}}), Laws.i32_rank(Int.I32.abs(Int.I32{U32{w}})), Laws.signed_rank(31n, w), Laws.signed_rank(31n, o),
        L.pow2(31n), L.pow2(32n), {==}, rank32(o, Int.S32.abs(U32{w}), D.abs32(w)), abs_rank(31n, w))

def Laws.i64_neg_int(a):
  match a:
    case Int.I64{+x}:
      +o = M.Int.neg(64n, H.word(x))
      neg_at(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64.neg(Int.I64{x})), Laws.signed_rank(63n, H.word(x)), Laws.signed_rank(63n, o),
        L.pow2(64n), Halves.rank(x), Halves.rank_of(Int.W64.neg(x), o, H.ref_neg(x)), neg_rank(63n, H.word(x)))

def Laws.i64_abs_int(a):
  match a:
    case Int.I64{+x}:
      +o = M.Int.abs(64n, H.word(x))
      abs_at(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64.abs(Int.I64{x})), Laws.signed_rank(63n, H.word(x)), Laws.signed_rank(63n, o),
        L.pow2(63n), L.pow2(64n), Halves.rank(x), Halves.rank_of(Int.W64.abs(x), o, O.ref_abs(x)), abs_rank(63n, H.word(x)))

# From U32 and Nat
# ----------------

def same_mod(+z: Nat, +c: Nat, +n: Nat, +m: Nat, ez: {c == z : Nat}, h: {c == Nat.mod(n, m) : Nat}) -> {z == Nat.mod(n, m) : Nat}:
  %ez : {_ == Nat.mod(n, m) : Nat}
  h

def Laws.u8_from_u32_nat(x):
  same_mod(Int.U8.to_nat(Int.U8.from_u32(x)), U32.to_nat(U32.and(x, Nar.mask(8n))), U32.to_nat(x), L.pow2(8n), {==}, Nar.u32_mask_mod(x, 8n))

def Laws.u16_from_u32_nat(x):
  same_mod(Int.U16.to_nat(Int.U16.from_u32(x)), U32.to_nat(U32.and(x, Nar.mask(16n))), U32.to_nat(x), L.pow2(16n), {==}, Nar.u32_mask_mod(x, 16n))

def Laws.i32_from_u32_nat(x):
  {==}

def Laws.u64_from_u32_nat(x):
  N.add_zero(U32.to_nat(x))

def Laws.i64_from_u32_nat(x):
  N.add_zero(U32.to_nat(x))

def pow_pow2(k: Nat) -> {Nat.pow(2n, k) == L.pow2(k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+ +j:
      Equal.trans(Nat, Nat.mul(2n, Nat.pow(2n, j)), Nat.double(Nat.pow(2n, j)), Nat.double(L.pow2(j)), N.double_eq_two_mul_sym(Nat.pow(2n, j)),
        Equal.cong(Nat, Nat, Nat.double, Nat.pow(2n, j), L.pow2(j), pow_pow2(j)))

def u32_from_nat(+n: Nat) -> {U32.to_nat(U32.from_nat(n)) == Nat.mod(n, L.pow2(32n)) : Nat}:
  MU32.internal_u32_to_nat_from_nat_mod(L.pow2(32n), pow_pow2(32n), n)

def narrow_from_nat(+n: Nat, +k: Nat, +q: Nat, +m: Nat, e: {Nat.mul(L.pow2(k), q) == m : Nat}, h: {U32.to_nat(U32.from_nat(n)) == Nat.mod(n, m) : Nat}) ->
  {U32.to_nat(U32.and(U32.from_nat(n), Nar.mask(k))) == Nat.mod(n, L.pow2(k)) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.and(U32.from_nat(n), Nar.mask(k))), Nat.mod(U32.to_nat(U32.from_nat(n)), L.pow2(k)), Nat.mod(n, L.pow2(k)),
    Nar.u32_mask_mod(U32.from_nat(n), k),
    (%Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), Nat.mod(n, m), h) : {Nat.mod(_, L.pow2(k)) == Nat.mod(n, L.pow2(k)) : Nat}
      Sh.mod_of_mul(n, L.pow2(k), q, m, e)))

def Laws.u8_from_nat_mod(n):
  same_mod(Int.U8.to_nat(Int.U8.from_nat(n)), U32.to_nat(U32.and(U32.from_nat(n), Nar.mask(8n))), n, L.pow2(8n), {==},
    narrow_from_nat(n, 8n, L.pow2(24n), L.pow2(32n), Nar.split_eq(8n, 24n, 32n, {==}), u32_from_nat(n)))

def Laws.u16_from_nat_mod(n):
  same_mod(Int.U16.to_nat(Int.U16.from_nat(n)), U32.to_nat(U32.and(U32.from_nat(n), Nar.mask(16n))), n, L.pow2(16n), {==},
    narrow_from_nat(n, 16n, L.pow2(16n), L.pow2(32n), Nar.split_eq(16n, 16n, 32n, {==}), u32_from_nat(n)))

def Laws.i32_from_nat_mod(n):
  same_mod(Laws.i32_residue(Int.I32.from_nat(n)), U32.to_nat(U32.from_nat(n)), n, L.pow2(32n), {==}, u32_from_nat(n))

def halve_div(k: Nat, +n: Nat) -> {Int.W64.halve(k, n) == Nat.div(n, L.pow2(k)) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, Nat.div(n, 1n), n, N.div_one(n))
    case 1n+ +j:
      Equal.trans(Nat, Int.W64.halve(j, Nat.div(n, 2n)), Nat.div(Nat.div(n, 2n), L.pow2(j)), Nat.div(n, Nat.double(L.pow2(j))),
        halve_div(j, Nat.div(n, 2n)), Sh.div_two_in(n, L.pow2(j), Nar.pow2_pos(j)))

# The two residues of base p put together, with m = p * p.
def digits(+n: Nat, +c: Nat, +hi: Nat, +lo: Nat, +p: Nat, +m: Nat, +hp: N.lt(0n, p), ec: {c == Nat.div(n, p) : Nat},
  eh: {hi == Nat.mod(c, p) : Nat}, el: {lo == Nat.mod(n, p) : Nat}, em: {Nat.mul(p, p) == m : Nat}) ->
  {Nat.add(Nat.mul(hi, p), lo) == Nat.mod(n, m) : Nat}:
  +d = Nat.div(n, p)
  %em : {Nat.add(Nat.mul(hi, p), lo) == Nat.mod(n, _) : Nat}
  %Equal.sym(Nat, lo, Nat.mod(n, p), el) : {Nat.add(Nat.mul(hi, p), _) == Nat.mod(n, Nat.mul(p, p)) : Nat}
  %Equal.sym(Nat, hi, Nat.mod(c, p), eh) : {Nat.add(Nat.mul(_, p), Nat.mod(n, p)) == Nat.mod(n, Nat.mul(p, p)) : Nat}
  %Equal.sym(Nat, c, d, ec) : {Nat.add(Nat.mul(Nat.mod(_, p), p), Nat.mod(n, p)) == Nat.mod(n, Nat.mul(p, p)) : Nat}
  L.mod_unique(Nat.div(d, p), Nat.add(Nat.mul(Nat.mod(d, p), p), Nat.mod(n, p)), n, Nat.mul(p, p),
    School.digit_lt(Nat.mod(d, p), Nat.mod(n, p), p, p, Nar.mod_lt_pos(d, p, hp), Nar.mod_lt_pos(n, p, hp)), Sh.mul_split(n, p, p))

def w64_digits(+h: U32, +l: U32) -> {Nat.add(Nat.mul(U32.to_nat(h), L.pow2(32n)), U32.to_nat(l)) == Int.W64.to_nat(Int.W64{h, l}) : Nat}:
  Mul.value_at(32n, U32.to_nat(h), U32.to_nat(l), Int.W64.to_nat(Int.W64{h, l}), {==})

def Laws.u64_from_nat_mod(n):
  +c = Int.W64.halve(32n, n)
  +h = U32.from_nat(c)
  +l = U32.from_nat(n)
  same_mod(Int.U64.to_nat(Int.U64.from_nat(n)), Int.W64.to_nat(Int.W64{h, l}), n, L.pow2(64n), {==},
    same_mod(Int.W64.to_nat(Int.W64{h, l}), Nat.add(Nat.mul(U32.to_nat(h), L.pow2(32n)), U32.to_nat(l)), n, L.pow2(64n), w64_digits(h, l),
      digits(n, c, U32.to_nat(h), U32.to_nat(l), L.pow2(32n), L.pow2(64n), Nar.pow2_pos(32n), halve_div(32n, n),
        u32_from_nat(c), u32_from_nat(n), Nar.split_eq(32n, 32n, 64n, {==}))))

def Laws.i64_from_nat_mod(n):
  +c = Int.W64.halve(32n, n)
  +h = U32.from_nat(c)
  +l = U32.from_nat(n)
  same_mod(Laws.i64_residue(Int.I64.from_nat(n)), Int.W64.to_nat(Int.W64{h, l}), n, L.pow2(64n), {==},
    same_mod(Int.W64.to_nat(Int.W64{h, l}), Nat.add(Nat.mul(U32.to_nat(h), L.pow2(32n)), U32.to_nat(l)), n, L.pow2(64n), w64_digits(h, l),
      digits(n, c, U32.to_nat(h), U32.to_nat(l), L.pow2(32n), L.pow2(64n), Nar.pow2_pos(32n), halve_div(32n, n),
        u32_from_nat(c), u32_from_nat(n), Nar.split_eq(32n, 32n, 64n, {==}))))

# To U32, Nat and I64
# -------------------

def mod_at(+z: Nat, +x: Nat, +c: Nat, +a: Nat, +p: Nat, ez: {c == z : Nat}, ex: {a == x : Nat}, h: {c == Nat.mod(a, p) : Nat}) -> {z == Nat.mod(x, p) : Nat}:
  %ez : {_ == Nat.mod(x, p) : Nat}
  %ex : {c == Nat.mod(_, p) : Nat}
  h

def low_half(+l: U32, +x: Nat, +h: Nat, +p: Nat, hl: N.lt(U32.to_nat(l), p), e: {Nat.add(Nat.mul(h, p), U32.to_nat(l)) == x : Nat}) ->
  {U32.to_nat(l) == Nat.mod(x, p) : Nat}:
  L.mod_unique(h, U32.to_nat(l), x, p, hl, e)

def Laws.u64_to_u32_mod(a):
  match a:
    case Int.U64{Int.W64{+h, +l}}:
      mod_at(U32.to_nat(Int.U64.to_u32(Int.U64{Int.W64{h, l}})), Int.U64.to_nat(Int.U64{Int.W64{h, l}}), U32.to_nat(l), Int.W64.to_nat(Int.W64{h, l}), L.pow2(32n), {==}, {==},
        low_half(l, Int.W64.to_nat(Int.W64{h, l}), U32.to_nat(h), L.pow2(32n), L.u32_to_nat_lt(l), w64_digits(h, l)))

def Laws.i64_to_u32_mod(a):
  match a:
    case Int.I64{Int.W64{+h, +l}}:
      mod_at(U32.to_nat(Int.I64.to_u32(Int.I64{Int.W64{h, l}})), Laws.i64_residue(Int.I64{Int.W64{h, l}}), U32.to_nat(l), Int.W64.to_nat(Int.W64{h, l}), L.pow2(32n), {==}, {==},
        low_half(l, Int.W64.to_nat(Int.W64{h, l}), U32.to_nat(h), L.pow2(32n), L.u32_to_nat_lt(l), w64_digits(h, l)))

def nat_core(s: Bool, +h: Nat, +l: Nat) ->
  {Laws.checked_result(s, Nat.add(L.scale(s, h), l)) == Laws.checked_result(s, Nat.sub(Nat.add(L.scale(Bool.not(s), h), l), h)) : Maybe<&2, Nat>}:
  match s:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Nat, Maybe<&2, Nat>, v => Some{v}, l, Nat.sub(Nat.add(h, l), h), N.add_sub_cancel_left_sym(h, l))

def nat_rank(+n: Nat, +w: Word(1n+n)) ->
  {Laws.checked_result(Bits.top(n, w), Word.to_nat(1n+n, w)) ==
    Laws.checked_result(Nat.is_lt(Laws.signed_rank(n, w), L.pow2(n)), Nat.sub(Laws.signed_rank(n, w), L.pow2(n))) : Maybe<&2, Nat>}:
  +h = L.pow2(n)
  +s = Bits.top(n, w)
  +l = Bits.low(n, w)
  %Equal.sym(Bool, Nat.is_lt(Laws.signed_rank(n, w), h), s, D.rank_sign(n, w)) :
    {Laws.checked_result(s, Word.to_nat(1n+n, w)) == Laws.checked_result(_, Nat.sub(Laws.signed_rank(n, w), h)) : Maybe<&2, Nat>}
  %Equal.sym(Nat, Laws.signed_rank(n, w), Nat.add(L.scale(Bool.not(s), h), l), S.rank_split(n, w)) :
    {Laws.checked_result(s, Word.to_nat(1n+n, w)) == Laws.checked_result(s, Nat.sub(_, h)) : Maybe<&2, Nat>}
  %Equal.sym(Nat, Word.to_nat(1n+n, w), Nat.add(L.scale(s, h), l), Bits.value_split(n, w)) :
    {Laws.checked_result(s, _) == Laws.checked_result(s, Nat.sub(Nat.add(L.scale(Bool.not(s), h), l), h)) : Maybe<&2, Nat>}
  nat_core(s, h, l)

def nat_at(+x: Nat, +a: Nat, +z: Maybe<&2, Nat>, +c: Maybe<&2, Nat>, +h: Nat, ex: {a == x : Nat}, ez: {c == z : Maybe<&2, Nat>},
  e: {c == Laws.checked_result(Nat.is_lt(a, h), Nat.sub(a, h)) : Maybe<&2, Nat>}) ->
  {z == Laws.checked_result(Nat.is_lt(x, h), Nat.sub(x, h)) : Maybe<&2, Nat>}:
  %ez : {_ == Laws.checked_result(Nat.is_lt(x, h), Nat.sub(x, h)) : Maybe<&2, Nat>}
  %ex : {c == Laws.checked_result(Nat.is_lt(_, h), Nat.sub(_, h)) : Maybe<&2, Nat>}
  e

def opt32(c: Bool, x: U32) -> {Laws.checked_result(c, U32.to_nat(x)) == Int.S32.to_nat.if(c, x) : Maybe<&2, Nat>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def opt64(c: Bool, x: Int.W64) -> {Laws.checked_result(c, Int.W64.to_nat(x)) == Int.W64.to_nat.s(c, x) : Maybe<&2, Nat>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def nat32(+w: Word(32n)) -> {Laws.checked_result(Bits.top(31n, w), Word.to_nat(32n, w)) == Int.I32.to_nat(Int.I32{U32{w}}) : Maybe<&2, Nat>}:
  %S.neg32(w) : {Laws.checked_result(_, Word.to_nat(32n, w)) == Int.I32.to_nat(Int.I32{U32{w}}) : Maybe<&2, Nat>}
  opt32(Int.S32.is_neg(U32{w}), U32{w})

def nat64(+x: Int.W64) -> {Laws.checked_result(Bits.top(63n, H.word(x)), Word.to_nat(64n, H.word(x))) == Int.I64.to_nat(Int.I64{x}) : Maybe<&2, Nat>}:
  %Sh.ref_top(x) : {Laws.checked_result(_, Word.to_nat(64n, H.word(x))) == Int.I64.to_nat(Int.I64{x}) : Maybe<&2, Nat>}
  %Equal.sym(Nat, Word.to_nat(64n, H.word(x)), Int.W64.to_nat(x), Halves.value(x)) :
    {Laws.checked_result(Int.W64.msb(x), _) == Int.I64.to_nat(Int.I64{x}) : Maybe<&2, Nat>}
  opt64(Int.W64.msb(x), x)

def Laws.i32_to_nat_int(a):
  match a:
    case Int.I32{U32{+w}}:
      nat_at(Laws.i32_rank(Int.I32{U32{w}}), Laws.signed_rank(31n, w), Int.I32.to_nat(Int.I32{U32{w}}),
        Laws.checked_result(Bits.top(31n, w), Word.to_nat(32n, w)), L.pow2(31n), {==}, nat32(w), nat_rank(31n, w))

def Laws.i64_to_nat_int(a):
  match a:
    case Int.I64{+x}:
      nat_at(Laws.i64_rank(Int.I64{x}), Laws.signed_rank(63n, H.word(x)), Int.I64.to_nat(Int.I64{x}),
        Laws.checked_result(Bits.top(63n, H.word(x)), Word.to_nat(64n, H.word(x))), L.pow2(63n), Halves.rank(x), nat64(x), nat_rank(63n, H.word(x)))

def rank_zero(n: Nat) -> {Laws.signed_rank(n, Word.zero(1n+n)) == L.pow2(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      Equal.cong(Nat, Nat, Nat.double, Laws.signed_rank(p, Word.zero(1n+p)), L.pow2(p), rank_zero(p))

def rank_ones(n: Nat) -> {1n+Laws.signed_rank(n, M.Int.ones(1n+n)) == L.pow2(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      Equal.cong(Nat, Nat, Nat.double, 1n+Laws.signed_rank(p, M.Int.ones(1n+p)), L.pow2(p), rank_ones(p))

# a is 2^31, p is 2^32 and q is 2^63. r is the rank of the high half.
def extend(s: Bool, +l: Nat, +a: Nat, +p: Nat, +q: Nat, +z: Nat, +o: Nat, ez: {z == a : Nat}, eo: {1n+o == a : Nat},
  ep: {Nat.add(a, a) == p : Nat}, eq: {Nat.mul(a, p) == q : Nat}) ->
  {Nat.add(Nat.add(Nat.add(L.scale(s, a), l), Nat.mul(Bool.pick(Nat, s, o, z), p)), a) ==
    Nat.add(Nat.add(L.scale(Bool.not(s), a), l), q) : Nat}:
  match s:
    case False{}:
      %Equal.sym(Nat, z, a, ez) : {Nat.add(Nat.add(l, Nat.mul(_, p)), a) == Nat.add(Nat.add(a, l), q) : Nat}
      %Equal.sym(Nat, Nat.mul(a, p), q, eq) : {Nat.add(Nat.add(l, _), a) == Nat.add(Nat.add(a, l), q) : Nat}
      %N.add_comm(a, Nat.add(l, q)) : {_ == Nat.add(Nat.add(a, l), q) : Nat}
      N.add_assoc_sym(a, l, q)
    case True{}:
      +m = Nat.mul(o, p)
      +eqm = {(%eq : {Nat.add(p, m) == _ : Nat}
        %eo : {Nat.add(p, m) == Nat.mul(_, p) : Nat}
        {==}) : {Nat.add(p, m) == q : Nat}}
      %eqm : {Nat.add(Nat.add(Nat.add(a, l), m), a) == Nat.add(l, _) : Nat}
      %ep : {Nat.add(Nat.add(Nat.add(a, l), m), a) == Nat.add(l, Nat.add(_, m)) : Nat}
      %N.add_comm(a, Nat.add(Nat.add(a, l), m)) : {_ == Nat.add(l, Nat.add(Nat.add(a, a), m)) : Nat}
      %N.add_assoc_sym(a, l, m) : {Nat.add(a, _) == Nat.add(l, Nat.add(Nat.add(a, a), m)) : Nat}
      %N.add_assoc_sym(a, a, m) : {Nat.add(a, Nat.add(a, Nat.add(l, m))) == Nat.add(l, _) : Nat}
      %N.add_left_comm(a, l, Nat.add(a, m)) : {Nat.add(a, Nat.add(a, Nat.add(l, m))) == _ : Nat}
      Equal.cong(Nat, Nat, v => Nat.add(a, v), Nat.add(a, Nat.add(l, m)), Nat.add(l, Nat.add(a, m)), N.add_left_comm(a, l, m))

def high_rank(s: Bool, +o: Nat, +z: Nat, +g: U32, +f: U32, eo: {o == Laws.i32_rank(Int.I32{g}) : Nat}, ez: {z == Laws.i32_rank(Int.I32{f}) : Nat}) ->
  {Bool.pick(Nat, s, o, z) == Laws.i32_rank(Int.I32{Bool.pick(U32, s, g, f)}) : Nat}:
  match s:
    case True{}:
      eo
    case False{}:
      ez

def rank64_at(+v: Nat, +t: Nat, +k: Nat, +s: Bool, +l: Nat, +a: Nat, +p: Nat, +r: Nat, +g: Nat, el: {v == Nat.add(L.scale(s, a), l) : Nat},
  eg: {r == g : Nat}, ep: {Nat.mul(g, p) == k : Nat}, et: {Nat.add(v, k) == t : Nat}) ->
  {Nat.add(Nat.add(L.scale(s, a), l), Nat.mul(r, p)) == t : Nat}:
  %et : {Nat.add(Nat.add(L.scale(s, a), l), Nat.mul(r, p)) == _ : Nat}
  %ep : {Nat.add(Nat.add(L.scale(s, a), l), Nat.mul(r, p)) == Nat.add(v, _) : Nat}
  %el : {Nat.add(_, Nat.mul(r, p)) == Nat.add(v, Nat.mul(g, p)) : Nat}
  %eg : {Nat.add(v, Nat.mul(r, p)) == Nat.add(v, Nat.mul(_, p)) : Nat}
  {==}

def sum_at(+x: Nat, +y: Nat, +u: Nat, +v: Nat, +a: Nat, +q: Nat, ex: {u == x : Nat}, ey: {v == y : Nat}, h: {Nat.add(u, a) == Nat.add(v, q) : Nat}) ->
  {Nat.add(x, a) == Nat.add(y, q) : Nat}:
  %ex : {Nat.add(_, a) == Nat.add(y, q) : Nat}
  %ey : {Nat.add(u, a) == Nat.add(_, q) : Nat}
  h

def double_pow(+n: Nat) -> {Nat.add(L.pow2(n), L.pow2(n)) == L.pow2(1n+n) : Nat}:
  N.double_eq_add_sym(L.pow2(n))

def sign32(+w: Word(32n)) -> {Bits.top(31n, w) == Int.S32.is_neg(U32{w}) : Bool}:
  Equal.sym(Bool, Int.S32.is_neg(U32{w}), Bits.top(31n, w), S.neg32(w))

def value_sign(+n: Nat, +w: Word(1n+n), +c: Bool, e: {Bits.top(n, w) == c : Bool}) ->
  {Word.to_nat(1n+n, w) == Nat.add(L.scale(c, L.pow2(n)), Bits.low(n, w)) : Nat}:
  %e : {Word.to_nat(1n+n, w) == Nat.add(L.scale(_, L.pow2(n)), Bits.low(n, w)) : Nat}
  Bits.value_split(n, w)

def rank_sign_at(+n: Nat, +w: Word(1n+n), +c: Bool, e: {Bits.top(n, w) == c : Bool}) ->
  {Nat.add(L.scale(Bool.not(c), L.pow2(n)), Bits.low(n, w)) == Laws.signed_rank(n, w) : Nat}:
  %e : {Nat.add(L.scale(Bool.not(_), L.pow2(n)), Bits.low(n, w)) == Laws.signed_rank(n, w) : Nat}
  Equal.sym(Nat, Laws.signed_rank(n, w), Nat.add(L.scale(Bool.not(Bits.top(n, w)), L.pow2(n)), Bits.low(n, w)), S.rank_split(n, w))

def low_value(+w: Word(32n)) -> {Word.to_nat(32n, w) == Nat.add(L.scale(Int.S32.is_neg(U32{w}), L.pow2(31n)), Bits.low(31n, w)) : Nat}:
  value_sign(31n, w, Int.S32.is_neg(U32{w}), sign32(w))

def low_rank(+w: Word(32n)) -> {Nat.add(L.scale(Bool.not(Int.S32.is_neg(U32{w})), L.pow2(31n)), Bits.low(31n, w)) == Laws.signed_rank(31n, w) : Nat}:
  rank_sign_at(31n, w, Int.S32.is_neg(U32{w}), sign32(w))

def zero_31() -> {Laws.signed_rank(31n, Word.zero(32n)) == L.pow2(31n) : Nat}:
  rank_zero(31n)

def ones_31() -> {1n+Laws.signed_rank(31n, M.Int.ones(32n)) == L.pow2(31n) : Nat}:
  rank_ones(31n)

def double_31() -> {Nat.add(L.pow2(31n), L.pow2(31n)) == L.pow2(32n) : Nat}:
  double_pow(31n)

def zero_rank() -> {Laws.signed_rank(31n, Word.zero(32n)) == Laws.i32_rank(Int.I32{0}) : Nat}:
  rank32(Word.zero(32n), 0, {==})

def ones_rank() -> {Laws.signed_rank(31n, M.Int.ones(32n)) == Laws.i32_rank(Int.I32{4294967295}) : Nat}:
  rank32(M.Int.ones(32n), 4294967295, {==})

def extended(+w: Word(32n)) -> {Nat.add(Word.to_nat(32n, w), Int.W64.scale(32n, Laws.i32_rank(Int.I32{Bool.pick(U32, Int.S32.is_neg(U32{w}), 4294967295, 0)}))) == Laws.i64_rank(Int.I64.from_i32(Int.I32{U32{w}})) : Nat}:
  {==}

def Laws.i64_from_i32_int(a):
  match a:
    case Int.I32{U32{+w}}:
      +l = Bits.low(31n, w)
      +c = Int.S32.is_neg(U32{w})
      +o = Laws.signed_rank(31n, M.Int.ones(32n))
      +z = Laws.signed_rank(31n, Word.zero(32n))
      +r = Bool.pick(Nat, c, o, z)
      +g = Laws.i32_rank(Int.I32{Bool.pick(U32, c, 4294967295, 0)})
      sum_at(Laws.i64_rank(Int.I64.from_i32(Int.I32{U32{w}})), Laws.i32_rank(Int.I32{U32{w}}),
        Nat.add(Nat.add(L.scale(c, L.pow2(31n)), l), Nat.mul(r, L.pow2(32n))), Nat.add(L.scale(Bool.not(c), L.pow2(31n)), l),
        L.pow2(31n), L.pow2(63n),
        rank64_at(Word.to_nat(32n, w), Laws.i64_rank(Int.I64.from_i32(Int.I32{U32{w}})), Int.W64.scale(32n, g), c, l, L.pow2(31n), L.pow2(32n), r, g,
          low_value(w), high_rank(c, o, z, 4294967295, 0, ones_rank(), zero_rank()), Mul.scale_mul(32n, g), extended(w)),
        Equal.trans(Nat, Nat.add(L.scale(Bool.not(c), L.pow2(31n)), l), Laws.signed_rank(31n, w), Laws.i32_rank(Int.I32{U32{w}}), low_rank(w), {==}),
        extend(c, l, L.pow2(31n), L.pow2(32n), L.pow2(63n), z, o, zero_31(), ones_31(), double_31(), Nar.split_eq(31n, 32n, 63n, {==})))
