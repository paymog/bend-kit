import Base
import ./int.bend as Int
import ./LAWS.bend as Laws
import ./narrow-proof.bend as Nar
import ./halves-proof.bend as H
import ./halves-laws-proof.bend as Halves
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Bit i of a word. A word has no bits past its width.
def get(n: Nat, i: Nat, w: Word(n)) -> Bool:
  match n i w:
    case 0n _ WNil{}:
      False{}
    case 1n+p 0n WCon{b, t}:
      b
    case 1n+p 1n+j WCon{b, t}:
      get(p, j, t)

def b2n_lt(b: Bool) -> N.lt(L.b2n(b), 2n):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def bit_sum(b: Bool, +v: Nat) -> {Nat.add(Nat.mul(v, 2n), L.b2n(b)) == L.bit(b, v) : Nat}:
  match b:
    case False{}:
      Equal.trans(Nat, Nat.add(Nat.mul(v, 2n), 0n), Nat.mul(v, 2n), Nat.double(v), N.add_zero(Nat.mul(v, 2n)),
        Equal.trans(Nat, Nat.mul(v, 2n), Nat.double(Nat.mul(v, 1n)), Nat.double(v), N.mul_double(v, 1n),
          Equal.cong(Nat, Nat, Nat.double, Nat.mul(v, 1n), v, N.mul_one(v))))
    case True{}:
      Equal.trans(Nat, Nat.add(Nat.mul(v, 2n), 1n), 1n+Nat.mul(v, 2n), 1n+Nat.double(v), N.add_comm(Nat.mul(v, 2n), 1n),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.mul(v, 2n), Nat.double(v),
          Equal.trans(Nat, Nat.mul(v, 2n), Nat.double(Nat.mul(v, 1n)), Nat.double(v), N.mul_double(v, 1n),
            Equal.cong(Nat, Nat, Nat.double, Nat.mul(v, 1n), v, N.mul_one(v)))))

def bit_half(+b: Bool, +v: Nat) -> {v == Nat.div(L.bit(b, v), 2n) : Nat}:
  L.div_unique(2n, v, L.b2n(b), L.bit(b, v), {==}, b2n_lt(b), bit_sum(b, v))

def bit_low(+b: Bool, +v: Nat) -> {L.b2n(b) == Nat.mod(L.bit(b, v), 2n) : Nat}:
  L.mod_unique(v, L.b2n(b), L.bit(b, v), 2n, b2n_lt(b), bit_sum(b, v))

def b2n_one(b: Bool) -> {Nat.is_eq(L.b2n(b), 1n) == b : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def zero_bit(i: Nat) -> {Laws.bit_at(i, 0n) == False{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      zero_bit(j)

def bit_get(n: Nat, +i: Nat, w: Word(n)) -> {Laws.bit_at(i, Word.to_nat(n, w)) == get(n, i, w) : Bool}:
  match n i w:
    case 0n _ WNil{}:
      zero_bit(i)
    case 1n+ +p 0n WCon{+b, +t}:
      +v = Word.to_nat(p, t)
      %L.to_nat_con(p, b, t) : {Nat.is_eq(Nat.mod(_, 2n), 1n) == b : Bool}
      %bit_low(b, v) : {Nat.is_eq(_, 1n) == b : Bool}
      b2n_one(b)
    case 1n+ +p 1n+ +j WCon{+b, +t}:
      +v = Word.to_nat(p, t)
      %L.to_nat_con(p, b, t) : {Laws.bit_at(j, Nat.div(_, 2n)) == get(p, j, t) : Bool}
      %bit_half(b, v) : {Laws.bit_at(j, _) == get(p, j, t) : Bool}
      bit_get(p, j, t)

def get_and(n: Nat, i: Nat, a: Word(n), b: Word(n)) ->
  {get(n, i, Word.and(n, a, b)) == Bool.and(get(n, i, a), get(n, i, b)) : Bool}:
  match n i a b:
    case 0n _ WNil{} WNil{}:
      {==}
    case 1n+p 0n WCon{x, t} WCon{y, u}:
      {==}
    case 1n+p 1n+j WCon{x, t} WCon{y, u}:
      get_and(p, j, t, u)

def get_or(n: Nat, i: Nat, a: Word(n), b: Word(n)) ->
  {get(n, i, Word.or(n, a, b)) == Bool.or(get(n, i, a), get(n, i, b)) : Bool}:
  match n i a b:
    case 0n _ WNil{} WNil{}:
      {==}
    case 1n+p 0n WCon{x, t} WCon{y, u}:
      {==}
    case 1n+p 1n+j WCon{x, t} WCon{y, u}:
      get_or(p, j, t, u)

def get_xor(n: Nat, i: Nat, a: Word(n), b: Word(n)) ->
  {get(n, i, Word.xor(n, a, b)) == Bool.xor(get(n, i, a), get(n, i, b)) : Bool}:
  match n i a b:
    case 0n _ WNil{} WNil{}:
      {==}
    case 1n+p 0n WCon{x, t} WCon{y, u}:
      {==}
    case 1n+p 1n+j WCon{x, t} WCon{y, u}:
      get_xor(p, j, t, u)

def word_bits(+n: Nat, +i: Nat, +a: Word(n), +b: Word(n)) ->
  Laws.bitwise(i, Word.to_nat(n, a), Word.to_nat(n, b),
    Word.to_nat(n, Word.and(n, a, b)), Word.to_nat(n, Word.or(n, a, b)), Word.to_nat(n, Word.xor(n, a, b))):
  %Equal.sym(Bool, Laws.bit_at(i, Word.to_nat(n, a)), get(n, i, a), bit_get(n, i, a)) :
    {Laws.bit_at(i, Word.to_nat(n, Word.and(n, a, b))) == Bool.and(_, Laws.bit_at(i, Word.to_nat(n, b))) : Bool} &
    {Laws.bit_at(i, Word.to_nat(n, Word.or(n, a, b))) == Bool.or(_, Laws.bit_at(i, Word.to_nat(n, b))) : Bool} &
    {Laws.bit_at(i, Word.to_nat(n, Word.xor(n, a, b))) == Bool.xor(_, Laws.bit_at(i, Word.to_nat(n, b))) : Bool}
  %Equal.sym(Bool, Laws.bit_at(i, Word.to_nat(n, b)), get(n, i, b), bit_get(n, i, b)) :
    {Laws.bit_at(i, Word.to_nat(n, Word.and(n, a, b))) == Bool.and(get(n, i, a), _) : Bool} &
    {Laws.bit_at(i, Word.to_nat(n, Word.or(n, a, b))) == Bool.or(get(n, i, a), _) : Bool} &
    {Laws.bit_at(i, Word.to_nat(n, Word.xor(n, a, b))) == Bool.xor(get(n, i, a), _) : Bool}
  (Equal.trans(Bool, Laws.bit_at(i, Word.to_nat(n, Word.and(n, a, b))), get(n, i, Word.and(n, a, b)),
      Bool.and(get(n, i, a), get(n, i, b)), bit_get(n, i, Word.and(n, a, b)), get_and(n, i, a, b)),
    (Equal.trans(Bool, Laws.bit_at(i, Word.to_nat(n, Word.or(n, a, b))), get(n, i, Word.or(n, a, b)),
        Bool.or(get(n, i, a), get(n, i, b)), bit_get(n, i, Word.or(n, a, b)), get_or(n, i, a, b)),
      Equal.trans(Bool, Laws.bit_at(i, Word.to_nat(n, Word.xor(n, a, b))), get(n, i, Word.xor(n, a, b)),
        Bool.xor(get(n, i, a), get(n, i, b)), bit_get(n, i, Word.xor(n, a, b)), get_xor(n, i, a, b))))

def move(+i: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +a1: Nat, +b1: Nat, +c1: Nat, +d1: Nat, +e1: Nat,
  ea: {a1 == a : Nat}, eb: {b1 == b : Nat}, ec: {c1 == c : Nat}, ed: {d1 == d : Nat}, ee: {e1 == e : Nat},
  h: Laws.bitwise(i, a1, b1, c1, d1, e1)) -> Laws.bitwise(i, a, b, c, d, e):
  %ea : Laws.bitwise(i, _, b, c, d, e)
  %eb : Laws.bitwise(i, a1, _, c, d, e)
  %ec : Laws.bitwise(i, a1, b1, _, d, e)
  %ed : Laws.bitwise(i, a1, b1, c1, _, e)
  %ee : Laws.bitwise(i, a1, b1, c1, d1, _)
  h

def Laws.u8_bits(a, b, i):
  match a b:
    case Int.U8{U32{+x}} Int.U8{U32{+y}}:
      word_bits(32n, i, x, y)

def Laws.u16_bits(a, b, i):
  match a b:
    case Int.U16{U32{+x}} Int.U16{U32{+y}}:
      word_bits(32n, i, x, y)

def Laws.i32_bits(a, b, i):
  match a b:
    case Int.I32{U32{+x}} Int.I32{U32{+y}}:
      word_bits(32n, i, x, y)

def w64_bits(+i: Nat, +x: Int.W64, +y: Int.W64) ->
  Laws.bitwise(i, Int.W64.to_nat(x), Int.W64.to_nat(y),
    Int.W64.to_nat(Int.W64.and(x, y)), Int.W64.to_nat(Int.W64.or(x, y)), Int.W64.to_nat(Int.W64.xor(x, y))):
  +a = H.word(x)
  +b = H.word(y)
  move(i, Int.W64.to_nat(x), Int.W64.to_nat(y),
    Int.W64.to_nat(Int.W64.and(x, y)), Int.W64.to_nat(Int.W64.or(x, y)), Int.W64.to_nat(Int.W64.xor(x, y)),
    Word.to_nat(64n, a), Word.to_nat(64n, b),
    Word.to_nat(64n, Word.and(64n, a, b)), Word.to_nat(64n, Word.or(64n, a, b)), Word.to_nat(64n, Word.xor(64n, a, b)),
    Halves.value(x), Halves.value(y),
    Halves.value_of(Int.W64.and(x, y), Word.and(64n, a, b), H.ref_and(x, y)),
    Halves.value_of(Int.W64.or(x, y), Word.or(64n, a, b), H.ref_or(x, y)),
    Halves.value_of(Int.W64.xor(x, y), Word.xor(64n, a, b), H.ref_xor(x, y)),
    word_bits(64n, i, a, b))

def Laws.u64_bits(a, b, i):
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      w64_bits(i, x, y)

def Laws.i64_bits(a, b, i):
  match a b:
    case Int.I64{+x} Int.I64{+y}:
      w64_bits(i, x, y)

# a and not a
# -----------

def xor_false(b: Bool) -> {b == Bool.xor(b, False{}) : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def flip(b: Bool, +u: Nat, +v: Nat) -> {1n+Nat.add(L.bit(Bool.xor(b, True{}), u), L.bit(b, v)) == Nat.double(1n+Nat.add(u, v)) : Nat}:
  match b:
    case False{}:
      Equal.cong(Nat, Nat, x => 2n+x, Nat.add(Nat.double(u), Nat.double(v)), Nat.double(Nat.add(u, v)), N.double_add_sym(u, v))
    case True{}:
      Equal.trans(Nat, 1n+Nat.add(Nat.double(u), 1n+Nat.double(v)), 2n+Nat.add(Nat.double(u), Nat.double(v)), Nat.double(1n+Nat.add(u, v)),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.double(u), 1n+Nat.double(v)), 1n+Nat.add(Nat.double(u), Nat.double(v)),
          N.add_succ(Nat.double(u), Nat.double(v))),
        Equal.cong(Nat, Nat, x => 2n+x, Nat.add(Nat.double(u), Nat.double(v)), Nat.double(Nat.add(u, v)), N.double_add_sym(u, v)))

def zero_of(v: Nat, h: N.lt(v, 1n)) -> {v == 0n : Nat}:
  match v:
    case 0n:
      {==}
    case 1n+w:
      Empty.absurd({1n+w == 0n : Nat}, N.lt_zero(w)(h))

def xor_none(n: Nat, w: Word(n)) -> {w == Word.xor(n, w, Nar.low_mask(n, 0n)) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{+b, +t}:
      %xor_false(b) : {WCon{b, t} == WCon{_, Word.xor(p, t, Nar.low_mask(p, 0n))} : Word(1n+p)}
      Equal.cong(Word(p), Word(1n+p), x => WCon{b, x}, t, Word.xor(p, t, Nar.low_mask(p, 0n)), xor_none(p, t))

def le_bit(b: Bool, +v: Nat) -> N.le(Nat.double(v), L.bit(b, v)):
  match b:
    case False{}:
      N.le_refl(Nat.double(v))
    case True{}:
      N.le_succ(Nat.double(v))

def half_lt(c: Bool, +b: Bool, +v: Nat, +m: Nat, +e: {Nat.is_lt(v, m) == c : Bool}, +h: N.lt(L.bit(b, v), Nat.double(m))) -> N.lt(v, m):
  match c:
    case True{}:
      e
    case False{}:
      Empty.absurd(N.lt(v, m), N.lt_irrefl(L.bit(b, v))(N.lt_of_lt_of_le(L.bit(b, v), Nat.double(m), L.bit(b, v), h,
        N.le_trans(Nat.double(m), Nat.double(v), L.bit(b, v), N.double_le_double(m, v, N.le_of_not_lt(v, m, e)), le_bit(b, v)))))

def xor_mask(+n: Nat, +k: Nat, w: Word(n), hk: N.le(k, n), +h: N.lt(Word.to_nat(n, w), L.pow2(k))) ->
  {1n+Nat.add(Word.to_nat(n, Word.xor(n, w, Nar.low_mask(n, k))), Word.to_nat(n, w)) == L.pow2(k) : Nat}:
  match n k w:
    case 0n 0n WNil{}:
      {==}
    case 0n 1n+ +j WNil{}:
      Empty.absurd({1n == L.pow2(1n+j) : Nat}, N.lt_zero(j)(N.lt_of_succ_le(j, 0n, hk)))
    case 1n+ +p 0n +x:
      +v = Word.to_nat(1n+p, x)
      %xor_none(1n+p, x) : {1n+Nat.add(Word.to_nat(1n+p, _), v) == 1n : Nat}
      %Equal.sym(Nat, v, 0n, zero_of(v, h)) : {1n+Nat.add(_, _) == 1n : Nat}
      {==}
    case 1n+ +p 1n+ +j WCon{+b, +t}:
      +m = Word.xor(p, t, Nar.low_mask(p, j))
      +v = Word.to_nat(p, t)
      %L.to_nat_con(p, Bool.xor(b, True{}), m) : {1n+Nat.add(_, Word.to_nat(1n+p, WCon{b, t})) == L.pow2(1n+j) : Nat}
      %L.to_nat_con(p, b, t) : {1n+Nat.add(L.bit(Bool.xor(b, True{}), Word.to_nat(p, m)), _) == L.pow2(1n+j) : Nat}
      Equal.trans(Nat, 1n+Nat.add(L.bit(Bool.xor(b, True{}), Word.to_nat(p, m)), L.bit(b, v)),
        Nat.double(1n+Nat.add(Word.to_nat(p, m), v)), Nat.double(L.pow2(j)), flip(b, Word.to_nat(p, m), v),
        Equal.cong(Nat, Nat, Nat.double, 1n+Nat.add(Word.to_nat(p, m), v), L.pow2(j),
          xor_mask(p, j, t, N.le_of_succ_le_succ(j, p, hk),
            half_lt(Nat.is_lt(v, L.pow2(j)), b, v, L.pow2(j), {==},
              (%Equal.sym(Nat, L.bit(b, v), Word.to_nat(1n+p, WCon{b, t}), L.to_nat_con(p, b, t)) : N.lt(_, Nat.double(L.pow2(j)))
                h)))))

def narrow_not(x: U32, +k: Nat, +hk: N.le(k, 32n), v: {U32.is_le(x, Nar.mask(k)) == True{} : Bool}) ->
  {1n+Nat.add(U32.to_nat(U32.xor(x, Nar.mask(k))), U32.to_nat(x)) == L.pow2(k) : Nat}:
  match x:
    case U32{+w}:
      xor_mask(32n, k, w, hk, Nar.valid_lt(U32{w}, k, hk, v))

def sum_to(+x: Nat, +y: Nat, +a: Nat, +b: Nat, +m: Nat, ex: {a == x : Nat}, ey: {b == y : Nat}, h: {1n+Nat.add(a, b) == m : Nat}) ->
  {1n+Nat.add(x, y) == m : Nat}:
  %ex : {1n+Nat.add(_, y) == m : Nat}
  %ey : {1n+Nat.add(a, _) == m : Nat}
  h

def Laws.u8_not_nat(a, va):
  match a:
    case Int.U8{+x}:
      sum_to(Int.U8.to_nat(Int.U8.not(Int.U8{x})), Int.U8.to_nat(Int.U8{x}), U32.to_nat(U32.xor(x, Nar.mask(8n))), U32.to_nat(x),
        L.pow2(8n), {==}, {==}, narrow_not(x, 8n, {==}, va))

def Laws.u16_not_nat(a, va):
  match a:
    case Int.U16{+x}:
      sum_to(Int.U16.to_nat(Int.U16.not(Int.U16{x})), Int.U16.to_nat(Int.U16{x}), U32.to_nat(U32.xor(x, Nar.mask(16n))), U32.to_nat(x),
        L.pow2(16n), {==}, {==}, narrow_not(x, 16n, {==}, va))

def Laws.i32_not_nat(a):
  match a:
    case Int.I32{U32{+w}}:
      sum_to(Laws.i32_residue(Int.I32.not(Int.I32{U32{w}})), Laws.i32_residue(Int.I32{U32{w}}), Word.to_nat(32n, Word.not(32n, w)),
        Word.to_nat(32n, w), L.pow2(32n), {==}, {==}, L.word_not_nat(32n, w))

def Laws.u64_not_nat(a):
  match a:
    case Int.U64{+x}:
      +w = H.word(x)
      sum_to(Int.U64.to_nat(Int.U64.not(Int.U64{x})), Int.U64.to_nat(Int.U64{x}), Word.to_nat(64n, Word.not(64n, w)), Word.to_nat(64n, w),
        L.pow2(64n), Halves.value_of(Int.W64.not(x), Word.not(64n, w), H.ref_not(x)), Halves.value(x), L.word_not_nat(64n, w))

def Laws.i64_not_nat(a):
  match a:
    case Int.I64{+x}:
      +w = H.word(x)
      sum_to(Laws.i64_residue(Int.I64.not(Int.I64{x})), Laws.i64_residue(Int.I64{x}), Word.to_nat(64n, Word.not(64n, w)), Word.to_nat(64n, w),
        L.pow2(64n), Halves.value_of(Int.W64.not(x), Word.not(64n, w), H.ref_not(x)), Halves.value(x), L.word_not_nat(64n, w))
