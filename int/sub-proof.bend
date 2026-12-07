import Base
import ./int.bend as Int
import ./LAWS.bend as Laws
import ../lemmas/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Interpret the same underflow test as Nat order. In range, only the exact
# difference is returned; below zero, the two operations return None and 0.
def sub_model(low: Bool, +a: Nat, +b: Nat, +r: Nat,
  flag: {low == Nat.is_lt(a, b) : Bool},
  exact: MNat.le(b, a) -> {r == Nat.sub(a, b) : Nat}) ->
  {Laws.checked_sub_result(low, r) == Laws.checked_sub_result(low, Nat.sub(a, b)) : Maybe<&2, Nat>} &
  {Bool.pick(Nat, low, 0n, r) == Nat.sub(a, b) : Nat}:
  match low:
    case False{}:
      +e = exact(MNat.le_of_not_lt(a, b, Equal.sym(Bool, False{}, Nat.is_lt(a, b), flag)))
      (Equal.cong(Nat, Maybe<&2, Nat>, n => Some{n}, r, Nat.sub(a, b), e), e)
    case True{}:
      ({==}, Equal.sym(Nat, Nat.sub(a, b), 0n,
        MNat.sub_eq_zero_of_le(a, b, MNat.le_of_lt(a, b, Equal.sym(Bool, True{}, Nat.is_lt(a, b), flag)))))

def u8_arms(f: Bool, +x: U32, +y: U32) ->
  {Laws.checked_nat(Int.U8, Int.U8.to_nat, Int.U8.some(Int.Nar.opt(f, U32.sub(x, y)))) ==
    Laws.checked_sub_result(f, U32.to_nat(U32.sub(x, y))) : Maybe<&2, Nat>} &
  {U32.to_nat(Int.Nar.sat_sub(f, x, y)) == Bool.pick(Nat, f, 0n, U32.to_nat(U32.sub(x, y))) : Nat}:
  match f:
    case False{}:
      ({==}, {==})
    case True{}:
      ({==}, {==})

def u16_arms(f: Bool, +x: U32, +y: U32) ->
  {Laws.checked_nat(Int.U16, Int.U16.to_nat, Int.U16.some(Int.Nar.opt(f, U32.sub(x, y)))) ==
    Laws.checked_sub_result(f, U32.to_nat(U32.sub(x, y))) : Maybe<&2, Nat>} &
  {U32.to_nat(Int.Nar.sat_sub(f, x, y)) == Bool.pick(Nat, f, 0n, U32.to_nat(U32.sub(x, y))) : Nat}:
  match f:
    case False{}:
      ({==}, {==})
    case True{}:
      ({==}, {==})

def word_arms(f: Bool, +w: Word(64n)) ->
  {Laws.checked_nat(Int.U64, Int.U64.to_nat, Int.U64.some(Int.Int.checked(64n, (f, w)))) ==
    Laws.checked_sub_result(f, Word.to_nat(64n, w)) : Maybe<&2, Nat>} &
  {Word.to_nat(64n, Int.Int.saturate(64n, False{}, True{}, (f, w))) ==
    Bool.pick(Nat, f, 0n, Word.to_nat(64n, w)) : Nat}:
  match f:
    case False{}:
      ({==}, {==})
    case True{}:
      ({==}, {==})

def sub_join(+f: Bool, +a: Nat, +b: Nat, +r: Nat, +c: Maybe<&2, Nat>, +s: Nat,
  +ef: {f == Nat.is_lt(a, b) : Bool},
  arms: {c == Laws.checked_sub_result(f, r) : Maybe<&2, Nat>} & {s == Bool.pick(Nat, f, 0n, r) : Nat},
  model: {Laws.checked_sub_result(f, r) == Laws.checked_sub_result(f, Nat.sub(a, b)) : Maybe<&2, Nat>} &
    {Bool.pick(Nat, f, 0n, r) == Nat.sub(a, b) : Nat}) ->
  {c == Laws.checked_sub_result(Nat.is_lt(a, b), Nat.sub(a, b)) : Maybe<&2, Nat>} &
  {s == Nat.sub(a, b) : Nat}:
  (ec, es) = arms
  (hc, hs) = model
  (
    (%Equal.sym(Maybe<&2, Nat>, c, Laws.checked_sub_result(f, r), ec) :
      {_ == Laws.checked_sub_result(Nat.is_lt(a, b), Nat.sub(a, b)) : Maybe<&2, Nat>}
    %ef : {Laws.checked_sub_result(f, r) == Laws.checked_sub_result(_, Nat.sub(a, b)) : Maybe<&2, Nat>}
    hc),
    (%Equal.sym(Nat, s, Bool.pick(Nat, f, 0n, r), es) : {_ == Nat.sub(a, b) : Nat}
    hs)
  )

def Laws.u8_sub_nat(a, b):
  match a b:
    case Int.U8{+x} Int.U8{+y}:
      +f = U32.is_lt(x, y)
      +r = U32.to_nat(U32.sub(x, y))
      +nx = U32.to_nat(x)
      +ny = U32.to_nat(y)
      +ef = Lemmas.u32_is_lt_nat(x, y)
      sub_join(f, nx, ny, r,
        Laws.checked_nat(Int.U8, Int.U8.to_nat, Int.U8.checked_sub(Int.U8{x}, Int.U8{y})),
        Int.U8.to_nat(Int.U8.saturating_sub(Int.U8{x}, Int.U8{y})), ef, u8_arms(f, x, y),
        sub_model(f, nx, ny, r, ef, h => Lemmas.u32_sub_nat(x, y, h)))

def Laws.u16_sub_nat(a, b):
  match a b:
    case Int.U16{+x} Int.U16{+y}:
      +f = U32.is_lt(x, y)
      +r = U32.to_nat(U32.sub(x, y))
      +nx = U32.to_nat(x)
      +ny = U32.to_nat(y)
      +ef = Lemmas.u32_is_lt_nat(x, y)
      sub_join(f, nx, ny, r,
        Laws.checked_nat(Int.U16, Int.U16.to_nat, Int.U16.checked_sub(Int.U16{x}, Int.U16{y})),
        Int.U16.to_nat(Int.U16.saturating_sub(Int.U16{x}, Int.U16{y})), ef, u16_arms(f, x, y),
        sub_model(f, nx, ny, r, ef, h => Lemmas.u32_sub_nat(x, y, h)))

def Laws.u64_sub_nat(a, b):
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      +f = Cmp.is_lt(Word.cmp(64n, x, y))
      +r = Word.sub(64n, x, y)
      +nx = Word.to_nat(64n, x)
      +ny = Word.to_nat(64n, y)
      +nr = Word.to_nat(64n, r)
      +ef = Equal.cong(Cmp, Bool, Cmp.is_lt, Word.cmp(64n, x, y),
        Nat.cmp(nx, ny), Lemmas.word_cmp_nat(64n, x, y))
      sub_join(f, nx, ny, nr,
        Laws.checked_nat(Int.U64, Int.U64.to_nat, Int.U64.checked_sub(Int.U64{x}, Int.U64{y})),
        Int.U64.to_nat(Int.U64.saturating_sub(Int.U64{x}, Int.U64{y})), ef, word_arms(f, r),
        sub_model(f, nx, ny, nr, ef, h => Lemmas.word_sub_nat(64n, x, y, h)))

def borrow_case(low: Bool, +a: Nat, +b: Nat, +m: Nat, +r: Nat,
  +flag: {low == Nat.is_lt(a, b) : Bool},
  fit: MNat.le(b, a) -> {r == Nat.sub(a, b) : Nat},
  wrap: MNat.lt(a, b) -> {r == Nat.sub(Nat.add(a, m), b) : Nat}) ->
  {r == Laws.wrap_sub(a, b, m) : Nat}:
  match low:
    case False{}:
      %flag : {r == Bool.pick(Nat, _, Nat.sub(Nat.add(a, m), b), Nat.sub(a, b)) : Nat}
      fit(MNat.le_of_not_lt(a, b, Equal.sym(Bool, False{}, Nat.is_lt(a, b), flag)))
    case True{}:
      %flag : {r == Bool.pick(Nat, _, Nat.sub(Nat.add(a, m), b), Nat.sub(a, b)) : Nat}
      wrap(Equal.sym(Bool, True{}, Nat.is_lt(a, b), flag))

def word_sub_residue(+n: Nat, +a: Word(n), +b: Word(n)) ->
  {Word.to_nat(n, Word.sub(n, a, b)) ==
    Laws.wrap_sub(Word.to_nat(n, a), Word.to_nat(n, b), Lemmas.pow2(n)) : Nat}:
  +x = Word.to_nat(n, a)
  +y = Word.to_nat(n, b)
  borrow_case(Nat.is_lt(x, y), x, y, Lemmas.pow2(n), Word.to_nat(n, Word.sub(n, a, b)),
    {==}, h => Lemmas.word_sub_nat(n, a, b, h), h => Lemmas.word_sub_wrap(n, a, b, h))

def u32_sub_residue(+a: U32, +b: U32) ->
  {U32.to_nat(U32.sub(a, b)) == Laws.wrap_sub(U32.to_nat(a), U32.to_nat(b), Lemmas.pow2(32n)) : Nat}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  borrow_case(Nat.is_lt(x, y), x, y, Lemmas.pow2(32n), U32.to_nat(U32.sub(a, b)),
    {==}, h => Lemmas.u32_sub_nat(a, b, h), h => Lemmas.u32_sub_wrap(a, b, h))

def transport_sub(+x: Nat, +y: Nat, +z: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat,
  ex: {x == a : Nat}, ey: {y == b : Nat}, ez: {z == c : Nat},
  h: {c == Laws.wrap_sub(a, b, m) : Nat}) -> {z == Laws.wrap_sub(x, y, m) : Nat}:
  %Equal.sym(Nat, x, a, ex) : {z == Laws.wrap_sub(_, y, m) : Nat}
  %Equal.sym(Nat, y, b, ey) : {z == Laws.wrap_sub(a, _, m) : Nat}
  %Equal.sym(Nat, z, c, ez) : {_ == Laws.wrap_sub(a, b, m) : Nat}
  h

def Laws.u64_sub_residue(a, b):
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      transport_sub(Int.U64.to_nat(Int.U64{x}), Int.U64.to_nat(Int.U64{y}),
        Int.U64.to_nat(Int.U64.sub(Int.U64{x}, Int.U64{y})),
        Word.to_nat(64n, x), Word.to_nat(64n, y), Word.to_nat(64n, Word.sub(64n, x, y)),
        Lemmas.pow2(64n), {==}, {==}, {==}, word_sub_residue(64n, x, y))

def Laws.i32_sub_residue(a, b):
  match a b:
    case Int.I32{+x} Int.I32{+y}:
      transport_sub(Laws.i32_residue(Int.I32{x}), Laws.i32_residue(Int.I32{y}),
        Laws.i32_residue(Int.I32.sub(Int.I32{x}, Int.I32{y})),
        U32.to_nat(x), U32.to_nat(y), U32.to_nat(U32.sub(x, y)),
        Lemmas.pow2(32n), {==}, {==}, {==}, u32_sub_residue(x, y))

def Laws.i64_sub_residue(a, b):
  match a b:
    case Int.I64{+x} Int.I64{+y}:
      transport_sub(Laws.i64_residue(Int.I64{x}), Laws.i64_residue(Int.I64{y}),
        Laws.i64_residue(Int.I64.sub(Int.I64{x}, Int.I64{y})),
        Word.to_nat(64n, x), Word.to_nat(64n, y), Word.to_nat(64n, Word.sub(64n, x, y)),
        Lemmas.pow2(64n), {==}, {==}, {==}, word_sub_residue(64n, x, y))
