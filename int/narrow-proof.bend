import Base
import ./int.bend as Int
import ./LAWS.bend as Laws
import ./sub-proof.bend as Sub
import ./div-proof.bend as Div
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/u32.bend as MU32

def and_head(c: Cmp, a: Bool, b: Bool, h: {Cmp.is_le(c) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp.fin(Bool.and(a, b), b, c)) == True{} : Bool}:
  match c a b:
    case LT{} _ _:
      {==}
    case EQ{} False{} False{}:
      {==}
    case EQ{} False{} True{}:
      {==}
    case EQ{} True{} False{}:
      {==}
    case EQ{} True{} True{}:
      {==}
    case GT{} _ _:
      h

def and_bound(+n: Nat, a: Word(n), +b: Word(n)) ->
  {Cmp.is_le(Word.cmp(n, Word.and(n, a, b), b)) == True{} : Bool}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+ +p WCon{+a0, +at} WCon{+b0, +bt}:
      and_head(Word.cmp(p, Word.and(p, at, bt), bt), a0, b0, and_bound(p, at, bt))

def u32_mask_bound(v: U32, m: U32) -> {U32.is_le(U32.and(v, m), m) == True{} : Bool}:
  match v m:
    case U32{a} U32{b}:
      and_bound(32n, a, b)

def Laws.u8_wrap_closed(a, b):
  match a b:
    case Int.U8{+x} Int.U8{+y}:
      (u32_mask_bound(U32.add(x, y), 255), (u32_mask_bound(U32.sub(x, y), 255), u32_mask_bound(U32.mul(x, y), 255)))

def Laws.u16_wrap_closed(a, b):
  match a b:
    case Int.U16{+x} Int.U16{+y}:
      (u32_mask_bound(U32.add(x, y), 65535), (u32_mask_bound(U32.sub(x, y), 65535), u32_mask_bound(U32.mul(x, y), 65535)))

# The word whose low k bits are set: 2^k - 1, the U8 and U16 MAX and mask.
def low_mask(n: Nat, k: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match k:
        case 0n:
          WCon{False{}, low_mask(p, 0n)}
        case 1n+j:
          WCon{True{}, low_mask(p, j)}

def mask(k: Nat) -> U32:
  U32{low_mask(32n, k)}

def pow2_pos(k: Nat) -> N.lt(0n, L.pow2(k)):
  match k:
    case 0n:
      {==}
    case 1n+ +j:
      N.double_lt_double(0n, L.pow2(j), pow2_pos(j))

def pow2_add(a: Nat, +b: Nat) -> {L.pow2(Nat.add(a, b)) == Nat.mul(L.pow2(a), L.pow2(b)) : Nat}:
  match a:
    case 0n:
      N.one_mul_sym(L.pow2(b))
    case 1n+ +c:
      Equal.trans(Nat, Nat.double(L.pow2(Nat.add(c, b))), Nat.double(Nat.mul(L.pow2(c), L.pow2(b))),
        Nat.mul(Nat.double(L.pow2(c)), L.pow2(b)),
        Equal.cong(Nat, Nat, Nat.double, L.pow2(Nat.add(c, b)), Nat.mul(L.pow2(c), L.pow2(b)), pow2_add(c, b)),
        N.double_mul(L.pow2(c), L.pow2(b)))

def pow2_mono(+a: Nat, d: Nat) -> N.le(L.pow2(a), L.pow2(Nat.add(d, a))):
  match d:
    case 0n:
      N.le_refl(L.pow2(a))
    case 1n+ +e:
      N.le_trans(L.pow2(a), L.pow2(Nat.add(e, a)), Nat.double(L.pow2(Nat.add(e, a))),
        pow2_mono(a, e), N.le_double(L.pow2(Nat.add(e, a))))

def mask_value(+n: Nat, +k: Nat, h: N.le(k, n)) ->
  {1n+Word.to_nat(n, low_mask(n, k)) == L.pow2(k) : Nat}:
  match n k:
    case 0n 0n:
      {==}
    case 0n 1n+ +j:
      Empty.absurd({1n == L.pow2(1n+j) : Nat}, N.lt_zero(j)(N.lt_of_succ_le(j, 0n, h)))
    case 1n+ +p 0n:
      +t = Word.to_nat(p, low_mask(p, 0n))
      %Equal.sym(Nat, t, 0n, N.succ_inj(t, 0n, mask_value(p, 0n, N.zero_le(p)))) :
        {1n+Nat.double(_) == 1n : Nat}
      {==}
    case 1n+ +p 1n+ +j:
      Equal.cong(Nat, Nat, Nat.double, 1n+Word.to_nat(p, low_mask(p, j)), L.pow2(j),
        mask_value(p, j, N.le_of_succ_le_succ(j, p, h)))

def mod_lt_pos(+t: Nat, p: Nat, pos: N.lt(0n, p)) -> N.lt(Nat.mod(t, p), p):
  match p:
    case 0n:
      Empty.absurd(N.lt(Nat.mod(t, 0n), 0n), N.lt_irrefl(0n)(pos))
    case 1n+q:
      N.mod_lt(t, q)

# Appending a low bit doubles the modulus of a residue.
def bit_mod(+b: Bool, +t: Nat, +p: Nat, pos: N.lt(0n, p)) ->
  {L.bit(b, Nat.mod(t, p)) == Nat.mod(L.bit(b, t), Nat.double(p)) : Nat}:
  +q = Nat.div(t, p)
  +r = Nat.mod(t, p)
  L.mod_unique(q, L.bit(b, r), L.bit(b, t), Nat.double(p), L.bit_lt_double(b, r, p, mod_lt_pos(t, p, pos)),
    Equal.trans(Nat, Nat.add(Nat.mul(q, Nat.double(p)), L.bit(b, r)),
      L.bit(b, Nat.add(Nat.mul(q, p), r)), L.bit(b, t),
      (%N.mul_double_sym(q, p) : {Nat.add(_, L.bit(b, r)) == L.bit(b, Nat.add(Nat.mul(q, p), r)) : Nat}
        L.double_add_bit(b, Nat.mul(q, p), r)),
      Equal.cong(Nat, Nat, v => L.bit(b, v), Nat.add(Nat.mul(q, p), r), t,
        (%N.mul_comm(p, q) : {Nat.add(_, r) == t : Nat}
          N.div_add_mod(t, p)))))

def false_and(b: Bool) -> {False{} == Bool.and(b, False{}) : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def true_and(b: Bool) -> {b == Bool.and(b, True{}) : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# Masking with the low k bits leaves the value mod 2^k.
def mask_mod(+n: Nat, +w: Word(n), +k: Nat) ->
  {Word.to_nat(n, Word.and(n, w, low_mask(n, k))) == Nat.mod(Word.to_nat(n, w), L.pow2(k)) : Nat}:
  match n w k:
    case 0n WNil{} _:
      N.zero_mod_sym(L.pow2(k))
    case 1n+ +p WCon{+b, +t} 0n:
      +inner = Word.to_nat(p, Word.and(p, t, low_mask(p, 0n)))
      %false_and(b) : {Word.to_nat(1n+p, WCon{_, Word.and(p, t, low_mask(p, 0n))}) ==
        Nat.mod(Word.to_nat(1n+p, WCon{b, t}), 1n) : Nat}
      %N.mod_one_sym(Word.to_nat(1n+p, WCon{b, t})) : {Nat.double(inner) == _ : Nat}
      %Equal.sym(Nat, inner, 0n,
        Equal.trans(Nat, inner, Nat.mod(Word.to_nat(p, t), 1n), 0n, mask_mod(p, t, 0n), N.mod_one(Word.to_nat(p, t)))) :
        {Nat.double(_) == 0n : Nat}
      {==}
    case 1n+ +p WCon{+b, +t} 1n+ +j:
      +inner = Word.and(p, t, low_mask(p, j))
      %true_and(b) : {Word.to_nat(1n+p, WCon{_, inner}) ==
        Nat.mod(Word.to_nat(1n+p, WCon{b, t}), L.pow2(1n+j)) : Nat}
      %L.to_nat_con(p, b, inner) : {_ == Nat.mod(Word.to_nat(1n+p, WCon{b, t}), L.pow2(1n+j)) : Nat}
      %L.to_nat_con(p, b, t) : {L.bit(b, Word.to_nat(p, inner)) == Nat.mod(_, L.pow2(1n+j)) : Nat}
      %Equal.sym(Nat, Word.to_nat(p, inner), Nat.mod(Word.to_nat(p, t), L.pow2(j)), mask_mod(p, t, j)) :
        {L.bit(b, _) == Nat.mod(L.bit(b, Word.to_nat(p, t)), L.pow2(1n+j)) : Nat}
      bit_mod(b, Word.to_nat(p, t), L.pow2(j), pow2_pos(j))

def u32_mask_mod(v: U32, +k: Nat) ->
  {U32.to_nat(U32.and(v, mask(k))) == Nat.mod(U32.to_nat(v), L.pow2(k)) : Nat}:
  match v:
    case U32{+w}:
      mask_mod(32n, w, k)

# A valid payload is at most the mask, so below 2^k.
def valid_le(+x: U32, +k: Nat, v: {U32.is_le(x, mask(k)) == True{} : Bool}) ->
  N.le(U32.to_nat(x), Word.to_nat(32n, low_mask(32n, k))):
  Equal.trans(Bool, Nat.is_le(U32.to_nat(x), Word.to_nat(32n, low_mask(32n, k))), U32.is_le(x, mask(k)), True{},
    Equal.sym(Bool, U32.is_le(x, mask(k)), Nat.is_le(U32.to_nat(x), Word.to_nat(32n, low_mask(32n, k))),
      L.u32_is_le_nat(x, mask(k))), v)

def valid_lt(+x: U32, +k: Nat, hk: N.le(k, 32n), v: {U32.is_le(x, mask(k)) == True{} : Bool}) ->
  N.lt(U32.to_nat(x), L.pow2(k)):
  +m = Word.to_nat(32n, low_mask(32n, k))
  %mask_value(32n, k, hk) : N.lt(U32.to_nat(x), _)
  N.lt_succ_of_le(U32.to_nat(x), m, valid_le(x, k, v))

def le_valid(+x: U32, +k: Nat, h: N.le(U32.to_nat(x), Word.to_nat(32n, low_mask(32n, k)))) ->
  {U32.is_le(x, mask(k)) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(x, mask(k)), Nat.is_le(U32.to_nat(x), Word.to_nat(32n, low_mask(32n, k))), True{},
    L.u32_is_le_nat(x, mask(k)), h)

def gt_mask(+s: U32, +k: Nat, hk: N.le(k, 32n)) ->
  {U32.is_gt(s, mask(k)) == Bool.not(Nat.is_lt(U32.to_nat(s), L.pow2(k))) : Bool}:
  +sn = U32.to_nat(s)
  +m = Word.to_nat(32n, low_mask(32n, k))
  %mask_value(32n, k, hk) : {U32.is_gt(s, mask(k)) == Bool.not(Nat.is_lt(sn, _)) : Bool}
  %N.not_is_lt_sym(sn, 1n+m) : {U32.is_gt(s, mask(k)) == _ : Bool}
  %N.is_lt_eq_succ_le(m, sn) : {U32.is_gt(s, mask(k)) == _ : Bool}
  Equal.trans(Bool, U32.is_gt(s, mask(k)), Nat.is_gt(sn, m), Nat.is_lt(m, sn),
    MU32.u32_is_gt_to_nat(s, mask(k)), N.is_gt_eq_is_lt(sn, m))

# An exact U32 result e lands in all three modes as the width's laws require.
def narrow_finish(+k: Nat, +s: U32, +e: Nat, +hk: N.le(k, 32n), hs: {U32.to_nat(s) == e : Nat}) ->
  Laws.narrow_ops(e, L.pow2(k), U32.to_nat(U32.and(s, mask(k))),
    Laws.checked_result(U32.is_gt(s, mask(k)), U32.to_nat(s)), U32.to_nat(U32.min(s, mask(k)))):
  +sn = U32.to_nat(s)
  +m = Word.to_nat(32n, low_mask(32n, k))
  +p = L.pow2(k)
  %hs : Laws.narrow_ops(_, p, U32.to_nat(U32.and(s, mask(k))),
    Laws.checked_result(U32.is_gt(s, mask(k)), sn), U32.to_nat(U32.min(s, mask(k))))
  (u32_mask_mod(s, k),
    (Equal.cong(Bool, Maybe<&2, Nat>, f => Laws.checked_result(f, sn), U32.is_gt(s, mask(k)),
      Bool.not(Nat.is_lt(sn, p)), gt_mask(s, k, hk)),
    (%mask_value(32n, k, hk) : {U32.to_nat(U32.min(s, mask(k))) == Nat.min(sn, Nat.sub(_, 1n)) : Nat}
      %N.sub_zero_sym(m) : {U32.to_nat(U32.min(s, mask(k))) == Nat.min(sn, _) : Nat}
      MU32.u32_min_to_nat(s, mask(k)))))

def add_ops(+k: Nat, +x: U32, +y: U32, hk: N.le(k, 32n),
  vx: N.lt(U32.to_nat(x), L.pow2(k)), vy: N.lt(U32.to_nat(y), L.pow2(k)),
  room: N.le(Nat.double(L.pow2(k)), L.pow2(32n))) ->
  Laws.narrow_ops(Nat.add(U32.to_nat(x), U32.to_nat(y)), L.pow2(k), U32.to_nat(U32.and(U32.add(x, y), mask(k))),
    Laws.checked_result(U32.is_gt(U32.add(x, y), mask(k)), U32.to_nat(U32.add(x, y))),
    U32.to_nat(U32.min(U32.add(x, y), mask(k)))):
  +p = L.pow2(k)
  +e = Nat.add(U32.to_nat(x), U32.to_nat(y))
  narrow_finish(k, U32.add(x, y), e, hk,
    L.u32_add_nat(x, y, N.lt_of_lt_of_le(e, Nat.double(p), L.pow2(32n),
      (%N.double_eq_add_sym(p) : N.lt(e, _)
        N.add_lt_add(U32.to_nat(x), U32.to_nat(y), p, p, vx, vy)), room)))

def mul_ops(+k: Nat, +x: U32, +y: U32, hk: N.le(k, 32n),
  vx: N.lt(U32.to_nat(x), L.pow2(k)), vy: N.lt(U32.to_nat(y), L.pow2(k)),
  room: N.le(Nat.mul(L.pow2(k), L.pow2(k)), L.pow2(32n))) ->
  Laws.narrow_ops(Nat.mul(U32.to_nat(x), U32.to_nat(y)), L.pow2(k), U32.to_nat(U32.and(U32.mul(x, y), mask(k))),
    Laws.checked_result(U32.is_gt(U32.mul(x, y), mask(k)), U32.to_nat(U32.mul(x, y))),
    U32.to_nat(U32.min(U32.mul(x, y), mask(k)))):
  +p = L.pow2(k)
  +e = Nat.mul(U32.to_nat(x), U32.to_nat(y))
  narrow_finish(k, U32.mul(x, y), e, hk,
    L.u32_mul_nat(x, y, N.lt_of_lt_of_le(e, Nat.mul(p, p), L.pow2(32n),
      N.mul_lt_mul_of_lt_of_lt(U32.to_nat(x), U32.to_nat(y), p, p, vx, vy), room)))

def u8_checked(f: Bool, +s: U32) ->
  {Laws.checked_result(f, U32.to_nat(s)) == Laws.checked_nat(Int.U8, Int.U8.to_nat, Int.U8.some(Int.Nar.opt(f, s))) :
    Maybe<&2, Nat>}:
  match f:
    case True{}:
      {==}
    case False{}:
      {==}

def u16_checked(f: Bool, +s: U32) ->
  {Laws.checked_result(f, U32.to_nat(s)) == Laws.checked_nat(Int.U16, Int.U16.to_nat, Int.U16.some(Int.Nar.opt(f, s))) :
    Maybe<&2, Nat>}:
  match f:
    case True{}:
      {==}
    case False{}:
      {==}

# The bounds below mention 2^32 only through n, so the checker never unfolds it
# (bendlang/bend#1071, #1488): callers pass n = 32n with e checked by {==}.
def room_le(+k: Nat, +d: Nat, +n: Nat, e: {Nat.add(d, 1n+k) == n : Nat}) ->
  N.le(Nat.double(L.pow2(k)), L.pow2(n)):
  %e : N.le(Nat.double(L.pow2(k)), L.pow2(_))
  pow2_mono(1n+k, d)

def square_le(+k: Nat, +d: Nat, +n: Nat, e: {Nat.add(d, Nat.add(k, k)) == n : Nat}) ->
  N.le(Nat.mul(L.pow2(k), L.pow2(k)), L.pow2(n)):
  %pow2_add(k, k) : N.le(_, L.pow2(n))
  %e : N.le(L.pow2(Nat.add(k, k)), L.pow2(_))
  pow2_mono(Nat.add(k, k), d)

def split_eq(+k: Nat, +j: Nat, +n: Nat, e: {Nat.add(k, j) == n : Nat}) ->
  {Nat.mul(L.pow2(k), L.pow2(j)) == L.pow2(n) : Nat}:
  %e : {Nat.mul(L.pow2(k), L.pow2(j)) == L.pow2(_) : Nat}
  Equal.sym(Nat, L.pow2(Nat.add(k, j)), Nat.mul(L.pow2(k), L.pow2(j)), pow2_add(k, j))

def u8_room() -> N.le(Nat.double(L.pow2(8n)), L.pow2(32n)):
  room_le(8n, 23n, 32n, {==})

def u16_room() -> N.le(Nat.double(L.pow2(16n)), L.pow2(32n)):
  room_le(16n, 15n, 32n, {==})

def u8_square() -> N.le(Nat.mul(L.pow2(8n), L.pow2(8n)), L.pow2(32n)):
  square_le(8n, 16n, 32n, {==})

def u16_square() -> N.le(Nat.mul(L.pow2(16n), L.pow2(16n)), L.pow2(32n)):
  square_le(16n, 0n, 32n, {==})

# Restate narrow_ops through the wrapper conversions, each checked on its own,
# so the checker never compares terms holding a large 2^k (#1488).
def narrow_move(+e1: Nat, +e2: Nat, +limit: Nat, +w1: Nat, +w2: Nat,
  +c1: Maybe<&2, Nat>, +c2: Maybe<&2, Nat>, +s1: Nat, +s2: Nat,
  ee: {e2 == e1 : Nat}, ew: {w2 == w1 : Nat}, ec: {c2 == c1 : Maybe<&2, Nat>}, es: {s2 == s1 : Nat},
  h: Laws.narrow_ops(e2, limit, w2, c2, s2)) -> Laws.narrow_ops(e1, limit, w1, c1, s1):
  %ee : Laws.narrow_ops(_, limit, w1, c1, s1)
  %ew : Laws.narrow_ops(e2, limit, _, c1, s1)
  %ec : Laws.narrow_ops(e2, limit, w2, _, s1)
  %es : Laws.narrow_ops(e2, limit, w2, c2, _)
  h

def Laws.u8_add_nat(a, b, va, vb):
  match a b:
    case Int.U8{+x} Int.U8{+y}:
      +s = U32.add(x, y)
      narrow_move(Nat.add(Int.U8.to_nat(Int.U8{x}), Int.U8.to_nat(Int.U8{y})), Nat.add(U32.to_nat(x), U32.to_nat(y)),
        L.pow2(8n), Int.U8.to_nat(Int.U8.add(Int.U8{x}, Int.U8{y})), U32.to_nat(U32.and(s, mask(8n))),
        Laws.checked_nat(Int.U8, Int.U8.to_nat, Int.U8.checked_add(Int.U8{x}, Int.U8{y})),
        Laws.checked_result(U32.is_gt(s, mask(8n)), U32.to_nat(s)),
        Int.U8.to_nat(Int.U8.saturating_add(Int.U8{x}, Int.U8{y})), U32.to_nat(U32.min(s, mask(8n))),
        {==}, {==}, u8_checked(U32.is_gt(s, mask(8n)), s), {==},
        add_ops(8n, x, y, {==}, valid_lt(x, 8n, {==}, va), valid_lt(y, 8n, {==}, vb), u8_room()))

def Laws.u8_mul_nat(a, b, va, vb):
  match a b:
    case Int.U8{+x} Int.U8{+y}:
      +s = U32.mul(x, y)
      narrow_move(Nat.mul(Int.U8.to_nat(Int.U8{x}), Int.U8.to_nat(Int.U8{y})), Nat.mul(U32.to_nat(x), U32.to_nat(y)),
        L.pow2(8n), Int.U8.to_nat(Int.U8.mul(Int.U8{x}, Int.U8{y})), U32.to_nat(U32.and(s, mask(8n))),
        Laws.checked_nat(Int.U8, Int.U8.to_nat, Int.U8.checked_mul(Int.U8{x}, Int.U8{y})),
        Laws.checked_result(U32.is_gt(s, mask(8n)), U32.to_nat(s)),
        Int.U8.to_nat(Int.U8.saturating_mul(Int.U8{x}, Int.U8{y})), U32.to_nat(U32.min(s, mask(8n))),
        {==}, {==}, u8_checked(U32.is_gt(s, mask(8n)), s), {==},
        mul_ops(8n, x, y, {==}, valid_lt(x, 8n, {==}, va), valid_lt(y, 8n, {==}, vb), u8_square()))

def Laws.u16_add_nat(a, b, va, vb):
  match a b:
    case Int.U16{+x} Int.U16{+y}:
      +s = U32.add(x, y)
      narrow_move(Nat.add(Int.U16.to_nat(Int.U16{x}), Int.U16.to_nat(Int.U16{y})), Nat.add(U32.to_nat(x), U32.to_nat(y)),
        L.pow2(16n), Int.U16.to_nat(Int.U16.add(Int.U16{x}, Int.U16{y})), U32.to_nat(U32.and(s, mask(16n))),
        Laws.checked_nat(Int.U16, Int.U16.to_nat, Int.U16.checked_add(Int.U16{x}, Int.U16{y})),
        Laws.checked_result(U32.is_gt(s, mask(16n)), U32.to_nat(s)),
        Int.U16.to_nat(Int.U16.saturating_add(Int.U16{x}, Int.U16{y})), U32.to_nat(U32.min(s, mask(16n))),
        {==}, {==}, u16_checked(U32.is_gt(s, mask(16n)), s), {==},
        add_ops(16n, x, y, {==}, valid_lt(x, 16n, {==}, va), valid_lt(y, 16n, {==}, vb), u16_room()))

def Laws.u16_mul_nat(a, b, va, vb):
  match a b:
    case Int.U16{+x} Int.U16{+y}:
      +s = U32.mul(x, y)
      narrow_move(Nat.mul(Int.U16.to_nat(Int.U16{x}), Int.U16.to_nat(Int.U16{y})), Nat.mul(U32.to_nat(x), U32.to_nat(y)),
        L.pow2(16n), Int.U16.to_nat(Int.U16.mul(Int.U16{x}, Int.U16{y})), U32.to_nat(U32.and(s, mask(16n))),
        Laws.checked_nat(Int.U16, Int.U16.to_nat, Int.U16.checked_mul(Int.U16{x}, Int.U16{y})),
        Laws.checked_result(U32.is_gt(s, mask(16n)), U32.to_nat(s)),
        Int.U16.to_nat(Int.U16.saturating_mul(Int.U16{x}, Int.U16{y})), U32.to_nat(U32.min(s, mask(16n))),
        {==}, {==}, u16_checked(U32.is_gt(s, mask(16n)), s), {==},
        mul_ops(16n, x, y, {==}, valid_lt(x, 16n, {==}, va), valid_lt(y, 16n, {==}, vb), u16_square()))

# Below zero, (x + 2^32) - y reduces mod p to (x + p) - y when p divides 2^32.
def wrap_mod(+x: Nat, +y: Nat, +p: Nat, q: Nat, pos: N.lt(0n, q), hxy: N.lt(x, y), hy: N.lt(y, p)) ->
  {Nat.mod(Nat.sub(Nat.add(x, Nat.mul(p, q)), y), p) == Nat.sub(Nat.add(x, p), y) : Nat}:
  match q:
    case 0n:
      Empty.absurd({Nat.mod(Nat.sub(Nat.add(x, Nat.mul(p, 0n)), y), p) == Nat.sub(Nat.add(x, p), y) : Nat},
        N.lt_irrefl(0n)(pos))
    case 1n+ +c:
      +r = Nat.sub(Nat.add(x, p), y)
      +pc = Nat.mul(p, c)
      +hle = N.le_trans(y, p, Nat.add(x, p), N.le_of_lt(y, p, hy), N.le_add_left(p, x))
      +hr = N.lt_of_add_lt_add_right(r, p, y,
        (%Equal.sym(Nat, Nat.add(r, y), Nat.add(x, p), N.sub_add_cancel(Nat.add(x, p), y, hle)) : N.lt(_, Nat.add(p, y))
          %N.add_comm(y, p) : N.lt(Nat.add(x, p), _)
          N.add_lt_add_right(x, y, p, hxy)))
      %N.mul_succ_sym(p, c) : {Nat.mod(Nat.sub(Nat.add(x, _), y), p) == r : Nat}
      %Equal.trans(Nat, Nat.add(Nat.add(x, p), pc), Nat.add(x, Nat.add(p, pc)), Nat.add(x, Nat.add(pc, p)),
        N.add_assoc(x, p, pc),
        Equal.cong(Nat, Nat, v => Nat.add(x, v), Nat.add(p, pc), Nat.add(pc, p), N.add_comm(p, pc))) :
        {Nat.mod(Nat.sub(_, y), p) == r : Nat}
      %Equal.sym(Nat, Nat.sub(Nat.add(Nat.add(x, p), pc), y), Nat.add(r, pc),
        N.sub_add_comm(Nat.add(x, p), pc, y, hle)) : {Nat.mod(_, p) == r : Nat}
      %N.add_mul_mod_self_left_sym(r, p, c) : {_ == r : Nat}
      N.mod_eq_of_lt(r, p, hr)

# m is 2^32, kept folded (#1488); wrap is u32_sub_wrap at m.
def narrow_sub(+k: Nat, +j: Nat, +m: Nat, +x: U32, +y: U32,
  vx: N.lt(U32.to_nat(x), L.pow2(k)), vy: N.lt(U32.to_nat(y), L.pow2(k)),
  split: {Nat.mul(L.pow2(k), L.pow2(j)) == m : Nat},
  wrap: N.lt(U32.to_nat(x), U32.to_nat(y)) ->
    {U32.to_nat(U32.sub(x, y)) == Nat.sub(Nat.add(U32.to_nat(x), m), U32.to_nat(y)) : Nat}) ->
  {U32.to_nat(U32.and(U32.sub(x, y), mask(k))) == Laws.wrap_sub(U32.to_nat(x), U32.to_nat(y), L.pow2(k)) : Nat}:
  +p = L.pow2(k)
  +nx = U32.to_nat(x)
  +ny = U32.to_nat(y)
  +d = U32.to_nat(U32.sub(x, y))
  %Equal.sym(Nat, U32.to_nat(U32.and(U32.sub(x, y), mask(k))), Nat.mod(d, p), u32_mask_mod(U32.sub(x, y), k)) :
    {_ == Laws.wrap_sub(nx, ny, p) : Nat}
  Sub.borrow_case(Nat.is_lt(nx, ny), nx, ny, p, Nat.mod(d, p), {==},
    h => (
      %Equal.sym(Nat, d, Nat.sub(nx, ny), L.u32_sub_nat(x, y, h)) : {Nat.mod(_, p) == Nat.sub(nx, ny) : Nat}
      N.mod_eq_of_lt(Nat.sub(nx, ny), p, N.lt_of_le_of_lt(Nat.sub(nx, ny), nx, p, N.sub_le(nx, ny), vx))),
    +h => (
      %Equal.sym(Nat, d, Nat.sub(Nat.add(nx, m), ny), wrap(h)) :
        {Nat.mod(_, p) == Nat.sub(Nat.add(nx, p), ny) : Nat}
      %split : {Nat.mod(Nat.sub(Nat.add(nx, _), ny), p) == Nat.sub(Nat.add(nx, p), ny) : Nat}
      wrap_mod(nx, ny, p, L.pow2(j), pow2_pos(j), h, vy)))

def Laws.u8_sub_residue(a, b, va, vb):
  match a b:
    case Int.U8{+x} Int.U8{+y}:
      Sub.transport_sub(Int.U8.to_nat(Int.U8{x}), Int.U8.to_nat(Int.U8{y}),
        Int.U8.to_nat(Int.U8.sub(Int.U8{x}, Int.U8{y})), U32.to_nat(x), U32.to_nat(y),
        U32.to_nat(U32.and(U32.sub(x, y), mask(8n))), L.pow2(8n), {==}, {==}, {==},
        narrow_sub(8n, 24n, L.pow2(32n), x, y, valid_lt(x, 8n, {==}, va), valid_lt(y, 8n, {==}, vb),
          split_eq(8n, 24n, 32n, {==}), h => L.u32_sub_wrap(x, y, h)))

def Laws.u16_sub_residue(a, b, va, vb):
  match a b:
    case Int.U16{+x} Int.U16{+y}:
      Sub.transport_sub(Int.U16.to_nat(Int.U16{x}), Int.U16.to_nat(Int.U16{y}),
        Int.U16.to_nat(Int.U16.sub(Int.U16{x}, Int.U16{y})), U32.to_nat(x), U32.to_nat(y),
        U32.to_nat(U32.and(U32.sub(x, y), mask(16n))), L.pow2(16n), {==}, {==}, {==},
        narrow_sub(16n, 16n, L.pow2(32n), x, y, valid_lt(x, 16n, {==}, va), valid_lt(y, 16n, {==}, vb),
          split_eq(16n, 16n, 32n, {==}), h => L.u32_sub_wrap(x, y, h)))

def sat_sub_le(f: Bool, +x: U32, +y: U32, +k: Nat, hf: {f == U32.is_lt(x, y) : Bool},
  vx: N.le(U32.to_nat(x), Word.to_nat(32n, low_mask(32n, k)))) ->
  {U32.is_le(Int.Nar.sat_sub(f, x, y), mask(k)) == True{} : Bool}:
  match f:
    case True{}:
      le_valid(0, k, N.zero_le(Word.to_nat(32n, low_mask(32n, k))))
    case False{}:
      +nx = U32.to_nat(x)
      +ny = U32.to_nat(y)
      +h = N.le_of_not_lt(nx, ny,
        Equal.trans(Bool, Nat.is_lt(nx, ny), U32.is_lt(x, y), False{},
          Equal.sym(Bool, U32.is_lt(x, y), Nat.is_lt(nx, ny), L.u32_is_lt_nat(x, y)), Equal.sym(Bool, False{}, U32.is_lt(x, y), hf)))
      le_valid(U32.sub(x, y), k,
        (%Equal.sym(Nat, U32.to_nat(U32.sub(x, y)), Nat.sub(nx, ny), L.u32_sub_nat(x, y, h)) :
          N.le(_, Word.to_nat(32n, low_mask(32n, k)))
          N.le_trans(Nat.sub(nx, ny), nx, Word.to_nat(32n, low_mask(32n, k)), N.sub_le(nx, ny), vx)))

def min_le_mask(+s: U32, +k: Nat) -> {U32.is_le(U32.min(s, mask(k)), mask(k)) == True{} : Bool}:
  le_valid(U32.min(s, mask(k)), k,
    (%Equal.sym(Nat, U32.to_nat(U32.min(s, mask(k))), Nat.min(U32.to_nat(s), Word.to_nat(32n, low_mask(32n, k))),
      MU32.u32_min_to_nat(s, mask(k))) : N.le(_, Word.to_nat(32n, low_mask(32n, k)))
      N.min_le_right(U32.to_nat(s), Word.to_nat(32n, low_mask(32n, k)))))

def divmod_le(+x: U32, +y: U32, +k: Nat, +vx: N.le(U32.to_nat(x), Word.to_nat(32n, low_mask(32n, k))),
  eqs: {U32.to_nat(U32.div(x, y)) == Nat.div(U32.to_nat(x), U32.to_nat(y)) : Nat} &
    {U32.to_nat(U32.mod(x, y)) == Nat.mod(U32.to_nat(x), U32.to_nat(y)) : Nat}) ->
  {U32.is_le(U32.div(x, y), mask(k)) == True{} : Bool} & {U32.is_le(U32.mod(x, y), mask(k)) == True{} : Bool}:
  (eq, er) = eqs
  +nx = U32.to_nat(x)
  +ny = U32.to_nat(y)
  +m = Word.to_nat(32n, low_mask(32n, k))
  (le_valid(U32.div(x, y), k,
      (%Equal.sym(Nat, U32.to_nat(U32.div(x, y)), Nat.div(nx, ny), eq) : N.le(_, m)
        N.le_trans(Nat.div(nx, ny), nx, m, N.div_le_self(nx, ny), vx))),
    le_valid(U32.mod(x, y), k,
      (%Equal.sym(Nat, U32.to_nat(U32.mod(x, y)), Nat.mod(nx, ny), er) : N.le(_, m)
        N.le_trans(Nat.mod(nx, ny), nx, m, N.mod_le(nx, ny), vx))))

def narrow_closed(+k: Nat, +x: U32, +y: U32, +vx: N.le(U32.to_nat(x), Word.to_nat(32n, low_mask(32n, k))),
  dm: {U32.is_le(U32.div(x, y), mask(k)) == True{} : Bool} & {U32.is_le(U32.mod(x, y), mask(k)) == True{} : Bool}) ->
  {U32.is_le(U32.div(x, y), mask(k)) == True{} : Bool} & {U32.is_le(U32.mod(x, y), mask(k)) == True{} : Bool} &
  {U32.is_le(U32.min(U32.add(x, y), mask(k)), mask(k)) == True{} : Bool} &
  {U32.is_le(Int.Nar.saturating_sub(x, y), mask(k)) == True{} : Bool} &
  {U32.is_le(U32.min(U32.mul(x, y), mask(k)), mask(k)) == True{} : Bool}:
  (hd, hm) = dm
  (hd, (hm, (min_le_mask(U32.add(x, y), k),
    (sat_sub_le(U32.is_lt(x, y), x, y, k, {==}, vx), min_le_mask(U32.mul(x, y), k)))))

def narrow_closed.at(+k: Nat, +x: U32, +y: U32, +vx: N.le(U32.to_nat(x), Word.to_nat(32n, low_mask(32n, k)))) ->
  {U32.is_le(U32.div(x, y), mask(k)) == True{} : Bool} & {U32.is_le(U32.mod(x, y), mask(k)) == True{} : Bool} &
  {U32.is_le(U32.min(U32.add(x, y), mask(k)), mask(k)) == True{} : Bool} &
  {U32.is_le(Int.Nar.saturating_sub(x, y), mask(k)) == True{} : Bool} &
  {U32.is_le(U32.min(U32.mul(x, y), mask(k)), mask(k)) == True{} : Bool}:
  narrow_closed(k, x, y, vx,
    divmod_le(x, y, k, vx, Div.u32_divmod_case(U32.is_zero(y), x, y, L.u32_is_eq_nat(y, 0))))

def Laws.u8_closed(a, b, va):
  match a b:
    case Int.U8{+x} Int.U8{+y}:
      narrow_closed.at(8n, x, y, valid_le(x, 8n, va))

def Laws.u16_closed(a, b, va):
  match a b:
    case Int.U16{+x} Int.U16{+y}:
      narrow_closed.at(16n, x, y, valid_le(x, 16n, va))
