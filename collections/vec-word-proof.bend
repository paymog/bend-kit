import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def low_mask(+d: Nat, k: Nat) -> Word(d):
  match d:
    case 0n:
      WNil{}
    case 1n+p:
      match k:
        case 0n:
          Word.zero(1n+p)
        case 1n+q:
          WCon{True{}, low_mask(p, q)}

def power(+d: Nat, k: Nat) -> Word(d):
  match d:
    case 0n:
      WNil{}
    case 1n+p:
      match k:
        case 0n:
          WCon{True{}, Word.zero(p)}
        case 1n+q:
          WCon{False{}, power(p, q)}

def and_true(+x: Bool) -> {Bool.and(x, True{}) == x : Bool}:
  match x:
    case False{}:
      {==}
    case True{}:
      {==}

def and_false(+x: Bool) -> {Bool.and(x, False{}) == False{} : Bool}:
  match x:
    case False{}:
      {==}
    case True{}:
      {==}

def word_and_zero(+d: Nat, +w: Word(d)) -> {
  Word.and(d, w, Word.zero(d)) == Word.zero(d) : Word(d)}:
  match d:
    case 0n:
      {==}
    case 1n+ +p:
      match w:
        case WCon{+x, +t}:
          %and_false(x) : {WCon{Bool.and(x, False{}), Word.and(p, t, Word.zero(p))} == WCon{_, Word.zero(p)} : Word(1n+p)}
          %word_and_zero(p, t) : {WCon{Bool.and(x, False{}), Word.and(p, t, Word.zero(p))} == WCon{Bool.and(x, False{}), _} : Word(1n+p)}
          {==}


def put_zero(+d: Nat) -> {
  Word.shl.put(d, False{}, Word.zero(d)) == Word.zero(d) : Word(d)}:
  match d:
    case 0n:
      {==}
    case 1n+ +p:
      %put_zero(p) : {WCon{False{}, Word.shl.put(p, False{}, Word.zero(p))} == WCon{False{}, _} : Word(1n+p)}
      {==}

def put_one(+d: Nat) -> {
  Word.shl.put(d, True{}, Word.zero(d)) == power(d, 0n) : Word(d)}:
  match d:
    case 0n:
      {==}
    case 1n+ +p:
      %put_zero(p) : {WCon{True{}, Word.shl.put(p, False{}, Word.zero(p))} == WCon{True{}, _} : Word(1n+p)}
      {==}

def put_power(+d: Nat, +k: Nat) -> {
  Word.shl.put(d, False{}, power(d, k)) == power(d, 1n+k) : Word(d)}:
  match d:
    case 0n:
      {==}
    case 1n+ +p:
      match k:
        case 0n:
          %put_one(p) : {WCon{False{}, Word.shl.put(p, True{}, Word.zero(p))} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case 1n+ +q:
          %put_power(p, q) : {WCon{False{}, Word.shl.put(p, False{}, power(p, q))} == WCon{False{}, _} : Word(1n+p)}
          {==}

def shl_power(+d: Nat, +k: Nat) -> {
  Word.shl(d, power(d, k)) == power(d, 1n+k) : Word(d)}:
  match d:
    case 0n:
      {==}
    case 1n+ +p:
      match k:
        case 0n:
          %put_one(p) : {WCon{False{}, Word.shl.put(p, True{}, Word.zero(p))} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case 1n+ +q:
          %put_power(p, q) : {WCon{False{}, Word.shl.put(p, False{}, power(p, q))} == WCon{False{}, _} : Word(1n+p)}
          {==}


def adc_zero(+d: Nat) -> {
  Word.adc(d, Word.zero(d), Word.zero(d), True{}, True{}) == Word.zero(d) : Word(d)}:
  match d:
    case 0n:
      {==}
    case 1n+ +p:
      %adc_zero(p) : {WCon{False{}, Word.adc(p, Word.zero(p), Word.zero(p), True{}, True{})} == WCon{False{}, _} : Word(1n+p)}
      {==}

def pred_power(+d: Nat, +k: Nat) -> {
  Word.adc(d, power(d, k), Word.zero(d), True{}, False{}) == low_mask(d, k) : Word(d)}:
  match d:
    case 0n:
      {==}
    case 1n+ +p:
      match k:
        case 0n:
          %adc_zero(p) : {WCon{False{}, Word.adc(p, Word.zero(p), Word.zero(p), True{}, True{})} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case 1n+ +q:
          %pred_power(p, q) : {WCon{True{}, Word.adc(p, power(p, q), Word.zero(p), True{}, False{})} == WCon{True{}, _} : Word(1n+p)}
          {==}

def sub_one_pred(+d: Nat, +w: Word(d)) -> {
  Word.sub(d, w, power(d, 0n)) == Word.adc(d, w, Word.zero(d), True{}, False{}) : Word(d)}:
  match d:
    case 0n:
      {==}
    case 1n+ +p:
      match w:
        case WCon{False{}, t}:
          {==}
        case WCon{True{}, t}:
          {==}

def power_nat(+d: Nat, +k: Nat, h: MNat.lt(k, d)) -> {
  Word.to_nat(d, power(d, k)) == Lemmas.pow2(k) : Nat}:
  match d:
    case 0n:
      Empty.absurd({Word.to_nat(0n, power(0n, k)) == Lemmas.pow2(k) : Nat}, MNat.lt_zero(k)(h))
    case 1n+ +p:
      match k:
        case 0n:
          %Equal.sym(Nat, Word.to_nat(p, Word.zero(p)), 0n, Lemmas.word_zero_nat(p)) :
            {1n+Nat.double(_) == 1n : Nat}
          {==}
        case 1n+ +q:
          Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(p, power(p, q)), Lemmas.pow2(q),
            power_nat(p, q, h))

def cap(d: Nat) -> U32:
  U32{power(32n, d)}

def cap_nat(+d: Nat, h: MNat.lt(d, 32n)) -> {U32.to_nat(cap(d)) == Lemmas.pow2(d) : Nat}:
  %Lemmas.u32_to_nat_word(power(32n, d)) : {_ == Lemmas.pow2(d) : Nat}
  power_nat(32n, d, h)

def cap_next(+d: Nat) -> {U32.shl(cap(d)) == cap(1n+d) : U32}:
  Equal.cong(Word(32n), U32, w => U32{w}, Word.shl(32n, power(32n, d)), power(32n, 1n+d), shl_power(32n, d))

def pad_zero(d: Nat) -> {Word.shr.pad(d, Word.zero(d)) == Word.zero(1n+d) : Word(1n+d)}:
  match d:
    case 0n:
      {==}
    case 1n+ +p:
      Equal.cong(Word(1n+p), Word(1n+1n+p), x => WCon{False{}, x}, Word.shr.pad(p, Word.zero(p)), Word.zero(1n+p), pad_zero(p))

def pad_power(d: Nat, k: Nat, h: MNat.lt(k, d)) -> {Word.shr.pad(d, power(d, k)) == power(1n+d, k) : Word(1n+d)}:
  match d k:
    case 0n _:
      Empty.absurd({Word.shr.pad(0n, power(0n, k)) == power(1n, k) : Word(1n)}, MNat.lt_zero(k)(h))
    case 1n+ +p 0n:
      Equal.cong(Word(1n+p), Word(1n+1n+p), x => WCon{True{}, x}, Word.shr.pad(p, Word.zero(p)), Word.zero(1n+p), pad_zero(p))
    case 1n+ +p 1n+ +q:
      Equal.cong(Word(1n+p), Word(1n+1n+p), x => WCon{False{}, x}, Word.shr.pad(p, power(p, q)), power(1n+p, q), pad_power(p, q, h))

def cap_half(+d: Nat, h: MNat.lt(1n+d, 32n)) -> {U32.shr(cap(1n+d)) == cap(d) : U32}:
  Equal.cong(Word(32n), U32, w => U32{w}, Word.shr.pad(31n, power(31n, d)), power(32n, d), pad_power(31n, d, h))

def lt_one(n: Nat, h: MNat.lt(n, 1n)) -> {n == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Empty.absurd({1n+p == 0n : Nat}, MNat.lt_zero(p)(h))

def even_lower(b: Bool, +n: Nat) -> MNat.le(Nat.double(n), Lemmas.bit(b, n)):
  match b:
    case False{}:
      MNat.le_refl(Nat.double(n))
    case True{}:
      MNat.le_succ(Nat.double(n))

def tail_fits(+d: Nat, +n: Nat, +b: Bool, +w: Word(d), h: MNat.lt(Word.to_nat(1n+d, WCon{b, w}), Lemmas.pow2(1n+n))) -> MNat.lt(Word.to_nat(d, w), Lemmas.pow2(n)):
  +a = Word.to_nat(d, w)
  +p = Lemmas.pow2(n)
  Lemmas.lt_of_double_lt(a, p, MNat.lt_of_le_of_lt(Nat.double(a), Lemmas.bit(b, a), Nat.double(p), even_lower(b, a),
    Equal.trans(Bool, Nat.is_lt(Lemmas.bit(b, a), Nat.double(p)), Nat.is_lt(Word.to_nat(1n+d, WCon{b, w}), Nat.double(p)), True{},
      Equal.cong(Nat, Bool, x => Nat.is_lt(x, Nat.double(p)), Lemmas.bit(b, a), Word.to_nat(1n+d, WCon{b, w}), Lemmas.to_nat_con(d, b, w)), h)))

def and_fit(+d: Nat, +k: Nat, +w: Word(d), h: MNat.lt(Word.to_nat(d, w), Lemmas.pow2(k))) -> {Word.and(d, w, low_mask(d, k)) == w : Word(d)}:
  match d k:
    case 0n _:
      match w:
        case WNil{}:
          {==}
    case 1n+ +p 0n:
      +zero = Word.zero(1n+p)
      Equal.trans(Word(1n+p), Word.and(1n+p, w, zero), zero, w, word_and_zero(1n+p, w),
        Lemmas.word_to_nat_inj(1n+p, zero, w,
          Equal.trans(Nat, Word.to_nat(1n+p, zero), 0n, Word.to_nat(1n+p, w), Lemmas.word_zero_nat(1n+p),
            Equal.sym(Nat, Word.to_nat(1n+p, w), 0n, lt_one(Word.to_nat(1n+p, w), h)))))
    case 1n+ +p 1n+ +q:
      match w:
        case WCon{+b, +tail}:
          %Equal.sym(Bool, Bool.and(b, True{}), b, and_true(b)) : {WCon{_, Word.and(p, tail, low_mask(p, q))} == WCon{b, tail} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), x => WCon{b, x}, Word.and(p, tail, low_mask(p, q)), tail, and_fit(p, q, tail, tail_fits(p, q, b, tail, h)))

def mask_word(+d: Nat) -> {U32.sub(cap(d), 1) == U32{low_mask(32n, d)} : U32}:
  Equal.cong(Word(32n), U32, x => U32{x}, Word.sub(32n, power(32n, d), power(32n, 0n)), low_mask(32n, d),
    Equal.trans(Word(32n), Word.sub(32n, power(32n, d), power(32n, 0n)), Word.adc(32n, power(32n, d), Word.zero(32n), True{}, False{}),
      low_mask(32n, d), sub_one_pred(32n, power(32n, d)), pred_power(32n, d)))

def unmask(+d: Nat, i: U32, h: MNat.lt(U32.to_nat(i), Lemmas.pow2(d))) -> {U32.and(i, U32.sub(cap(d), 1)) == i : U32}:
  match i:
    case U32{+w}:
      %Equal.sym(U32, U32.sub(cap(d), 1), U32{low_mask(32n, d)}, mask_word(d)) : {U32.and(U32{w}, _) == U32{w} : U32}
      Equal.cong(Word(32n), U32, x => U32{x}, Word.and(32n, w, low_mask(32n, d)), w,
        and_fit(32n, d, w, (%Equal.sym(Nat, Word.to_nat(32n, w), U32.to_nat(U32{w}), Lemmas.u32_to_nat_word(w)) : MNat.lt(_, Lemmas.pow2(d)); h)))
