import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./field-proof.bend as F
import ./huff-reverse-proof.bend as R

def pack(+d: Nat, xs: List<&2, Bool>) -> Word(d):
  match d xs:
    case 0n _: WNil{}
    case 1n+ +p Nil{}: Word.zero(1n+p)
    case 1n+ +p Con{x, tail}: WCon{x, pack(p, tail)}

def nil(+d: Nat) -> {pack(d, Nil{}) == Word.zero(d) : Word(d)}:
  match d:
    case 0n: {==}
    case 1n+p: {==}

def cut(+d: Nat, xs: List<&2, Bool>) -> {F.init(d, pack(1n+d, xs)) == pack(d, xs) : Word(d)}:
  match d xs:
    case 0n Nil{}: {==}
    case 0n Con{x, tail}: {==}
    case 1n+ +p Nil{}:
      %nil(p) : {F.init(1n+p, pack(2n+p, Nil{})) == WCon{False{}, _} : Word(1n+p)}
      Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, F.init(p, pack(1n+p, Nil{})), pack(p, Nil{}), cut(p, Nil{}))
    case 1n+ +p Con{+x, +tail}:
      %Equal.sym(Word(1n+p), Word.shl.put(1n+p, x, pack(1n+p, tail)), WCon{x, F.init(p, pack(1n+p, tail))}, F.put_view(p, x, pack(1n+p, tail))) :
        {_ == WCon{x, pack(p, tail)} : Word(1n+p)}
      Equal.cong(Word(p), Word(1n+p), w => WCon{x, w}, F.init(p, pack(1n+p, tail)), pack(p, tail), cut(p, tail))

def put_word(x: Bool, +w: Word(31n)) -> {U32.or(U32{WCon{False{}, w}}, R.word_bit(x)) == U32{WCon{x, w}} : U32}:
  match x:
    case False{}:
      Equal.cong(Word(31n), U32, t => U32{WCon{False{}, t}}, Word.or(31n, w, Word.zero(31n)), w, F.word_or_zero(31n, w))
    case True{}:
      Equal.cong(Word(31n), U32, t => U32{WCon{True{}, t}}, Word.or(31n, w, Word.zero(31n)), w, F.word_or_zero(31n, w))

def prepend(+x: Bool, +tail: List<&2, Bool>) ->
    {U32.or(U32.shl(U32{pack(32n, tail)}), R.word_bit(x)) == U32{WCon{x, pack(31n, tail)}} : U32}:
  +w = pack(32n, tail)
  +t = F.init(31n, w)
  shape : {U32.shl(U32{w}) == U32{WCon{False{}, t}} : U32} =
    Equal.cong(Word(32n), U32, z => U32{z}, Word.shl(32n, w), WCon{False{}, t}, F.shl_init(31n, w))
  %Equal.sym(U32, U32.shl(U32{w}), U32{WCon{False{}, t}}, shape) : {U32.or(_, R.word_bit(x)) == U32{WCon{x, pack(31n, tail)}} : U32}
  %cut(31n, tail) : {U32.or(U32{WCon{False{}, t}}, R.word_bit(x)) == U32{WCon{x, _}} : U32}
  put_word(x, t)

def reify(+xs: List<&2, Bool>) -> {R.eval(xs) == U32{pack(32n, xs)} : U32}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +tail}:
      %Equal.sym(U32, R.eval(tail), U32{pack(32n, tail)}, reify(tail)) : {U32.or(U32.shl(_), R.word_bit(x)) == U32{WCon{x, pack(31n, tail)}} : U32}
      prepend(x, tail)

def padded(+d: Nat, xs: List<&2, Bool>, fit: N.le(List.length(&2, Bool, xs), d)) ->
    {Word.shr.pad(d, pack(d, xs)) == pack(1n+d, xs) : Word(1n+d)}:
  match d xs:
    case 0n Nil{}: {==}
    case 0n Con{x, tail}:
      Empty.absurd({Word.shr.pad(0n, pack(0n, Con{x, tail})) == pack(1n, Con{x, tail}) : Word(1n)}, N.internal_false_ne_true(fit))
    case 1n+ +p Nil{}:
      F.pad_zero(1n+p)
    case 1n+ +p Con{+x, +tail}:
      Equal.cong(Word(1n+p), Word(2n+p), w => WCon{x, w}, Word.shr.pad(p, pack(p, tail)), pack(1n+p, tail), padded(p, tail, fit))

def flag(x: Bool) -> {U32.is_eq(R.word_bit(x), 1) == x : Bool}:
  match x:
    case False{}: {==}
    case True{}: {==}

def head(+x: Bool, +xs: List<&2, Bool>) -> {R.low_bit(R.eval(Con{x, xs})) == x : Bool}:
  +w = pack(31n, xs)
  %Equal.sym(U32, R.eval(Con{x, xs}), U32{WCon{x, w}}, reify(Con{x, xs})) : {R.low_bit(_) == x : Bool}
  %Equal.sym(U32, U32.and(U32{WCon{x, w}}, 1), R.word_bit(x), R.low_word(x, w)) : {U32.is_eq(_, 1) == x : Bool}
  flag(x)

def tail(+x: Bool, +xs: List<&2, Bool>, fit: N.le(List.length(&2, Bool, xs), 31n)) -> {U32.shrn(R.eval(Con{x, xs}), 1n) == R.eval(xs) : U32}:
  +w = pack(31n, xs)
  %Equal.sym(U32, R.eval(Con{x, xs}), U32{WCon{x, w}}, reify(Con{x, xs})) : {U32.shrn(_, 1n) == R.eval(xs) : U32}
  %Equal.sym(U32, R.eval(xs), U32{pack(32n, xs)}, reify(xs)) : {U32.shrn(U32{WCon{x, w}}, 1n) == _ : U32}
  %Equal.sym(U32, U32.shrn(U32{WCon{x, w}}, 1n), U32{F.wshr(1n, 32n, WCon{x, w})}, F.shrn_word(1n, U32{WCon{x, w}})) :
    {_ == U32{pack(32n, xs)} : U32}
  %Equal.sym(Word(32n), F.wshr(1n, 32n, WCon{x, w}), Word.shr.pad(31n, w), F.wshr_con(0n, 31n, x, w)) : {U32{_} == U32{pack(32n, xs)} : U32}
  Equal.cong(Word(32n), U32, z => U32{z}, Word.shr.pad(31n, w), pack(32n, xs), padded(31n, xs, fit))

def inverse(xs: List<&2, Bool>, fit: N.le(List.length(&2, Bool, xs), 32n)) -> {R.bits(List.length(&2, Bool, xs), R.eval(xs)) == xs : List<&2, Bool>}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}:
      +q = List.length(&2, Bool, rest)
      +w = R.eval(Con{x, rest})
      +h : N.le(q, 31n) = fit
      %Equal.sym(Bool, R.low_bit(w), x, head(x, rest)) : {Con{_, R.bits(q, U32.shrn(w, 1n))} == Con{x, rest} : List<&2, Bool>}
      %Equal.sym(U32, U32.shrn(w, 1n), R.eval(rest), tail(x, rest, h)) : {Con{x, R.bits(q, _)} == Con{x, rest} : List<&2, Bool>}
      Equal.cong(List<&2, Bool>, List<&2, Bool>, t => Con{x, t}, R.bits(q, R.eval(rest)), rest,
        inverse(rest, N.le_trans(q, 31n, 32n, h, {==})))

def value(xs: List<&2, Bool>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{x, rest}: L.bit(x, value(rest))

def value_small(xs: List<&2, Bool>) -> N.lt(value(xs), L.pow2(List.length(&2, Bool, xs))):
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}: L.bit_lt_double(x, value(rest), L.pow2(List.length(&2, Bool, rest)), value_small(rest))

def value_cat(+xs: List<&2, Bool>, +ys: List<&2, Bool>) ->
    {Nat.add(Nat.mul(value(ys), L.pow2(List.length(&2, Bool, xs))), value(xs)) == value(List.append(&2, Bool, xs, ys)) : Nat}:
  match xs:
    case Nil{}:
      %Equal.sym(Nat, Nat.mul(value(ys), 1n), value(ys), N.mul_one(value(ys))) : {Nat.add(_, 0n) == value(ys) : Nat}
      N.add_zero(value(ys))
    case Con{+x, +rest}:
      F.split_step(x, value(ys), value(rest), L.pow2(List.length(&2, Bool, rest)), value(List.append(&2, Bool, rest, ys)), value_cat(rest, ys))

def packed_value(+d: Nat, xs: List<&2, Bool>, fit: N.le(List.length(&2, Bool, xs), d)) ->
    {Word.to_nat(d, pack(d, xs)) == value(xs) : Nat}:
  match d xs:
    case 0n Nil{}: {==}
    case 0n Con{x, rest}: Empty.absurd({0n == value(Con{x, rest}) : Nat}, N.internal_false_ne_true(fit))
    case 1n+ +p Nil{}: L.word_zero_nat(1n+p)
    case 1n+ +p Con{+x, +rest}:
      %L.to_nat_con(p, x, pack(p, rest)) : {_ == L.bit(x, value(rest)) : Nat}
      Equal.cong(Nat, Nat, a => L.bit(x, a), Word.to_nat(p, pack(p, rest)), value(rest), packed_value(p, rest, fit))

def eval_nat(+xs: List<&2, Bool>, fit: N.le(List.length(&2, Bool, xs), 32n)) -> {U32.to_nat(R.eval(xs)) == value(xs) : Nat}:
  %Equal.sym(U32, R.eval(xs), U32{pack(32n, xs)}, reify(xs)) : {U32.to_nat(_) == value(xs) : Nat}
  packed_value(32n, xs, fit)

def init_pad(+d: Nat, w: Word(d)) -> {F.init(d, Word.shr.pad(d, w)) == w : Word(d)}:
  match d w:
    case 0n WNil{}: {==}
    case 1n+ +p WCon{+x, +rest}: F.put_pad(p, x, rest)

def trim_pad(+d: Nat, +k: Nat, +w: Word(d)) -> {F.init(d, F.low(1n+d, k, Word.shr.pad(d, w))) == F.low(d, k, w) : Word(d)}:
  +pad = Word.shr.pad(d, w)
  %Equal.sym(Word(d), F.init(d, F.low(1n+d, k, pad)), F.low(d, k, F.init(d, pad)), F.init_low(d, k, pad)) :
    {_ == F.low(d, k, w) : Word(d)}
  Equal.cong(Word(d), Word(d), z => F.low(d, k, z), F.init(d, pad), w, init_pad(d, w))

def low_flag(+x: Bool, +w: Word(31n)) -> {R.low_bit(U32{WCon{x, w}}) == x : Bool}:
  %Equal.sym(U32, U32.and(U32{WCon{x, w}}, 1), R.word_bit(x), R.low_word(x, w)) : {U32.is_eq(_, 1) == x : Bool}
  flag(x)

def shifted(+x: Bool, +w: Word(31n)) -> {U32.shrn(U32{WCon{x, w}}, 1n) == U32{Word.shr.pad(31n, w)} : U32}:
  %Equal.sym(U32, U32.shrn(U32{WCon{x, w}}, 1n), U32{F.wshr(1n, 32n, WCon{x, w})}, F.shrn_word(1n, U32{WCon{x, w}})) :
    {_ == U32{Word.shr.pad(31n, w)} : U32}
  Equal.cong(Word(32n), U32, z => U32{z}, F.wshr(1n, 32n, WCon{x, w}), Word.shr.pad(31n, w), F.wshr_con(0n, 31n, x, w))

def trim_bits(+xs: List<&2, Bool>, +k: Nat, +w: Word(31n),
    h: {pack(32n, xs) == F.low(32n, k, Word.shr.pad(31n, w)) : Word(32n)}) -> {pack(31n, xs) == F.low(31n, k, w) : Word(31n)}:
  %cut(31n, xs) : {_ == F.low(31n, k, w) : Word(31n)}
  %Equal.sym(Word(32n), pack(32n, xs), F.low(32n, k, Word.shr.pad(31n, w)), h) : {F.init(31n, _) == F.low(31n, k, w) : Word(31n)}
  trim_pad(31n, k, w)

def trace(k: Nat, +v: U32) -> {pack(32n, R.bits(k, v)) == F.low(32n, k, F.word(v)) : Word(32n)}:
  match k v:
    case 0n _: {==}
    case 1n+ +p U32{WCon{+x, +w}}:
      +a : U32 = U32{WCon{x, w}}
      +b : U32 = U32{Word.shr.pad(31n, w)}
      %Equal.sym(Bool, R.low_bit(a), x, low_flag(x, w)) : {WCon{_, pack(31n, R.bits(p, U32.shrn(a, 1n)))} == WCon{x, F.low(31n, p, w)} : Word(32n)}
      %Equal.sym(U32, U32.shrn(a, 1n), b, shifted(x, w)) : {WCon{x, pack(31n, R.bits(p, _))} == WCon{x, F.low(31n, p, w)} : Word(32n)}
      Equal.cong(Word(31n), Word(32n), z => WCon{x, z}, pack(31n, R.bits(p, b)), F.low(31n, p, w),
        trim_bits(R.bits(p, b), p, w, trace(p, b)))

def mask(+width: U32, +v: U32) -> {R.eval(R.bits(U32.to_nat(width), v)) == U32.and(v, B.mask(width)) : U32}:
  +k = U32.to_nat(width)
  %Equal.sym(U32, R.eval(R.bits(k, v)), U32{pack(32n, R.bits(k, v))}, reify(R.bits(k, v))) :
    {_ == U32.and(v, B.mask(width)) : U32}
  %Equal.sym(U32, U32.and(v, B.mask(width)), U32{F.low(32n, k, F.word(v))}, F.and_mask_word(v, width)) :
    {U32{pack(32n, R.bits(k, v))} == _ : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, pack(32n, R.bits(k, v)), F.low(32n, k, F.word(v)), trace(k, v))
