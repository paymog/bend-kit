import Base
import ./huffman-stream-proof.bend as Stream
import ../bits/field-proof.bend as Field
import bend-mathlib@0.8.0.0/nat.bend as MNat

def number(b: Bool) -> U32:
  match b:
    case False{}: 0
    case True{}: 1

def at(n: Nat, d: Nat, w: Word(d)) -> Bool:
  match n d w:
    case _ 0n WNil{}:
      False{}
    case 0n 1n+p WCon{b, _}:
      b
    case 1n+k 1n+p WCon{_, t}:
      at(k, p, t)

def at_empty(n: Nat) -> {at(n, 0n, WNil{}) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: {==}

def at_pad(n: Nat, d: Nat, +w: Word(d)) -> {at(n, 1n+d, Word.shr.pad(d, w)) == at(n, d, w) : Bool}:
  match n d w:
    case 0n 0n WNil{}: {==}
    case 0n 1n+p WCon{_, _}: {==}
    case 1n+k 0n WNil{}: at_empty(k)
    case 1n+k 1n+p WCon{_, t}:
      at_pad(k, p, t)

def shifted(n: Nat, d: Nat, +w: Word(d)) -> {at(0n, d, Field.wshr(n, d, w)) == at(n, d, w) : Bool}:
  match n d w:
    case _ 0n WNil{}: {==}
    case 0n 1n+p WCon{_, _}: {==}
    case 1n+ +k 1n+ +p WCon{+b, +t}:
      %Equal.sym(Word(1n+p), Field.wshr(1n+k, 1n+p, WCon{b, t}), Word.shr.pad(p, Field.wshr(k, p, t)), Field.wshr_con(k, p, b, t)) :
        {at(0n, 1n+p, _) == at(k, p, t) : Bool}
      %Equal.sym(Bool, at(0n, 1n+p, Word.shr.pad(p, Field.wshr(k, p, t))), at(0n, p, Field.wshr(k, p, t)), at_pad(0n, p, Field.wshr(k, p, t))) :
        {_ == at(k, p, t) : Bool}
      shifted(k, p, t)

def low1(w: Word(32n)) -> {U32.and(U32{w}, 1) == number(at(0n, 32n, w)) : U32}:
  match w:
    case WCon{False{}, +t}:
      %Equal.sym(Word(32n), Word.and(32n, WCon{False{}, t}, Field.low_mask(32n, 1n)), Field.low(32n, 1n, WCon{False{}, t}),
          Field.and_low_mask(32n, 1n, WCon{False{}, t})) : {U32{_} == 0 : U32}
      {==}
    case WCon{True{}, +t}:
      %Equal.sym(Word(32n), Word.and(32n, WCon{True{}, t}, Field.low_mask(32n, 1n)), Field.low(32n, 1n, WCon{True{}, t}),
          Field.and_low_mask(32n, 1n, WCon{True{}, t})) : {U32{_} == 1 : U32}
      {==}

def bit(+x: U32, +n: Nat) -> {Stream.bit(x, n) == number(at(n, 32n, Field.word(x))) : U32}:
  match x:
    case U32{+w}:
      %Equal.sym(U32, U32.shrn(U32{w}, n), U32{Field.wshr(n, 32n, w)}, Field.shrn_word(n, U32{w})) :
        {U32.and(_, 1) == number(at(n, 32n, w)) : U32}
      %shifted(n, 32n, w) : {U32.and(U32{Field.wshr(n, 32n, w)}, 1) == number(_) : U32}
      low1(Field.wshr(n, 32n, w))

def init_at(n: Nat, d: Nat, +w: Word(1n+d), h: MNat.lt(n, d)) ->
    {at(n, d, Field.init(d, w)) == at(n, 1n+d, w) : Bool}:
  match n d w:
    case k 0n WCon{+b, WNil{}}:
      Empty.absurd({at(k, 0n, Field.init(0n, WCon{b, WNil{}})) == at(k, 1n, WCon{b, WNil{}}) : Bool}, MNat.lt_zero(k)(h))
    case 0n 1n+p WCon{_, WCon{_, _}}:
      {==}
    case 1n+k 1n+p WCon{_, WCon{b, t}}:
      init_at(k, p, WCon{b, t}, h)

def shifted_in(b: Bool, +w: Word(32n)) ->
    {U32.or(U32.shln(U32{w}, 1n), number(b)) == U32{WCon{b, Field.init(31n, w)}} : U32}:
  match b w:
    case False{} WCon{+a, +t}:
      %Equal.sym(U32, U32.shln(U32{WCon{a, t}}, 1n), U32{Word.shl(32n, WCon{a, t})}, Field.shln_word(1n, U32{WCon{a, t}})) :
        {U32.or(_, 0) == U32{WCon{False{}, Field.init(31n, WCon{a, t})}} : U32}
      %Equal.sym(Word(31n), Word.or(31n, Word.shl.put(31n, a, t), Word.zero(31n)), Word.shl.put(31n, a, t), Field.word_or_zero(31n, Word.shl.put(31n, a, t))) :
        {U32{WCon{False{}, _}} == U32{WCon{False{}, Field.init(31n, WCon{a, t})}} : U32}
      {==}
    case True{} WCon{+a, +t}:
      %Equal.sym(U32, U32.shln(U32{WCon{a, t}}, 1n), U32{Word.shl(32n, WCon{a, t})}, Field.shln_word(1n, U32{WCon{a, t}})) :
        {U32.or(_, 1) == U32{WCon{True{}, Field.init(31n, WCon{a, t})}} : U32}
      %Equal.sym(Word(31n), Word.or(31n, Word.shl.put(31n, a, t), Word.zero(31n)), Word.shl.put(31n, a, t), Field.word_or_zero(31n, Word.shl.put(31n, a, t))) :
        {U32{WCon{True{}, _}} == U32{WCon{True{}, Field.init(31n, WCon{a, t})}} : U32}
      {==}

def shift_bit(+w: Word(32n), +b: Bool, +n: Nat, h: MNat.lt(n, 31n)) ->
    {Stream.bit(U32{WCon{b, Field.init(31n, w)}}, 1n+n) == Stream.bit(U32{w}, n) : U32}:
  +shifted : U32 = U32{WCon{b, Field.init(31n, w)}}
  %Equal.sym(U32, Stream.bit(shifted, 1n+n), number(at(n, 31n, Field.init(31n, w))), bit(shifted, 1n+n)) : {_ == Stream.bit(U32{w}, n) : U32}
  %Equal.sym(U32, Stream.bit(U32{w}, n), number(at(n, 32n, w)), bit(U32{w}, n)) : {number(at(n, 31n, Field.init(31n, w))) == _ : U32}
  Equal.cong(Bool, U32, number, at(n, 31n, Field.init(31n, w)), at(n, 32n, w), init_at(n, 31n, w, h))

def push_word(n: Nat, +w: Word(32n), +b: Bool, +rest: List<&2, U32>, h: MNat.le(n, 31n)) ->
    {Stream.emit(1n+n, U32{WCon{b, Field.init(31n, w)}}, rest) == Stream.emit(n, U32{w}, Con{number(b), rest}) : List<&2, U32>}:
  match n:
    case 0n:
      +x : U32 = U32{WCon{b, Field.init(31n, w)}}
      Equal.cong(U32, List<&2, U32>, z => Con{z, rest}, Stream.bit(x, 0n), number(b), bit(x, 0n))
    case 1n+ +p:
      +x : U32 = U32{WCon{b, Field.init(31n, w)}}
      +old : U32 = U32{w}
      +hp = MNat.lt_of_succ_le(p, 31n, h)
      %Equal.sym(U32, Stream.bit(x, 1n+p), Stream.bit(old, p), shift_bit(w, b, p, hp)) :
        {Con{_, Stream.emit(1n+p, x, rest)} == Con{Stream.bit(old, p), Stream.emit(p, old, Con{number(b), rest})} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, t => Con{Stream.bit(old, p), t}, Stream.emit(1n+p, x, rest),
        Stream.emit(p, old, Con{number(b), rest}), push_word(p, w, b, rest, MNat.le_of_lt(p, 31n, hp)))

def push(+n: Nat, +x: U32, +b: Bool, +rest: List<&2, U32>, h: MNat.le(n, 31n)) ->
    {Stream.emit(1n+n, U32.or(U32.shln(x, 1n), number(b)), rest) == Stream.emit(n, x, Con{number(b), rest}) : List<&2, U32>}:
  match x:
    case U32{+w}:
      %Equal.sym(U32, U32.or(U32.shln(U32{w}, 1n), number(b)), U32{WCon{b, Field.init(31n, w)}}, shifted_in(b, w)) :
        {Stream.emit(1n+n, _, rest) == Stream.emit(n, U32{w}, Con{number(b), rest}) : List<&2, U32>}
      push_word(n, w, b, rest, h)
