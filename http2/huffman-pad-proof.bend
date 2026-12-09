import Base
import ./huffman-stream-proof.bend as Stream
import ./huffman-word-proof.bend as WordBits
import ../bits/field-proof.bend as Field
import bend-mathlib@0.8.0.0/nat.bend as MNat

def mask_zero(n: Nat) -> {Field.low_mask(n, 0n) == Word.zero(n) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n+p: {==}

def or_true(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

# Shifting a masked word once extends the low run of ones by one bit.
def shift_mask(d: Nat, k: Nat, +carry: Bool, +w: Word(d)) ->
    {Word.or(d, Word.shl.put(d, carry, w), Field.low_mask(d, 1n+k)) ==
      Word.shl.put(d, True{}, Word.or(d, w, Field.low_mask(d, k))) : Word(d)}:
  match d k w:
    case 0n _ WNil{}:
      {==}
    case 1n+ +p 0n WCon{+b, +t}:
      %Equal.sym(Word(1n+p), Word.or(1n+p, WCon{b, t}, Word.zero(1n+p)), WCon{b, t}, Field.word_or_zero(1n+p, WCon{b, t})) :
        {Word.or(1n+p, Word.shl.put(1n+p, carry, WCon{b, t}), Field.low_mask(1n+p, 1n)) == Word.shl.put(1n+p, True{}, _) : Word(1n+p)}
      %Equal.sym(Word(p), Field.low_mask(p, 0n), Word.zero(p), mask_zero(p)) :
        {WCon{Bool.or(carry, True{}), Word.or(p, Word.shl.put(p, b, t), _)} == WCon{True{}, Word.shl.put(p, b, t)} : Word(1n+p)}
      %Equal.sym(Word(p), Word.or(p, Word.shl.put(p, b, t), Word.zero(p)), Word.shl.put(p, b, t), Field.word_or_zero(p, Word.shl.put(p, b, t))) :
        {WCon{Bool.or(carry, True{}), _} == WCon{True{}, Word.shl.put(p, b, t)} : Word(1n+p)}
      %Equal.sym(Bool, Bool.or(carry, True{}), True{}, or_true(carry)) :
        {WCon{_, Word.shl.put(p, b, t)} == WCon{True{}, Word.shl.put(p, b, t)} : Word(1n+p)}
      {==}
    case 1n+ +p 1n+ +q WCon{+b, +t}:
      %Equal.sym(Bool, Bool.or(carry, True{}), True{}, or_true(carry)) :
        {WCon{_, Word.or(p, Word.shl.put(p, b, t), Field.low_mask(p, 1n+q))} ==
          WCon{True{}, Word.shl.put(p, Bool.or(b, True{}), Word.or(p, t, Field.low_mask(p, q)))} : Word(1n+p)}
      %Equal.sym(Bool, Bool.or(b, True{}), True{}, or_true(b)) :
        {WCon{True{}, Word.or(p, Word.shl.put(p, b, t), Field.low_mask(p, 1n+q))} ==
          WCon{True{}, Word.shl.put(p, _, Word.or(p, t, Field.low_mask(p, q)))} : Word(1n+p)}
      Equal.cong(Word(p), Word(1n+p), v => WCon{True{}, v}, Word.or(p, Word.shl.put(p, b, t), Field.low_mask(p, 1n+q)),
        Word.shl.put(p, True{}, Word.or(p, t, Field.low_mask(p, q))), shift_mask(p, q, b, t))

def put_init(+d: Nat, +b: Bool, +w: Word(1n+d)) ->
    {Word.shl.put(1n+d, b, w) == WCon{b, Field.init(d, w)} : Word(1n+d)}:
  match w:
    case WCon{_, _}: {==}

def step(+k: Nat, +x: U32) ->
    {U32.or(U32.shln(x, 1n), U32{Field.low_mask(32n, 1n+k)}) ==
      U32.or(U32.shln(U32.or(x, U32{Field.low_mask(32n, k)}), 1n), 1) : U32}:
  match x:
    case U32{WCon{+b, +t}}:
      +w : Word(32n) = WCon{b, t}
      +v : U32 = U32{Word.or(32n, w, Field.low_mask(32n, k))}
      %Equal.sym(U32, U32.or(U32.shln(v, 1n), 1), U32{WCon{True{}, Field.init(31n, Field.word(v))}}, WordBits.shifted_in(True{}, Field.word(v))) :
        {U32.or(U32.shln(U32{w}, 1n), U32{Field.low_mask(32n, 1n+k)}) == _ : U32}
      %put_init(31n, True{}, Field.word(v)) : {U32.or(U32.shln(U32{w}, 1n), U32{Field.low_mask(32n, 1n+k)}) == U32{_} : U32}
      Equal.cong(Word(32n), U32, z => U32{z}, Word.or(32n, Word.shl(32n, w), Field.low_mask(32n, 1n+k)),
        Word.shl.put(32n, True{}, Field.word(v)), shift_mask(32n, k, False{}, w))

def padded(+p: Nat, +v: U32) -> U32:
  U32.or(U32.shln(v, p), U32{Field.low_mask(32n, p)})

def ones(p: Nat, tail: List<&2, U32>) -> List<&2, U32>:
  match p:
    case 0n: tail
    case 1n+q: Con{1, ones(q, tail)}

def ones_last(p: Nat, +tail: List<&2, U32>) -> {ones(p, Con{1, tail}) == ones(1n+p, tail) : List<&2, U32>}:
  match p:
    case 0n: {==}
    case 1n+ +q:
      Equal.cong(List<&2, U32>, List<&2, U32>, xs => Con{1, xs}, ones(q, Con{1, tail}), ones(1n+q, tail), ones_last(q, tail))

def emit(p: Nat, +n: Nat, +v: U32, +tail: List<&2, U32>, h: MNat.le(Nat.add(p, n), 8n)) ->
    {Stream.emit(Nat.add(p, n), padded(p, v), tail) == Stream.emit(n, v, ones(p, tail)) : List<&2, U32>}:
  match p:
    case 0n:
      match v:
        case U32{+w}:
          %Equal.sym(Word(32n), Word.or(32n, w, Word.zero(32n)), w, Field.word_or_zero(32n, w)) :
            {Stream.emit(n, U32{_}, tail) == Stream.emit(n, U32{w}, tail) : List<&2, U32>}
          {==}
    case 1n+ +q:
      +m = Nat.add(q, n)
      +lt = MNat.lt_of_succ_le(m, 8n, h)
      %Equal.sym(U32, padded(1n+q, v), U32.or(U32.shln(padded(q, v), 1n), 1), step(q, U32.shln(v, q))) :
        {Stream.emit(1n+m, _, tail) == Stream.emit(n, v, ones(1n+q, tail)) : List<&2, U32>}
      %Equal.sym(List<&2, U32>, Stream.emit(1n+m, U32.or(U32.shln(padded(q, v), 1n), 1), tail),
          Stream.emit(m, padded(q, v), Con{1, tail}), WordBits.push(m, padded(q, v), True{}, tail, MNat.le_of_lt(m, 31n, MNat.lt_trans(m, 8n, 31n, lt, {==})))) :
        {_ == Stream.emit(n, v, ones(1n+q, tail)) : List<&2, U32>}
      %ones_last(q, tail) : {Stream.emit(m, padded(q, v), Con{1, tail}) == Stream.emit(n, v, _) : List<&2, U32>}
      emit(q, n, v, Con{1, tail}, MNat.le_of_lt(m, 8n, lt))
