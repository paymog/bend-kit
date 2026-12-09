import Base

# The reflected ISO-HDLC polynomial. These lemmas separate the linear
# transition from the particular tables used by the native CRC.
def poly() -> U32:
  3988292384

def choose(n: Nat, +b: Bool, w: Word(n)) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match w:
        case WCon{x, t}:
          WCon{Bool.and(b, x), choose(p, b, t)}

def bits(v: U32) -> Word(32n):
  U32{w} = v
  w

def bit(+v: U32) -> U32:
  match v:
    case U32{WCon{b, t}}:
      U32{Word.xor(32n, Word.shr.pad(31n, t), choose(32n, b, bits(poly())))}

def advance(n: Nat, v: U32) -> U32:
  match n:
    case 0n:
      v
    case 1n+p:
      advance(p, bit(v))

def pad_xor(n: Nat, +a: Word(n), +b: Word(n)) ->
    {Word.shr.pad(n, Word.xor(n, a, b)) == Word.xor(1n+n, Word.shr.pad(n, a), Word.shr.pad(n, b)) : Word(1n+n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+x, +xs} WCon{+y, +ys}:
          %pad_xor(p, xs, ys) : {WCon{Bool.xor(x, y), Word.shr.pad(p, Word.xor(p, xs, ys))} == WCon{Bool.xor(x, y), _} : Word(2n+p)}
          {==}

def xor_shuffle_bool(+a: Bool, +b: Bool, +c: Bool, +d: Bool) ->
    {Bool.xor(Bool.xor(a, b), Bool.xor(c, d)) == Bool.xor(Bool.xor(a, c), Bool.xor(b, d)) : Bool}:
  match a b c d:
    case False{} False{} _ _:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{}:
      {==}

def xor_shuffle(n: Nat, +a: Word(n), +b: Word(n), +c: Word(n), +d: Word(n)) ->
    {Word.xor(n, Word.xor(n, a, b), Word.xor(n, c, d)) == Word.xor(n, Word.xor(n, a, c), Word.xor(n, b, d)) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match a b c d:
        case WCon{x, xs} WCon{y, ys} WCon{z, zs} WCon{w, ws}:
          %xor_shuffle_bool(x, y, z, w) : {WCon{Bool.xor(Bool.xor(x, y), Bool.xor(z, w)), Word.xor(p, Word.xor(p, xs, ys), Word.xor(p, zs, ws))} == WCon{_, Word.xor(p, Word.xor(p, xs, zs), Word.xor(p, ys, ws))} : Word(1n+p)}
          %xor_shuffle(p, xs, ys, zs, ws) : {WCon{Bool.xor(Bool.xor(x, y), Bool.xor(z, w)), Word.xor(p, Word.xor(p, xs, ys), Word.xor(p, zs, ws))} == WCon{Bool.xor(Bool.xor(x, y), Bool.xor(z, w)), _} : Word(1n+p)}
          {==}

def choose_xor_step(+a: Bool, +b: Bool, +x: Bool) ->
    {Bool.and(Bool.xor(a, b), x) == Bool.xor(Bool.and(a, x), Bool.and(b, x)) : Bool}:
  match a b x:
    case False{} _ _:
      {==}
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      {==}

def choose_xor(n: Nat, +a: Bool, +b: Bool, +w: Word(n)) ->
    {choose(n, Bool.xor(a, b), w) == Word.xor(n, choose(n, a, w), choose(n, b, w)) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{+x, +t}:
          %choose_xor_step(a, b, x) : {WCon{Bool.and(Bool.xor(a, b), x), choose(p, Bool.xor(a, b), t)} == WCon{_, Word.xor(p, choose(p, a, t), choose(p, b, t))} : Word(1n+p)}
          %choose_xor(p, a, b, t) : {WCon{Bool.and(Bool.xor(a, b), x), choose(p, Bool.xor(a, b), t)} == WCon{Bool.and(Bool.xor(a, b), x), _} : Word(1n+p)}
          {==}

def bit_xor(+a: U32, +b: U32) -> {bit(U32.xor(a, b)) == U32.xor(bit(a), bit(b)) : U32}:
  match a b:
    case U32{WCon{+x, +xs}} U32{WCon{+y, +ys}}:
      +u = Word.shr.pad(31n, xs)
      +v = Word.shr.pad(31n, ys)
      +p = bits(poly())
      +l = choose(32n, x, p)
      +r = choose(32n, y, p)
      +s = Word.shr.pad(31n, Word.xor(31n, xs, ys))
      +m = choose(32n, Bool.xor(x, y), p)
      +left = Word.xor(32n, s, m)
      +mid = Word.xor(32n, Word.xor(32n, u, v), Word.xor(32n, l, r))
      +right = Word.xor(32n, Word.xor(32n, u, l), Word.xor(32n, v, r))
      Equal.cong(Word(32n), U32, q => U32{q}, left, right, Equal.trans(Word(32n), left, mid, right,
        (%pad_xor(31n, xs, ys) : {left == Word.xor(32n, _, Word.xor(32n, l, r)) : Word(32n)}
         %choose_xor(32n, x, y, p) : {left == Word.xor(32n, s, _) : Word(32n)}
         {==}),
        xor_shuffle(32n, u, v, l, r)))

def linear(n: Nat, +a: U32, +b: U32) -> {advance(n, U32.xor(a, b)) == U32.xor(advance(n, a), advance(n, b)) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(U32, bit(U32.xor(a, b)), U32.xor(bit(a), bit(b)), bit_xor(a, b)) : {advance(p, _) == U32.xor(advance(p, bit(a)), advance(p, bit(b))) : U32}
      linear(p, bit(a), bit(b))
