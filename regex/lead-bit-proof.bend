import Base
import bend-mathlib@0.8.0.0/nat.bend as N

# Observe the kth little-endian bit without shifting the full word.
def bit(d: Nat, k: Nat, w: Word(d)) -> Bool:
  match d:
    case 0n:
      False{}
    case 1n+p:
      match k w:
        case 0n WCon{h, _}:
          h
        case 1n+j WCon{_, t}:
          bit(p, j, t)

def pad(+d: Nat, +k: Nat, +w: Word(d)) -> {bit(1n+d, k, Word.shr.pad(d, w)) == bit(d, k, w) : Bool}:
  match d:
    case 0n:
      match k:
        case 0n:
          {==}
        case 1n+j:
          {==}
    case 1n+p:
      match k w:
        case 0n WCon{_, _}:
          {==}
        case 1n+j WCon{_, t}:
          pad(p, j, t)

def shr(+d: Nat, +k: Nat, +w: Word(d)) -> {bit(d, k, Word.shr(d, w)) == bit(d, 1n+k, w) : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{_, t}:
          pad(p, k, t)

def word(v: U32) -> Word(32n):
  match v:
    case U32{w}:
      w

def shr.word(+v: U32) -> {word(U32.shr(v)) == Word.shr(32n, word(v)) : Word(32n)}:
  match v:
    case U32{_}:
      {==}

def shrn(+k: Nat, +j: Nat, +v: U32) -> {bit(32n, j, word(U32.shrn(v, k))) == bit(32n, Nat.add(k, j), word(v)) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +x = U32.shrn(v, p)
      %Equal.sym(Word(32n), word(U32.shr(x)), Word.shr(32n, word(x)), shr.word(x)) : {bit(32n, j, _) == bit(32n, Nat.add(1n+p, j), word(v)) : Bool}
      %Equal.sym(Bool, bit(32n, j, Word.shr(32n, word(x))), bit(32n, 1n+j, word(x)), shr(32n, j, word(x))) : {_ == bit(32n, Nat.add(1n+p, j), word(v)) : Bool}
      %N.add_succ(p, j) : {bit(32n, 1n+j, word(x)) == bit(32n, _, word(v)) : Bool}
      shrn(p, 1n+j, v)

def masked(+d: Nat, +w: Word(d)) -> {Word.and(d, w, Word.zero(d)) == Word.zero(d) : Word(d)}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          %masked(p, t) : {WCon{False{}, Word.and(p, t, Word.zero(p))} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, +t}:
          %masked(p, t) : {WCon{False{}, Word.and(p, t, Word.zero(p))} == WCon{False{}, _} : Word(1n+p)}
          {==}

def low(+v: U32) -> {U32.is_ne(U32.and(v, 1), 0) == bit(32n, 0n, word(v)) : Bool}:
  match v:
    case U32{WCon{False{}, +t}}:
      %Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), masked(31n, t)) :
        {U32.is_ne(U32{WCon{False{}, _}}, 0) == False{} : Bool}
      {==}
    case U32{WCon{True{}, +t}}:
      %Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), masked(31n, t)) :
        {U32.is_ne(U32{WCon{True{}, _}}, 0) == True{} : Bool}
      {==}

def observed(+k: Nat, +v: U32) -> {U32.is_ne(U32.and(U32.shrn(v, k), 1), 0) == bit(32n, k, word(v)) : Bool}:
  +x = U32.shrn(v, k)
  %Equal.sym(Bool, U32.is_ne(U32.and(x, 1), 0), bit(32n, 0n, word(x)), low(x)) : {_ == bit(32n, k, word(v)) : Bool}
  %N.add_zero(k) : {bit(32n, 0n, word(x)) == bit(32n, _, word(v)) : Bool}
  shrn(k, 0n, v)

def or(+d: Nat, +k: Nat, +a: Word(d), +b: Word(d)) ->
    {bit(d, k, Word.or(d, a, b)) == Bool.or(bit(d, k, a), bit(d, k, b)) : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      match k a b:
        case 0n WCon{_, _} WCon{_, _}:
          {==}
        case 1n+j WCon{_, at} WCon{_, bt}:
          or(p, j, at, bt)

def and(+d: Nat, +k: Nat, +a: Word(d), +b: Word(d)) ->
    {bit(d, k, Word.and(d, a, b)) == Bool.and(bit(d, k, a), bit(d, k, b)) : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      match k a b:
        case 0n WCon{_, _} WCon{_, _}:
          {==}
        case 1n+j WCon{_, at} WCon{_, bt}:
          and(p, j, at, bt)

def not(+d: Nat, +k: Nat, +a: Word(d), inside: N.lt(k, d)) ->
    {bit(d, k, Word.not(d, a)) == Bool.not(bit(d, k, a)) : Bool}:
  match d:
    case 0n:
      Empty.absurd({False{} == True{} : Bool}, N.lt_zero(k)(inside))
    case 1n+p:
      match k a:
        case 0n WCon{_, _}:
          {==}
        case 1n+j WCon{_, t}:
          not(p, j, t, inside)

def zero(+d: Nat, +k: Nat) -> {bit(d, k, Word.zero(d)) == False{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      match k:
        case 0n:
          {==}
        case 1n+j:
          zero(p, j)

def ones(+d: Nat, +k: Nat) -> {bit(d, k, Word.not(d, Word.zero(d))) == Nat.is_lt(k, d) : Bool}:
  match d:
    case 0n:
      match k:
        case 0n:
          {==}
        case 1n+j:
          {==}
    case 1n+p:
      match k:
        case 0n:
          {==}
        case 1n+j:
          ones(p, j)

def put.head(+d: Nat, +c: Bool, +w: Word(d)) -> {bit(d, 0n, Word.shl.put(d, c, w)) == Bool.and(Nat.is_lt(0n, d), c) : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{_, _}:
          {==}

def put.succ(+d: Nat, +k: Nat, +c: Bool, +w: Word(d)) ->
    {bit(d, 1n+k, Word.shl.put(d, c, w)) == Bool.and(Nat.is_lt(1n+k, d), bit(d, k, w)) : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      match k w:
        case 0n WCon{h, t}:
          put.head(p, h, t)
        case 1n+j WCon{h, t}:
          put.succ(p, j, h, t)

def shl.zero(+d: Nat, +w: Word(d)) -> {bit(d, 0n, Word.shl(d, w)) == False{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{_, _}:
          {==}

def shl.succ(+d: Nat, +j: Nat, +w: Word(d), h: N.lt(1n+j, d)) ->
    {bit(d, 1n+j, Word.shl(d, w)) == bit(d, j, w) : Bool}:
  match d:
    case 0n:
      Empty.absurd({False{} == False{} : Bool}, N.lt_zero(1n+j)(h))
    case 1n+p:
      match w:
        case WCon{+x, +t}:
          %h : {bit(p, j, Word.shl.put(p, x, t)) == Bool.and(_, bit(1n+p, j, WCon{x, t})) : Bool}
          put.succ(1n+p, j, False{}, WCon{x, t})

def shl.word(+v: U32) -> {word(U32.shl(v)) == Word.shl(32n, word(v)) : Word(32n)}:
  match v:
    case U32{_}:
      {==}

def shln(+k: Nat, +j: Nat, +v: U32, +inside: N.lt(j, 32n)) ->
    {bit(32n, j, word(U32.shln(v, k))) == Bool.and(Nat.is_le(k, j), bit(32n, Nat.sub(j, k), word(v))) : Bool}:
  match k:
    case 0n:
      %Equal.sym(Bool, Nat.is_le(0n, j), True{}, N.zero_le(j)) : {bit(32n, j, word(v)) == Bool.and(_, bit(32n, Nat.sub(j, 0n), word(v))) : Bool}
      %Equal.sym(Nat, Nat.sub(j, 0n), j, N.sub_zero(j)) : {bit(32n, j, word(v)) == bit(32n, _, word(v)) : Bool}
      {==}
    case 1n+p:
      match j:
        case 0n:
          +x = U32.shln(v, p)
          %Equal.sym(Word(32n), word(U32.shl(x)), Word.shl(32n, word(x)), shl.word(x)) : {bit(32n, 0n, _) == False{} : Bool}
          shl.zero(32n, word(x))
        case 1n+q:
          +x = U32.shln(v, p)
          %Equal.sym(Word(32n), word(U32.shl(x)), Word.shl(32n, word(x)), shl.word(x)) :
            {bit(32n, 1n+q, _) == Bool.and(Nat.is_le(p, q), bit(32n, Nat.sub(q, p), word(v))) : Bool}
          %Equal.sym(Bool, bit(32n, 1n+q, Word.shl(32n, word(x))), bit(32n, q, word(x)), shl.succ(32n, q, word(x), inside)) :
            {_ == Bool.and(Nat.is_le(p, q), bit(32n, Nat.sub(q, p), word(v))) : Bool}
          shln(p, q, v, N.lt_trans(q, 1n+q, 32n, N.lt_succ_self(q), inside))
