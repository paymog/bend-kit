import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B
import ./prefix-model.bend as M

def low(+d: Nat, k: Nat) -> Word(d):
  match d k:
    case 0n _:
      WNil{}
    case 1n+p 0n:
      WCon{False{}, low(p, 0n)}
    case 1n+p 1n+q:
      WCon{True{}, low(p, q)}

def pad.low(+d: Nat, +k: Nat, h: N.le(k, d)) ->
  {Word.shr.pad(d, low(d, k)) == low(1n+d, k) : Word(1n+d)}:
  match d k:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({Word.shr.pad(0n, low(0n, 1n+q)) == low(1n, 1n+q) : Word(1n)}, B.false_ne_true()(h))
    case 1n+ +p 0n:
      Equal.cong(Word(1n+p), Word(2n+p), t => WCon{False{}, t}, Word.shr.pad(p, low(p, 0n)), low(1n+p, 0n), pad.low(p, 0n, N.zero_le(p)))
    case 1n+ +p 1n+ +q:
      Equal.cong(Word(1n+p), Word(2n+p), t => WCon{True{}, t}, Word.shr.pad(p, low(p, q)), low(1n+p, q), pad.low(p, q, N.le_of_succ_le_succ(q, p, h)))

def pred(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      p

def shr.low(+d: Nat, +k: Nat, h: N.le(k, d)) -> {Word.shr(d, low(d, k)) == low(d, pred(k)) : Word(d)}:
  match d k:
    case 0n _:
      {==}
    case 1n+ +p 0n:
      pad.low(p, 0n, N.zero_le(p))
    case 1n+ +p 1n+ +q:
      pad.low(p, q, N.le_of_succ_le_succ(q, p, h))

def sub.next(+d: Nat, +k: Nat) -> {Nat.sub(d, 1n+k) == pred(Nat.sub(d, k)) : Nat}:
  match d k:
    case 0n _:
      {==}
    case 1n+ +p 0n:
      %Equal.sym(Nat, Nat.sub(p, 0n), p, N.sub_zero(p)) : {_ == pred(Nat.sub(1n+p, 0n)) : Nat}
      %Equal.sym(Nat, Nat.sub(1n+p, 0n), 1n+p, N.sub_zero(1n+p)) : {p == pred(_) : Nat}
      {==}
    case 1n+p 1n+q:
      sub.next(p, q)

def shift(+d: Nat, k: Nat, +w: Word(d)) -> Word(d):
  match k:
    case 0n:
      w
    case 1n+p:
      Word.shr(d, shift(d, p, w))

def shift.low(+d: Nat, +k: Nat) -> {shift(d, k, low(d, d)) == low(d, Nat.sub(d, k)) : Word(d)}:
  match k:
    case 0n:
      Equal.cong(Nat, Word(d), q => low(d, q), d, Nat.sub(d, 0n), N.sub_zero_sym(d))
    case 1n+ +p:
      +rem = Nat.sub(d, p)
      %Equal.sym(Word(d), shift(d, p, low(d, d)), low(d, rem), shift.low(d, p)) :
        {Word.shr(d, _) == low(d, Nat.sub(d, 1n+p)) : Word(d)}
      %Equal.sym(Nat, Nat.sub(d, 1n+p), pred(rem), sub.next(d, p)) :
        {Word.shr(d, low(d, rem)) == low(d, _) : Word(d)}
      shr.low(d, rem, N.sub_le(d, p))

def shift.u32(+k: Nat, +w: Word(32n)) -> {U32.shrn(U32{w}, k) == U32{shift(32n, k, w)} : U32}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(U32, U32, a => U32.shr(a), U32.shrn(U32{w}, p), U32{shift(32n, p, w)}, shift.u32(p, w))

def mask(+k: Nat) -> {U32.not(U32.shrn(4294967295, k)) == U32{Word.not(32n, low(32n, Nat.sub(32n, k)))} : U32}:
  %Equal.sym(U32, U32.shrn(U32{low(32n, 32n)}, k), U32{shift(32n, k, low(32n, 32n))}, shift.u32(k, low(32n, 32n))) :
    {U32.not(_) == U32{Word.not(32n, low(32n, Nat.sub(32n, k)))} : U32}
  Equal.cong(Word(32n), U32, a => U32{Word.not(32n, a)}, shift(32n, k, low(32n, 32n)), low(32n, Nat.sub(32n, k)), shift.low(32n, k))

def bit.keep(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def bit.clear(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def apply(+d: Nat, skip: Nat, a: Word(d)) -> Word(d):
  Word.and(d, a, Word.not(d, low(d, skip)))

def apply.all(+d: Nat, +a: Word(d)) -> {apply(d, 0n, a) == a : Word(d)}:
  match d:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+ +p:
      match a:
        case WCon{+b, +t}:
          %Equal.sym(Bool, Bool.and(b, True{}), b, bit.keep(b)) : {WCon{_, apply(p, 0n, t)} == WCon{b, t} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), x => WCon{b, x}, apply(p, 0n, t), t, apply.all(p, t))

def apply.clear(+d: Nat, +k: Nat, +b: Bool, +t: Word(d)) ->
  {apply(1n+d, 1n+k, WCon{b, t}) == WCon{False{}, apply(d, k, t)} : Word(1n+d)}:
  Equal.cong(Bool, Word(1n+d), x => WCon{x, apply(d, k, t)}, Bool.and(b, False{}), False{}, bit.clear(b))

def cmp.clear(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def apply.compare(+d: Nat, +skip: Nat, +a: Word(d), +b: Word(d)) ->
  {Cmp.is_eq(Word.cmp(d, apply(d, skip, a), apply(d, skip, b))) == M.equal.high(d, skip, a, b) : Bool}:
  match d skip:
    case 0n _:
      {==}
    case 1n+ +p 0n:
      %Equal.sym(Word(1n+p), apply(1n+p, 0n, a), a, apply.all(1n+p, a)) :
        {Cmp.is_eq(Word.cmp(1n+p, _, apply(1n+p, 0n, b))) == M.equal.high(1n+p, 0n, a, b) : Bool}
      %Equal.sym(Word(1n+p), apply(1n+p, 0n, b), b, apply.all(1n+p, b)) :
        {Cmp.is_eq(Word.cmp(1n+p, a, _)) == M.equal.high(1n+p, 0n, a, b) : Bool}
      {==}
    case 1n+ +p 1n+ +k:
      match a b:
        case WCon{+x, +xs} WCon{+y, +ys}:
          %Equal.sym(Word(1n+p), apply(1n+p, 1n+k, WCon{x, xs}), WCon{False{}, apply(p, k, xs)}, apply.clear(p, k, x, xs)) :
            {Cmp.is_eq(Word.cmp(1n+p, _, apply(1n+p, 1n+k, WCon{y, ys}))) == M.equal.high(p, k, xs, ys) : Bool}
          %Equal.sym(Word(1n+p), apply(1n+p, 1n+k, WCon{y, ys}), WCon{False{}, apply(p, k, ys)}, apply.clear(p, k, y, ys)) :
            {Cmp.is_eq(Word.cmp(1n+p, WCon{False{}, apply(p, k, xs)}, _)) == M.equal.high(p, k, xs, ys) : Bool}
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, apply(p, k, xs), apply(p, k, ys)))),
            Cmp.is_eq(Word.cmp(p, apply(p, k, xs), apply(p, k, ys))), cmp.clear(Word.cmp(p, apply(p, k, xs), apply(p, k, ys)))) :
            {_ == M.equal.high(p, k, xs, ys) : Bool}
          apply.compare(p, k, xs, ys)
