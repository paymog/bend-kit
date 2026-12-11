import Base
import ./LAWS.bend as Laws
import ./lemmas.bend as L

def odd_bit(b: Bool, n: Nat) -> {Laws.nat_odd(L.bit(b, n)) == b : Bool}:
  match b n:
    case False{} 0n: {==}
    case True{} 0n: {==}
    case False{} 1n+p: odd_bit(False{}, p)
    case True{} 1n+p: odd_bit(True{}, p)

def half_succ(+b: Bool, +n: Nat, h: {Laws.nat_half(L.bit(b, n)) == n : Nat}) ->
  {1n+Laws.nat_half(L.bit(b, n)) == 1n+n : Nat}:
  Equal.cong(Nat, Nat, p => 1n+p, Laws.nat_half(L.bit(b, n)), n, h)

def half_bit(b: Bool, n: Nat) -> {Laws.nat_half(L.bit(b, n)) == n : Nat}:
  match b n:
    case False{} 0n: {==}
    case True{} 0n: {==}
    case False{} 1n++p: half_succ(False{}, p, half_bit(False{}, p))
    case True{} 1n++p: half_succ(True{}, p, half_bit(True{}, p))

def zip_step(~f: Bool -> Bool -> Bool, +n: Nat, +a: Bool, +b: Bool, +x: Nat, +y: Nat, +out: Nat,
  h: {out == Laws.nat_zip(~f, n, x, y) : Nat}) ->
  {L.bit(f(a, b), out) == Laws.nat_zip(~f, 1n+n, L.bit(a, x), L.bit(b, y)) : Nat}:
  +xa = L.bit(a, x)
  +yb = L.bit(b, y)
  %Equal.sym(Bool, Laws.nat_odd(xa), a, odd_bit(a, x)) :
    {L.bit(f(a, b), out) == L.bit(f(_, Laws.nat_odd(yb)), Laws.nat_zip(~f, n, Laws.nat_half(xa), Laws.nat_half(yb))) : Nat}
  %Equal.sym(Bool, Laws.nat_odd(yb), b, odd_bit(b, y)) :
    {L.bit(f(a, b), out) == L.bit(f(a, _), Laws.nat_zip(~f, n, Laws.nat_half(xa), Laws.nat_half(yb))) : Nat}
  %Equal.sym(Nat, Laws.nat_half(xa), x, half_bit(a, x)) :
    {L.bit(f(a, b), out) == L.bit(f(a, b), Laws.nat_zip(~f, n, _, Laws.nat_half(yb))) : Nat}
  %Equal.sym(Nat, Laws.nat_half(yb), y, half_bit(b, y)) :
    {L.bit(f(a, b), out) == L.bit(f(a, b), Laws.nat_zip(~f, n, x, _)) : Nat}
  Equal.cong(Nat, Nat, t => L.bit(f(a, b), t), out, Laws.nat_zip(~f, n, x, y), h)

type Op is Data:
  And{}
  Or{}
  Xor{}

def bit_op(o: Op) -> Bool -> Bool -> Bool:
  match o:
    case And{}: Bool.and
    case Or{}: Bool.or
    case Xor{}: Bool.xor

def word_op(o: Op, +n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  match o:
    case And{}: Word.and(n, a, b)
    case Or{}: Word.or(n, a, b)
    case Xor{}: Word.xor(n, a, b)

def op_cons(o: Op, +n: Nat, +a: Bool, +b: Bool, +x: Word(n), +y: Word(n)) ->
  {word_op(o, 1n+n, WCon{a, x}, WCon{b, y}) == WCon{bit_op(o, a, b), word_op(o, n, x, y)} : Word(1n+n)}:
  match o:
    case And{}: {==}
    case Or{}: {==}
    case Xor{}: {==}

def zip_word(~o: Op, n: Nat, +x: Word(n), +y: Word(n)) ->
  {Word.to_nat(n, word_op(o, n, x, y)) == Laws.nat_zip(~bit_op(o), n, Word.to_nat(n, x), Word.to_nat(n, y)) : Nat}:
  match n:
    case 0n: {==}
    case 1n++p:
      match x y:
        case WCon{+a, +u} WCon{+b, +v}:
          +t = word_op(o, p, u, v)
          %Equal.sym(Word(1n+p), word_op(o, 1n+p, WCon{a, u}, WCon{b, v}), WCon{bit_op(o, a, b), t}, op_cons(o, p, a, b, u, v)) :
            {Word.to_nat(1n+p, _) == Laws.nat_zip(~bit_op(o), 1n+p, Word.to_nat(1n+p, WCon{a, u}), Word.to_nat(1n+p, WCon{b, v})) : Nat}
          %L.to_nat_con(p, bit_op(o, a, b), t) :
            {_ == Laws.nat_zip(~bit_op(o), 1n+p, Word.to_nat(1n+p, WCon{a, u}), Word.to_nat(1n+p, WCon{b, v})) : Nat}
          %L.to_nat_con(p, a, u) :
            {L.bit(bit_op(o, a, b), Word.to_nat(p, t)) == Laws.nat_zip(~bit_op(o), 1n+p, _, Word.to_nat(1n+p, WCon{b, v})) : Nat}
          %L.to_nat_con(p, b, v) :
            {L.bit(bit_op(o, a, b), Word.to_nat(p, t)) == Laws.nat_zip(~bit_op(o), 1n+p, L.bit(a, Word.to_nat(p, u)), _) : Nat}
          zip_step(~bit_op(o), p, a, b, Word.to_nat(p, u), Word.to_nat(p, v), Word.to_nat(p, t), zip_word(~o, p, u, v))

def pad_value(n: Nat, +w: Word(n)) -> {Word.to_nat(1n+n, Word.shr.pad(n, w)) == Word.to_nat(n, w) : Nat}:
  match n:
    case 0n: {==}
    case 1n++p:
      match w:
        case WCon{+b, +t}:
          %L.to_nat_con(1n+p, b, Word.shr.pad(p, t)) : {_ == Word.to_nat(1n+p, WCon{b, t}) : Nat}
          %L.to_nat_con(p, b, t) : {L.bit(b, Word.to_nat(1n+p, Word.shr.pad(p, t))) == _ : Nat}
          Equal.cong(Nat, Nat, q => L.bit(b, q), Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t), pad_value(p, t))

def shr_value(n: Nat, +w: Word(n)) -> {Word.to_nat(n, Word.shr(n, w)) == Laws.nat_half(Word.to_nat(n, w)) : Nat}:
  match n:
    case 0n: {==}
    case 1n++p:
      match w:
        case WCon{+b, +t}:
          %Equal.sym(Nat, Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t), pad_value(p, t)) :
            {_ == Laws.nat_half(Word.to_nat(1n+p, WCon{b, t})) : Nat}
          %L.to_nat_con(p, b, t) : {Word.to_nat(p, t) == Laws.nat_half(_) : Nat}
          Equal.sym(Nat, Laws.nat_half(L.bit(b, Word.to_nat(p, t))), Word.to_nat(p, t), half_bit(b, Word.to_nat(p, t)))
