import Base
import ./tty.bend as Tty
import ./text.bend as T
import ./grapheme-proof.bend as G
import bend-kit-unicode@0.1.0.0/unicode.bend as U
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def word_left3(+n: Nat, +a: Word(n), +b: Word(n), +c: Word(n)) ->
    {Word.to_nat(n, Word.add(n, Word.add(n, a, b), c)) == Nat.mod(Nat.add(Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), Word.to_nat(n, c)), L.pow2(n)) : Nat}:
  +x = Word.to_nat(n, a)
  +y = Word.to_nat(n, b)
  +z = Word.to_nat(n, c)
  %Equal.sym(Nat, Word.to_nat(n, Word.add(n, Word.add(n, a, b), c)), Nat.mod(Nat.add(Word.to_nat(n, Word.add(n, a, b)), z), L.pow2(n)), L.word_add_mod(n, Word.add(n, a, b), c)) :
    {_ == Nat.mod(Nat.add(Nat.add(x, y), z), L.pow2(n)) : Nat}
  %Equal.sym(Nat, Word.to_nat(n, Word.add(n, a, b)), Nat.mod(Nat.add(x, y), L.pow2(n)), L.word_add_mod(n, a, b)) :
    {Nat.mod(Nat.add(_, z), L.pow2(n)) == Nat.mod(Nat.add(Nat.add(x, y), z), L.pow2(n)) : Nat}
  L.mod_add_left(Nat.add(x, y), z, L.pow2(n))

def word_right3(+n: Nat, +a: Word(n), +b: Word(n), +c: Word(n)) ->
    {Word.to_nat(n, Word.add(n, a, Word.add(n, b, c))) == Nat.mod(Nat.add(Word.to_nat(n, a), Nat.add(Word.to_nat(n, b), Word.to_nat(n, c))), L.pow2(n)) : Nat}:
  +x = Word.to_nat(n, a)
  +y = Word.to_nat(n, b)
  +z = Word.to_nat(n, c)
  %Equal.sym(Nat, Word.to_nat(n, Word.add(n, a, Word.add(n, b, c))), Nat.mod(Nat.add(x, Word.to_nat(n, Word.add(n, b, c))), L.pow2(n)), L.word_add_mod(n, a, Word.add(n, b, c))) :
    {_ == Nat.mod(Nat.add(x, Nat.add(y, z)), L.pow2(n)) : Nat}
  %Equal.sym(Nat, Word.to_nat(n, Word.add(n, b, c)), Nat.mod(Nat.add(y, z), L.pow2(n)), L.word_add_mod(n, b, c)) :
    {Nat.mod(Nat.add(x, _), L.pow2(n)) == Nat.mod(Nat.add(x, Nat.add(y, z)), L.pow2(n)) : Nat}
  L.mod_add_right(x, Nat.add(y, z), L.pow2(n))

def word_assoc(+n: Nat, +a: Word(n), +b: Word(n), +c: Word(n)) -> {Word.add(n, Word.add(n, a, b), c) == Word.add(n, a, Word.add(n, b, c)) : Word(n)}:
  +x = Word.to_nat(n, a)
  +y = Word.to_nat(n, b)
  +z = Word.to_nat(n, c)
  +l = Word.add(n, Word.add(n, a, b), c)
  +r = Word.add(n, a, Word.add(n, b, c))
  +p = Nat.mod(Nat.add(Nat.add(x, y), z), L.pow2(n))
  +q = Nat.mod(Nat.add(x, Nat.add(y, z)), L.pow2(n))
  L.word_to_nat_inj(n, l, r, Equal.trans(Nat, Word.to_nat(n, l), p, Word.to_nat(n, r), word_left3(n, a, b, c),
    Equal.trans(Nat, p, q, Word.to_nat(n, r), Equal.cong(Nat, Nat, v => Nat.mod(v, L.pow2(n)), Nat.add(Nat.add(x, y), z), Nat.add(x, Nat.add(y, z)), N.add_assoc(x, y, z)),
      Equal.sym(Nat, Word.to_nat(n, r), q, word_right3(n, a, b, c)))))

def word_comm(+n: Nat, +a: Word(n), +b: Word(n)) -> {Word.add(n, a, b) == Word.add(n, b, a) : Word(n)}:
  +x = Word.to_nat(n, a)
  +y = Word.to_nat(n, b)
  L.word_to_nat_inj(n, Word.add(n, a, b), Word.add(n, b, a),
    (%Equal.sym(Nat, Word.to_nat(n, Word.add(n, a, b)), Nat.mod(Nat.add(x, y), L.pow2(n)), L.word_add_mod(n, a, b)) : {_ == Word.to_nat(n, Word.add(n, b, a)) : Nat};
     %Equal.sym(Nat, Word.to_nat(n, Word.add(n, b, a)), Nat.mod(Nat.add(y, x), L.pow2(n)), L.word_add_mod(n, b, a)) : {Nat.mod(Nat.add(x, y), L.pow2(n)) == _ : Nat};
     Equal.cong(Nat, Nat, v => Nat.mod(v, L.pow2(n)), Nat.add(x, y), Nat.add(y, x), N.add_comm(x, y))))

def assoc(+a: U32, +b: U32, +c: U32) -> {U32.add(U32.add(a, b), c) == U32.add(a, U32.add(b, c)) : U32}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.add(32n, Word.add(32n, x, y), z), Word.add(32n, x, Word.add(32n, y, z)), word_assoc(32n, x, y, z))

def comm(+a: U32, +b: U32) -> {U32.add(a, b) == U32.add(b, a) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.add(32n, x, y), Word.add(32n, y, x), word_comm(32n, x, y))

def add_zero(+a: U32) -> {U32.add(a, 0) == a : U32}:
  match a:
    case U32{+x}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.add(32n, x, Word.zero(32n)), x, L.adc_zero(32n, x, False{}))

def fold_cat(+a: G.Clusters(), +b: G.Clusters(), +w: U32) -> {T.width.go(G.cat(a, b), w) == T.width.go(b, T.width.go(a, w)) : U32}:
  match a:
    case Nil{}: {==}
    case Con{+h, +t}: fold_cat(t, b, U32.add(w, T.cluster(h)))

def push_acc(+a: G.Clusters(), +x: U32, +w: U32) ->
    {T.width.go(a, U32.add(x, w)) == U32.add(x, T.width.go(a, w)) : U32}:
  match a:
    case Nil{}: {==}
    case Con{+h, +t}:
      +c = T.cluster(h)
      %Equal.sym(U32, U32.add(U32.add(x, w), c), U32.add(x, U32.add(w, c)), assoc(x, w, c)) :
        {T.width.go(t, _) == U32.add(x, T.width.go(t, U32.add(w, c))) : U32}
      push_acc(t, x, U32.add(w, c))

def plus(+a: G.Clusters(), +w: U32) -> {T.width.go(a, w) == U32.add(w, T.width.go(a, 0)) : U32}:
  %add_zero(w) : {T.width.go(a, _) == U32.add(w, T.width.go(a, 0)) : U32}
  push_acc(a, w, 0)

def append(+a: String, +b: String, e: G.Split(a, b)) ->
    {Tty.width(String.append(a, b)) == U32.add(Tty.width(a), Tty.width(b)) : U32}:
  +p = U.graphemes(a)
  +q = U.graphemes(b)
  %Equal.sym(G.Clusters(), U.graphemes(String.append(a, b)), G.cat(p, q), e) :
    {T.width.go(_, 0) == U32.add(T.width.go(p, 0), T.width.go(q, 0)) : U32}
  %Equal.sym(U32, T.width.go(G.cat(p, q), 0), T.width.go(q, T.width.go(p, 0)), fold_cat(p, q, 0)) :
    {_ == U32.add(T.width.go(p, 0), T.width.go(q, 0)) : U32}
  plus(q, T.width.go(p, 0))
