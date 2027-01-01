import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./bits.bend as B
import ./field-proof.bend as F

def word_bit(x: Bool) -> U32:
  Bool.pick(U32, x, 1, 0)

def low_bit(v: U32) -> Bool:
  U32.is_eq(U32.and(v, 1), 1)

def low_word(x: Bool, +t: Word(31n)) -> {U32.and(U32{WCon{x, t}}, 1) == word_bit(x) : U32}:
  match x:
    case False{}: F.and_mask_word(U32{WCon{False{}, t}}, 1)
    case True{}: F.and_mask_word(U32{WCon{True{}, t}}, 1)

def bit_word(x: Bool) -> {word_bit(x) == word_bit(U32.is_eq(word_bit(x), 1)) : U32}:
  match x:
    case False{}: {==}
    case True{}: {==}

def extract(+v: U32) -> {U32.and(v, 1) == word_bit(low_bit(v)) : U32}:
  match v:
    case U32{WCon{+x, +t}}:
      %Equal.sym(U32, U32.and(U32{WCon{x, t}}, 1), word_bit(x), low_word(x, t)) : {_ == word_bit(U32.is_eq(_, 1)) : U32}
      bit_word(x)

def bits(k: Nat, +v: U32) -> List<&2, Bool>:
  match k:
    case 0n: Nil{}
    case 1n+ +p: Con{low_bit(v), bits(p, U32.shrn(v, 1n))}

def eval(xs: List<&2, Bool>) -> U32:
  match xs:
    case Nil{}: 0
    case Con{x, tail}: U32.or(U32.shl(eval(tail)), word_bit(x))

def reverse(xs: List<&2, Bool>, acc: List<&2, Bool>) -> List<&2, Bool>:
  match xs:
    case Nil{}: acc
    case Con{x, tail}: reverse(tail, Con{x, acc})

def represent(k: Nat, +v: U32, +acc: List<&2, Bool>) -> {B.rev(k, v, eval(acc)) == eval(reverse(bits(k, v), acc)) : U32}:
  match k:
    case 0n: {==}
    case 1n+ +p:
      +x = low_bit(v)
      %Equal.sym(U32, U32.and(v, 1), word_bit(x), extract(v)) :
        {B.rev(p, U32.shrn(v, 1n), U32.or(U32.shl(eval(acc)), _)) == eval(reverse(bits(p, U32.shrn(v, 1n)), Con{x, acc})) : U32}
      represent(p, U32.shrn(v, 1n), Con{x, acc})

def split(xs: List<&2, Bool>, +ys: List<&2, Bool>, +acc: List<&2, Bool>) ->
    {reverse(List.append(&2, Bool, xs, ys), acc) == reverse(ys, reverse(xs, acc)) : List<&2, Bool>}:
  match xs:
    case Nil{}: {==}
    case Con{b, tail}: split(tail, ys, Con{b, acc})

def onto(xs: List<&2, Bool>, +a: List<&2, Bool>, +b: List<&2, Bool>) ->
    {reverse(xs, List.append(&2, Bool, a, b)) == List.append(&2, Bool, reverse(xs, a), b) : List<&2, Bool>}:
  match xs:
    case Nil{}: {==}
    case Con{x, tail}: onto(tail, Con{x, a}, b)

def flip(xs: List<&2, Bool>, +acc: List<&2, Bool>) ->
    {reverse(reverse(xs, acc), Nil{}) == reverse(acc, xs) : List<&2, Bool>}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +tail}: flip(tail, Con{x, acc})

def width(k: Nat, +v: U32) -> {List.length(&2, Bool, bits(k, v)) == k : Nat}:
  match k:
    case 0n: {==}
    case 1n+ +p:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bool, bits(p, U32.shrn(v, 1n))), p, width(p, U32.shrn(v, 1n)))

def reverse_width(xs: List<&2, Bool>, +acc: List<&2, Bool>) ->
    {List.length(&2, Bool, reverse(xs, acc)) == Nat.add(List.length(&2, Bool, xs), List.length(&2, Bool, acc)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +tail}:
      %N.add_succ(List.length(&2, Bool, tail), List.length(&2, Bool, acc)) : {List.length(&2, Bool, reverse(tail, Con{x, acc})) == _ : Nat}
      reverse_width(tail, Con{x, acc})

def reversed_width(+xs: List<&2, Bool>) -> {List.length(&2, Bool, reverse(xs, Nil{})) == List.length(&2, Bool, xs) : Nat}:
  Equal.trans(Nat, List.length(&2, Bool, reverse(xs, Nil{})), Nat.add(List.length(&2, Bool, xs), 0n), List.length(&2, Bool, xs),
    reverse_width(xs, Nil{}), N.add_zero(List.length(&2, Bool, xs)))