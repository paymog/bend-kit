import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./unicode.bend as U
import ./tables.bend as T
import ./normalization-fixed-proof.bend as F
import ./normalization-order-proof.bend as O
import ./normalization-jamo-proof.bend as Word

def put(+c: U32, acc: String) -> String:
  U.nfd.put(U32.is_eq(T.ccc(c), 0), acc, c, T.ccc(c))

def load(s: String, acc: String) -> String:
  match s:
    case SNil{}: acc
    case SCon{Chr{+c}, tail}: put(c, load(tail, acc))

def reverse_push(s: String, +tail: String, +acc: String) -> {U.nfd.push(String.reverse.go(s, tail), acc) == U.nfd.push(tail, load(s, acc)) : String}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +rest}: reverse_push(rest, SCon{Chr{c}, tail}, acc)

def put_known(starter: Bool, +c: U32, +tail: String, h: O.ordered(tail, Bool.pick(Maybe<&2, U32>, starter, None{}, Some{T.ccc(c)}))) ->
    {U.nfd.put(starter, tail, c, T.ccc(c)) == SCon{Chr{c}, tail} : String}:
  match starter tail:
    case True{} _: {==}
    case False{} SNil{}: {==}
    case False{} SCon{Chr{+x}, +rest}:
      (room, _) = h
      +k = T.ccc(c)
      +q = T.ccc(x)
      +le : N.le(U32.to_nat(q), U32.to_nat(k)) = (%L.u32_is_le_nat(q, k) : {_ == True{} : Bool}; room)
      %Equal.sym(Bool, U32.is_lt(k, q), False{}, Word.not_lt_word(k, q, le)) :
        {U.order.put(SCon{Chr{x}, rest}, _, c, k) == SCon{Chr{c}, SCon{Chr{x}, rest}} : String}
      {==}

def repeat_head(+c: U32, +tail: String, h: O.ordered(tail, O.ceiling(T.ccc(c))), e: {load(tail, "") == tail : String}) ->
    {load(SCon{Chr{c}, tail}, "") == SCon{Chr{c}, tail} : String}:
  %Equal.sym(String, load(tail, ""), tail, e) : {put(c, _) == SCon{Chr{c}, tail} : String}
  put_known(U32.is_eq(T.ccc(c), 0), c, tail, h)

def repeat(s: String, +upper: Maybe<&2, U32>, h: O.ordered(s, upper)) -> {load(s, "") == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +tail}:
      (r, +rest) = h
      repeat_head(c, tail, rest, repeat(tail, O.ceiling(T.ccc(c)), rest))

def fixed_push(s: String, +acc: String, h: F.fixed(s)) -> {U.nfd.go(s, acc) == String.reverse(U.nfd.push(s, acc)) : String}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +tail}:
      (eq, rest) = h
      %Equal.sym(String, U.decomp(c), F.one(c), eq) : {U.nfd.go(tail, U.nfd.push(_, acc)) == String.reverse(U.nfd.push(tail, put(c, acc))) : String}
      fixed_push(tail, put(c, acc), rest)
