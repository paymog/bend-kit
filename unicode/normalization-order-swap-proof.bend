import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./unicode.bend as U
import ./tables.bend as T
import ./normalization-jamo-proof.bend as J

def insert(+c: U32, +acc: String) -> String:
  U.order.put(acc, U.order.gt(acc, T.ccc(c)), c, T.ccc(c))

def not_back(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_lt(b, a) == False{} : Bool}:
  J.not_lt_word(b, a, N.le_of_lt(U32.to_nat(a), U32.to_nat(b), J.lt(a, b, h)))

def conflict(+k: U32, +l: U32, +h: U32, kl: {U32.is_lt(k, l) == True{} : Bool}, lh: {U32.is_lt(l, h) == True{} : Bool},
    kh: {U32.is_lt(k, h) == False{} : Bool}) -> Empty:
  +a = U32.to_nat(k)
  +b = U32.to_nat(l)
  +c = U32.to_nat(h)
  N.lt_irrefl(a)(N.lt_of_lt_of_le(a, c, a, N.lt_trans(a, b, c, J.lt(k, l, kl), J.lt(l, h, lh)), J.lower(k, h, kh)))

def head(+h: U32, s: String) -> String:
  SCon{Chr{h}, s}

def step(skip_low: Bool, skip_high: Bool, +c: U32, +d: U32, +h: U32, +rest: String,
    ec: {U32.is_lt(T.ccc(c), T.ccc(h)) == skip_low : Bool}, ed: {U32.is_lt(T.ccc(d), T.ccc(h)) == skip_high : Bool},
    +order: {U32.is_lt(T.ccc(c), T.ccc(d)) == True{} : Bool}, rec: {insert(c, insert(d, rest)) == insert(d, insert(c, rest)) : String}) ->
    {insert(c, U.order.put(head(h, rest), skip_high, d, T.ccc(d))) == insert(d, U.order.put(head(h, rest), skip_low, c, T.ccc(c))) : String}:
  match skip_low skip_high:
    case True{} True{}:
      +k = T.ccc(c)
      +l = T.ccc(d)
      %Equal.sym(Bool, U32.is_lt(k, T.ccc(h)), True{}, ec) : {U.order.put(head(h, insert(d, rest)), _, c, k) == insert(d, head(h, insert(c, rest))) : String}
      %Equal.sym(Bool, U32.is_lt(l, T.ccc(h)), True{}, ed) : {head(h, insert(c, insert(d, rest))) == U.order.put(head(h, insert(c, rest)), _, d, l) : String}
      Equal.cong(String, String, s => head(h, s), insert(c, insert(d, rest)), insert(d, insert(c, rest)), rec)
    case True{} False{}:
      +k = T.ccc(c)
      +l = T.ccc(d)
      +xs = head(h, rest)
      %Equal.sym(Bool, U32.is_lt(k, l), True{}, order) : {U.order.put(head(d, xs), _, c, k) == insert(d, head(h, insert(c, rest))) : String}
      %Equal.sym(Bool, U32.is_lt(l, T.ccc(h)), False{}, ed) : {head(d, insert(c, xs)) == U.order.put(head(h, insert(c, rest)), _, d, l) : String}
      %Equal.sym(Bool, U32.is_lt(k, T.ccc(h)), True{}, ec) : {head(d, U.order.put(xs, _, c, k)) == head(d, head(h, insert(c, rest))) : String}
      {==}
    case False{} True{}:
      Empty.absurd({insert(c, head(h, insert(d, rest))) == insert(d, head(c, head(h, rest))) : String}, conflict(T.ccc(c), T.ccc(d), T.ccc(h), order, ed, ec))
    case False{} False{}:
      +k = T.ccc(c)
      +l = T.ccc(d)
      +xs = head(h, rest)
      +reverse = not_back(k, l, order)
      %Equal.sym(Bool, U32.is_lt(k, l), True{}, order) : {U.order.put(head(d, xs), _, c, k) == insert(d, head(c, xs)) : String}
      %Equal.sym(Bool, U32.is_lt(l, k), False{}, reverse) : {head(d, insert(c, xs)) == U.order.put(head(c, xs), _, d, l) : String}
      %Equal.sym(Bool, U32.is_lt(k, T.ccc(h)), False{}, ec) : {head(d, U.order.put(xs, _, c, k)) == head(d, head(c, xs)) : String}
      {==}

def swap(acc: String, +c: U32, +d: U32, +order: {U32.is_lt(T.ccc(c), T.ccc(d)) == True{} : Bool}) ->
    {insert(c, insert(d, acc)) == insert(d, insert(c, acc)) : String}:
  match acc:
    case SNil{}:
      +k = T.ccc(c)
      +l = T.ccc(d)
      %Equal.sym(Bool, U32.is_lt(k, l), True{}, order) : {U.order.put(head(d, ""), _, c, k) == insert(d, head(c, "")) : String}
      %Equal.sym(Bool, U32.is_lt(l, k), False{}, not_back(k, l, order)) : {head(d, head(c, "")) == U.order.put(head(c, ""), _, d, l) : String}
      {==}
    case SCon{Chr{+h}, +tail}:
      step(U32.is_lt(T.ccc(c), T.ccc(h)), U32.is_lt(T.ccc(d), T.ccc(h)), c, d, h, tail, {==}, {==}, order, swap(tail, c, d, order))
