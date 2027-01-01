import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./unicode.bend as U
import ./tables.bend as T
import ./normalization-fixed-proof.bend as Fixed

def lt(+a: U32, +b: U32, yes: {U32.is_lt(a, b) == True{} : Bool}) -> N.lt(U32.to_nat(a), U32.to_nat(b)):
  %L.u32_is_lt_nat(a, b) : {_ == True{} : Bool}
  yes

def lower(+a: U32, +b: U32, h: {U32.is_lt(a, b) == False{} : Bool}) -> N.le(U32.to_nat(b), U32.to_nat(a)):
  N.le_of_not_lt(U32.to_nat(a), U32.to_nat(b), (%L.u32_is_lt_nat(a, b) : {_ == False{} : Bool}; h))

def lt_word(+a: U32, +b: U32, h: N.lt(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_lt(a, b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), L.u32_is_lt_nat(a, b)) : {_ == True{} : Bool}
  h

def not_lt(increasing: Bool, +a: Nat, +b: Nat, seen: {Nat.is_lt(a, b) == increasing : Bool}, h: N.le(b, a)) ->
    {increasing == False{} : Bool}:
  match increasing:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool}, N.lt_irrefl(a)(N.lt_of_lt_of_le(a, b, a, seen, h)))

def not_lt_word(+a: U32, +b: U32, h: N.le(U32.to_nat(b), U32.to_nat(a))) -> {U32.is_lt(a, b) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), L.u32_is_lt_nat(a, b)) : {_ == False{} : Bool}
  not_lt(Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(a), U32.to_nat(b), {==}, h)

def hi(+c: U32, +k: U32, h: N.lt(U32.to_nat(c), U32.to_nat(6918)), e: {U32.is_lt(6918, k) == True{} : Bool}) -> {U32.is_lt(c, k) == True{} : Bool}:
  lt_word(c, k, N.lt_trans(U32.to_nat(c), U32.to_nat(6918), U32.to_nat(k), h, lt(6918, k, e)))

def lo(+c: U32, +k: U32, h: N.le(U32.to_nat(4135), U32.to_nat(c)), e: {U32.is_lt(4135, k) == False{} : Bool}) -> {U32.is_lt(c, k) == False{} : Bool}:
  not_lt_word(c, k, N.le_trans(U32.to_nat(k), U32.to_nat(4135), U32.to_nat(c), lower(4135, k, e), h))

def table(+c: U32, +a: N.le(U32.to_nat(4135), U32.to_nat(c)), +b: N.lt(U32.to_nat(c), U32.to_nat(6918))) -> {T.dec(c) == Fixed.one(c) : String}:
  %Equal.sym(Bool, U32.is_lt(c, 12467), True{}, hi(c, 12467, b, {==})) : {T.dec.n2309(_, c) == Fixed.one(c) : String}
  %Equal.sym(Bool, U32.is_lt(c, 7733), True{}, hi(c, 7733, b, {==})) : {T.dec.n1153(_, c) == Fixed.one(c) : String}
  %Equal.sym(Bool, U32.is_lt(c, 895), False{}, lo(c, 895, a, {==})) : {T.dec.n575(_, c) == Fixed.one(c) : String}
  %Equal.sym(Bool, U32.is_lt(c, 2654), False{}, lo(c, 2654, a, {==})) : {T.dec.n574(_, c) == Fixed.one(c) : String}
  %Equal.sym(Bool, U32.is_lt(c, 6919), True{}, hi(c, 6919, b, {==})) : {T.dec.n573(_, c) == Fixed.one(c) : String}
  %Equal.sym(Bool, U32.is_lt(c, 3907), False{}, lo(c, 3907, a, {==})) : {T.dec.n500(_, c) == Fixed.one(c) : String}
  %Equal.sym(Bool, U32.is_lt(c, 3961), False{}, lo(c, 3961, a, {==})) : {T.dec.n499(_, c) == Fixed.one(c) : String}
  %Equal.sym(Bool, U32.is_lt(c, 4007), False{}, lo(c, 4007, a, {==})) : {T.dec.n498(_, c) == Fixed.one(c) : String}
  %Equal.sym(Bool, U32.is_lt(c, 4025), False{}, lo(c, 4025, a, {==})) : {T.dec.n497(_, c) == Fixed.one(c) : String}
  %Equal.sym(Bool, U32.is_lt(c, 4134), False{}, lo(c, 4134, a, {==})) : {T.dec.n496(_, c) == Fixed.one(c) : String}
  %Equal.sym(Bool, U32.is_lt(c, 4135), False{}, not_lt_word(c, 4135, a)) : {T.dec.n495(_, c) == Fixed.one(c) : String}
  %Equal.sym(Bool, U32.is_lt(c, 6918), True{}, lt_word(c, 6918, b)) : {T.dec.n494(_, c) == Fixed.one(c) : String}
  {==}

def sub_floor(+x: Nat, +y: Nat, +a: Nat, h: N.le(Nat.add(x, y), a)) -> N.le(y, Nat.sub(a, x)):
  %N.add_sub_cancel(y, x) : N.le(_, Nat.sub(a, x))
  N.sub_le_sub_right(Nat.add(y, x), a, (%N.add_comm(x, y) : N.le(_, a); h), x)

def outside(+c: U32, +start: U32, +size: U32, small: N.lt(U32.to_nat(c), U32.to_nat(start)),
    bound: N.le(Nat.add(U32.to_nat(start), U32.to_nat(size)), L.pow2(32n))) -> {U32.is_lt(U32.sub(c, start), size) == False{} : Bool}:
  +x = U32.to_nat(c)
  +a = U32.to_nat(start)
  +b = U32.to_nat(size)
  +max = L.pow2(32n)
  +e = L.u32_sub_wrap(c, start, small)
  not_lt_word(U32.sub(c, start), size,
    (%Equal.sym(Nat, U32.to_nat(U32.sub(c, start)), Nat.sub(Nat.add(x, max), a), e) : N.le(b, _)
     sub_floor(a, b, Nat.add(x, max), N.le_trans(Nat.add(a, b), max, Nat.add(x, max), bound, N.le_add_left(max, x)))))

def scalar(+c: U32, +a: N.le(U32.to_nat(4135), U32.to_nat(c)), +b: N.lt(U32.to_nat(c), U32.to_nat(6918)),
    limit: N.le(Nat.add(U32.to_nat(44032), U32.to_nat(11172)), L.pow2(32n))) -> {U.decomp(c) == Fixed.one(c) : String}:
  +s = U32.sub(c, 44032)
  %Equal.sym(Bool, U32.is_lt(s, 11172), False{}, outside(c, 44032, 11172, lt(c, 44032, hi(c, 44032, b, {==})), limit)) :
    {U.decomp.if(_, s, c) == Fixed.one(c) : String}
  table(c, a, b)
