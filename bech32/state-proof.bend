import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ./bech32.bend as B32
import ./model.bend as M
import ./model-proof.bend as MP
import ./tables-proof.bend as T

def word5(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool) -> U32:
  U32{WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, Word.zero(27n)}}}}}}

def num5(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool) -> Nat:
  U32.to_nat(word5(a, b, c, d, e))

def five_num(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool) -> {B32.five(num5(a, b, c, d, e)) == word5(a, b, c, d, e) : U32}:
  match a b c d e:
    case False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{}:
      {==}

def num_zero(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool) -> {M.xor(num5(a, b, c, d, e), 0n) == num5(a, b, c, d, e) : Nat}:
  match a b c d e:
    case False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{}:
      {==}

# A multiple of 2^k does not change the low k bits.
def go_mod(k: Nat, +r: Nat, +q: Nat, +s: Nat, +u: Nat) ->
  {M.xor.go(k, Nat.add(r, Nat.mul(MP.p2(k), q)), Nat.add(s, Nat.mul(MP.p2(k), u))) == M.xor.go(k, r, s) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+ +j:
      +P = MP.p2(j)
      +A = Nat.add(r, Nat.mul(2n, Nat.mul(P, q)))
      +B = Nat.add(s, Nat.mul(2n, Nat.mul(P, u)))
      %MNat.mul_assoc_sym(2n, P, q) : {M.xor.go(1n+j, Nat.add(r, _), Nat.add(s, Nat.mul(Nat.mul(2n, P), u))) == M.xor.go(1n+j, r, s) : Nat}
      %MNat.mul_assoc_sym(2n, P, u) : {M.xor.go(1n+j, A, Nat.add(s, _)) == M.xor.go(1n+j, r, s) : Nat}
      %MNat.add_mul_mod_self_left_sym(r, 2n, Nat.mul(P, q)) :
        {Nat.add(Nat.mod(Nat.add(_, Nat.mod(B, 2n)), 2n), Nat.mul(2n, M.xor.go(j, Nat.div(A, 2n), Nat.div(B, 2n)))) == M.xor.go(1n+j, r, s) : Nat}
      %MNat.add_mul_mod_self_left_sym(s, 2n, Nat.mul(P, u)) :
        {Nat.add(Nat.mod(Nat.add(Nat.mod(r, 2n), _), 2n), Nat.mul(2n, M.xor.go(j, Nat.div(A, 2n), Nat.div(B, 2n)))) == M.xor.go(1n+j, r, s) : Nat}
      %Equal.sym(Nat, Nat.div(A, 2n), Nat.add(Nat.div(r, 2n), Nat.mul(P, q)), MNat.add_mul_div_left(r, Nat.mul(P, q), 1n)) :
        {Nat.add(Nat.mod(Nat.add(Nat.mod(r, 2n), Nat.mod(s, 2n)), 2n), Nat.mul(2n, M.xor.go(j, _, Nat.div(B, 2n)))) == M.xor.go(1n+j, r, s) : Nat}
      %Equal.sym(Nat, Nat.div(B, 2n), Nat.add(Nat.div(s, 2n), Nat.mul(P, u)), MNat.add_mul_div_left(s, Nat.mul(P, u), 1n)) :
        {Nat.add(Nat.mod(Nat.add(Nat.mod(r, 2n), Nat.mod(s, 2n)), 2n), Nat.mul(2n, M.xor.go(j, Nat.add(Nat.div(r, 2n), Nat.mul(P, q)), _))) == M.xor.go(1n+j, r, s) : Nat}
      %Equal.sym(Nat, M.xor.go(j, Nat.add(Nat.div(r, 2n), Nat.mul(P, q)), Nat.add(Nat.div(s, 2n), Nat.mul(P, u))), M.xor.go(j, Nat.div(r, 2n), Nat.div(s, 2n)),
        go_mod(j, Nat.div(r, 2n), q, Nat.div(s, 2n), u)) :
        {Nat.add(Nat.mod(Nat.add(Nat.mod(r, 2n), Nat.mod(s, 2n)), 2n), Nat.mul(2n, _)) == M.xor.go(1n+j, r, s) : Nat}
      {==}

def model_mod(+a: Nat, +b: Nat) -> {M.xor(a, b) == M.xor(Nat.mod(a, 32n), Nat.mod(b, 32n)) : Nat}:
  %MNat.mod_add_div(a, 32n) : {M.xor(_, b) == M.xor(Nat.mod(a, 32n), Nat.mod(b, 32n)) : Nat}
  %MNat.mod_add_div(b, 32n) : {M.xor(Nat.add(Nat.mod(a, 32n), Nat.mul(32n, Nat.div(a, 32n))), _) == M.xor(Nat.mod(a, 32n), Nat.mod(b, 32n)) : Nat}
  Equal.cong(Nat, Nat, x => Nat.mod(x, 32n), M.xor.go(5n, Nat.add(Nat.mod(a, 32n), Nat.mul(32n, Nat.div(a, 32n))), Nat.add(Nat.mod(b, 32n), Nat.mul(32n, Nat.div(b, 32n)))),
    M.xor.go(5n, Nat.mod(a, 32n), Nat.mod(b, 32n)), go_mod(5n, Nat.mod(a, 32n), Nat.div(a, 32n), Nat.mod(b, 32n), Nat.div(b, 32n)))

def cell(+a: Nat, +b: Nat) -> Bool:
  Nat.is_eq(U32.to_nat(U32.xor(U32.from_nat(a), U32.from_nat(b))), M.xor(a, b))

# Does cell(a, b) hold for every b below k?
def row(k: Nat, +a: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+ +j:
      Bool.and(cell(a, j), row(j, a))

def row_at.eq(e: Bool, +a: Nat, +j: Nat, +b: Nat, lt: MNat.lt(b, 1n+j), hp: {cell(a, j) == True{} : Bool},
  rest: MNat.lt(b, j) -> {cell(a, b) == True{} : Bool}, he: {Nat.is_eq(b, j) == e : Bool}) -> {cell(a, b) == True{} : Bool}:
  match e:
    case True{}:
      %Equal.sym(Nat, b, j, MNat.eq_of_is_eq(b, j, he)) : {cell(a, _) == True{} : Bool}
      hp
    case False{}:
      rest(Equal.trans(Bool, Nat.is_lt(b, j), Bool.or(Nat.is_lt(b, j), Nat.is_eq(b, j)), True{},
        T.or_false(Nat.is_lt(b, j), Nat.is_eq(b, j), he),
        Equal.trans(Bool, Bool.or(Nat.is_lt(b, j), Nat.is_eq(b, j)), Nat.is_le(b, j), True{},
          MNat.le_iff_lt_or_eq_sym(b, j), MNat.le_of_lt_succ(b, j, lt))))

def row_at(k: Nat, +a: Nat, +b: Nat, lt: MNat.lt(b, k), +h: {row(k, a) == True{} : Bool}) -> {cell(a, b) == True{} : Bool}:
  match k:
    case 0n:
      Empty.absurd({cell(a, b) == True{} : Bool}, T.not_lt_zero(b, lt))
    case 1n+ +j:
      row_at.eq(Nat.is_eq(b, j), a, j, b, lt, T.and_l(cell(a, j), row(j, a), h), l => row_at(j, a, b, l, T.and_r(cell(a, j), row(j, a), h)), {==})

def row32(+a: Nat) -> Bool:
  row(32n, a)

def small(+a: Nat, +b: Nat, +ha: MNat.lt(a, 32n), +hb: MNat.lt(b, 32n)) -> {U32.to_nat(U32.xor(U32.from_nat(a), U32.from_nat(b))) == M.xor(a, b) : Nat}:
  MNat.eq_of_is_eq(U32.to_nat(U32.xor(U32.from_nat(a), U32.from_nat(b))), M.xor(a, b), row_at(32n, a, b, hb, T.all_at(~row32, 32n, a, ha, {==})))

def xor_same(+a: Nat, +b: Nat) -> {B32.xor(a, b) == M.xor(a, b) : Nat}:
  Equal.trans(Nat, B32.xor(a, b), M.xor(Nat.mod(a, 32n), Nat.mod(b, 32n)), M.xor(a, b),
    small(Nat.mod(a, 32n), Nat.mod(b, 32n), MNat.mod_lt(a, 31n), MNat.mod_lt(b, 31n)),
    Equal.sym(Nat, M.xor(a, b), M.xor(Nat.mod(a, 32n), Nat.mod(b, 32n)), model_mod(a, b)))

def xors_same(xs: List<&2, Nat>, ys: List<&2, Nat>) -> {B32.xors(xs, ys) == M.xors(xs, ys) : List<&2, Nat>}:
  match xs ys:
    case Con{+x, +xt} Con{+y, +yt}:
      %xor_same(x, y) : {Con{B32.xor(x, y), B32.xors(xt, yt)} == Con{_, M.xors(xt, yt)} : List<&2, Nat>}
      %xors_same(xt, yt) : {Con{B32.xor(x, y), B32.xors(xt, yt)} == Con{B32.xor(x, y), _} : List<&2, Nat>}
      {==}
    case Nil{} _:
      {==}
    case Con{x, xt} Nil{}:
      {==}

def six(+p0: Nat, +p1: Nat, +p2: Nat, +p3: Nat, +p4: Nat, +p5: Nat, +q0: Nat, +q1: Nat, +q2: Nat, +q3: Nat, +q4: Nat, +q5: Nat, e0: {p0 == q0 : Nat}, e1: {p1 == q1 : Nat}, e2: {p2 == q2 : Nat}, e3: {p3 == q3 : Nat}, e4: {p4 == q4 : Nat}, e5: {p5 == q5 : Nat}) ->
  {[p0, p1, p2, p3, p4, p5] == [q0, q1, q2, q3, q4, q5] : List<&2, Nat>}:
  %e0 : {[p0, p1, p2, p3, p4, p5] == [_, q1, q2, q3, q4, q5] : List<&2, Nat>}
  %e1 : {[p0, p1, p2, p3, p4, p5] == [p0, _, q2, q3, q4, q5] : List<&2, Nat>}
  %e2 : {[p0, p1, p2, p3, p4, p5] == [p0, p1, _, q3, q4, q5] : List<&2, Nat>}
  %e3 : {[p0, p1, p2, p3, p4, p5] == [p0, p1, p2, _, q4, q5] : List<&2, Nat>}
  %e4 : {[p0, p1, p2, p3, p4, p5] == [p0, p1, p2, p3, _, q5] : List<&2, Nat>}
  %e5 : {[p0, p1, p2, p3, p4, p5] == [p0, p1, p2, p3, p4, _] : List<&2, Nat>}
  {==}

def num_xor(+x0: Bool, +x1: Bool, +x2: Bool, +x3: Bool, +x4: Bool, +y0: Bool, +y1: Bool, +y2: Bool, +y3: Bool, +y4: Bool) ->
  {M.xor(num5(x0, x1, x2, x3, x4), num5(y0, y1, y2, y3, y4)) == num5(Bool.xor(x0, y0), Bool.xor(x1, y1), Bool.xor(x2, y2), Bool.xor(x3, y3), Bool.xor(x4, y4)) : Nat}:
  +n = num5(x0, x1, x2, x3, x4)
  +m = num5(y0, y1, y2, y3, y4)
  %xor_same(n, m) : {_ == num5(Bool.xor(x0, y0), Bool.xor(x1, y1), Bool.xor(x2, y2), Bool.xor(x3, y3), Bool.xor(x4, y4)) : Nat}
  %Equal.sym(U32, B32.five(n), word5(x0, x1, x2, x3, x4), five_num(x0, x1, x2, x3, x4)) : {U32.to_nat(U32.xor(_, B32.five(m))) == num5(Bool.xor(x0, y0), Bool.xor(x1, y1), Bool.xor(x2, y2), Bool.xor(x3, y3), Bool.xor(x4, y4)) : Nat}
  %Equal.sym(U32, B32.five(m), word5(y0, y1, y2, y3, y4), five_num(y0, y1, y2, y3, y4)) : {U32.to_nat(U32.xor(word5(x0, x1, x2, x3, x4), _)) == num5(Bool.xor(x0, y0), Bool.xor(x1, y1), Bool.xor(x2, y2), Bool.xor(x3, y3), Bool.xor(x4, y4)) : Nat}
  {==}

# XOR of two states is XOR of their symbols.
def symbols_xor(x: U32, y: U32) -> {M.xors(B32.symbols(x), B32.symbols(y)) == B32.symbols(U32.xor(x, y)) : List<&2, Nat>}:
  match x y:
    case U32{WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WCon{+x8, WCon{+x9, WCon{+x10, WCon{+x11, WCon{+x12, WCon{+x13, WCon{+x14, WCon{+x15, WCon{+x16, WCon{+x17, WCon{+x18, WCon{+x19, WCon{+x20, WCon{+x21, WCon{+x22, WCon{+x23, WCon{+x24, WCon{+x25, WCon{+x26, WCon{+x27, WCon{+x28, WCon{+x29, WCon{+x30, WCon{+x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WCon{+y8, WCon{+y9, WCon{+y10, WCon{+y11, WCon{+y12, WCon{+y13, WCon{+y14, WCon{+y15, WCon{+y16, WCon{+y17, WCon{+y18, WCon{+y19, WCon{+y20, WCon{+y21, WCon{+y22, WCon{+y23, WCon{+y24, WCon{+y25, WCon{+y26, WCon{+y27, WCon{+y28, WCon{+y29, WCon{+y30, WCon{+y31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      six(M.xor(num5(x25, x26, x27, x28, x29), num5(y25, y26, y27, y28, y29)), M.xor(num5(x20, x21, x22, x23, x24), num5(y20, y21, y22, y23, y24)), M.xor(num5(x15, x16, x17, x18, x19), num5(y15, y16, y17, y18, y19)), M.xor(num5(x10, x11, x12, x13, x14), num5(y10, y11, y12, y13, y14)), M.xor(num5(x5, x6, x7, x8, x9), num5(y5, y6, y7, y8, y9)), M.xor(num5(x0, x1, x2, x3, x4), num5(y0, y1, y2, y3, y4)),
        num5(Bool.xor(x25, y25), Bool.xor(x26, y26), Bool.xor(x27, y27), Bool.xor(x28, y28), Bool.xor(x29, y29)), num5(Bool.xor(x20, y20), Bool.xor(x21, y21), Bool.xor(x22, y22), Bool.xor(x23, y23), Bool.xor(x24, y24)), num5(Bool.xor(x15, y15), Bool.xor(x16, y16), Bool.xor(x17, y17), Bool.xor(x18, y18), Bool.xor(x19, y19)), num5(Bool.xor(x10, y10), Bool.xor(x11, y11), Bool.xor(x12, y12), Bool.xor(x13, y13), Bool.xor(x14, y14)), num5(Bool.xor(x5, y5), Bool.xor(x6, y6), Bool.xor(x7, y7), Bool.xor(x8, y8), Bool.xor(x9, y9)), num5(Bool.xor(x0, y0), Bool.xor(x1, y1), Bool.xor(x2, y2), Bool.xor(x3, y3), Bool.xor(x4, y4)),
        num_xor(x25, x26, x27, x28, x29, y25, y26, y27, y28, y29),
        num_xor(x20, x21, x22, x23, x24, y20, y21, y22, y23, y24),
        num_xor(x15, x16, x17, x18, x19, y15, y16, y17, y18, y19),
        num_xor(x10, x11, x12, x13, x14, y10, y11, y12, y13, y14),
        num_xor(x5, x6, x7, x8, x9, y5, y6, y7, y8, y9),
        num_xor(x0, x1, x2, x3, x4, y0, y1, y2, y3, y4))

def five_symbols.ok(+n: Nat) -> Bool:
  B32.eqs(B32.symbols(U32.from_nat(n)), [0n, 0n, 0n, 0n, 0n, n])

def five_symbols(+v: Nat) -> {B32.symbols(B32.five(v)) == [0n, 0n, 0n, 0n, 0n, Nat.mod(v, 32n)] : List<&2, Nat>}:
  +n = Nat.mod(v, 32n)
  MP.eqs_eq(B32.symbols(U32.from_nat(n)), [0n, 0n, 0n, 0n, 0n, n], T.all_at(~five_symbols.ok, 32n, n, MNat.mod_lt(v, 31n), {==}))

def zero_xor.ok(+n: Nat) -> Bool:
  Nat.is_eq(M.xor(0n, n), n)

def zero_xor(+v: Nat) -> {M.xor(0n, Nat.mod(v, 32n)) == Nat.mod(v, 32n) : Nat}:
  +n = Nat.mod(v, 32n)
  MNat.eq_of_is_eq(M.xor(0n, n), n, T.all_at(~zero_xor.ok, 32n, n, MNat.mod_lt(v, 31n), {==}))

def rest(c: List<&2, Nat>, +v: Nat) -> List<&2, Nat>:
  match c:
    case Nil{}:
      Nil{}
    case Con{b, t}:
      List.append(&2, Nat, t, [Nat.mod(v, 32n)])

# Five bits up and a new symbol at the bottom.
def shift(c: U32, +v: Nat) -> {rest(B32.symbols(c), v) == B32.symbols(U32.xor(U32.shln(c, 5n), B32.five(v))) : List<&2, Nat>}:
  match c:
    case U32{WCon{+c0, WCon{+c1, WCon{+c2, WCon{+c3, WCon{+c4, WCon{+c5, WCon{+c6, WCon{+c7, WCon{+c8, WCon{+c9, WCon{+c10, WCon{+c11, WCon{+c12, WCon{+c13, WCon{+c14, WCon{+c15, WCon{+c16, WCon{+c17, WCon{+c18, WCon{+c19, WCon{+c20, WCon{+c21, WCon{+c22, WCon{+c23, WCon{+c24, WCon{+c25, WCon{+c26, WCon{+c27, WCon{+c28, WCon{+c29, WCon{+c30, WCon{+c31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +w : U32 = U32{WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WCon{c5, WCon{c6, WCon{c7, WCon{c8, WCon{c9, WCon{c10, WCon{c11, WCon{c12, WCon{c13, WCon{c14, WCon{c15, WCon{c16, WCon{c17, WCon{c18, WCon{c19, WCon{c20, WCon{c21, WCon{c22, WCon{c23, WCon{c24, WCon{c25, WCon{c26, WCon{c27, WCon{c28, WCon{c29, WCon{c30, WCon{c31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      %symbols_xor(U32.shln(w, 5n), B32.five(v)) : {rest(B32.symbols(w), v) == _ : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, B32.symbols(B32.five(v)), [0n, 0n, 0n, 0n, 0n, Nat.mod(v, 32n)], five_symbols(v)) :
        {rest(B32.symbols(w), v) == M.xors(B32.symbols(U32.shln(w, 5n)), _) : List<&2, Nat>}
      six(num5(c20, c21, c22, c23, c24), num5(c15, c16, c17, c18, c19), num5(c10, c11, c12, c13, c14), num5(c5, c6, c7, c8, c9), num5(c0, c1, c2, c3, c4), Nat.mod(v, 32n),
        M.xor(num5(c20, c21, c22, c23, c24), 0n), M.xor(num5(c15, c16, c17, c18, c19), 0n), M.xor(num5(c10, c11, c12, c13, c14), 0n), M.xor(num5(c5, c6, c7, c8, c9), 0n), M.xor(num5(c0, c1, c2, c3, c4), 0n), M.xor(0n, Nat.mod(v, 32n)),
        Equal.sym(Nat, M.xor(num5(c20, c21, c22, c23, c24), 0n), num5(c20, c21, c22, c23, c24), num_zero(c20, c21, c22, c23, c24)),
        Equal.sym(Nat, M.xor(num5(c15, c16, c17, c18, c19), 0n), num5(c15, c16, c17, c18, c19), num_zero(c15, c16, c17, c18, c19)),
        Equal.sym(Nat, M.xor(num5(c10, c11, c12, c13, c14), 0n), num5(c10, c11, c12, c13, c14), num_zero(c10, c11, c12, c13, c14)),
        Equal.sym(Nat, M.xor(num5(c5, c6, c7, c8, c9), 0n), num5(c5, c6, c7, c8, c9), num_zero(c5, c6, c7, c8, c9)),
        Equal.sym(Nat, M.xor(num5(c0, c1, c2, c3, c4), 0n), num5(c0, c1, c2, c3, c4), num_zero(c0, c1, c2, c3, c4)),
        Equal.sym(Nat, M.xor(0n, Nat.mod(v, 32n)), Nat.mod(v, 32n), zero_xor(v)))

def unit(b: Bool) -> Nat:
  Bool.pick(Nat, b, 1n, 0n)

def mix_same(on: Bool, +t: Nat, e: {unit(on) == t : Nat}, +i: Nat, +g: U32, eg: {M.gen(i) == B32.symbols(g) : List<&2, Nat>}, +x: U32) ->
  {M.mix(t, i, B32.symbols(x)) == B32.symbols(B32.mix(on, g, x)) : List<&2, Nat>}:
  match on:
    case False{}:
      %e : {M.mix(_, i, B32.symbols(x)) == B32.symbols(x) : List<&2, Nat>}
      {==}
    case True{}:
      %e : {M.mix(_, i, B32.symbols(x)) == B32.symbols(U32.xor(x, g)) : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, M.gen(i), B32.symbols(g), eg) : {M.xors(B32.symbols(x), _) == B32.symbols(U32.xor(x, g)) : List<&2, Nat>}
      symbols_xor(x, g)

def top0(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool) -> {unit(U32.is_eq(word5(a, False{}, False{}, False{}, False{}), 1)) == Nat.mod(num5(a, b, c, d, e), 2n) : Nat}:
  match a b c d e:
    case False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{}:
      {==}

def top1(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool) -> {unit(U32.is_eq(word5(b, False{}, False{}, False{}, False{}), 1)) == Nat.mod(Nat.div(num5(a, b, c, d, e), 2n), 2n) : Nat}:
  match a b c d e:
    case False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{}:
      {==}

def top2(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool) -> {unit(U32.is_eq(word5(c, False{}, False{}, False{}, False{}), 1)) == Nat.mod(Nat.div(Nat.div(num5(a, b, c, d, e), 2n), 2n), 2n) : Nat}:
  match a b c d e:
    case False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{}:
      {==}

def top3(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool) -> {unit(U32.is_eq(word5(d, False{}, False{}, False{}, False{}), 1)) == Nat.mod(Nat.div(Nat.div(Nat.div(num5(a, b, c, d, e), 2n), 2n), 2n), 2n) : Nat}:
  match a b c d e:
    case False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{}:
      {==}

def top4(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool) -> {unit(U32.is_eq(word5(e, False{}, False{}, False{}, False{}), 1)) == Nat.mod(Nat.div(Nat.div(Nat.div(Nat.div(num5(a, b, c, d, e), 2n), 2n), 2n), 2n), 2n) : Nat}:
  match a b c d e:
    case False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{}:
      {==}

def bit(i: Nat, +x: Nat) -> Nat:
  match i:
    case 0n:
      Nat.mod(x, 2n)
    case 1n+j:
      bit(j, Nat.div(x, 2n))

def set0(c: U32) -> {unit(B32.is_set(c, 25n)) == bit(0n, B32.symbol(c, 25n)) : Nat}:
  match c:
    case U32{WCon{+c0, WCon{+c1, WCon{+c2, WCon{+c3, WCon{+c4, WCon{+c5, WCon{+c6, WCon{+c7, WCon{+c8, WCon{+c9, WCon{+c10, WCon{+c11, WCon{+c12, WCon{+c13, WCon{+c14, WCon{+c15, WCon{+c16, WCon{+c17, WCon{+c18, WCon{+c19, WCon{+c20, WCon{+c21, WCon{+c22, WCon{+c23, WCon{+c24, WCon{+c25, WCon{+c26, WCon{+c27, WCon{+c28, WCon{+c29, WCon{+c30, WCon{+c31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      top0(c25, c26, c27, c28, c29)

def set1(c: U32) -> {unit(B32.is_set(c, 26n)) == bit(1n, B32.symbol(c, 25n)) : Nat}:
  match c:
    case U32{WCon{+c0, WCon{+c1, WCon{+c2, WCon{+c3, WCon{+c4, WCon{+c5, WCon{+c6, WCon{+c7, WCon{+c8, WCon{+c9, WCon{+c10, WCon{+c11, WCon{+c12, WCon{+c13, WCon{+c14, WCon{+c15, WCon{+c16, WCon{+c17, WCon{+c18, WCon{+c19, WCon{+c20, WCon{+c21, WCon{+c22, WCon{+c23, WCon{+c24, WCon{+c25, WCon{+c26, WCon{+c27, WCon{+c28, WCon{+c29, WCon{+c30, WCon{+c31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      top1(c25, c26, c27, c28, c29)

def set2(c: U32) -> {unit(B32.is_set(c, 27n)) == bit(2n, B32.symbol(c, 25n)) : Nat}:
  match c:
    case U32{WCon{+c0, WCon{+c1, WCon{+c2, WCon{+c3, WCon{+c4, WCon{+c5, WCon{+c6, WCon{+c7, WCon{+c8, WCon{+c9, WCon{+c10, WCon{+c11, WCon{+c12, WCon{+c13, WCon{+c14, WCon{+c15, WCon{+c16, WCon{+c17, WCon{+c18, WCon{+c19, WCon{+c20, WCon{+c21, WCon{+c22, WCon{+c23, WCon{+c24, WCon{+c25, WCon{+c26, WCon{+c27, WCon{+c28, WCon{+c29, WCon{+c30, WCon{+c31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      top2(c25, c26, c27, c28, c29)

def set3(c: U32) -> {unit(B32.is_set(c, 28n)) == bit(3n, B32.symbol(c, 25n)) : Nat}:
  match c:
    case U32{WCon{+c0, WCon{+c1, WCon{+c2, WCon{+c3, WCon{+c4, WCon{+c5, WCon{+c6, WCon{+c7, WCon{+c8, WCon{+c9, WCon{+c10, WCon{+c11, WCon{+c12, WCon{+c13, WCon{+c14, WCon{+c15, WCon{+c16, WCon{+c17, WCon{+c18, WCon{+c19, WCon{+c20, WCon{+c21, WCon{+c22, WCon{+c23, WCon{+c24, WCon{+c25, WCon{+c26, WCon{+c27, WCon{+c28, WCon{+c29, WCon{+c30, WCon{+c31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      top3(c25, c26, c27, c28, c29)

def set4(c: U32) -> {unit(B32.is_set(c, 29n)) == bit(4n, B32.symbol(c, 25n)) : Nat}:
  match c:
    case U32{WCon{+c0, WCon{+c1, WCon{+c2, WCon{+c3, WCon{+c4, WCon{+c5, WCon{+c6, WCon{+c7, WCon{+c8, WCon{+c9, WCon{+c10, WCon{+c11, WCon{+c12, WCon{+c13, WCon{+c14, WCon{+c15, WCon{+c16, WCon{+c17, WCon{+c18, WCon{+c19, WCon{+c20, WCon{+c21, WCon{+c22, WCon{+c23, WCon{+c24, WCon{+c25, WCon{+c26, WCon{+c27, WCon{+c28, WCon{+c29, WCon{+c30, WCon{+c31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      top4(c25, c26, c27, c28, c29)

def step_same(+c: U32, +v: Nat) -> {M.step(B32.symbols(c), v) == B32.symbols(B32.step(c, v)) : List<&2, Nat>}:
  +b = B32.symbol(c, 25n)
  +x = U32.xor(U32.shln(c, 5n), B32.five(v))
  %Equal.sym(List<&2, Nat>, rest(B32.symbols(c), v), B32.symbols(x), shift(c, v)) : {M.mix(bit(4n, b), 4n, M.mix(bit(3n, b), 3n, M.mix(bit(2n, b), 2n, M.mix(bit(1n, b), 1n, M.mix(bit(0n, b), 0n, _))))) == B32.symbols(B32.step(c, v)) : List<&2, Nat>}
  +y0 = B32.mix(B32.is_set(c, 25n), 996825010, x)
  %Equal.sym(List<&2, Nat>, M.mix(bit(0n, b), 0n, B32.symbols(x)), B32.symbols(y0), mix_same(B32.is_set(c, 25n), bit(0n, b), set0(c), 0n, 996825010, {==}, x)) : {M.mix(bit(4n, b), 4n, M.mix(bit(3n, b), 3n, M.mix(bit(2n, b), 2n, M.mix(bit(1n, b), 1n, _)))) == B32.symbols(B32.step(c, v)) : List<&2, Nat>}
  +y1 = B32.mix(B32.is_set(c, 26n), 642813549, y0)
  %Equal.sym(List<&2, Nat>, M.mix(bit(1n, b), 1n, B32.symbols(y0)), B32.symbols(y1), mix_same(B32.is_set(c, 26n), bit(1n, b), set1(c), 1n, 642813549, {==}, y0)) : {M.mix(bit(4n, b), 4n, M.mix(bit(3n, b), 3n, M.mix(bit(2n, b), 2n, _))) == B32.symbols(B32.step(c, v)) : List<&2, Nat>}
  +y2 = B32.mix(B32.is_set(c, 27n), 513874426, y1)
  %Equal.sym(List<&2, Nat>, M.mix(bit(2n, b), 2n, B32.symbols(y1)), B32.symbols(y2), mix_same(B32.is_set(c, 27n), bit(2n, b), set2(c), 2n, 513874426, {==}, y1)) : {M.mix(bit(4n, b), 4n, M.mix(bit(3n, b), 3n, _)) == B32.symbols(B32.step(c, v)) : List<&2, Nat>}
  +y3 = B32.mix(B32.is_set(c, 28n), 1027748829, y2)
  %Equal.sym(List<&2, Nat>, M.mix(bit(3n, b), 3n, B32.symbols(y2)), B32.symbols(y3), mix_same(B32.is_set(c, 28n), bit(3n, b), set3(c), 3n, 1027748829, {==}, y2)) : {M.mix(bit(4n, b), 4n, _) == B32.symbols(B32.step(c, v)) : List<&2, Nat>}
  +y4 = B32.mix(B32.is_set(c, 29n), 705979059, y3)
  %Equal.sym(List<&2, Nat>, M.mix(bit(4n, b), 4n, B32.symbols(y3)), B32.symbols(y4), mix_same(B32.is_set(c, 29n), bit(4n, b), set4(c), 4n, 705979059, {==}, y3)) : {_ == B32.symbols(B32.step(c, v)) : List<&2, Nat>}
  {==}

def polymod_same(xs: List<&2, Nat>, +c: U32) -> {M.polymod(xs, B32.symbols(c)) == B32.symbols(B32.polymod(xs, c)) : List<&2, Nat>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %Equal.sym(List<&2, Nat>, M.step(B32.symbols(c), x), B32.symbols(B32.step(c, x)), step_same(c, x)) : {M.polymod(t, _) == B32.symbols(B32.polymod(t, B32.step(c, x))) : List<&2, Nat>}
      polymod_same(t, B32.step(c, x))

def polymod_app(xs: List<&2, Nat>, +ys: List<&2, Nat>, +c: U32) -> {B32.polymod(List.append(&2, Nat, xs, ys), c) == B32.polymod(ys, B32.polymod(xs, c)) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      polymod_app(t, ys, B32.step(c, x))

def state_same(+hrp: String, +data: List<&2, Nat>) -> {M.state(hrp, data) == B32.symbols(B32.polymod([0n, 0n, 0n, 0n, 0n, 0n], B32.polymod(data, B32.prefix(hrp)))) : List<&2, Nat>}:
  +pre = List.append(&2, Nat, B32.high(hrp), Con{0n, B32.low(hrp)})
  +dz = List.append(&2, Nat, data, [0n, 0n, 0n, 0n, 0n, 0n])
  %polymod_app(data, [0n, 0n, 0n, 0n, 0n, 0n], B32.prefix(hrp)) : {M.state(hrp, data) == B32.symbols(_) : List<&2, Nat>}
  %polymod_app(pre, dz, 1) : {M.state(hrp, data) == B32.symbols(_) : List<&2, Nat>}
  polymod_same(List.append(&2, Nat, pre, dz), 1)
