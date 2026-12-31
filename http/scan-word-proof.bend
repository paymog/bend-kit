import Base
import ./pure.bend as H
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./scan-index-proof.bend as I
import ../bytes/word-proof.bend as W
import bend-mathlib@0.8.0.0/bool.bend as B

# The scalar reference reads exactly one octet per round.
def scan(n: Nat, lf: Bool, r: Array<U32> & U32, +i: U32, +w: U32, +e: U32, +col: U32, +vs: U32, +ve: U32, +ns: U32, +ne: U32, bad: Bool, h: H.Headers) -> H.Scan:
  match n lf:
    case 0n _:
      (a, c) = r
      H.Scan{a, e, bad, h}
    case 1n+p True{}:
      (a, +c) = r
      +j = (i + 1 : U32)
      +e2 = Bool.pick(U32, U32.is_eq(c, 13), i, j)
      +cl = U32.is_eq(c, 58)
      +em = U32.is_eq(e, (i + 2 : U32))
      scan(p, U32.is_eq(c, 10), Bytes.peek(a, (U32.max(i, 1) - 1 : U32)), (i - 1 : U32), ((w << 8n) .|. c : U32), e2,
        Bool.pick(U32, cl, i, e2), Bool.pick(U32, cl, j, 0), Bool.pick(U32, cl, j, 0), i, Bool.pick(U32, H.is_sp(c), 0, j),
        Bool.or(bad, H.scan.folded(em, w)), H.scan.push(em, w, (i + 2 : U32), col, vs, ve, h))
    case 1n+p False{}:
      (a, +c) = r
      +j = (i + 1 : U32)
      +cl = U32.is_eq(c, 58)
      +sp = H.is_sp(c)
      +no = U32.is_eq(ne, 0)
      scan(p, U32.is_eq(c, 10), Bytes.peek(a, (U32.max(i, 1) - 1 : U32)), (i - 1 : U32), ((w << 8n) .|. c : U32), e,
        Bool.pick(U32, cl, i, col), Bool.pick(U32, cl, Bool.pick(U32, no, j, ns), vs), Bool.pick(U32, cl, Bool.pick(U32, no, j, ne), ve),
        Bool.pick(U32, sp, ns, i), Bool.pick(U32, Bool.and(no, Bool.not(sp)), j, ne), bad, h)

def arr(t: T.Tree<U32>) -> Array<U32>:
  T.reify(U32, t)

def word(+t: T.Tree<U32>, +i: U32) -> U32:
  T.read(U32, t, I.slot(i))

def read(+t: T.Tree<U32>, +i: U32, +k: Nat, +s: U32, lane: I.lane(i, k, s)) ->
    {Bytes.peek(arr(t), i) == (arr(t), I.octet(T.read(U32, t, s), k)) : Array<U32> & U32}:
  (shift, slot) = lane
  %shift : {Bytes.peek(arr(t), i) == (arr(t), I.octet(T.read(U32, t, s), _)) : Array<U32> & U32}
  %slot : {Bytes.peek(arr(t), i) == (arr(t), I.octet(T.read(U32, t, _), Bytes.shift(i))) : Array<U32> & U32}
  %T.tree_get(U32, t, I.slot(i)) : {Bytes.peek.of(Bytes.shift(i), _) == (arr(t), I.octet(word(t, i), Bytes.shift(i))) : Array<U32> & U32}
  {==}

def off(x: Bool, ok: {Bool.not(x) == True{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, W.false_true(ok))

def ns.at(+i: U32, +ns: U32, +c: U32) -> U32:
  Bool.pick(U32, H.is_sp(c), ns, i)

def step(+p: Nat, +t: T.Tree<U32>, +i: U32, +w: U32, +e: U32, +col: U32, +vs: U32, +ve: U32, +ns: U32, +ne: U32,
    +bad: Bool, +h: H.Headers, +c: U32, +lf: Bool, +cl: Bool, +no: Bool) -> H.Scan:
  +j = U32.add(i, 1)
  scan(p, lf, Bytes.peek(arr(t), I.before(i)), I.prev(i), U32.or(U32.shln(w, 8n), c), e,
    Bool.pick(U32, cl, i, col), Bool.pick(U32, cl, Bool.pick(U32, no, j, ns), vs), Bool.pick(U32, cl, Bool.pick(U32, no, j, ne), ve),
    ns.at(i, ns, c), Bool.pick(U32, Bool.and(no, Bool.not(H.is_sp(c))), j, ne), bad, h)

def take(+p: Nat, +t: T.Tree<U32>, +i: U32, +j: U32, +w: U32, +e: U32, +col: U32, +vs: U32, +ve: U32, +ns: U32, +ne: U32,
    +bad: Bool, +h: H.Headers, +c: U32, got: {Bytes.peek(arr(t), j) == (arr(t), c) : Array<U32> & U32},
    +clear: {H.scan.text(c) == True{} : Bool}, known: {U32.is_eq(ne, 0) == False{} : Bool}) ->
    {scan(1n+p, False{}, Bytes.peek(arr(t), j), i, w, e, col, vs, ve, ns, ne, bad, h) ==
      scan(p, False{}, Bytes.peek(arr(t), I.before(i)), I.prev(i), U32.or(U32.shln(w, 8n), c), e, col, vs, ve, ns.at(i, ns, c), ne, bad, h) : H.Scan}:
  +lf = B.eq_true_of_and_left(Bool.not(U32.is_eq(c, 10)), Bool.not(U32.is_eq(c, 58)), clear)
  +cl = B.eq_true_of_and_right(Bool.not(U32.is_eq(c, 10)), Bool.not(U32.is_eq(c, 58)), clear)
  -out = step(p, t, i, w, e, col, vs, ve, ns, ne, bad, h, c, False{}, False{}, False{})
  %Equal.sym(Array<U32> & U32, Bytes.peek(arr(t), j), (arr(t), c), got) :
    {scan(1n+p, False{}, _, i, w, e, col, vs, ve, ns, ne, bad, h) == out : H.Scan}
  -start = scan(1n+p, False{}, (arr(t), c), i, w, e, col, vs, ve, ns, ne, bad, h)
  %off(U32.is_eq(c, 10), lf) : {start == step(p, t, i, w, e, col, vs, ve, ns, ne, bad, h, c, _, False{}, False{}) : H.Scan}
  %off(U32.is_eq(c, 58), cl) : {start == step(p, t, i, w, e, col, vs, ve, ns, ne, bad, h, c, U32.is_eq(c, 10), _, False{}) : H.Scan}
  %known : {start == step(p, t, i, w, e, col, vs, ve, ns, ne, bad, h, c, U32.is_eq(c, 10), U32.is_eq(c, 58), _) : H.Scan}
  {==}

def preceding(+t: T.Tree<U32>, +i: U32, +p: Nat, +k: Nat, +s: U32, eq: {U32.to_nat(i) == 1n+p : Nat}, lane: I.lane(I.prev(i), k, s)) ->
    {Bytes.peek(arr(t), I.before(i)) == (arr(t), I.octet(T.read(U32, t, s), k)) : Array<U32> & U32}:
  %Equal.sym(U32, I.before(i), I.prev(i), I.clamp(i, p, eq)) : {Bytes.peek(arr(t), _) == (arr(t), I.octet(T.read(U32, t, s), k)) : Array<U32> & U32}
  read(t, I.prev(i), k, s, lane)

def end(+p: Nat, +t: T.Tree<U32>, +j: U32, +v: U32, +e: U32, +col: U32, +vs: U32, +ve: U32, +ns: U32, +ne: U32, +bad: Bool, +h: H.Headers) -> H.Scan:
  scan(p, False{}, Bytes.peek(arr(t), I.before(j)), I.prev(j), v, e, col, vs, ve, ns, ne, bad, h)

def four(+p: Nat, +t: T.Tree<U32>, +i: U32, +w: U32, +e: U32, +col: U32, +vs: U32, +ve: U32, +ns: U32, +ne: U32, +bad: Bool, +h: H.Headers,
    +eq: {U32.to_nat(i) == 3n+p : Nat}, layout: I.layout(i), +known: {U32.is_eq(ne, 0) == False{} : Bool}, +ok: {H.scan.plain(word(t, i)) == True{} : Bool}) ->
    {scan(4n+p, False{}, Bytes.peek(arr(t), i), i, w, e, col, vs, ve, ns, ne, bad, h) ==
      end(p, t, U32.sub(i, 3), word(t, i), e, col, vs, ve, U32.sub(i, 3), ne, bad, h) : H.Scan}:
  (top, second, third, low, sub) = layout
  +s = I.slot(i)
  +v = word(t, i)
  +b = I.prev(i)
  +c = I.prev(b)
  +d = I.prev(c)
  +eb = I.down(i, 2n+p, eq)
  +ec = I.down(b, 1n+p, eb)
  +x = I.octet(v, 24n)
  +y = I.octet(v, 16n)
  +z = I.octet(v, 8n)
  +u = I.octet(v, 0n)
  +space = B.eq_true_of_and_left(Bool.not(H.is_sp(u)), Bool.and(H.scan.text(u), Bool.and(H.scan.text(z), Bool.and(H.scan.text(y), H.scan.text(x)))), ok)
  +rest0 = B.eq_true_of_and_right(Bool.not(H.is_sp(u)), Bool.and(H.scan.text(u), Bool.and(H.scan.text(z), Bool.and(H.scan.text(y), H.scan.text(x)))), ok)
  +gu = B.eq_true_of_and_left(H.scan.text(u), Bool.and(H.scan.text(z), Bool.and(H.scan.text(y), H.scan.text(x))), rest0)
  +rest1 = B.eq_true_of_and_right(H.scan.text(u), Bool.and(H.scan.text(z), Bool.and(H.scan.text(y), H.scan.text(x))), rest0)
  +gz = B.eq_true_of_and_left(H.scan.text(z), Bool.and(H.scan.text(y), H.scan.text(x)), rest1)
  +rest2 = B.eq_true_of_and_right(H.scan.text(z), Bool.and(H.scan.text(y), H.scan.text(x)), rest1)
  +gy = B.eq_true_of_and_left(H.scan.text(y), H.scan.text(x), rest2)
  +gx = B.eq_true_of_and_right(H.scan.text(y), H.scan.text(x), rest2)
  +a1 = I.push(w, v, 24n)
  +a2 = I.push(a1, v, 16n)
  +a3 = I.push(a2, v, 8n)
  +n1 = ns.at(i, ns, x)
  +n2 = ns.at(b, n1, y)
  +n3 = ns.at(c, n2, z)
  -start = scan(4n+p, False{}, Bytes.peek(arr(t), i), i, w, e, col, vs, ve, ns, ne, bad, h)
  -one = end(3n+p, t, i, a1, e, col, vs, ve, n1, ne, bad, h)
  -two = end(2n+p, t, b, a2, e, col, vs, ve, n2, ne, bad, h)
  -three = end(1n+p, t, c, a3, e, col, vs, ve, n3, ne, bad, h)
  -finish = end(p, t, d, I.packed(w, v), e, col, vs, ve, ns.at(d, n3, u), ne, bad, h)
  %Equal.sym(U32, U32.sub(i, 3), d, sub) : {start == end(p, t, _, v, e, col, vs, ve, _, ne, bad, h) : H.Scan}
  %I.rebuild(w, v) : {start == end(p, t, d, _, e, col, vs, ve, d, ne, bad, h) : H.Scan}
  %off(H.is_sp(u), space) : {start == end(p, t, d, I.packed(w, v), e, col, vs, ve, Bool.pick(U32, _, n3, d), ne, bad, h) : H.Scan}
  Equal.trans(H.Scan, start, one, finish,
    take(3n+p, t, i, i, w, e, col, vs, ve, ns, ne, bad, h, x, read(t, i, 24n, s, top), gx, known),
    Equal.trans(H.Scan, one, two, finish,
      take(2n+p, t, b, I.before(i), a1, e, col, vs, ve, n1, ne, bad, h, y, preceding(t, i, 2n+p, 16n, s, eq, second), gy, known),
      Equal.trans(H.Scan, two, three, finish,
        take(1n+p, t, c, I.before(b), a2, e, col, vs, ve, n2, ne, bad, h, z, preceding(t, b, 1n+p, 8n, s, eb, third), gz, known),
        take(p, t, d, I.before(c), a3, e, col, vs, ve, n3, ne, bad, h, u, preceding(t, c, p, 0n, s, ec, low), gu, known))))
