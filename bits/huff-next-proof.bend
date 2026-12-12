import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-kraft.bend as K
import ./huff-count-nat-proof.bend as C

def flag(r: Array<U32> & Bool) -> Bool:
  (ignored, ok) = r
  ok

def dead(f: Nat, +l: U32, +code: U32, +left: U32, -n: Array<U32>, r: Array<U32> & U32) ->
    {flag(B.next.go(f, l, code, left, False{}, n, r)) == False{} : Bool}:
  match f:
    case 0n:
      match r:
        case (t, v):
          {==}
    case 1n+p:
      match r:
        case (t, +v):
          +nx = U32.shln(U32.add(code, v), 1n)
          dead(p, U32.add(l, 1), nx, U32.mul(U32.sub(left, v), 2), Array.set(U32, n, l, nx), Array.get(U32, t, l))

def mul(+a: U32, +b: U32, +limit: Nat, eq: {L.pow2(32n) == limit : Nat}, h: N.lt(Nat.mul(U32.to_nat(a), U32.to_nat(b)), limit)) ->
    {U32.to_nat(U32.mul(a, b)) == Nat.mul(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  L.u32_mul_nat(a, b, C.below(Nat.mul(U32.to_nat(a), U32.to_nat(b)), limit, eq, h))

def next_slots(+left: U32, +c: U32, +limit: Nat, eq: {L.pow2(32n) == limit : Nat},
    ok: N.le(U32.to_nat(c), U32.to_nat(left)), h: N.lt(Nat.double(Nat.sub(U32.to_nat(left), U32.to_nat(c))), limit)) ->
    {U32.to_nat(U32.mul(U32.sub(left, c), 2)) == Nat.double(Nat.sub(U32.to_nat(left), U32.to_nat(c))) : Nat}:
  +s = U32.sub(left, c)
  +d = Nat.sub(U32.to_nat(left), U32.to_nat(c))
  +es = L.u32_sub_nat(left, c, ok)
  +em : {Nat.mul(d, 2n) == Nat.double(d) : Nat} =
    Equal.trans(Nat, Nat.mul(d, 2n), Nat.double(Nat.mul(d, 1n)), Nat.double(d),
      Equal.sym(Nat, Nat.double(Nat.mul(d, 1n)), Nat.mul(d, 2n), N.mul_double_sym(d, 1n)),
      Equal.cong(Nat, Nat, x => Nat.double(x), Nat.mul(d, 1n), d, N.mul_one(d)))
  room : N.lt(Nat.mul(U32.to_nat(s), 2n), limit) =
    (%Equal.sym(Nat, U32.to_nat(s), d, es) : N.lt(Nat.mul(_, 2n), limit)
     %Equal.sym(Nat, Nat.mul(d, 2n), Nat.double(d), em) : N.lt(_, limit)
     h)
  %em : {U32.to_nat(U32.mul(s, 2)) == _ : Nat}
  %es : {U32.to_nat(U32.mul(s, 2)) == Nat.mul(_, 2n) : Nat}
  mul(s, 2, limit, eq, room)

def bound_slots(+p: Nat, +left: Nat, +c: Nat, +limit: Nat, fit: N.lt(K.scale(1n+p, left), limit)) ->
    N.lt(K.scale(p, Nat.double(Nat.sub(left, c))), limit):
  N.lt_of_le_of_lt(K.scale(p, Nat.double(Nat.sub(left, c))), K.scale(p, Nat.double(left)), limit,
    K.scale_le(p, Nat.double(Nat.sub(left, c)), Nat.double(left), N.double_le_double(Nat.sub(left, c), left, N.sub_le(left, c))), fit)

def cmp_nat(~S: Data, ~counts: S -> Nat -> Nat, +s: S, +q: U32, +v: U32, +left: U32, eq: {U32.to_nat(v) == counts(s, U32.to_nat(q)) : Nat}) ->
    {Nat.is_le(counts(s, U32.to_nat(q)), U32.to_nat(left)) == U32.is_le(v, left) : Bool}:
  %eq : {Nat.is_le(_, U32.to_nat(left)) == U32.is_le(v, left) : Bool}
  L.u32_le_nat_sym(v, left)

def step(~S: Data, ~counts: S -> Nat -> Nat, b: Bool, +p: Nat, +s: S, +q: U32, +l: U32, +left: U32, +code: U32, +v: U32, +t: A.Tree, -n: Array<U32>,
    +e: {U32.is_le(v, left) == b : Bool}, cv: {U32.to_nat(v) == counts(s, U32.to_nat(q)) : Nat},
    next: N.le(U32.to_nat(v), U32.to_nat(left)) ->
      {flag(B.next.go(p, U32.add(l, 1), U32.shln(U32.add(code, v), 1n), U32.mul(U32.sub(left, v), 2), True{},
          Array.set(U32, n, l, U32.shln(U32.add(code, v), 1n)), Array.get(U32, A.build(t), l)))
       == K.accept(~S, ~counts, p, s, 1n+U32.to_nat(q), Nat.double(Nat.sub(U32.to_nat(left), counts(s, U32.to_nat(q))))) : Bool}) ->
    {flag(B.next.go(p, U32.add(l, 1), U32.shln(U32.add(code, v), 1n), U32.mul(U32.sub(left, v), 2), b,
        Array.set(U32, n, l, U32.shln(U32.add(code, v), 1n)), Array.get(U32, A.build(t), l)))
     == K.accept(~S, ~counts, 1n+p, s, U32.to_nat(q), U32.to_nat(left)) : Bool}:
  match b:
    case True{}:
      +nx = U32.shln(U32.add(code, v), 1n)
      +ok = Equal.trans(Bool, Nat.is_le(counts(s, U32.to_nat(q)), U32.to_nat(left)), U32.is_le(v, left), True{}, cmp_nat(~S, ~counts, s, q, v, left, cv), e)
      %Equal.sym(Bool, Nat.is_le(counts(s, U32.to_nat(q)), U32.to_nat(left)), True{}, ok) :
        {flag(B.next.go(p, U32.add(l, 1), nx, U32.mul(U32.sub(left, v), 2), True{}, Array.set(U32, n, l, nx), Array.get(U32, A.build(t), l)))
         == Bool.and(_, K.accept(~S, ~counts, p, s, 1n+U32.to_nat(q), Nat.double(Nat.sub(U32.to_nat(left), counts(s, U32.to_nat(q)))))) : Bool}
      next(Equal.trans(Bool, Nat.is_le(U32.to_nat(v), U32.to_nat(left)), U32.is_le(v, left), True{}, L.u32_le_nat_sym(v, left), e))
    case False{}:
      +nx = U32.shln(U32.add(code, v), 1n)
      +ok = Equal.trans(Bool, Nat.is_le(counts(s, U32.to_nat(q)), U32.to_nat(left)), U32.is_le(v, left), False{}, cmp_nat(~S, ~counts, s, q, v, left, cv), e)
      %Equal.sym(Bool, Nat.is_le(counts(s, U32.to_nat(q)), U32.to_nat(left)), False{}, ok) :
        {flag(B.next.go(p, U32.add(l, 1), nx, U32.mul(U32.sub(left, v), 2), False{}, Array.set(U32, n, l, nx), Array.get(U32, A.build(t), l)))
         == Bool.and(_, K.accept(~S, ~counts, p, s, 1n+U32.to_nat(q), Nat.double(Nat.sub(U32.to_nat(left), counts(s, U32.to_nat(q)))))) : Bool}
      dead(p, U32.add(l, 1), nx, U32.mul(U32.sub(left, v), 2), Array.set(U32, n, l, nx), Array.get(U32, A.build(t), l))

def index_now(+q: U32, +f: Nat, b: N.le(Nat.add(U32.to_nat(q), f), 17n)) -> N.lt(U32.to_nat(q), 32n):
  N.lt_of_le_of_lt(U32.to_nat(q), 17n, 32n, N.le_trans(U32.to_nat(q), Nat.add(U32.to_nat(q), f), 17n, N.le_add_right(U32.to_nat(q), f), b), {==})

def index_next(+q: U32, +l: U32, +p: Nat, el: {U32.to_nat(l) == 1n+U32.to_nat(q) : Nat}, b: N.le(Nat.add(U32.to_nat(q), 1n+p), 17n)) ->
    N.le(Nat.add(U32.to_nat(l), p), 17n):
  %Equal.sym(Nat, U32.to_nat(l), 1n+U32.to_nat(q), el) : N.le(Nat.add(_, p), 17n)
  %N.add_succ(U32.to_nat(q), p) : N.le(_, 17n)
  b

def index_follow(+l: U32, +p: Nat, +limit: Nat, width: {L.pow2(32n) == limit : Nat}, high: N.lt(18n, limit),
    b: N.le(Nat.add(U32.to_nat(l), p), 17n)) -> {U32.to_nat(U32.add(l, 1)) == 1n+U32.to_nat(l) : Nat}:
  C.inc(l, limit, width, N.lt_of_le_of_lt(1n+U32.to_nat(l), 18n, limit,
    N.le_trans(U32.to_nat(l), Nat.add(U32.to_nat(l), p), 17n, N.le_add_right(U32.to_nat(l), p), b), high))

def live(~S: Data, ~counts: S -> Nat -> Nat, ~tree: S -> A.Tree, ~Evidence: S -> Data,
    ~oracle: @+s: S -> Evidence(s) -> @+i: U32 -> N.lt(U32.to_nat(i), 32n) -> {U32.to_nat(A.get(tree(s), i)) == counts(s, U32.to_nat(i)) : Nat},
    f: Nat, +s: S, +evidence: Evidence(s), +q: U32, +l: U32, +left: U32, +code: U32, -n: Array<U32>,
    +limit: Nat, +width: {L.pow2(32n) == limit : Nat}, +high: N.lt(18n, limit), +rb: N.le(Nat.add(U32.to_nat(q), f), 17n),
    +el: {U32.to_nat(l) == 1n+U32.to_nat(q) : Nat}, fit: N.lt(K.scale(f, U32.to_nat(left)), limit)) ->
    {flag(B.next.go(f, l, code, left, True{}, n, Array.get(U32, A.build(tree(s)), q))) == K.accept(~S, ~counts, f, s, U32.to_nat(q), U32.to_nat(left)) : Bool}:
  match f:
    case 0n:
      +t = tree(s)
      %Equal.sym(Array<U32> & U32, Array.get(U32, A.build(t), q), (A.build(t), A.get(t, q)), A.get_bridge(t, q)) :
        {flag(B.next.go(0n, l, code, left, True{}, n, _)) == True{} : Bool}
      {==}
    case 1n+ +p:
      +t = tree(s)
      +v = A.get(t, q)
      +nx = U32.shln(U32.add(code, v), 1n)
      +b = U32.is_le(v, left)
      +nl = U32.mul(U32.sub(left, v), 2)
      +leftn = U32.to_nat(left)
      +vn = U32.to_nat(v)
      +after = Nat.double(Nat.sub(leftn, vn))
      +room = bound_slots(p, leftn, vn, limit, fit)
      +nb = index_next(q, l, p, el, rb)
      +ev = oracle(s, evidence, q, index_now(q, 1n+p, rb))
      -tab = Array.set(U32, n, l, nx)
      %Equal.sym(Array<U32> & U32, Array.get(U32, A.build(t), q), (A.build(t), v), A.get_bridge(t, q)) :
        {flag(B.next.go(1n+p, l, code, left, True{}, n, _)) == K.accept(~S, ~counts, 1n+p, s, U32.to_nat(q), leftn) : Bool}
      step(~S, ~counts, b, p, s, q, l, left, code, v, t, n, {==}, ev,
        ok => (
          +en = next_slots(left, v, limit, width, ok, N.lt_of_le_of_lt(after, K.scale(p, after), limit, K.scale_ge(p, after), room))
          %el : {flag(B.next.go(p, U32.add(l, 1), nx, nl, True{}, tab, Array.get(U32, A.build(t), l))) ==
            K.accept(~S, ~counts, p, s, _, Nat.double(Nat.sub(leftn, counts(s, U32.to_nat(q))))) : Bool}
          %ev : {flag(B.next.go(p, U32.add(l, 1), nx, nl, True{}, tab, Array.get(U32, A.build(t), l))) ==
            K.accept(~S, ~counts, p, s, U32.to_nat(l), Nat.double(Nat.sub(leftn, _))) : Bool}
          %en : {flag(B.next.go(p, U32.add(l, 1), nx, nl, True{}, tab, Array.get(U32, A.build(t), l))) ==
            K.accept(~S, ~counts, p, s, U32.to_nat(l), _) : Bool}
          live(~S, ~counts, ~tree, ~Evidence, ~oracle, p, s, evidence, l, U32.add(l, 1), nl, nx, tab, limit, width, high, nb,
            index_follow(l, p, limit, width, high, nb),
            (%Equal.sym(Nat, U32.to_nat(nl), after, en) : N.lt(K.scale(p, _), limit); room))))
