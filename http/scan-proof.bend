import Base
import ./pure.bend as H
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./scan-index-proof.bend as I
import ./scan-word-proof.bend as S
import bend-mathlib@0.8.0.0/bool.bend as B

def get(+t: T.Tree<U32>, +j: U32) -> Array<U32> & U32:
  Array.get(U32, S.arr(t), I.slot(j))

def fast(+p: Nat, +t: T.Tree<U32>, +i: U32, +j: U32, +lf: Bool, +w: U32, +e: U32, +col: U32, +vs: U32, +ve: U32, +ns: U32, +ne: U32, +bad: Bool, +h: H.Headers) -> H.Scan:
  H.scanw(p, H.scan.next(i, lf, ne, get(t, j)), lf, i, w, e, col, vs, ve, ns, ne, bad, h)

def slow(+p: Nat, +t: T.Tree<U32>, +i: U32, +j: U32, +lf: Bool, +w: U32, +e: U32, +col: U32, +vs: U32, +ve: U32, +ns: U32, +ne: U32, +bad: Bool, +h: H.Headers) -> H.Scan:
  S.scan(p, lf, Bytes.peek(S.arr(t), j), i, w, e, col, vs, ve, ns, ne, bad, h)

def Tail(+p: Nat, +t: T.Tree<U32>, +i: U32, +lf: Bool, +w: U32, +e: U32, +col: U32, +vs: U32, +ve: U32, +ns: U32, +ne: U32, +bad: Bool, +h: H.Headers) -> Type:
  +k = I.prev(i)
  +j = I.before(i)
  {fast(p, t, k, j, lf, w, e, col, vs, ve, ns, ne, bad, h) == slow(p, t, k, j, lf, w, e, col, vs, ve, ns, ne, bad, h) : H.Scan}

def Resume(+p: Nat, +t: T.Tree<U32>) -> Type:
  @+i:U32 -> {U32.to_nat(i) == p : Nat} -> @+lf:Bool ->
  @+w:U32 -> @+e:U32 -> @+col:U32 -> @+vs:U32 -> @+ve:U32 -> @+ns:U32 -> @+ne:U32 -> @+bad:Bool -> @+h:H.Headers ->
  Tail(p, t, i, lf, w, e, col, vs, ve, ns, ne, bad, h)

def finish(+t: T.Tree<U32>, +i: U32, +lf: Bool, +w: U32, +e: U32, +col: U32, +vs: U32, +ve: U32, +ns: U32, +ne: U32, +bad: Bool, +h: H.Headers) -> Tail(0n, t, i, lf, w, e, col, vs, ve, ns, ne, bad, h):
  +k = I.prev(i)
  +j = I.before(i)
  %T.tree_get(U32, t, I.slot(j)) :
    {H.scanw(0n, H.scan.next(k, lf, ne, _), lf, k, w, e, col, vs, ve, ns, ne, bad, h) == S.scan(0n, lf, Bytes.peek.of(Bytes.shift(j), _), k, w, e, col, vs, ve, ns, ne, bad, h) : H.Scan}
  {==}

def enabled(+t: T.Tree<U32>, +i: U32, +lf: Bool, +ne: U32) -> Bool:
  +ok = Bool.and(U32.is_eq(U32.and(i, 3), 3), Bool.and(Bool.not(lf), Bool.not(U32.is_eq(ne, 0))))
  Bool.and(ok, H.scan.plain(S.word(t, i)))

def loaded(+p: Nat, +go: Bool, +lf: Bool, +t: T.Tree<U32>, +i: U32, +w: U32, +e: U32, +col: U32, +vs: U32, +ve: U32, +ns: U32, +ne: U32, +bad: Bool, +h: H.Headers) -> H.Scan:
  H.scanw(1n+p, (go, (S.arr(t), S.word(t, i))), lf, i, w, e, col, vs, ve, ns, ne, bad, h)

def skip(+p: Nat, +lf: Bool, +t: T.Tree<U32>, +i: U32, +w: U32, +e: U32, +col: U32, +vs: U32, +ve: U32, +ns: U32, +ne: U32, +bad: Bool, +h: H.Headers,
    +eq: {U32.to_nat(i) == 3n+p : Nat}, +go: {enabled(t, i, lf, ne) == True{} : Bool}, next: Resume(p, t)) ->
    {loaded(3n+p, True{}, lf, t, i, w, e, col, vs, ve, ns, ne, bad, h) == slow(4n+p, t, i, i, lf, w, e, col, vs, ve, ns, ne, bad, h) : H.Scan}:
  +test = U32.is_eq(U32.and(i, 3), 3)
  +live = Bool.not(lf)
  +full = Bool.not(U32.is_eq(ne, 0))
  +v = S.word(t, i)
  +ok = Bool.and(test, Bool.and(live, full))
  +plain = B.eq_true_of_and_right(ok, H.scan.plain(v), go)
  +guard = B.eq_true_of_and_left(ok, H.scan.plain(v), go)
  +aligned = B.eq_true_of_and_left(test, Bool.and(live, full), guard)
  +rest = B.eq_true_of_and_right(test, Bool.and(live, full), guard)
  +off = S.off(lf, B.eq_true_of_and_left(live, full, rest))
  +known = S.off(U32.is_eq(ne, 0), B.eq_true_of_and_right(live, full, rest))
  +j = U32.sub(i, 3)
  +le : N.le(3n, U32.to_nat(i)) = (%Equal.sym(Nat, U32.to_nat(i), 3n+p, eq) : N.le(3n, _); N.zero_le(p))
  +at = Equal.trans(Nat, U32.to_nat(j), Nat.sub(U32.to_nat(i), 3n), p, L.u32_sub_nat(i, 3, le),
    (%Equal.sym(Nat, U32.to_nat(i), 3n+p, eq) : {Nat.sub(_, 3n) == p : Nat}; N.sub_zero(p)))
  -a = loaded(3n+p, True{}, False{}, t, i, w, e, col, vs, ve, ns, ne, bad, h)
  -b = S.end(p, t, j, v, e, col, vs, ve, j, ne, bad, h)
  -c = slow(4n+p, t, i, i, False{}, w, e, col, vs, ve, ns, ne, bad, h)
  %Equal.sym(Bool, lf, False{}, off) : {loaded(3n+p, True{}, _, t, i, w, e, col, vs, ve, ns, ne, bad, h) == slow(4n+p, t, i, i, _, w, e, col, vs, ve, ns, ne, bad, h) : H.Scan}
  Equal.trans(H.Scan, a, b, c, next(j, at, False{}, v, e, col, vs, ve, j, ne, bad, h),
    Equal.sym(H.Scan, c, b, S.four(p, t, i, w, e, col, vs, ve, ns, ne, bad, h, eq, I.aligned(i, aligned), known, plain)))

def After(p: Nat, +t: T.Tree<U32>) -> Type:
  match p:
    case 3n+q:
      Resume(q, t)
    case _:
      Unit

def once(lf: Bool, +p: Nat, +t: T.Tree<U32>, +i: U32, +w: U32, +e: U32, +col: U32, +vs: U32, +ve: U32, +ns: U32, +ne: U32, +bad: Bool, +h: H.Headers) -> H.Scan:
  match lf:
    case True{}:
      +c = I.octet(S.word(t, i), Bytes.shift(i))
      +j = U32.add(i, 1)
      +e2 = Bool.pick(U32, U32.is_eq(c, 13), i, j)
      +cl = U32.is_eq(c, 58)
      +em = U32.is_eq(e, U32.add(i, 2))
      H.scanw(p, H.scan.next(I.prev(i), U32.is_eq(c, 10), Bool.pick(U32, H.is_sp(c), 0, j), get(t, I.before(i))), U32.is_eq(c, 10), I.prev(i), U32.or(U32.shln(w, 8n), c), e2,
        Bool.pick(U32, cl, i, e2), Bool.pick(U32, cl, j, 0), Bool.pick(U32, cl, j, 0), i, Bool.pick(U32, H.is_sp(c), 0, j),
        Bool.or(bad, H.scan.folded(em, w)), H.scan.push(em, w, U32.add(i, 2), col, vs, ve, h))
    case False{}:
      +c = I.octet(S.word(t, i), Bytes.shift(i))
      +j = U32.add(i, 1)
      +cl = U32.is_eq(c, 58)
      +sp = H.is_sp(c)
      +no = U32.is_eq(ne, 0)
      H.scanw(p, H.scan.next(I.prev(i), U32.is_eq(c, 10), Bool.pick(U32, Bool.and(no, Bool.not(sp)), j, ne), get(t, I.before(i))), U32.is_eq(c, 10), I.prev(i), U32.or(U32.shln(w, 8n), c), e,
        Bool.pick(U32, cl, i, col), Bool.pick(U32, cl, Bool.pick(U32, no, j, ns), vs), Bool.pick(U32, cl, Bool.pick(U32, no, j, ne), ve),
        Bool.pick(U32, sp, ns, i), Bool.pick(U32, Bool.and(no, Bool.not(sp)), j, ne), bad, h)

def scalar(+lf: Bool, +p: Nat, +go: Bool, +t: T.Tree<U32>, +i: U32, +w: U32, +e: U32, +col: U32, +vs: U32, +ve: U32, +ns: U32, +ne: U32, +bad: Bool, +h: H.Headers,
    eq: {U32.to_nat(i) == p : Nat}, next: Resume(p, t),
    current: {loaded(p, go, lf, t, i, w, e, col, vs, ve, ns, ne, bad, h) == once(lf, p, t, i, w, e, col, vs, ve, ns, ne, bad, h) : H.Scan}) ->
    {loaded(p, go, lf, t, i, w, e, col, vs, ve, ns, ne, bad, h) == slow(1n+p, t, i, i, lf, w, e, col, vs, ve, ns, ne, bad, h) : H.Scan}:
  match lf:
    case True{}:
      +c = I.octet(S.word(t, i), Bytes.shift(i))
      +j = U32.add(i, 1)
      +e2 = Bool.pick(U32, U32.is_eq(c, 13), i, j)
      +cl = U32.is_eq(c, 58)
      +em = U32.is_eq(e, U32.add(i, 2))
      %Equal.sym(H.Scan, loaded(p, go, True{}, t, i, w, e, col, vs, ve, ns, ne, bad, h), once(True{}, p, t, i, w, e, col, vs, ve, ns, ne, bad, h), current) : { _ == slow(1n+p, t, i, i, True{}, w, e, col, vs, ve, ns, ne, bad, h) : H.Scan}
      %T.tree_get(U32, t, I.slot(i)) : {once(True{}, p, t, i, w, e, col, vs, ve, ns, ne, bad, h) == S.scan(1n+p, True{}, Bytes.peek.of(Bytes.shift(i), _), i, w, e, col, vs, ve, ns, ne, bad, h) : H.Scan}
      next(i, eq, U32.is_eq(c, 10), U32.or(U32.shln(w, 8n), c), e2,
        Bool.pick(U32, cl, i, e2), Bool.pick(U32, cl, j, 0), Bool.pick(U32, cl, j, 0), i, Bool.pick(U32, H.is_sp(c), 0, j),
        Bool.or(bad, H.scan.folded(em, w)), H.scan.push(em, w, U32.add(i, 2), col, vs, ve, h))
    case False{}:
      +c = I.octet(S.word(t, i), Bytes.shift(i))
      +j = U32.add(i, 1)
      +cl = U32.is_eq(c, 58)
      +sp = H.is_sp(c)
      +no = U32.is_eq(ne, 0)
      %Equal.sym(H.Scan, loaded(p, go, False{}, t, i, w, e, col, vs, ve, ns, ne, bad, h), once(False{}, p, t, i, w, e, col, vs, ve, ns, ne, bad, h), current) : { _ == slow(1n+p, t, i, i, False{}, w, e, col, vs, ve, ns, ne, bad, h) : H.Scan}
      %T.tree_get(U32, t, I.slot(i)) : {once(False{}, p, t, i, w, e, col, vs, ve, ns, ne, bad, h) == S.scan(1n+p, False{}, Bytes.peek.of(Bytes.shift(i), _), i, w, e, col, vs, ve, ns, ne, bad, h) : H.Scan}
      next(i, eq, U32.is_eq(c, 10), U32.or(U32.shln(w, 8n), c), e,
        Bool.pick(U32, cl, i, col), Bool.pick(U32, cl, Bool.pick(U32, no, j, ns), vs), Bool.pick(U32, cl, Bool.pick(U32, no, j, ne), ve),
        Bool.pick(U32, sp, ns, i), Bool.pick(U32, Bool.and(no, Bool.not(sp)), j, ne), bad, h)

def dispatch(+p: Nat, +go: Bool, +lf: Bool, +t: T.Tree<U32>, +i: U32, +w: U32, +e: U32, +col: U32, +vs: U32, +ve: U32, +ns: U32, +ne: U32, +bad: Bool, +h: H.Headers,
    +eq: {U32.to_nat(i) == p : Nat}, ok: {enabled(t, i, lf, ne) == go : Bool}, next: Resume(p, t), jump: After(p, t)) ->
    {loaded(p, go, lf, t, i, w, e, col, vs, ve, ns, ne, bad, h) == slow(1n+p, t, i, i, lf, w, e, col, vs, ve, ns, ne, bad, h) : H.Scan}:
  match p go lf:
    case 3n+ +q True{} _:
      skip(q, lf, t, i, w, e, col, vs, ve, ns, ne, bad, h, eq, ok, jump)
    case 3n+ +q False{} True{}:
      scalar(True{}, 3n+q, False{}, t, i, w, e, col, vs, ve, ns, ne, bad, h, eq, next, {==})
    case 3n+ +q False{} False{}:
      scalar(False{}, 3n+q, False{}, t, i, w, e, col, vs, ve, ns, ne, bad, h, eq, next, {==})
    case 2n _ True{}:
      scalar(True{}, 2n, go, t, i, w, e, col, vs, ve, ns, ne, bad, h, eq, next, {==})
    case 2n _ False{}:
      scalar(False{}, 2n, go, t, i, w, e, col, vs, ve, ns, ne, bad, h, eq, next, {==})
    case 1n _ True{}:
      scalar(True{}, 1n, go, t, i, w, e, col, vs, ve, ns, ne, bad, h, eq, next, {==})
    case 1n _ False{}:
      scalar(False{}, 1n, go, t, i, w, e, col, vs, ve, ns, ne, bad, h, eq, next, {==})
    case 0n _ True{}:
      scalar(True{}, 0n, go, t, i, w, e, col, vs, ve, ns, ne, bad, h, eq, next, {==})
    case 0n _ False{}:
      scalar(False{}, 0n, go, t, i, w, e, col, vs, ve, ns, ne, bad, h, eq, next, {==})

def advance(+p: Nat, +t: T.Tree<U32>, +old: U32, +pos: {U32.to_nat(old) == 1n+p : Nat}, +lf: Bool, +w: U32, +e: U32, +col: U32, +vs: U32, +ve: U32, +ns: U32, +ne: U32, +bad: Bool, +h: H.Headers,
    next: Resume(p, t), jump: After(p, t)) -> Tail(1n+p, t, old, lf, w, e, col, vs, ve, ns, ne, bad, h):
  +i = I.prev(old)
  -rhs = slow(1n+p, t, i, i, lf, w, e, col, vs, ve, ns, ne, bad, h)
  %Equal.sym(U32, I.before(old), i, I.clamp(old, p, pos)) :
    {fast(1n+p, t, i, _, lf, w, e, col, vs, ve, ns, ne, bad, h) == slow(1n+p, t, i, _, lf, w, e, col, vs, ve, ns, ne, bad, h) : H.Scan}
  %T.tree_get(U32, t, I.slot(i)) :
    {H.scanw(1n+p, H.scan.next(i, lf, ne, _), lf, i, w, e, col, vs, ve, ns, ne, bad, h) == rhs : H.Scan}
  dispatch(p, enabled(t, i, lf, ne), lf, t, i, w, e, col, vs, ve, ns, ne, bad, h, I.down(old, p, pos), {==}, next, jump)

def more(+p: Nat, +t: T.Tree<U32>, next: Resume(p, t), jump: After(p, t)) -> Resume(1n+p, t):
  i => eq => lf => w => e => col => vs => ve => ns => ne => bad => h =>
    advance(p, t, i, eq, lf, w, e, col, vs, ve, ns, ne, bad, h, next, jump)

def loop(n: Nat, +t: T.Tree<U32>) -> Resume(n, t):
  match n:
    case 0n:
      i => eq => lf => w => e => col => vs => ve => ns => ne => bad => h =>
        finish(t, i, lf, w, e, col, vs, ve, ns, ne, bad, h)
    case 1n:
      more(0n, t, loop(0n, t), Unit{})
    case 2n:
      more(1n, t, loop(1n, t), Unit{})
    case 3n:
      more(2n, t, loop(2n, t), Unit{})
    case 4n+ +p:
      more(3n+p, t, loop(3n+p, t), loop(p, t))

def Claim(+n: U32, -a: Array<U32>) -> Type:
  +i = I.prev(n)
  {H.scanw.from(n, i, Array.get(U32, a, I.slot(i))) ==
    S.scan(U32.to_nat(n), False{}, Bytes.peek(a, i), i, 0, n, n, 0, 0, 0, 0, False{}, H.HEnd{}) : H.Scan}

def tree(p: Nat, +n: U32, +t: T.Tree<U32>, +eq: {U32.to_nat(n) == p : Nat}, ok: N.lt(0n, p)) -> Claim(n, S.arr(t)):
  match p:
    case 0n:
      Empty.absurd(Claim(n, S.arr(t)), N.lt_zero(0n)(ok))
    case 1n+ +q:
      +i = I.prev(n)
      %I.clamp(n, q, eq) : {fast(U32.to_nat(n), t, i, _, False{}, 0, n, n, 0, 0, 0, 0, False{}, H.HEnd{}) ==
        slow(U32.to_nat(n), t, i, _, False{}, 0, n, n, 0, 0, 0, 0, False{}, H.HEnd{}) : H.Scan}
      loop(U32.to_nat(n), t)(n, {==}, False{}, 0, n, n, 0, 0, 0, 0, False{}, H.HEnd{})

def snapshot(+n: U32, -a: Array<U32>, ok: {U32.is_lt(0, n) == True{} : Bool}, snap: T.Snapshot(U32, a)) -> Claim(n, a):
  match snap:
    case Tuple{+t, Tuple{eq, u}}:
      %eq : Claim(n, _)
      tree(U32.to_nat(n), n, t, {==}, (%L.u32_is_lt_nat(0, n) : {_ == True{} : Bool}; ok))

# No capacity assumption: both scans make the same array observations.
def same(+n: U32, a: Array<U32>, ok: {U32.is_lt(0, n) == True{} : Bool}) -> Claim(n, a):
  snapshot(n, a, ok, T.snapshot(U32, a))
