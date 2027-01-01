import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./array-proof.bend as A
import ./huff-bands-proof.bend as Bands
import ./huff-kraft.bend as K
import ./huff-cursors-proof.bend as C
import ./huff-cursor-frame-proof.bend as Frame
import ./huff-canonical-step.bend as Step
import ./huff-step-arithmetic.bend as Arith

def earlier(+j: U32, +l: U32, e: {U32.to_nat(l) == 1n+U32.to_nat(j) : Nat}) -> N.lt(U32.to_nat(j), U32.to_nat(l)):
  %Equal.sym(Nat, U32.to_nat(l), 1n+U32.to_nat(j), e) : N.lt(U32.to_nat(j), _)
  N.lt_succ_self(U32.to_nat(j))

def count_ok(~S: Data, ~counts: S -> Nat -> Nat, +s: S, +q: Nat, +v: U32, +slots: U32, +f: Nat,
    ev: {U32.to_nat(v) == counts(s, q) : Nat}, ok: {K.accept(~S, ~counts, 1n+f, s, q, U32.to_nat(slots)) == True{} : Bool}) ->
    N.le(U32.to_nat(v), U32.to_nat(slots)):
  %Equal.sym(Nat, U32.to_nat(v), counts(s, q), ev) : N.le(_, U32.to_nat(slots))
  Step.accept_head(~S, ~counts, f, s, q, U32.to_nat(slots), ok)

def keep_accept(~S: Data, ~counts: S -> Nat -> Nat, +s: S, +q: Nat, +l: Nat, +v: U32, +slots: U32, +f: Nat,
    ev: {U32.to_nat(v) == counts(s, q) : Nat}, el: {l == 1n+q : Nat}, eb: {U32.to_nat(U32.mul(U32.sub(slots, v), 2)) == Nat.double(Nat.sub(U32.to_nat(slots), U32.to_nat(v))) : Nat},
    ok: {K.accept(~S, ~counts, 1n+f, s, q, U32.to_nat(slots)) == True{} : Bool}) ->
    {K.accept(~S, ~counts, f, s, l, U32.to_nat(U32.mul(U32.sub(slots, v), 2))) == True{} : Bool}:
  %Equal.sym(Nat, l, 1n+q, el) : {K.accept(~S, ~counts, f, s, _, U32.to_nat(U32.mul(U32.sub(slots, v), 2))) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.mul(U32.sub(slots, v), 2)), Nat.double(Nat.sub(U32.to_nat(slots), U32.to_nat(v))), eb) :
    {K.accept(~S, ~counts, f, s, 1n+q, _) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(v), counts(s, q), ev) : {K.accept(~S, ~counts, f, s, 1n+q, Nat.double(Nat.sub(U32.to_nat(slots), _))) == True{} : Bool}
  Step.accept_tail(~S, ~counts, f, s, q, U32.to_nat(slots), ok)

def after_step(~S: Data, ~counts: S -> Nat -> Nat, -Goal: Type, +s: S, +q: Nat, +l: Nat, +code: U32, +v: U32, +slots: U32, +f: Nat, +limit: Nat,
    ec: {U32.to_nat(code) == Bands.start(~S, ~counts, q, s) : Nat}, +ev: {U32.to_nat(v) == counts(s, q) : Nat}, +el: {l == 1n+q : Nat},
    before: {K.accept(~S, ~counts, 1n+f, s, q, U32.to_nat(slots)) == True{} : Bool}, adv: Step.Advance<f, code, v, slots, limit>,
    cont: {U32.to_nat(U32.shln(U32.add(code, v), 1n)) == Bands.start(~S, ~counts, l, s) : Nat} ->
      {K.accept(~S, ~counts, f, s, l, U32.to_nat(U32.mul(U32.sub(slots, v), 2))) == True{} : Bool} ->
      N.lt(K.scale(f, Nat.add(U32.to_nat(U32.shln(U32.add(code, v), 1n)), U32.to_nat(U32.mul(U32.sub(slots, v), 2)))), limit) ->
      Goal) -> Goal:
  Step.ExactAdvance{ea, eb, room} = adv
  cont(Step.start_next(~S, ~counts, s, q, l, code, v, ec, ev, el, ea), keep_accept(~S, ~counts, s, q, l, v, slots, f, ev, el, eb, before), room)

def first_exact(~S: Data, ~counts: S -> Nat -> Nat, +s: S, +p: Nat, +l: U32, +q: U32, +code: U32, +slots: U32, +ok: Bool, +n: A.Tree, +hist: A.Tree, +j: U32,
    +limit: Nat, +width: {L.pow2(32n) == limit : Nat}, high: N.lt(18n, limit), b: N.le(Nat.add(U32.to_nat(l), 1n+p), 18n),
    el: {U32.to_nat(l) == 1n+U32.to_nat(q) : Nat}, ec: {U32.to_nat(code) == Bands.start(~S, ~counts, U32.to_nat(q), s) : Nat},
    +ev: {U32.to_nat(A.get(hist, q)) == counts(s, U32.to_nat(q)) : Nat}, expect: {U32.to_nat(j) == U32.to_nat(l) : Nat},
    room: N.lt(K.scale(1n+p, Nat.add(U32.to_nat(code), U32.to_nat(slots))), limit),
    accepted: {K.accept(~S, ~counts, 1n+p, s, U32.to_nat(q), U32.to_nat(slots)) == True{} : Bool}, sh: A.shape(5n, n)) ->
    {U32.to_nat(A.get(Frame.tree(C.next(1n+p, l, q, code, slots, ok, n, hist)), j)) == Bands.start(~S, ~counts, U32.to_nat(j), s) : Nat}:
  +v = A.get(hist, q)
  %Equal.sym(U32, j, l, L.u32_to_nat_inj(j, l, expect)) :
    {U32.to_nat(A.get(Frame.tree(C.next(1n+p, l, q, code, slots, ok, n, hist)), _)) == Bands.start(~S, ~counts, U32.to_nat(_), s) : Nat}
  %Equal.sym(U32, A.get(Frame.tree(C.next(1n+p, l, q, code, slots, ok, n, hist)), l), U32.shln(U32.add(code, v), 1n),
    Frame.written(p, l, q, code, slots, ok, n, hist, limit, width, high, b, sh)) : {U32.to_nat(_) == Bands.start(~S, ~counts, U32.to_nat(l), s) : Nat}
  Step.start_next(~S, ~counts, s, U32.to_nat(q), U32.to_nat(l), code, v, ec, ev, el,
    Arith.shift_sum(code, v, limit, width,
      Step.more_code(p, U32.to_nat(code), U32.to_nat(v), U32.to_nat(slots), limit,
        count_ok(~S, ~counts, s, U32.to_nat(q), v, slots, p, ev, accepted), room)))

def walk(~S: Data, ~counts: S -> Nat -> Nat, ~histogram: S -> A.Tree, ~Evidence: S -> Data,
    ~oracle: @+s:S -> Evidence(s) -> @+i:U32 -> N.lt(U32.to_nat(i), 32n) -> {U32.to_nat(A.get(histogram(s), i)) == counts(s, U32.to_nat(i)) : Nat},
    delta: Nat, f: Nat, +s: S, +evidence: Evidence(s), +l: U32, +q: U32, +code: U32, +slots: U32, +ok: Bool, +n: A.Tree, +j: U32,
    +limit: Nat, +width: {L.pow2(32n) == limit : Nat}, +high: N.lt(18n, limit),
    +b: N.le(Nat.add(U32.to_nat(l), f), 18n), +el: {U32.to_nat(l) == 1n+U32.to_nat(q) : Nat},
    at: N.lt(delta, f), je: {U32.to_nat(j) == Nat.add(delta, U32.to_nat(l)) : Nat}, sh: A.shape(5n, n),
    ec: {U32.to_nat(code) == Bands.start(~S, ~counts, U32.to_nat(q), s) : Nat},
    +room: N.lt(K.scale(f, Nat.add(U32.to_nat(code), U32.to_nat(slots))), limit),
    +accepted: {K.accept(~S, ~counts, f, s, U32.to_nat(q), U32.to_nat(slots)) == True{} : Bool}) ->
    {U32.to_nat(A.get(Frame.tree(C.next(f, l, q, code, slots, ok, n, histogram(s))), j)) == Bands.start(~S, ~counts, U32.to_nat(j), s) : Nat}:
  match delta f:
    case _ 0n:
      Empty.absurd({U32.to_nat(A.get(n, j)) == Bands.start(~S, ~counts, U32.to_nat(j), s) : Nat}, N.lt_zero(delta)(at))
    case 0n 1n+ +p:
      +ev = oracle(s, evidence, q, N.lt_trans(U32.to_nat(q), U32.to_nat(l), 32n, earlier(q, l, el), Frame.index_small(l, p, b)))
      first_exact(~S, ~counts, s, p, l, q, code, slots, ok, n, histogram(s), j, limit, width, high, b, el, ec, ev, je, room, accepted, sh)
    case 1n+ +d 1n+ +p:
      +t = histogram(s)
      +v = A.get(t, q)
      +nx = U32.shln(U32.add(code, v), 1n)
      +sl = U32.mul(U32.sub(slots, v), 2)
      +yes = Bool.and(ok, U32.is_le(v, slots))
      +nl = U32.add(l, 1)
      +nt = A.set(n, l, nx)
      +en = Frame.bump_index(l, p, limit, width, high, b)
      +ev = oracle(s, evidence, q, N.lt_trans(U32.to_nat(q), U32.to_nat(l), 32n, earlier(q, l, el), Frame.index_small(l, p, b)))
      +h = count_ok(~S, ~counts, s, U32.to_nat(q), v, slots, p, ev, accepted)
      after_step(~S, ~counts, {U32.to_nat(A.get(Frame.tree(C.next(p, nl, l, nx, sl, yes, nt, t)), j)) == Bands.start(~S, ~counts, U32.to_nat(j), s) : Nat},
        s, U32.to_nat(q), U32.to_nat(l), code, v, slots, p, limit, ec, ev, el, accepted, Step.exact(p, code, v, slots, limit, width, h, room),
        ne => na => nr => walk(~S, ~counts, ~histogram, ~Evidence, ~oracle, d, p, s, evidence, nl, l, nx, sl, yes, nt, j, limit, width, high,
          (%Equal.sym(Nat, U32.to_nat(nl), 1n+U32.to_nat(l), en) : N.le(Nat.add(_, p), 18n); Frame.open_index(l, p, b)),
          en, at,
          (%Equal.sym(Nat, U32.to_nat(nl), 1n+U32.to_nat(l), en) : {U32.to_nat(j) == Nat.add(d, _) : Nat}
           %Equal.sym(Nat, Nat.add(d, 1n+U32.to_nat(l)), 1n+Nat.add(d, U32.to_nat(l)), N.add_succ(d, U32.to_nat(l))) : {U32.to_nat(j) == _ : Nat}
           je),
          A.set_shape(5n, n, l, nx, sh), ne, nr, na))
