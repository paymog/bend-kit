# Generated from int/halves-div-proof.bend by python3 scripts/gen-int-hub-proof.py.
import Base
import bend-kit-int@0.3.3.0/int.bend as New
import ../word-model.bend as M
import ./append-proof.bend as A
import ./halves-proof.bend as H
import ./halves-shift-proof.bend as Shift
import ./halves-mul-proof.bend as Mul
import ../school-proof.bend as S
import ../div-core-proof.bend as Core
import ../../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# After p steps the model holds a quotient of p bits. The W64 quotient is that
# word zero-extended to 64 bits; ext(n, p, w) is the extension.
def ext(n: Nat, p: Nat, w: Word(p)) -> Word(n):
  M.Int.ext(n, p, False{}, w)

def put_zero(n: Nat) -> {Word.shl.put(n, False{}, ext(n, 0n, WNil{})) == ext(n, 0n, WNil{}) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+ +m:
      A.con(m, False{}, Word.shl.put(m, False{}, ext(m, 0n, WNil{})), ext(m, 0n, WNil{}), put_zero(m))

def put_ext(n: Nat, p: Nat, +c: Bool, w: Word(p)) -> {Word.shl.put(n, c, ext(n, p, w)) == ext(n, 1n+p, WCon{c, w}) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+ +m:
      match p:
        case 0n:
          match w:
            case WNil{}:
              A.con(m, c, Word.shl.put(m, False{}, ext(m, 0n, WNil{})), ext(m, 0n, WNil{}), put_zero(m))
        case 1n+ +q:
          match w:
            case WCon{+b, +t}:
              A.con(m, c, Word.shl.put(m, b, ext(m, q, t)), ext(m, 1n+q, WCon{b, t}), put_ext(m, q, b, t))

def pad_ext(n: Nat, p: Nat, w: Word(p), h: N.le(p, n)) -> {A.pad(n, False{}, ext(n, p, w)) == ext(1n+n, p, w) : Word(1n+n)}:
  match n:
    case 0n:
      match p:
        case 0n:
          match w:
            case WNil{}:
              {==}
        case 1n+ +q:
          Empty.absurd({A.pad(0n, False{}, ext(0n, 1n+q, w)) == ext(1n, 1n+q, w) : Word(1n)}, N.lt_zero(q)(N.lt_of_succ_le(q, 0n, h)))
    case 1n+ +m:
      match p:
        case 0n:
          match w:
            case WNil{}:
              A.con(1n+m, False{}, A.pad(m, False{}, ext(m, 0n, WNil{})), ext(1n+m, 0n, WNil{}), pad_ext(m, 0n, WNil{}, N.zero_le(m)))
        case 1n+ +q:
          match w:
            case WCon{+b, +t}:
              A.con(1n+m, b, A.pad(m, False{}, ext(m, q, t)), ext(1n+m, q, t), pad_ext(m, q, t, N.le_of_succ_le_succ(q, m, h)))

def ext_self(n: Nat, w: Word(n)) -> {ext(n, n, w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{+b, +t}:
      A.con(p, b, ext(p, p, t), t, ext_self(p, t))

# The W64 state after p steps against the model's.
def Same(+p: Nat, new: New.W64 & New.W64, old: Word(p) & Word(64n)) -> Type:
  (q, r) = new
  (qw, rw) = old
  {H.word(q) == ext(64n, p, qw) : Word(64n)} & {H.word(r) == rw : Word(64n)}

def digit(+p: Nat, +g: Bool, +q: New.W64, +qw: Word(p), e: {H.word(q) == ext(64n, p, qw) : Word(64n)}) ->
  {H.word(New.W64.shl.put(g, q)) == ext(64n, 1n+p, WCon{g, qw}) : Word(64n)}:
  Equal.trans(Word(64n), H.word(New.W64.shl.put(g, q)), Word.shl.put(64n, g, H.word(q)), ext(64n, 1n+p, WCon{g, qw}),
    Shift.ref_shl_put(g, q),
    (%Equal.sym(Word(64n), H.word(q), ext(64n, p, qw), e) : {Word.shl.put(64n, g, _) == ext(64n, 1n+p, WCon{g, qw}) : Word(64n)}
      put_ext(64n, p, g, qw)))

def fin(g: Bool, +p: Nat, +q: New.W64, +qw: Word(p), +s: New.W64, +b: New.W64, e: {H.word(q) == ext(64n, p, qw) : Word(64n)}) ->
  Same(1n+p, New.W64.divmod.fin(g, q, s, b), M.Int.udivmod.fin(p, qw, 64n, H.word(s), H.word(b), g)):
  match g:
    case True{}:
      (digit(p, True{}, q, qw, e), H.ref_sub(s, b))
    case False{}:
      (digit(p, False{}, q, qw, e), {==})

def rec(+p: Nat, +d: Bool, +q: New.W64, +qw: Word(p), +r: New.W64, +b: New.W64, e: {H.word(q) == ext(64n, p, qw) : Word(64n)}) ->
  Same(1n+p, New.W64.divmod.rec(d, b, (q, r)), M.Int.udivmod.rec(p, d, 64n, H.word(b), (qw, H.word(r)))):
  +s = New.W64.shl.put(d, r)
  %Equal.sym(Bool & Word(64n), Word.shl.out(64n, d, H.word(r)), (L.shl_carry(64n, d, H.word(r)), Word.shl.put(64n, d, H.word(r))),
    L.word_shl_out_put(64n, d, H.word(r))) :
    Same(1n+p, New.W64.divmod.rec(d, b, (q, r)), M.Int.udivmod.shl(p, qw, 64n, H.word(b), _))
  %Shift.msb_carry(d, r) : Same(1n+p, New.W64.divmod.rec(d, b, (q, r)), M.Int.udivmod.shl(p, qw, 64n, H.word(b), (_, Word.shl.put(64n, d, H.word(r)))))
  %Shift.ref_shl_put(d, r) : Same(1n+p, New.W64.divmod.rec(d, b, (q, r)), M.Int.udivmod.shl(p, qw, 64n, H.word(b), (New.W64.msb(r), _)))
  %H.ref_ucmp(s, b) :
    Same(1n+p, New.W64.divmod.rec(d, b, (q, r)), M.Int.udivmod.fin(p, qw, 64n, H.word(s), H.word(b), Bool.or(New.W64.msb(r), Cmp.is_ge(_))))
  fin(Bool.or(New.W64.msb(r), Cmp.is_ge(New.W64.ucmp(s, b))), p, q, qw, s, b, e)

def step(+p: Nat, +d: Bool, +b: New.W64, new: New.W64 & New.W64, old: Word(p) & Word(64n), h: Same(p, new, old)) ->
  Same(1n+p, New.W64.divmod.rec(d, b, new), M.Int.udivmod.rec(p, d, 64n, H.word(b), old)):
  (+q, +r) = new
  (+qw, +rw) = old
  (eq, er) = h
  %er : Same(1n+p, New.W64.divmod.rec(d, b, (q, r)), M.Int.udivmod.rec(p, d, 64n, H.word(b), (qw, _)))
  rec(p, d, q, qw, r, b, eq)

def low_digit(+a: New.W64, +p: Nat, +d: Bool, +t: Word(p), e: {H.word(a) == ext(64n, 1n+p, WCon{d, t}) : Word(64n)}) -> {d == New.W64.low(a) : Bool}:
  %Equal.sym(Bool, New.W64.low(a), Shift.head(H.word(a)), Shift.ref_low(a)) : {d == _ : Bool}
  %Equal.sym(Word(64n), H.word(a), ext(64n, 1n+p, WCon{d, t}), e) : {d == Shift.head(_) : Bool}
  {==}

def rest(+a: New.W64, +p: Nat, +d: Bool, +t: Word(p), h: N.le(p, 63n), e: {H.word(a) == ext(64n, 1n+p, WCon{d, t}) : Word(64n)}) ->
  {H.word(New.W64.shr.put(False{}, a)) == ext(64n, p, t) : Word(64n)}:
  %Equal.sym(Word(64n), H.word(New.W64.shr.put(False{}, a)), Shift.half(False{}, H.word(a)), Shift.ref_shr_put(False{}, a)) :
    {_ == ext(64n, p, t) : Word(64n)}
  %Equal.sym(Word(64n), H.word(a), ext(64n, 1n+p, WCon{d, t}), e) : {Shift.half(False{}, _) == ext(64n, p, t) : Word(64n)}
  pad_ext(63n, p, t, h)

def original(k: Nat, +wide: Bool, +a: New.W64, +b: New.W64) -> New.W64 & New.W64:
  match k:
    case 0n:
      (New.W64{0, 0}, Bool.pick(New.W64, wide, a, New.W64{0, 0}))
    case 1n+p:
      New.W64.divmod.rec(New.W64.low(a), b, original(p, wide, New.W64.shr.put(False{}, a), b))

def pop(+n: Nat, +rev: New.W64, +w: Word(n), +d: Bool, +b: New.W64, qr: New.W64 & New.W64,
    +h: N.le(n, 63n), +e: {H.word(rev) == ext(64n, n, w) : Word(64n)}) ->
    {New.W64.consume(1n+n, New.W64.shl.put(d, rev), b, qr) == New.W64.consume(n, rev, b, New.W64.divmod.rec(d, b, qr)) : New.W64 & New.W64}:
  +x = New.W64.shl.put(d, rev)
  +ex = digit(n, d, rev, w, e)
  +y = New.W64.shr.put(False{}, x)
  +ey = Equal.trans(Word(64n), H.word(y), ext(64n, n, w), H.word(rev), rest(x, n, d, w, h, ex), Equal.sym(Word(64n), H.word(rev), ext(64n, n, w), e))
  +same = Equal.trans(New.W64, y, H.halves(H.word(y)), rev, Equal.sym(New.W64, H.halves(H.word(y)), y, H.halves_word(y)),
    Equal.trans(New.W64, H.halves(H.word(y)), H.halves(H.word(rev)), rev, Equal.cong(Word(64n), New.W64, t => H.halves(t), H.word(y), H.word(rev), ey), H.halves_word(rev)))
  %low_digit(x, n, d, w, ex) : {New.W64.consume(n, y, b, New.W64.divmod.rec(_, b, qr)) == New.W64.consume(n, rev, b, New.W64.divmod.rec(d, b, qr)) : New.W64 & New.W64}
  Equal.cong(New.W64, New.W64 & New.W64, t => New.W64.consume(n, t, b, New.W64.divmod.rec(d, b, qr)), y, rev, same)

def collect(k: Nat, +wide: Bool, +a: New.W64, +b: New.W64, +rev: New.W64, +n: Nat, +w: Word(n),
    +h: N.le(Nat.add(k, n), 64n), +e: {H.word(rev) == ext(64n, n, w) : Word(64n)}) ->
    {New.W64.collect(k, wide, a, b, rev, n) == New.W64.consume(n, rev, b, original(k, wide, a, b)) : New.W64 & New.W64}:
  match k:
    case 0n: {==}
    case 1n+ +p:
      +d = New.W64.low(a)
      +next = New.W64.shr.put(False{}, a)
      +x = New.W64.shl.put(d, rev)
      +room : N.le(Nat.add(p, 1n+n), 64n) = (%Equal.sym(Nat, Nat.add(p, 1n+n), 1n+Nat.add(p, n), N.add_succ(p, n)) : N.le(_, 64n); h)
      +fit = N.le_trans(n, Nat.add(p, n), 63n, N.le_add_left(n, p), N.le_of_succ_le_succ(Nat.add(p, n), 63n, h))
      Equal.trans(New.W64 & New.W64, New.W64.collect(p, wide, next, b, x, 1n+n), New.W64.consume(1n+n, x, b, original(p, wide, next, b)),
        New.W64.consume(n, rev, b, original(1n+p, wide, a, b)),
        collect(p, wide, next, b, x, 1n+n, WCon{d, w}, room, digit(n, d, rev, w, e)),
        pop(n, rev, w, d, b, original(p, wide, next, b), fit, e))

def udivmod(k: Nat, +a: New.W64, aw: Word(k), +b: New.W64, +h: N.le(k, 64n), +e: {H.word(a) == ext(64n, k, aw) : Word(64n)}) ->
  Same(k, original(k, False{}, a, b), M.Int.udivmod.go(k, aw, 64n, H.word(b))):
  match k aw:
    case 0n WNil{}:
      ({==}, {==})
    case 1n+ +p WCon{+d, +t}:
      +a2 = New.W64.shr.put(False{}, a)
      %low_digit(a, p, d, t, e) :
        Same(1n+p, New.W64.divmod.rec(_, b, original(p, False{}, a2, b)), M.Int.udivmod.rec(p, d, 64n, H.word(b), M.Int.udivmod.go(p, t, 64n, H.word(b))))
      step(p, d, b, original(p, False{}, a2, b), M.Int.udivmod.go(p, t, 64n, H.word(b)),
        udivmod(p, a2, t, b, N.le_trans(p, 1n+p, 64n, N.le_succ(p), h), rest(a, p, d, t, N.le_of_succ_le_succ(p, 63n, h), e)))

# The pair of results as words.
def pair(p: New.W64 & New.W64) -> Word(64n) & Word(64n):
  (q, r) = p
  (H.word(q), H.word(r))

def join(new: New.W64 & New.W64, old: Word(64n) & Word(64n), h: Same(64n, new, old)) -> {pair(new) == old : Word(64n) & Word(64n)}:
  (+q, +r) = new
  (+qw, +rw) = old
  (eq, er) = h
  %Equal.sym(Word(64n), H.word(q), qw, Equal.trans(Word(64n), H.word(q), ext(64n, 64n, qw), qw, eq, ext_self(64n, qw))) :
    {(_, H.word(r)) == (qw, rw) : Word(64n) & Word(64n)}
  %Equal.sym(Word(64n), H.word(r), rw, er) : {(qw, _) == (qw, rw) : Word(64n) & Word(64n)}
  {==}

def ref_udivmod(+a: New.W64, +b: New.W64) ->
  {pair(New.W64.udivmod(64n, a, b)) == M.Int.udivmod.go(64n, H.word(a), 64n, H.word(b)) : Word(64n) & Word(64n)}:
  %Equal.sym(New.W64 & New.W64, New.W64.udivmod(64n, a, b), original(64n, False{}, a, b),
    collect(64n, False{}, a, b, New.W64{0, 0}, 0n, WNil{}, {==}, {==})) :
    {pair(_) == M.Int.udivmod.go(64n, H.word(a), 64n, H.word(b)) : Word(64n) & Word(64n)}
  join(original(64n, False{}, a, b), M.Int.udivmod.go(64n, H.word(a), 64n, H.word(b)),
    udivmod(64n, a, H.word(a), b, {==}, Equal.sym(Word(64n), ext(64n, 64n, H.word(a)), H.word(a), ext_self(64n, H.word(a)))))

# Two base-m digits form the low half. Each quotient digit fits because
# the previous remainder is below the divisor.
def below(+r: Nat, +s: Nat, +d: Nat, +m: Nat, hr: N.lt(r, d), hs: N.lt(s, m)) ->
  N.lt(Nat.div(Nat.add(Nat.mul(r, m), s), d), m):
  +x = Nat.add(Nat.mul(r, m), s)
  N.lt_of_mul_lt_mul_right(Nat.div(x, d), m, d,
    N.lt_of_le_of_lt(Nat.mul(Nat.div(x, d), d), x, Nat.mul(m, d), N.div_mul_le_self(x, d),
      Mul.lt_to(x, Nat.mul(d, m), Nat.mul(m, d), N.mul_comm(d, m), S.digit_lt(r, s, d, m, hr, hs))))

# Append a block to a prefix, combining the two division equations.
def combine(+q: Nat, +r: Nat, +d: Nat, +a: Nat, +m: Nat, +l: Nat, +u: Nat, +v: Nat,
  top: {Nat.add(Nat.mul(q, d), r) == a : Nat}, low: {Nat.add(Nat.mul(u, d), v) == Nat.add(Nat.mul(r, m), l) : Nat}) ->
  {Nat.add(Nat.mul(Nat.add(Nat.mul(q, m), u), d), v) == Nat.add(Nat.mul(a, m), l) : Nat}:
  +x = Nat.mul(Nat.mul(q, d), m)
  +end = Nat.add(Nat.mul(a, m), l)
  %N.add_mul_sym(Nat.mul(q, m), u, d) : {Nat.add(_, v) == end : Nat}
  %N.mul_right_comm(q, d, m) : {Nat.add(Nat.add(_, Nat.mul(u, d)), v) == end : Nat}
  %N.add_assoc_sym(x, Nat.mul(u, d), v) : {_ == end : Nat}
  %Equal.sym(Nat, Nat.add(Nat.mul(u, d), v), Nat.add(Nat.mul(r, m), l), low) : {Nat.add(x, _) == end : Nat}
  %N.add_assoc(x, Nat.mul(r, m), l) : {_ == end : Nat}
  %N.add_mul(Nat.mul(q, d), r, m) : {Nat.add(_, l) == end : Nat}
  %top : {Nat.add(Nat.mul(Nat.add(Nat.mul(q, d), r), m), l) == Nat.add(Nat.mul(_, m), l) : Nat}
  {==}

def two(+r: Nat, +m: Nat, +s: Nat, +t: Nat, +l: Nat, +p: Nat,
  base: {Nat.mul(m, m) == p : Nat}, split: {Nat.add(Nat.mul(s, m), t) == l : Nat}) ->
  {Nat.add(Nat.mul(Nat.add(Nat.mul(r, m), s), m), t) == Nat.add(Nat.mul(r, p), l) : Nat}:
  +lhs = Nat.add(Nat.mul(Nat.add(Nat.mul(r, m), s), m), t)
  %base : {lhs == Nat.add(Nat.mul(r, _), l) : Nat}
  %split : {lhs == Nat.add(Nat.mul(r, Nat.mul(m, m)), _) : Nat}
  %N.mul_assoc(r, m, m) : {lhs == Nat.add(_, Nat.add(Nat.mul(s, m), t)) : Nat}
  %N.add_assoc(Nat.mul(Nat.mul(r, m), m), Nat.mul(s, m), t) : {lhs == _ : Nat}
  Equal.cong(Nat, Nat, z => Nat.add(z, t), Nat.mul(Nat.add(Nat.mul(r, m), s), m), Nat.add(Nat.mul(Nat.mul(r, m), m), Nat.mul(s, m)), N.add_mul(Nat.mul(r, m), s, m))

def narrow(+x: U32) -> {U32.to_nat(x) == Word.to_nat(64n, H.word(New.W64{0, x})) : Nat}:
  Mul.value(0, x)

def spec(+a: New.W64, +b: New.W64, qr: New.W64 & New.W64) -> Type:
  Core.div_spec(64n, 64n, H.word(a), H.word(b), pair(qr))

def digits(+h: U32, +l: U32, +d: U32, +m: U32, +hd: N.lt(0n, U32.to_nat(d)),
  +hm: N.lt(0n, U32.to_nat(m)), +base: {Nat.mul(U32.to_nat(m), U32.to_nat(m)) == L.pow2(32n) : Nat}) ->
  spec(New.W64{h, l}, New.W64{0, d}, New.W64.digits(h, l, d, m)):
  +k = U32.to_nat(m)
  +b = U32.to_nat(d)
  +p = L.pow2(32n)
  +q = U32.div(h, d)
  +r = U32.to_nat(U32.mod(h, d))
  +s = U32.to_nat(U32.div(l, m))
  +t = U32.to_nat(U32.mod(l, m))
  +x = Nat.add(Nat.mul(r, k), s)
  +y = Nat.add(Nat.mul(Nat.mod(x, b), k), t)
  +u = Nat.add(Nat.mul(Nat.div(x, b), k), Nat.div(y, b))
  +v = Nat.mod(y, b)
  +hu = Mul.lt_to(u, Nat.mul(k, k), p, base,
    S.digit_lt(Nat.div(x, b), Nat.div(y, b), k, k,
      below(r, s, b, k, Mul.digit_mod(h, d, hd), Mul.digit_div(l, m, hm, base)),
      below(Nat.mod(x, b), t, b, k, S.mod_small(x, b, hd), Mul.digit_mod(l, m, hm))))
  +hv = S.mod_small(y, b, hd)
  +lo = Equal.trans(Nat, Nat.add(Nat.mul(u, b), v), Nat.add(Nat.mul(x, k), t), Nat.add(Nat.mul(r, p), U32.to_nat(l)),
    combine(Nat.div(x, b), Nat.mod(x, b), b, x, k, t, Nat.div(y, b), v, S.split(x, b), S.split(y, b)),
    two(r, k, s, t, U32.to_nat(l), p, base, Mul.parts(l, m, hm)))
  +qn = Word.to_nat(64n, H.word(New.W64{q, U32.from_nat(u)}))
  +rn = Word.to_nat(64n, H.word(New.W64{0, U32.from_nat(v)}))
  +an = Word.to_nat(64n, H.word(New.W64{h, l}))
  %narrow(d) : {Nat.add(Nat.mul(qn, _), rn) == an : Nat} & N.lt(rn, _)
  %narrow(U32.from_nat(v)) : {Nat.add(Nat.mul(qn, b), _) == an : Nat} & N.lt(_, b)
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(v)), v, L.u32_to_from_nat(v, N.lt_of_lt_of_le(v, b, p, hv, N.le_of_lt(b, p, L.u32_to_nat_lt(d))))) :
    {Nat.add(Nat.mul(qn, b), _) == an : Nat} & N.lt(_, b)
  %Mul.value(q, U32.from_nat(u)) : {Nat.add(Nat.mul(_, b), v) == an : Nat} & N.lt(v, b)
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(u)), u, L.u32_to_from_nat(u, hu)) :
    {Nat.add(Nat.mul(Nat.add(Nat.mul(U32.to_nat(q), p), _), b), v) == an : Nat} & N.lt(v, b)
  %Mul.value(h, l) : {Nat.add(Nat.mul(Nat.add(Nat.mul(U32.to_nat(q), p), u), b), v) == _ : Nat} & N.lt(v, b)
  (combine(U32.to_nat(q), r, b, U32.to_nat(h), p, U32.to_nat(l), u, v, Mul.parts(h, d, hd), lo), hv)

def small(+m: U32, +l: U32, +d: U32, +hd: N.lt(0n, U32.to_nat(d))) ->
  spec(New.W64{0, l}, New.W64{0, d}, New.W64.short(True{}, m, 0, l, d)):
  +q = U32.div(l, d)
  +r = U32.mod(l, d)
  +rn = Word.to_nat(64n, H.word(New.W64{0, r}))
  +an = Word.to_nat(64n, H.word(New.W64{0, l}))
  +b = U32.to_nat(d)
  %narrow(d) : {Nat.add(Nat.mul(Word.to_nat(64n, H.word(New.W64{0, q})), _), rn) == an : Nat} & N.lt(rn, _)
  %narrow(q) : {Nat.add(Nat.mul(_, b), rn) == an : Nat} & N.lt(rn, b)
  %narrow(r) : {Nat.add(Nat.mul(U32.to_nat(q), b), _) == an : Nat} & N.lt(_, b)
  %narrow(l) : {Nat.add(Nat.mul(U32.to_nat(q), b), U32.to_nat(r)) == _ : Nat} & N.lt(U32.to_nat(r), b)
  (Mul.parts(l, d, hd), Mul.digit_mod(l, d, hd))

# Both pairs satisfy q*d+r=a, r<d, so both components agree.
def unique(+n: Nat, +a: Word(n), +b: Word(64n), x: Word(n) & Word(64n), y: Word(n) & Word(64n),
  +hb: N.lt(0n, Word.to_nat(64n, b)), hx: Core.div_spec(n, 64n, a, b, x), hy: Core.div_spec(n, 64n, a, b, y)) ->
  {x == y : Word(n) & Word(64n)}:
  (+q, +r) = x
  (+u, +v) = y
  (+ex, +rx) = hx
  (+ey, +ry) = hy
  +an = Word.to_nat(n, a)
  +bn = Word.to_nat(64n, b)
  +qn = Word.to_nat(n, q)
  +rn = Word.to_nat(64n, r)
  +un = Word.to_nat(n, u)
  +vn = Word.to_nat(64n, v)
  +eq = L.div_unique(bn, qn, rn, an, hb, rx, ex)
  +er = L.mod_unique(qn, rn, an, bn, rx, ex)
  +eu = L.div_unique(bn, un, vn, an, hb, ry, ey)
  +ev = L.mod_unique(un, vn, an, bn, ry, ey)
  %L.word_to_nat_inj(n, q, u, Equal.trans(Nat, Word.to_nat(n, q), Nat.div(an, bn), Word.to_nat(n, u), eq,
    Equal.sym(Nat, Word.to_nat(n, u), Nat.div(an, bn), eu))) : {(q, r) == (_, v) : Word(n) & Word(64n)}
  %L.word_to_nat_inj(64n, r, v, Equal.trans(Nat, Word.to_nat(64n, r), Nat.mod(an, bn), Word.to_nat(64n, v), er,
    Equal.sym(Nat, Word.to_nat(64n, v), Nat.mod(an, bn), ev))) : {(q, r) == (q, _) : Word(n) & Word(64n)}
  {==}

def zero(+x: U32, h: {U32.is_eq(x, 0) == True{} : Bool}) -> {0 == x : U32}:
  Equal.sym(U32, x, 0, L.u32_to_nat_inj(x, 0, N.eq_of_is_eq(U32.to_nat(x), 0n,
    (%Mul.is_zero_nat(x) : {_ == True{} : Bool}
      h))))

def short(z: Bool, +m: U32, +base: {U32{Mul.single(32n, 16n)} == m : U32}, +h: U32, +l: U32, +d: U32, +hd: N.lt(0n, U32.to_nat(d)), e: {U32.is_eq(h, 0) == z : Bool}) ->
  spec(New.W64{h, l}, New.W64{0, d}, New.W64.short(z, m, h, l, d)):
  match z:
    case True{}:
      %zero(h, e) : spec(New.W64{_, l}, New.W64{0, d}, New.W64.short(True{}, m, _, l, d))
      small(m, l, d, hd)
    case False{}:
      digits(h, l, d, m, hd, Mul.base_pos(m, base), Mul.base_square(m, base))

def short_ref(+m: U32, +base: {U32{Mul.single(32n, 16n)} == m : U32}, +h: U32, +l: U32, +d: U32, +hd: N.lt(0n, U32.to_nat(d))) ->
  {pair(New.W64.short(U32.is_eq(h, 0), m, h, l, d)) == M.Int.udivmod.go(64n, H.word(New.W64{h, l}), 64n, H.word(New.W64{0, d})) : Word(64n) & Word(64n)}:
  +a = H.word(New.W64{h, l})
  +b = H.word(New.W64{0, d})
  +hb = Mul.lt_to(0n, U32.to_nat(d), Word.to_nat(64n, b), narrow(d), hd)
  unique(64n, a, b, pair(New.W64.short(U32.is_eq(h, 0), m, h, l, d)), M.Int.udivmod.go(64n, a, 64n, b), hb,
    short(U32.is_eq(h, 0), m, base, h, l, d, hd, {==}), Core.div_word(64n, 64n, a, b, hb))

# The model divides the top 32 bits too. With a wide divisor these
# bits are all remainder, so the low-half loop can start there.
def extend_nat(k: Nat, w: Word(k)) ->
  {Word.to_nat(Nat.add(k, 32n), ext(Nat.add(k, 32n), k, w)) == Word.to_nat(k, w) : Nat}:
  match k w:
    case 0n WNil{}:
      {==}
    case 1n+ +j WCon{+b, +t}:
      %L.to_nat_con(Nat.add(j, 32n), b, ext(Nat.add(j, 32n), j, t)) : {_ == Word.to_nat(1n+j, WCon{b, t}) : Nat}
      %L.to_nat_con(j, b, t) : {L.bit(b, Word.to_nat(Nat.add(j, 32n), ext(Nat.add(j, 32n), j, t))) == _ : Nat}
      Equal.cong(Nat, Nat, n => L.bit(b, n), Word.to_nat(Nat.add(j, 32n), ext(Nat.add(j, 32n), j, t)), Word.to_nat(j, t), extend_nat(j, t))

def large_nat(+h: Nat, +l: Nat, +m: Nat, +v: Nat, hh: N.lt(0n, h), e: {Nat.add(Nat.mul(h, m), l) == v : Nat}) -> N.le(m, v):
  %e : N.le(m, _)
  N.le_trans(m, Nat.mul(h, m), Nat.add(Nat.mul(h, m), l),
    (%N.one_mul(m) : N.le(_, Nat.mul(h, m))
      N.mul_le_mul_right(1n, h, m, N.succ_le_of_lt(0n, h, hh))), N.le_add_right(Nat.mul(h, m), l))

def large(+h: U32, +l: U32, hh: N.lt(0n, U32.to_nat(h))) -> N.le(L.pow2(32n), Word.to_nat(64n, H.word(New.W64{h, l}))):
  large_nat(U32.to_nat(h), U32.to_nat(l), L.pow2(32n), Word.to_nat(64n, H.word(New.W64{h, l})), hh, Mul.value(h, l))

def start(+w: Word(32n), +b: Word(64n), +hb: N.le(L.pow2(32n), Word.to_nat(64n, b))) ->
  {(Word.zero(32n), ext(64n, 32n, w)) == M.Int.udivmod.go(32n, w, 64n, b) : Word(32n) & Word(64n)}:
  +r = ext(64n, 32n, w)
  +x = Word.to_nat(32n, w)
  +y = Word.to_nat(64n, b)
  +lt = N.lt_of_lt_of_le(x, L.pow2(32n), y, L.word_to_nat_lt(32n, w), hb)
  +pos = N.lt_of_le_of_lt(0n, x, y, N.zero_le(x), lt)
  unique(32n, w, b, (Word.zero(32n), r), M.Int.udivmod.go(32n, w, 64n, b), pos,
    (extend_nat(32n, w), L.lt_rw(Word.to_nat(64n, r), x, y, extend_nat(32n, w), lt)), Core.div_word(32n, 64n, w, b, pos))

def wide(k: Nat, +a: New.W64, aw: Word(Nat.add(k, 32n)), +b: New.W64, +hb: N.le(L.pow2(32n), Word.to_nat(64n, H.word(b))),
  +h: N.le(Nat.add(k, 32n), 64n), +e: {H.word(a) == ext(64n, Nat.add(k, 32n), aw) : Word(64n)}) ->
  Same(Nat.add(k, 32n), original(k, True{}, a, b), M.Int.udivmod.go(Nat.add(k, 32n), aw, 64n, H.word(b))):
  match k:
    case 0n:
      %start(aw, H.word(b), hb) : Same(32n, original(0n, True{}, a, b), _)
      ({==}, e)
    case 1n+ +j:
      match aw:
        case WCon{+d, +t}:
          +p = Nat.add(j, 32n)
          +a2 = New.W64.shr.put(False{}, a)
          %low_digit(a, p, d, t, e) :
            Same(1n+p, New.W64.divmod.rec(_, b, original(j, True{}, a2, b)), M.Int.udivmod.rec(p, d, 64n, H.word(b), M.Int.udivmod.go(p, t, 64n, H.word(b))))
          step(p, d, b, original(j, True{}, a2, b), M.Int.udivmod.go(p, t, 64n, H.word(b)),
            wide(j, a2, t, b, hb, N.le_trans(p, 1n+p, 64n, N.le_succ(p), h), rest(a, p, d, t, N.le_of_succ_le_succ(p, 63n, h), e)))

def wide_ref(+a: New.W64, +b: New.W64, hb: N.le(L.pow2(32n), Word.to_nat(64n, H.word(b)))) ->
  {pair(New.W64.bits(32n, True{}, a, b)) == M.Int.udivmod.go(64n, H.word(a), 64n, H.word(b)) : Word(64n) & Word(64n)}:
  %Equal.sym(New.W64 & New.W64, New.W64.bits(32n, True{}, a, b), original(32n, True{}, a, b),
    collect(32n, True{}, a, b, New.W64{0, 0}, 0n, WNil{}, {==}, {==})) :
    {pair(_) == M.Int.udivmod.go(64n, H.word(a), 64n, H.word(b)) : Word(64n) & Word(64n)}
  join(original(32n, True{}, a, b), M.Int.udivmod.go(64n, H.word(a), 64n, H.word(b)),
    wide(32n, a, H.word(a), b, hb, {==}, Equal.sym(Word(64n), ext(64n, 64n, H.word(a)), H.word(a), ext_self(64n, H.word(a)))))

def route(z: Bool, t: Bool, +m: U32, +base: {U32{Mul.single(32n, 16n)} == m : U32}, +h: U32, +l: U32, +bh: U32, +d: U32,
  ez: {U32.is_eq(bh, 0) == z : Bool}, et: {U32.is_eq(d, 0) == t : Bool}) ->
  {pair(New.W64.route(z, t, m, h, l, bh, d)) == M.Int.udivmod.go(64n, H.word(New.W64{h, l}), 64n, H.word(New.W64{bh, d})) : Word(64n) & Word(64n)}:
  match z t:
    case True{} False{}:
      %zero(bh, ez) : {pair(New.W64.route(True{}, False{}, m, h, l, _, d)) == M.Int.udivmod.go(64n, H.word(New.W64{h, l}), 64n, H.word(New.W64{_, d})) : Word(64n) & Word(64n)}
      short_ref(m, base, h, l, d, Core.nonzero(U32.to_nat(d), (%Mul.is_zero_nat(d) : {_ == False{} : Bool}
        et)))
    case True{} True{}:
      ref_udivmod(New.W64{h, l}, New.W64{bh, d})
    case False{} _:
      wide_ref(New.W64{h, l}, New.W64{bh, d}, large(bh, d, Core.nonzero(U32.to_nat(bh),
        (%Mul.is_zero_nat(bh) : {_ == False{} : Bool}
          ez))))

def ref_quotrem(a: New.W64, b: New.W64) ->
  {pair(New.W64.quotrem(a, b)) == M.Int.udivmod.go(64n, H.word(a), 64n, H.word(b)) : Word(64n) & Word(64n)}:
  match a b:
    case New.W64{h, l} New.W64{+bh, +d}:
      route(U32.is_eq(bh, 0), U32.is_eq(d, 0), 65536, {==}, h, l, bh, d, {==}, {==})
