# Generated from int/halves-div-proof.bend by python3 scripts/gen-int-hub-proof.py.
import Base
import bend-kit-int@0.3.0.0/int.bend as New
import ../word-model.bend as M
import ./append-proof.bend as A
import ./halves-proof.bend as H
import ./halves-shift-proof.bend as Shift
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

def udivmod(k: Nat, +a: New.W64, aw: Word(k), +b: New.W64, +h: N.le(k, 64n), +e: {H.word(a) == ext(64n, k, aw) : Word(64n)}) ->
  Same(k, New.W64.udivmod(k, a, b), M.Int.udivmod.go(k, aw, 64n, H.word(b))):
  match k aw:
    case 0n WNil{}:
      ({==}, {==})
    case 1n+ +p WCon{+d, +t}:
      +a2 = New.W64.shr.put(False{}, a)
      %low_digit(a, p, d, t, e) :
        Same(1n+p, New.W64.divmod.rec(_, b, New.W64.udivmod(p, a2, b)), M.Int.udivmod.rec(p, d, 64n, H.word(b), M.Int.udivmod.go(p, t, 64n, H.word(b))))
      step(p, d, b, New.W64.udivmod(p, a2, b), M.Int.udivmod.go(p, t, 64n, H.word(b)),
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
  join(New.W64.udivmod(64n, a, b), M.Int.udivmod.go(64n, H.word(a), 64n, H.word(b)),
    udivmod(64n, a, H.word(a), b, {==}, Equal.sym(Word(64n), ext(64n, 64n, H.word(a)), H.word(a), ext_self(64n, H.word(a)))))
