import Base
import ./regex.bend as R
import ./byte-skip-proof.bend as Skip
import ./utf8-cursor-proof.bend as Utf8
import ./utf8-aligned-proof.bend as Align
import ../bytes/append-proof.bend as Bytes
import ../lemmas/array.bend as T
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

# A rejected raw byte is in bounds and ASCII: the table never skips a UTF-8
# lead or continuation byte. The decoder therefore consumes exactly one byte.
def AsciiMiss(+t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc) -> Type:
  {R.dec(T.reify(U32, t), len, i) == (T.reify(U32, t), R.Dc{Bytes.peek(t, i), 1}) : Array<U32> & R.Dc} &
  {R.asc.has(Bytes.peek(t, i), m) == False{} : Bool}

def missed.ascii(ascii: Bool, +t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc,
    relation: {U32.is_lt(Bytes.peek(t, i), 128) == ascii : Bool},
    within: {U32.is_lt(i, len) == True{} : Bool}, +miss: {R.asc.has(Bytes.peek(t, i), m) == False{} : Bool}) ->
    AsciiMiss(t, len, i, m):
  match ascii:
    case True{}:
      (Utf8.ascii(t, len, i, Bytes.peek(t, i), relation, within, {==}), miss)
    case False{}:
      +b = Bytes.peek(t, i)
      +bad : {True{} == False{} : Bool} = (
        %Word.not.lt.le(b, 128, relation) : {( _ || U32.is_ne((U32.shrn(R.asc.word((b >> 5n : U32), m), U32.to_nat((b .&. 31 : U32))) .&. 1 : U32), 0)) == False{} : Bool}
        miss)
      Empty.absurd(AsciiMiss(t, len, i, m), B.true_ne_false()(bad))

def missed.in(ok: Bool, +t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc,
    relation: {U32.is_lt(i, len) == ok : Bool},
    miss: {Bool.pick(Bool, ok, R.asc.has(Bytes.peek(t, i), m), True{}) == False{} : Bool}) ->
    AsciiMiss(t, len, i, m):
  match ok:
    case True{}:
      missed.ascii(U32.is_lt(Bytes.peek(t, i), 128), t, len, i, m, {==}, relation, miss)
    case False{}:
      Empty.absurd(AsciiMiss(t, len, i, m), B.true_ne_false()(miss))

def missed(+t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc, miss: {Skip.test(t, len, i, m) == False{} : Bool}) ->
    AsciiMiss(t, len, i, m):
  missed.in(U32.is_lt(i, len), t, len, i, m, {==}, miss)

def decoded(r: Array<U32> & R.Dc) -> R.Dc:
  (_, d) = r
  d

def arrival(+t: T.Tree<U32>, +len: U32, +i: U32, +d: R.Dc, +q: R.Dc,
    left: {R.dec(T.reify(U32, t), len, i) == (T.reify(U32, t), d) : Array<U32> & R.Dc},
    right: {R.dec(T.reify(U32, t), len, i) == (T.reify(U32, t), q) : Array<U32> & R.Dc}) ->
    {d == q : R.Dc}:
  -a = T.reify(U32, t)
  -r = R.dec(a, len, i)
  +eq = Equal.trans(Array<U32> & R.Dc, (a, d), r, (a, q), Equal.sym(Array<U32> & R.Dc, r, (a, d), left), right)
  Equal.cong(Array<U32> & R.Dc, R.Dc, decoded, (a, d), (a, q), eq)

def eof.miss(+t: T.Tree<U32>, +len: U32, +i: U32, +m: R.Asc, +d: R.Dc,
    empty: {d == R.DEnd{} : R.Dc}, read: {R.dec(T.reify(U32, t), len, i) == (T.reify(U32, t), d) : Array<U32> & R.Dc},
    raw: AsciiMiss(t, len, i, m)) -> Empty:
  (ascii, _) = raw
  +q = {R.Dc{Bytes.peek(t, i), 1} : R.Dc}
  +eq = Equal.trans(R.Dc, R.DEnd{}, d, q, Equal.sym(R.Dc, d, R.DEnd{}, empty), arrival(t, len, i, d, q, read, ascii))
  B.false_ne_true()(Equal.cong(R.Dc, Bool, x => Maybe.is_some(&2, Char, R.Dc.char(x)), R.DEnd{}, q, eq))

def next(+whole: String, +s: String, +c: U32, +t: T.Tree<U32>, +len: U32, +p: U32, +i: U32, +m: R.Asc,
    raw: AsciiMiss(t, len, i, m), cursor: Align.Ready(whole, SCon{Chr{c}, s}, T.reify(U32, t), len, p, i),
    -Out: Type, k: ({R.asc.has(c, m) == False{} : Bool} -> Align.Ready(whole, s, T.reify(U32, t), len, (p + 1 : U32), (i + 1 : U32)) -> Out)) ->
    Out:
  (ascii, missed) = raw
  (+d, (read, (_, (+w, (here, (_, (+d2, (read2, (head2, rest))))))))) = cursor
  +b = Bytes.peek(t, i)
  +lhs = {R.Dc{c, w} : R.Dc}
  +rhs = {R.Dc{b, 1} : R.Dc}
  +eq = Equal.trans(R.Dc, lhs, d, rhs, Equal.sym(R.Dc, d, lhs, here), arrival(t, len, i, d, rhs, read, ascii))
  +code = Equal.cong(R.Dc, U32, R.dc.c, lhs, rhs, eq)
  +width = Equal.cong(R.Dc, U32, R.dc.w, lhs, rhs, eq)
  k((%Equal.sym(U32, c, b, code) : {R.asc.has(_, m) == False{} : Bool}; missed),
    (%width : Align.Ready(whole, s, T.reify(U32, t), len, (p + 1 : U32), (i + _ : U32)); (d2, (read2, (head2, rest)))))

def Rejected(n: Nat, s: String, +m: R.Asc) -> Data:
  match n s:
    case 0n _:
      Unit
    case 1n+_ SNil{}:
      Empty
    case 1n+f SCon{Chr{+c}, +rest}:
      +Sigma<{R.asc.has(c, m) == False{} : Bool}, _ => Rejected(f, rest, m)>

def At(+n: Nat, +whole: String, +s: String, +t: T.Tree<U32>, +len: U32, +p: U32, +i: U32, +m: R.Asc) -> Type:
  Rejected(n, s, m) & Align.Ready(whole, String.drop(s, n), T.reify(U32, t), len, Bytes.advance(n, p), Bytes.advance(n, i))

def empty(+n: Nat, +whole: String, +t: T.Tree<U32>, +len: U32, +p: U32, +i: U32, +m: R.Asc,
    one: {Skip.test(t, len, i, m) == False{} : Bool},
    ready: Align.Ready(whole, SNil{}, T.reify(U32, t), len, p, i)) ->
    At(1n+n, whole, SNil{}, t, len, p, i, m):
  (+d, (read, (_, end))) = ready
  Empty.absurd(At(1n+n, whole, SNil{}, t, len, p, i, m), eof.miss(t, len, i, m, d, end, read, missed(t, len, i, m, one)))

def prepend(+n: Nat, +whole: String, +s: String, +c: U32, +t: T.Tree<U32>, +len: U32, +p: U32, +i: U32, +m: R.Asc,
    first: {R.asc.has(c, m) == False{} : Bool}, later: At(n, whole, s, t, len, (p + 1 : U32), (i + 1 : U32), m)) ->
    At(1n+n, whole, SCon{Chr{c}, s}, t, len, p, i, m):
  (misses, ready) = later
  ((first, misses), ready)

def prefix(+n: Nat, +whole: String, +s: String, +t: T.Tree<U32>, +len: U32, +p: U32, +i: U32, +m: R.Asc,
    misses: Skip.Missed(n, t, len, i, m), ready: Align.Ready(whole, s, T.reify(U32, t), len, p, i)) ->
    At(n, whole, s, t, len, p, i, m):
  match n s:
    case 0n SNil{}:
      (Unit{}, ready)
    case 0n SCon{_, _}:
      (Unit{}, ready)
    case 1n+f SNil{}:
      (first, _) = misses
      empty(f, whole, t, len, p, i, m, first, ready)
    case 1n+ +f SCon{Chr{+c}, +rest}:
      (first, later) = misses
      next(whole, rest, c, t, len, p, i, m, missed(t, len, i, m, first), ready,
        At(1n+f, whole, SCon{Chr{c}, rest}, t, len, p, i, m),
        no => tail => prepend(f, whole, rest, c, t, len, p, i, m, no, prefix(f, whole, rest, t, len, (p + 1 : U32), (i + 1 : U32), m, later, tail)))

def Relocated(+whole: String, +s: String, +t: T.Tree<U32>, +len: U32, +p: U32, +i: U32, +m: R.Asc, -r: Array<U32> & U32) -> Type:
  &n: Nat -> At(n, whole, s, t, len, p, i, m) &
    {r == (T.reify(U32, t), Bytes.advance(n, i)) : Array<U32> & U32}

def relocate.from(+whole: String, +s: String, +t: T.Tree<U32>, +len: U32, +p: U32, +i: U32, +m: R.Asc, -r: Array<U32> & U32,
    ready: Align.Ready(whole, s, T.reify(U32, t), len, p, i), skip: Skip.Bounded(t, len, i, m, r)) ->
    Relocated(whole, s, t, len, p, i, m, r):
  (+n, (_, (misses, (_, offset)))) = skip
  (n, (prefix(n, whole, s, t, len, p, i, m, misses, ready), offset))

# The real skip returns a scalar boundary. Every crossed byte is one crossed
# scalar, and the same packed input decodes the remaining String at the result.
def relocate(+whole: String, +s: String, +t: T.Tree<U32>, +len: U32, +p: U32, +i: U32, +m: R.Asc,
    within: N.le(U32.to_nat(i), U32.to_nat(len)), ready: Align.Ready(whole, s, T.reify(U32, t), len, p, i)) ->
    Relocated(whole, s, t, len, p, i, m, R.skip.from(T.reify(U32, t), len, i, m)):
  relocate.from(whole, s, t, len, p, i, m, R.skip.from(T.reify(U32, t), len, i, m), ready, Skip.bounded(t, len, i, m, within))
