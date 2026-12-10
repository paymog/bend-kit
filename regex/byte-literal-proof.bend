import Base
import ./regex.bend as R
import ./utf8-cursor-proof.bend as Read
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def Literal() -> Data:
  List<&2, List<&2, U32>>

# Test all positions of the literal in byte order. This reads the packed model
# directly; the shipped test performs affine reads and short circuits.
def spells(lit: Literal(), +t: T.Tree<U32>, +len: U32, +i: U32) -> Bool:
  match lit:
    case Nil{}:
      True{}
    case Con{set, rest}:
      (U32.is_lt(i, len) && R.pts.has(set, Read.read(t, len, i))) && spells(rest, t, len, (i + 1 : U32))

def spells.from(+lit: Literal(), +t: T.Tree<U32>, +len: U32, +i: U32, +ok: Bool) -> Bool:
  ok && spells(lit, t, len, i)

def blit(+lit: Literal(), ok: Bool, +t: T.Tree<U32>, +len: U32, +i: U32) ->
    {R.blit.go(lit, ok, (T.reify(U32, t), Read.read(t, len, i)), len, i) == (T.reify(U32, t), spells.from(lit, t, len, i, ok)) : Array<U32> & Bool}:
  match lit ok:
    case Nil{} False{}:
      {==}
    case Nil{} True{}:
      {==}
    case Con{_, _} False{}:
      {==}
    case Con{+set, +rest} True{}:
      +k = (i + 1 : U32)
      +next = U32.is_lt(i, len) && R.pts.has(set, Read.read(t, len, i))
      -a = T.reify(U32, t)
      %Equal.sym(Array<U32> & U32, R.pk(a, len, k), (a, Read.read(t, len, k)), Read.pk(t, len, k)) :
        {R.blit.go(rest, next, _, len, k) == (a, next && spells(rest, t, len, k)) : Array<U32> & Bool}
      blit(rest, next, t, len, k)

def anchor(+lit: Literal(), fits: Bool, +t: T.Tree<U32>, +len: U32, +i: U32) ->
    {R.banc.at(fits, lit, T.reify(U32, t), len, i) == (T.reify(U32, t), spells.from(lit, t, len, i, fits)) : Array<U32> & Bool}:
  match fits:
    case False{}:
      {==}
    case True{}:
      -a = T.reify(U32, t)
      %Equal.sym(Array<U32> & U32, R.pk(a, len, i), (a, Read.read(t, len, i)), Read.pk(t, len, i)) :
        {R.blit.go(lit, True{}, _, len, i) == (a, spells(lit, t, len, i)) : Array<U32> & Bool}
      blit(lit, True{}, t, len, i)

def at(x: R.Anc, +t: T.Tree<U32>, +len: U32, +k: U32) -> Bool:
  R.Anc{+offset, _, literal, _} = x
  U32.is_le(offset, k) && spells(literal, t, len, (k - offset : U32))

def step(ok: Bool, +x: R.Anc, +t: T.Tree<U32>, +len: U32, +k: U32) ->
    {R.blits.step(ok, x, T.reify(U32, t), len, k) == (T.reify(U32, t), ok || at(x, t, len, k)) : Array<U32> & Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      R.Anc{offset, _, literal, _} = x
      anchor(literal, U32.is_le(offset, k), t, len, (k - offset : U32))

def any(xs: List<&2, R.Anc>, +t: T.Tree<U32>, +len: U32, +k: U32, +ok: Bool) -> Bool:
  match xs:
    case Nil{}:
      ok
    case Con{x, rest}:
      any(rest, t, len, k, ok || at(x, t, len, k))

def test(xs: List<&2, R.Anc>, +t: T.Tree<U32>, +len: U32, +k: U32, +ok: Bool) ->
    {R.blits.go(xs, (T.reify(U32, t), ok), len, k) == (T.reify(U32, t), any(xs, t, len, k, ok)) : Array<U32> & Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      -a = T.reify(U32, t)
      +hit = ok || at(x, t, len, k)
      %Equal.sym(Array<U32> & Bool, R.blits.step(ok, x, a, len, k), (a, hit), step(ok, x, t, len, k)) :
        {R.blits.go(rest, _, len, k) == (a, any(rest, t, len, k, hit)) : Array<U32> & Bool}
      test(rest, t, len, k, hit)

def probe(+t: T.Tree<U32>, +wi: U32, +nw: U32, +first: List<&2, U32>) -> Bool:
  Bool.pick(Bool, U32.is_lt(wi, nw), U32.is_ne(R.swar.has(first, T.read(U32, t, wi), 0), 0), True{})

def wprobe.at(fits: Bool, +t: T.Tree<U32>, +wi: U32, +first: List<&2, U32>) ->
    {R.wprobe.if(fits, T.reify(U32, t), wi, first) ==
      (T.reify(U32, t), Bool.pick(Bool, fits, U32.is_ne(R.swar.has(first, T.read(U32, t, wi), 0), 0), True{})) : Array<U32> & Bool}:
  match fits:
    case False{}:
      {==}
    case True{}:
      %T.tree_get(U32, t, wi) :
        {R.wprobe.of(first, _) == (T.reify(U32, t), U32.is_ne(R.swar.has(first, T.read(U32, t, wi), 0), 0)) : Array<U32> & Bool}
      {==}

def wprobe(+t: T.Tree<U32>, +wi: U32, +nw: U32, +first: List<&2, U32>) ->
    {R.wprobe(T.reify(U32, t), wi, nw, first) == (T.reify(U32, t), probe(t, wi, nw, first)) : Array<U32> & Bool}:
  wprobe.at(U32.is_lt(wi, nw), t, wi, first)

def words(fuel: Nat, hit: Bool, +t: T.Tree<U32>, +wi: U32, +nw: U32, +first: List<&2, U32>) -> U32:
  match fuel hit:
    case 0n _:
      wi
    case 1n+f True{}:
      wi
    case 1n+f False{}:
      +next = (wi + 1 : U32)
      words(f, probe(t, next, nw, first), t, next, nw, first)

def wskip(+fuel: Nat, +hit: Bool, +t: T.Tree<U32>, +wi: U32, +nw: U32, +first: List<&2, U32>) ->
    {R.wskip(fuel, (T.reify(U32, t), hit), wi, nw, first) == (T.reify(U32, t), words(fuel, hit, t, wi, nw, first)) : Array<U32> & U32}:
  match fuel hit:
    case 0n _:
      {==}
    case 1n+f True{}:
      {==}
    case 1n+f False{}:
      -a = T.reify(U32, t)
      +next = (wi + 1 : U32)
      +check = probe(t, next, nw, first)
      %Equal.sym(Array<U32> & Bool, R.wprobe(a, next, nw, first), (a, check), wprobe(t, next, nw, first)) :
        {R.wskip(f, _, next, nw, first) == (a, words(f, check, t, next, nw, first)) : Array<U32> & U32}
      wskip(f, check, t, next, nw, first)

def skip(+t: T.Tree<U32>, +wi: U32, +nw: U32, +first: List<&2, U32>) -> U32:
  words(Nat.add(U32.to_nat((nw - wi : U32)), 1n), probe(t, wi, nw, first), t, wi, nw, first)

def wskip.from(+t: T.Tree<U32>, +wi: U32, +nw: U32, +first: List<&2, U32>) ->
    {R.wskip(Nat.add(U32.to_nat((nw - wi : U32)), 1n), R.wprobe(T.reify(U32, t), wi, nw, first), wi, nw, first) ==
      (T.reify(U32, t), skip(t, wi, nw, first)) : Array<U32> & U32}:
  +f = Nat.add(U32.to_nat((nw - wi : U32)), 1n)
  -a = T.reify(U32, t)
  +check = probe(t, wi, nw, first)
  %Equal.sym(Array<U32> & Bool, R.wprobe(a, wi, nw, first), (a, check), wprobe(t, wi, nw, first)) :
    {R.wskip(f, _, wi, nw, first) == (a, skip(t, wi, nw, first)) : Array<U32> & U32}
  wskip(f, check, t, wi, nw, first)

type Phase is Data:
  SkipWords{}
  ReadWord{}
  MarkWord{}
  TestByte{}
  TakeTest{}
  Found{}
  Absent{}

def phase(p: Phase) -> U32:
  match p:
    case SkipWords{}:
      0
    case ReadWord{}:
      3
    case MarkWord{}:
      4
    case TestByte{}:
      1
    case TakeTest{}:
      2
    case Found{}:
      5
    case Absent{}:
      6

def Find() -> Type:
  Array<U32> & Maybe<&2, U32>

def Frame(+t: T.Tree<U32>, -got: Find()) -> Data:
  +Sigma<Maybe<&2, U32>, k => {got == (T.reify(U32, t), k) : Find()}>

def FindGoal(+f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>) -> Type:
  @ph:Phase -> @+r:U32 -> @+wi:U32 -> @+j:U32 -> @+m:U32 ->
    Frame(t, R.bfind(f, phase(ph), (T.reify(U32, t), r), len, wi, j, m, first, ls, nw))

def read.word(over: Bool, +f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>, +wi: U32, +m: U32,
    below: FindGoal(f, t, len, nw, first, ls)) ->
    Frame(t, R.bfind(f, Bool.pick(U32, over, 6, 4), (T.reify(U32, t), T.read(U32, t, wi)), len, wi, 0, m, first, ls, nw)):
  match over:
    case False{}:
      below(MarkWord{}, T.read(U32, t, wi), wi, 0, m)
    case True{}:
      below(Absent{}, T.read(U32, t, wi), wi, 0, m)

def take.test(found: Bool, last: Bool, +f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    +wi: U32, +j: U32, +m: U32, below: FindGoal(f, t, len, nw, first, ls)) ->
    Frame(t, R.bfind(f, Bool.pick(U32, found, 5, Bool.pick(U32, found || last, 1, 0)), (T.reify(U32, t), 0), len,
      Bool.pick(U32, found || last, wi, (wi + 1 : U32)),
      Bool.pick(U32, found, j, Bool.pick(U32, found || last, (j + 1 : U32), 0)), m, first, ls, nw)):
  match found last:
    case True{} _:
      below(Found{}, 0, wi, j, m)
    case False{} True{}:
      below(TestByte{}, 0, wi, (j + 1 : U32), m)
    case False{} False{}:
      below(SkipWords{}, 0, (wi + 1 : U32), 0, m)

def find.step(+f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    below: FindGoal(f, t, len, nw, first, ls), ph: Phase, +r: U32, +wi: U32, +j: U32, +m: U32) ->
    Frame(t, R.bfind(1n+f, phase(ph), (T.reify(U32, t), r), len, wi, j, m, first, ls, nw)):
  match ph:
    case SkipWords{}:
      -a = T.reify(U32, t)
      +fuel = Nat.add(U32.to_nat((nw - wi : U32)), 1n)
      +w2 = skip(t, wi, nw, first)
      %Equal.sym(Array<U32> & U32, R.wskip(fuel, R.wprobe(a, wi, nw, first), wi, nw, first), (a, w2), wskip.from(t, wi, nw, first)) :
        Frame(t, R.bfind(f, 3, _, len, wi, j, m, first, ls, nw))
      below(ReadWord{}, w2, wi, j, m)
    case ReadWord{}:
      %T.tree_get(U32, t, r) :
        Frame(t, R.bfind(f, Bool.pick(U32, U32.is_le(nw, r), 6, 4), _, len, r, 0, m, first, ls, nw))
      read.word(U32.is_le(nw, r), f, t, len, nw, first, ls, r, m, below)
    case MarkWord{}:
      below(TestByte{}, 0, wi, 0, R.swar.has(first, r, 0))
    case TestByte{}:
      -a = T.reify(U32, t)
      +k = ((wi * 4) + j : U32)
      +cand = U32.is_ne((U32.shrn(m, U32.to_nat(((j * 8) + 7 : U32))) .&. 1 : U32), 0)
      +candidates = Bool.pick(List<&2, R.Anc>, cand, ls, Nil{})
      +hit = any(candidates, t, len, k, False{})
      %Equal.sym(Array<U32> & Bool, R.blits.go(candidates, (a, False{}), len, k), (a, hit), test(candidates, t, len, k, False{})) :
        Frame(t, R.bfind(f, 2, R.blits.u(_), len, wi, j, m, first, ls, nw))
      below(TakeTest{}, Bool.pick(U32, hit, 1, 0), wi, j, m)
    case TakeTest{}:
      take.test(U32.is_eq(r, 1), U32.is_ne(j, 3), f, t, len, nw, first, ls, wi, j, m, below)
    case Found{}:
      (Some{((wi * 4) + j : U32)}, {==})
    case Absent{}:
      (None{}, {==})

def empty(+t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    ph: Phase, +r: U32, +wi: U32, +j: U32, +m: U32) ->
    Frame(t, R.bfind(0n, phase(ph), (T.reify(U32, t), r), len, wi, j, m, first, ls, nw)):
  (None{}, {==})

def find(+f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>) -> FindGoal(f, t, len, nw, first, ls):
  match f:
    case 0n:
      empty(t, len, nw, first, ls)
    case 1n+p:
      find.step(p, t, len, nw, first, ls, find(p, t, len, nw, first, ls))

def start(+t: T.Tree<U32>, +len: U32, +ls: List<&2, R.Anc>) -> Frame(t, R.bfind.start(T.reify(U32, t), len, ls)):
  +nw = ((len + 3) >> 2n : U32)
  find(Nat.add(Nat.mul(12n, U32.to_nat(nw)), 8n), t, len, nw, R.ancs.sets(ls, Nil{}), ls)(SkipWords{}, 0, 0, 0, 0)

def boundary(+t: T.Tree<U32>, +len: U32, +k: U32) -> U32:
  R.bk.pick(k, Read.read(t, len, k), Read.read(t, len, (k - 1 : U32)), Read.read(t, len, (k - 2 : U32)), Read.read(t, len, (k - 3 : U32)))

def boundary.reads(+t: T.Tree<U32>, +len: U32, +k: U32) ->
    {R.bk.a0(len, k, R.pk(T.reify(U32, t), len, k)) == (Bytes.Bytes{len, T.reify(U32, t)}, Some{boundary(t, len, k)}) : Bytes.Bytes & Maybe<&2, U32>}:
  -a = T.reify(U32, t)
  +b0 = Read.read(t, len, k)
  +b1 = Read.read(t, len, (k - 1 : U32))
  +b2 = Read.read(t, len, (k - 2 : U32))
  +b3 = Read.read(t, len, (k - 3 : U32))
  -out : Bytes.Bytes & Maybe<&2, U32> = (Bytes.Bytes{len, a}, Some{boundary(t, len, k)})
  %Equal.sym(Array<U32> & U32, R.pk(a, len, k), (a, b0), Read.pk(t, len, k)) :
    {R.bk.a0(len, k, _) == out : Bytes.Bytes & Maybe<&2, U32>}
  %Equal.sym(Array<U32> & U32, R.pk(a, len, (k - 1 : U32)), (a, b1), Read.pk(t, len, (k - 1 : U32))) :
    {R.bk.a1(len, k, b0, _) == out : Bytes.Bytes & Maybe<&2, U32>}
  %Equal.sym(Array<U32> & U32, R.pk(a, len, (k - 2 : U32)), (a, b2), Read.pk(t, len, (k - 2 : U32))) :
    {R.bk.a2(len, k, b0, b1, _) == out : Bytes.Bytes & Maybe<&2, U32>}
  %Equal.sym(Array<U32> & U32, R.pk(a, len, (k - 3 : U32)), (a, b3), Read.pk(t, len, (k - 3 : U32))) :
    {R.bk.a3(len, k, b0, b1, b2, _) == out : Bytes.Bytes & Maybe<&2, U32>}
  {==}

def ByteFrame(+t: T.Tree<U32>, +len: U32, -got: Bytes.Bytes & Maybe<&2, U32>) -> Data:
  +Sigma<Maybe<&2, U32>, k => {got == (Bytes.Bytes{len, T.reify(U32, t)}, k) : Bytes.Bytes & Maybe<&2, U32>}>

def from.index(k: Maybe<&2, U32>, +t: T.Tree<U32>, +len: U32) ->
    ByteFrame(t, len, R.need.fromb.k(k, T.reify(U32, t), len)):
  match k:
    case None{}:
      (None{}, {==})
    case Some{+j}:
      (Some{boundary(t, len, j)}, boundary.reads(t, len, j))

def from(+t: T.Tree<U32>, +len: U32, +far: Maybe<&2, U32>, -got: Find(), scan: Frame(t, got)) ->
    ByteFrame(t, len, R.need.fromb(got, far, len)):
  (k, same) = scan
  %Equal.sym(Find(), got, (T.reify(U32, t), k), same) : ByteFrame(t, len, R.need.fromb(_, far, len))
  from.index(R.need.from(k, far), t, len)

# Literal routing returns the original buffer, including on rejection and
# when a candidate is rounded down to a scalar boundary.
def need(n: Maybe<&2, R.Need>, +t: T.Tree<U32>, +len: U32) ->
    ByteFrame(t, len, R.need.atb(n, Bytes.Bytes{len, T.reify(U32, t)})):
  match n:
    case None{}:
      (Some{0}, {==})
    case Some{R.Need{+ls, +far}}:
      +xs = R.lits.ancs(ls, True{})
      from(t, len, R.mx.add(Some{R.ancs.big(xs, 0)}, far), R.bfind.start(T.reify(U32, t), len, xs), start(t, len, xs))
