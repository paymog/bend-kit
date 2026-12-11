import Base
import ./regex.bend as R
import ./utf8-cursor-proof.bend as Read
import ./byte-mask-proof.bend as Mask
import ./lead-bit-proof.bend as Bit
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/lemmas.bend as L
import ./closure-budget-proof.bend as Closure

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

def Hit(+ls: List<&2, R.Anc>, +t: T.Tree<U32>, +len: U32, +k: U32) -> Data:
  {any(ls, t, len, k, False{}) == True{} : Bool}

def Outcome(k: Maybe<&2, U32>, +ls: List<&2, R.Anc>, +t: T.Tree<U32>, +len: U32) -> Data:
  match k:
    case None{}:
      Unit
    case Some{+p}:
      Hit(ls, t, len, p)

def Scan(+ls: List<&2, R.Anc>, +t: T.Tree<U32>, +len: U32, -got: Find()) -> Data:
  +Sigma<Maybe<&2, U32>, k => +Sigma<{got == (T.reify(U32, t), k) : Find()}, _ => Outcome(k, ls, t, len)>>

def Checked(hit: Bool, +ls: List<&2, R.Anc>, +t: T.Tree<U32>, +len: U32, +k: U32) -> Data:
  match hit:
    case False{}:
      Unit
    case True{}:
      Hit(ls, t, len, k)

def AtPhase(ph: Phase, +r: U32, +ls: List<&2, R.Anc>, +t: T.Tree<U32>, +len: U32, +k: U32) -> Data:
  match ph:
    case TakeTest{}:
      Checked(U32.is_eq(r, 1), ls, t, len, k)
    case Found{}:
      Hit(ls, t, len, k)
    case _:
      Unit

def test.hit(hit: Bool, candidate: Bool, +ls: List<&2, R.Anc>, +t: T.Tree<U32>, +len: U32, +k: U32,
    exact: {any(Bool.pick(List<&2, R.Anc>, candidate, ls, Nil{}), t, len, k, False{}) == hit : Bool}) ->
    Checked(U32.is_eq(Bool.pick(U32, hit, 1, 0), 1), ls, t, len, k):
  match hit candidate:
    case False{} _:
      Unit{}
    case True{} True{}:
      exact
    case True{} False{}:
      Empty.absurd(Hit(ls, t, len, k), Closure.impossible(Equal.sym(Bool, False{}, True{}, exact)))

def FindGoal(+f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>) -> Type:
  @ph:Phase -> @+r:U32 -> @+wi:U32 -> @+j:U32 -> @+m:U32 ->
    @ok:AtPhase(ph, r, ls, t, len, ((wi * 4) + j : U32)) ->
    Scan(ls, t, len, R.bfind(f, phase(ph), (T.reify(U32, t), r), len, wi, j, m, first, ls, nw))

def read.word(over: Bool, +f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>, +wi: U32, +m: U32,
    below: FindGoal(f, t, len, nw, first, ls)) ->
    Scan(ls, t, len, R.bfind(f, Bool.pick(U32, over, 6, 4), (T.reify(U32, t), T.read(U32, t, wi)), len, wi, 0, m, first, ls, nw)):
  match over:
    case False{}:
      below(MarkWord{}, T.read(U32, t, wi), wi, 0, m, Unit{})
    case True{}:
      below(Absent{}, T.read(U32, t, wi), wi, 0, m, Unit{})

def take.test(found: Bool, last: Bool, +f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    +wi: U32, +j: U32, +m: U32, hit: Checked(found, ls, t, len, ((wi * 4) + j : U32)), below: FindGoal(f, t, len, nw, first, ls)) ->
    Scan(ls, t, len, R.bfind(f, Bool.pick(U32, found, 5, Bool.pick(U32, found || last, 1, 0)), (T.reify(U32, t), 0), len,
      Bool.pick(U32, found || last, wi, (wi + 1 : U32)),
      Bool.pick(U32, found, j, Bool.pick(U32, found || last, (j + 1 : U32), 0)), m, first, ls, nw)):
  match found last:
    case True{} _:
      below(Found{}, 0, wi, j, m, hit)
    case False{} True{}:
      below(TestByte{}, 0, wi, (j + 1 : U32), m, Unit{})
    case False{} False{}:
      below(SkipWords{}, 0, (wi + 1 : U32), 0, m, Unit{})

def find.step(+f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    below: FindGoal(f, t, len, nw, first, ls), ph: Phase, +r: U32, +wi: U32, +j: U32, +m: U32,
    ok: AtPhase(ph, r, ls, t, len, ((wi * 4) + j : U32))) ->
    Scan(ls, t, len, R.bfind(1n+f, phase(ph), (T.reify(U32, t), r), len, wi, j, m, first, ls, nw)):
  match ph:
    case SkipWords{}:
      -a = T.reify(U32, t)
      +fuel = Nat.add(U32.to_nat((nw - wi : U32)), 1n)
      +w2 = skip(t, wi, nw, first)
      %Equal.sym(Array<U32> & U32, R.wskip(fuel, R.wprobe(a, wi, nw, first), wi, nw, first), (a, w2), wskip.from(t, wi, nw, first)) :
        Scan(ls, t, len, R.bfind(f, 3, _, len, wi, j, m, first, ls, nw))
      below(ReadWord{}, w2, wi, j, m, Unit{})
    case ReadWord{}:
      %T.tree_get(U32, t, r) :
        Scan(ls, t, len, R.bfind(f, Bool.pick(U32, U32.is_le(nw, r), 6, 4), _, len, r, 0, m, first, ls, nw))
      read.word(U32.is_le(nw, r), f, t, len, nw, first, ls, r, m, below)
    case MarkWord{}:
      below(TestByte{}, 0, wi, 0, R.swar.has(first, r, 0), Unit{})
    case TestByte{}:
      -a = T.reify(U32, t)
      +k = ((wi * 4) + j : U32)
      +cand = U32.is_ne((U32.shrn(m, U32.to_nat(((j * 8) + 7 : U32))) .&. 1 : U32), 0)
      +candidates = Bool.pick(List<&2, R.Anc>, cand, ls, Nil{})
      +hit = any(candidates, t, len, k, False{})
      %Equal.sym(Array<U32> & Bool, R.blits.go(candidates, (a, False{}), len, k), (a, hit), test(candidates, t, len, k, False{})) :
        Scan(ls, t, len, R.bfind(f, 2, R.blits.u(_), len, wi, j, m, first, ls, nw))
      below(TakeTest{}, Bool.pick(U32, hit, 1, 0), wi, j, m, test.hit(hit, cand, ls, t, len, k, {==}))
    case TakeTest{}:
      take.test(U32.is_eq(r, 1), U32.is_ne(j, 3), f, t, len, nw, first, ls, wi, j, m, ok, below)
    case Found{}:
      (Some{((wi * 4) + j : U32)}, ({==}, ok))
    case Absent{}:
      (None{}, ({==}, Unit{}))

def empty(+t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>,
    ph: Phase, +r: U32, +wi: U32, +j: U32, +m: U32, _ok: AtPhase(ph, r, ls, t, len, ((wi * 4) + j : U32))) ->
    Scan(ls, t, len, R.bfind(0n, phase(ph), (T.reify(U32, t), r), len, wi, j, m, first, ls, nw)):
  (None{}, ({==}, Unit{}))

def find(+f: Nat, +t: T.Tree<U32>, +len: U32, +nw: U32, +first: List<&2, U32>, +ls: List<&2, R.Anc>) -> FindGoal(f, t, len, nw, first, ls):
  match f:
    case 0n:
      empty(t, len, nw, first, ls)
    case 1n+p:
      find.step(p, t, len, nw, first, ls, find(p, t, len, nw, first, ls))

def scan(+t: T.Tree<U32>, +len: U32, +ls: List<&2, R.Anc>) -> Scan(ls, t, len, R.bfind.start(T.reify(U32, t), len, ls)):
  +nw = ((len + 3) >> 2n : U32)
  find(Nat.add(Nat.mul(12n, U32.to_nat(nw)), 8n), t, len, nw, R.ancs.sets(ls, Nil{}), ls)(SkipWords{}, 0, 0, 0, 0, Unit{})

def frame(+t: T.Tree<U32>, +len: U32, +ls: List<&2, R.Anc>, -out: Find(), certificate: Scan(ls, t, len, out)) -> Frame(t, out):
  (k, (same, _)) = certificate
  (k, same)

def start(+t: T.Tree<U32>, +len: U32, +ls: List<&2, R.Anc>) -> Frame(t, R.bfind.start(T.reify(U32, t), len, ls)):
  frame(t, len, ls, R.bfind.start(T.reify(U32, t), len, ls), scan(t, len, ls))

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

def lane(a: Bool, b: Bool) -> Mask.Lane:
  match a b:
    case False{} False{}:
      Mask.Low{}
    case True{} False{}:
      Mask.Second{}
    case False{} True{}:
      Mask.Third{}
    case True{} True{}:
      Mask.High{}

def lane.of(i: U32) -> Mask.Lane:
  U32{WCon{a, WCon{b, _}}} = i
  lane(a, b)

def shift.low(a: Bool, b: Bool) ->
    {U32.to_nat(U32.mul(U32{WCon{a, WCon{b, Word.zero(30n)}}}, 8)) == Mask.lane.shift(lane(a, b)) : Nat}:
  match a b:
    case False{} False{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} True{}:
      {==}

def shift.of(+i: U32) -> {Bytes.shift(i) == Mask.lane.shift(lane.of(i)) : Nat}:
  U32{WCon{+a, WCon{+b, +t}}} = i
  %Equal.sym(U32, U32.and(i, 3), U32{WCon{a, WCon{b, Word.zero(30n)}}}, Packed.low2(a, b, t)) :
    {U32.to_nat(U32.mul(_, 8)) == Mask.lane.shift(lane(a, b)) : Nat}
  shift.low(a, b)

def word.at(+t: T.Tree<U32>, +i: U32) -> U32:
  T.read(U32, t, U32.shrn(i, 2n))

def peek.lane(+t: T.Tree<U32>, +i: U32) ->
    {Packed.peek(t, i) == Mask.byte.word(Mask.octet(lane.of(i), Bit.word(word.at(t, i)))) : U32}:
  %Equal.sym(Nat, Bytes.shift(i), Mask.lane.shift(lane.of(i)), shift.of(i)) :
    {Bytes.b8(U32.shrn(word.at(t, i), _)) == Mask.byte.word(Mask.octet(lane.of(i), Bit.word(word.at(t, i)))) : U32}
  Mask.read.lane(lane.of(i), word.at(t, i))

def marks.peek(+t: T.Tree<U32>, +i: U32, +first: List<&2, U32>, +j: Nat,
    h: Mask.At(first, j, Packed.peek(t, i))) ->
    Mask.Marked(lane.of(i), R.swar.has(first, word.at(t, i), 0)):
  Mask.contains(first, j, lane.of(i), word.at(t, i), (%peek.lane(t, i) : Mask.At(first, j, _); h))

def probe.true(inrange: Bool, +t: T.Tree<U32>, +i: U32, +first: List<&2, U32>,
    h: Mask.Marked(lane.of(i), R.swar.has(first, word.at(t, i), 0))) ->
    {Bool.pick(Bool, inrange, U32.is_ne(R.swar.has(first, word.at(t, i), 0), 0), True{}) == True{} : Bool}:
  match inrange:
    case False{}:
      {==}
    case True{}:
      Mask.nonzero(lane.of(i), R.swar.has(first, word.at(t, i), 0), h)

def wprobe.peek(+t: T.Tree<U32>, +i: U32, +nw: U32, +first: List<&2, U32>, +j: Nat,
    h: Mask.At(first, j, Packed.peek(t, i))) ->
    {R.wprobe(T.reify(U32, t), U32.shrn(i, 2n), nw, first) == (T.reify(U32, t), True{}) : Array<U32> & Bool}:
  %Equal.sym(Array<U32> & Bool, R.wprobe(T.reify(U32, t), U32.shrn(i, 2n), nw, first),
    (T.reify(U32, t), probe(t, U32.shrn(i, 2n), nw, first)), wprobe(t, U32.shrn(i, 2n), nw, first)) :
    {_ == (T.reify(U32, t), True{}) : Array<U32> & Bool}
  Equal.cong(Bool, Array<U32> & Bool, b => (T.reify(U32, t), b), probe(t, U32.shrn(i, 2n), nw, first), True{},
    probe.true(U32.is_lt(U32.shrn(i, 2n), nw), t, i, first, marks.peek(t, i, first, j, h)))

def index.low(a: Bool, b: Bool) ->
    {U32.to_nat(((U32{WCon{a, WCon{b, Word.zero(30n)}}} * 8) + 7 : U32)) == Mask.index(lane(a, b)) : Nat}:
  match a b:
    case False{} False{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} True{}:
      {==}

def index.of(+i: U32) -> {U32.to_nat((((i .&. 3) * 8) + 7 : U32)) == Mask.index(lane.of(i)) : Nat}:
  U32{WCon{+a, WCon{+b, +t}}} = i
  %Equal.sym(U32, U32.and(i, 3), U32{WCon{a, WCon{b, Word.zero(30n)}}}, Packed.low2(a, b, t)) :
    {U32.to_nat(((_ * 8) + 7 : U32)) == Mask.index(lane(a, b)) : Nat}
  index.low(a, b)

def candidate.peek(+t: T.Tree<U32>, +i: U32, +first: List<&2, U32>, +j: Nat,
    h: Mask.At(first, j, Packed.peek(t, i))) ->
    {U32.is_ne((U32.shrn(R.swar.has(first, word.at(t, i), 0), U32.to_nat((((i .&. 3) * 8) + 7 : U32))) .&. 1 : U32), 0) == True{} : Bool}:
  +m = R.swar.has(first, word.at(t, i), 0)
  +s = U32.to_nat((((i .&. 3) * 8) + 7 : U32))
  +k = Mask.index(lane.of(i))
  %Equal.sym(Nat, s, k, index.of(i)) : {U32.is_ne(U32.and(U32.shrn(m, _), 1), 0) == True{} : Bool}
  %Equal.sym(Bool, U32.is_ne(U32.and(U32.shrn(m, k), 1), 0), Bit.bit(32n, k, Bit.word(m)), Bit.observed(k, m)) :
    {_ == True{} : Bool}
  marks.peek(t, i, first, j, h)

def same.or.less(a: Nat, b: Nat, le: N.le(a, b), no: {Nat.is_lt(a, b) == False{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({0n == 1n+q : Nat}, Closure.impossible(no))
    case 1n+p 0n:
      Empty.absurd({1n+p == 0n : Nat}, Closure.impossible(Equal.sym(Bool, False{}, True{}, le)))
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, x => 1n+x, p, q, same.or.less(p, q, le, no))

def next.before(+i: U32, +limit: U32, less: N.lt(U32.to_nat(i), U32.to_nat(limit))) ->
    N.le(U32.to_nat((i + 1 : U32)), U32.to_nat(limit)):
  +p = U32.to_nat(i)
  +end = U32.to_nat(limit)
  +next = N.le_of_lt_succ(1n+p, end, less)
  +room = N.lt_of_le_of_lt(1n+p, end, L.pow2(32n), next, L.u32_to_nat_lt(limit))
  %Equal.sym(U32, (i + 1 : U32), U32.inc(i), L.u32_add_one(i)) : N.le(U32.to_nat(_), end)
  %Equal.sym(Nat, U32.to_nat(U32.inc(i)), 1n+p, L.u32_inc_nat(i, room)) : N.le(_, end)
  next

def probe.more(less: Bool, +t: T.Tree<U32>, +i: U32, +limit: U32, +nw: U32, +first: List<&2, U32>,
    comparison: {Nat.is_lt(U32.to_nat(i), U32.to_nat(limit)) == less : Bool},
    before: N.le(U32.to_nat(i), U32.to_nat(limit)), miss: {probe(t, i, nw, first) == False{} : Bool},
    stop: {probe(t, limit, nw, first) == True{} : Bool}) -> N.lt(U32.to_nat(i), U32.to_nat(limit)):
  match less:
    case True{}:
      comparison
    case False{}:
      +same = L.u32_to_nat_inj(i, limit, same.or.less(U32.to_nat(i), U32.to_nat(limit), before, comparison))
      contra : {True{} == False{} : Bool} = (
        %stop : {_ == False{} : Bool}
        %same : {probe(t, _, nw, first) == False{} : Bool}
        miss)
      Empty.absurd(N.lt(U32.to_nat(i), U32.to_nat(limit)), Closure.impossible(contra))

def words.until(fuel: Nat, hit: Bool, +t: T.Tree<U32>, +wi: U32, +limit: U32, +nw: U32, +first: List<&2, U32>,
    before: N.le(U32.to_nat(wi), U32.to_nat(limit)),
    seen: {probe(t, wi, nw, first) == hit : Bool}, +stop: {probe(t, limit, nw, first) == True{} : Bool}) ->
    N.le(U32.to_nat(words(fuel, hit, t, wi, nw, first)), U32.to_nat(limit)):
  match fuel hit:
    case 0n _:
      before
    case 1n+f True{}:
      before
    case 1n+f False{}:
      +ni = (wi + 1 : U32)
      +less = probe.more(Nat.is_lt(U32.to_nat(wi), U32.to_nat(limit)), t, wi, limit, nw, first, {==}, before, seen, stop)
      words.until(f, probe(t, ni, nw, first), t, ni, limit, nw, first, next.before(wi, limit, less), {==}, stop)

type StopsBy<-t: T.Tree<U32>, -limit: U32, -result: Array<U32> & U32> is Type:
  StopsAt{wi: U32, same: {result == (T.reify(U32, t), wi) : Array<U32> & U32},
    before: N.le(U32.to_nat(wi), U32.to_nat(limit))}

def wskip.until(+t: T.Tree<U32>, +wi: U32, +limit: U32, +nw: U32, +first: List<&2, U32>,
    before: N.le(U32.to_nat(wi), U32.to_nat(limit)), stop: {probe(t, limit, nw, first) == True{} : Bool}) ->
    StopsBy<t, limit, R.wskip(Nat.add(U32.to_nat((nw - wi : U32)), 1n), R.wprobe(T.reify(U32, t), wi, nw, first), wi, nw, first)>:
  +fuel = Nat.add(U32.to_nat((nw - wi : U32)), 1n)
  StopsAt{skip(t, wi, nw, first), wskip.from(t, wi, nw, first),
    words.until(fuel, probe(t, wi, nw, first), t, wi, limit, nw, first, before, {==}, stop)}

def wskip.peek(+t: T.Tree<U32>, +wi: U32, +i: U32, +nw: U32, +first: List<&2, U32>, +j: Nat,
    before: N.le(U32.to_nat(wi), U32.to_nat(U32.shrn(i, 2n))), h: Mask.At(first, j, Packed.peek(t, i))) ->
    StopsBy<t, U32.shrn(i, 2n), R.wskip(Nat.add(U32.to_nat((nw - wi : U32)), 1n), R.wprobe(T.reify(U32, t), wi, nw, first), wi, nw, first)>:
  wskip.until(t, wi, U32.shrn(i, 2n), nw, first, before,
    probe.true(U32.is_lt(U32.shrn(i, 2n), nw), t, i, first, marks.peek(t, i, first, j, h)))
