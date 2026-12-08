import Base
import ./cbor.bend as C
import ./LAWS.bend as Laws
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def M() -> Type:
  Maybe<&1, C.Plan>

def R() -> Type:
  Nat & M

def accepts(m: M) -> Bool:
  Maybe.is_some(&1, C.Plan, m)

# A witness carries the affine plan once and relates it to both computations.
def MP(-want: M, -ok: Bool) -> Type:
  &m: M -> ({m == want : M} & {accepts(m) == ok : Bool})

def RP(-want: R, -ok: Bool) -> Type:
  &n: Nat -> &m: M -> ({(n, m) == want : R} & {accepts(m) == ok : Bool})

def when.ok(+ok: Bool, p: C.Plan) -> MP(C.plan.when(ok, p), ok):
  match ok:
    case True{}:
      (Some{p}, ({==}, {==}))
    case False{}:
      (None{}, ({==}, {==}))

def seq.raw(a: M, b: M) -> MP(C.plan.seq(a, b), accepts(a) && accepts(b)):
  match a b:
    case None{} _:
      (None{}, ({==}, {==}))
    case Some{x} None{}:
      (None{}, ({==}, {==}))
    case Some{x} Some{y}:
      (Some{C.PSeq{x, y}}, ({==}, {==}))

def and.eq(-a: Bool, -b: Bool, -x: Bool, -y: Bool, ea: {a == x : Bool}, eb: {b == y : Bool}) -> {(a && b) == (x && y) : Bool}:
  %ea : {(a && b) == (_ && y) : Bool}
  %eb : {(a && b) == (a && _) : Bool}
  {==}

def relabel(-m: M, -a: Bool, -b: Bool, p: MP(m, a), e: {a == b : Bool}) -> MP(m, b):
  (out, (eq, c)) = p
  (out, (eq, Equal.trans(Bool, accepts(out), a, b, c, e)))

def seq.ok(-a: M, -b: M, -va: Bool, -vb: Bool, pa: MP(a, va), pb: MP(b, vb)) -> MP(C.plan.seq(a, b), va && vb):
  (x, (ea, ca)) = pa
  (y, (eb, cb)) = pb
  %ea : MP(C.plan.seq(_, b), va && vb)
  %eb : MP(C.plan.seq(x, _), va && vb)
  relabel(C.plan.seq(x, y), accepts(x) && accepts(y), va && vb,
    seq.raw(x, y), and.eq(accepts(x), accepts(y), va, vb, ca, cb))

def n.wrap(n: Nat, -m: M, -ok: Bool, p: MP(m, ok)) -> RP((n, m), ok):
  (out, (eq, c)) = p
  (n, (out, (Equal.cong(M, R, x => (n, x), out, m, eq), c)))

def count.ok(+major: U32, hd: Bool, n: Nat, -m: M, -ok: Bool, p: MP(m, ok)) -> RP(C.plan.count(major, hd, n, m), ok):
  match hd:
    case True{}:
      n.wrap(0n, C.plan.head(major, n, m), ok,
        seq.ok(Some{C.PHead{major, C.W64{0, U32.from_nat(n)}}}, m, True{}, ok,
          (Some{C.PHead{major, C.W64{0, U32.from_nat(n)}}}, ({==}, {==})), p))
    case False{}:
      n.wrap(n, m, ok, p)

def cons.ok(+major: U32, hd: Bool, -r1: R, -r2: R, -ok1: Bool, -ok2: Bool, a: RP(r1, ok1), b: RP(r2, ok2)) ->
  RP(C.plan.cons(major, hd, r1, r2), ok1 && ok2):
  (na, (ma, (ea, pa))) = a
  (nb, (mb, (eb, pb))) = b
  %ea : RP(C.plan.cons(major, hd, _, r2), ok1 && ok2)
  %eb : RP(C.plan.cons(major, hd, (na, ma), _), ok1 && ok2)
  count.ok(major, hd, 1n+nb, C.plan.seq(ma, mb), ok1 && ok2,
    seq.ok(ma, mb, ok1, ok2, (ma, ({==}, pa)), (mb, ({==}, pb))))

def entry.ok(-r1: R, -r2: R, -ok1: Bool, -ok2: Bool, a: RP(r1, ok1), b: RP(r2, ok2)) ->
  RP(C.plan.entry(r1, r2), ok1 && ok2):
  (na, (ma, (ea, pa))) = a
  (nb, (mb, (eb, pb))) = b
  %ea : RP(C.plan.entry(_, r2), ok1 && ok2)
  %eb : RP(C.plan.entry((na, ma), _), ok1 && ok2)
  n.wrap(0n, C.plan.seq(ma, mb), ok1 && ok2,
    seq.ok(ma, mb, ok1, ok2, (ma, ({==}, pa)), (mb, ({==}, pb))))

def tag.ok(+number: C.W64, -r: R, -ok: Bool, a: RP(r, ok)) -> RP(C.plan.tag(number, r), ok):
  (n, (m, (e, p))) = a
  %e : RP(C.plan.tag(number, _), ok)
  n.wrap(0n, C.plan.seq(Some{C.PHead{6, number}}, m), ok,
    seq.ok(Some{C.PHead{6, number}}, m, True{}, ok, (Some{C.PHead{6, number}}, ({==}, {==})), (m, ({==}, p))))

def text.ok(r: Bytes.Bytes & Bool) -> RP((0n, C.plan.text(r)), Laws.utf8(r)):
  (b, +ok) = r
  n.wrap(0n, C.plan.when(ok, C.PString{3, b}), ok, when.ok(ok, C.PString{3, b}))

def simple.ok(v: C.Simple) -> RP((0n, C.plan.simple(v)), Laws.simple(v)):
  match v:
    case C.Other{+value}:
      +ok = C.simple.ok(value)
      n.wrap(0n, C.plan.when(ok, C.PSimple{C.Other{value}}), ok, when.ok(ok, C.PSimple{C.Other{value}}))
    case C.SFalse{}:
      (0n, (Some{C.PSimple{C.SFalse{}}}, ({==}, {==})))
    case C.STrue{}:
      (0n, (Some{C.PSimple{C.STrue{}}}, ({==}, {==})))
    case C.SNull{}:
      (0n, (Some{C.PSimple{C.SNull{}}}, ({==}, {==})))
    case C.SUndefined{}:
      (0n, (Some{C.PSimple{C.SUndefined{}}}, ({==}, {==})))

def float.ok(v: C.Float) -> RP((0n, C.plan.float(v)), Laws.float(v)):
  match v:
    case C.Half{+bits}:
      +ok = U32.is_eq(U32.shrn(bits, 16n), 0)
      n.wrap(0n, C.plan.when(ok, C.PFloat{C.Half{bits}}), ok, when.ok(ok, C.PFloat{C.Half{bits}}))
    case C.Single{bits}:
      (0n, (Some{C.PFloat{C.Single{bits}}}, ({==}, {==})))
    case C.Double{bits}:
      (0n, (Some{C.PFloat{C.Double{bits}}}, ({==}, {==})))

def valid.ok(v: C.Val, +hd: Bool) -> RP(C.plan(v, hd), Laws.valid(v)):
  match v:
    case C.Arr{items}:
      match items:
        case Nil{}:
          count.ok(4, hd, 0n, Some{C.PEnd{}}, True{}, (Some{C.PEnd{}}, ({==}, {==})))
        case Con{h, t}:
          cons.ok(4, hd, C.plan(h, True{}), C.plan(C.Arr{t}, False{}), Laws.valid(h), Laws.valid(C.Arr{t}),
            valid.ok(h, True{}), valid.ok(C.Arr{t}, False{}))
    case C.Obj{items}:
      match items:
        case Nil{}:
          count.ok(5, hd, 0n, Some{C.PEnd{}}, True{}, (Some{C.PEnd{}}, ({==}, {==})))
        case Con{(k, x), t}:
          cons.ok(5, hd, C.plan.entry(C.plan(k, True{}), C.plan(x, True{})), C.plan(C.Obj{t}, False{}),
            Laws.valid(k) && Laws.valid(x), Laws.valid(C.Obj{t}),
            entry.ok(C.plan(k, True{}), C.plan(x, True{}), Laws.valid(k), Laws.valid(x), valid.ok(k, True{}), valid.ok(x, True{})),
            valid.ok(C.Obj{t}, False{}))
    case C.Tag{number, value}:
      tag.ok(number, C.plan(value, True{}), Laws.valid(value), valid.ok(value, True{}))
    case C.TStr{value}:
      text.ok(C.text.check(value))
    case C.Sim{value}:
      simple.ok(value)
    case C.Flt{value}:
      float.ok(value)
    case C.UInt{value}:
      (0n, (Some{C.PHead{0, value}}, ({==}, {==})))
    case C.NInt{value}:
      (0n, (Some{C.PHead{1, value}}, ({==}, {==})))
    case C.BStr{value}:
      (0n, (Some{C.PString{2, value}}, ({==}, {==})))

def checked.ok(m: M) -> {Maybe.is_some(&1, Bytes.Bytes, C.encode.checked(m)) == accepts(m) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{p}:
      {==}

def encode.ok.from(-r: R, -ok: Bool, p: RP(r, ok)) -> {Maybe.is_some(&1, Bytes.Bytes, C.encode.checked(C.planned(r))) == ok : Bool}:
  (n, (m, (eq, good))) = p
  %eq : {Maybe.is_some(&1, Bytes.Bytes, C.encode.checked(C.planned(_))) == ok : Bool}
  Equal.trans(Bool, Maybe.is_some(&1, Bytes.Bytes, C.encode.checked(m)), accepts(m), ok, checked.ok(m), good)

def encode.ok(v: C.Val) -> {Maybe.is_some(&1, Bytes.Bytes, C.encode(v)) == Laws.valid(v) : Bool}:
  encode.ok.from(C.plan(v, True{}), Laws.valid(v), valid.ok(v, True{}))
