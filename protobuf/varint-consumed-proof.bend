import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ./protobuf.bend as P
import ./cursor-proof.bend as C
import ./wire-cursor-proof.bend as Window
import ./varint-decode-proof.bend as V
import ./varint-wire-read-proof.bend as Read
import ./varint-normalize-proof.bend as Norm
import ./varint-roundtrip-proof.bend as Varint

def Span(+fuel: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +i: U32, +w: P.Word64, r: V.Read) -> Type:
  match r:
    case V.VFail{e}: Unit
    case V.VRead{end, v}:
      &j: U32 -> &s: String -> {end == Window.at(n, t, j) : C.PbWindow} & {v == Read.digits(s, i, w) : P.Word64} &
        {U32.to_nat(j) == Nat.add(String.length(s), U32.to_nat(p)) : Nat} & N.le(U32.to_nat(j), U32.to_nat(n)) &
        N.lt(0n, String.length(s)) & N.le(String.length(s), fuel)

def inside(+n: U32, +p: U32, h: {C.readable(n, p, 0, n) == True{} : Bool}) -> N.le(1n+U32.to_nat(p), U32.to_nat(n)):
  +lt = Model.and_right(B.Cursor.fits(n, p, 0, n, 1), U32.is_lt(p, n), h)
  N.succ_le_of_lt(U32.to_nat(p), U32.to_nat(n), (%L.u32_is_lt_nat(p, n) : {_ == True{} : Bool}; lt))

def next_nat(+n: U32, +p: U32, h: N.le(1n+U32.to_nat(p), U32.to_nat(n))) -> {U32.to_nat(U32.add(p, 1)) == 1n+U32.to_nat(p) : Nat}:
  Packed.add_one_nat(p, N.lt_of_le_of_lt(1n+U32.to_nat(p), U32.to_nat(n), L.pow2(32n), h, L.u32_to_nat_lt(n)))

def extend(+fuel: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +i: U32, +w: P.Word64, +b: U32, +end: C.PbWindow, +v: P.Word64,
    eq: {U32.to_nat(U32.add(p, 1)) == 1n+U32.to_nat(p) : Nat},
    h: Span(fuel, n, t, U32.add(p, 1), U32.add(i, 1), V.advance(w, i, b), V.VRead{end, v})) ->
    Span(1n+fuel, n, t, p, i, w, V.VRead{end, v}):
  (+j, (+s, (ep, (ew, (es, (bound, (positive, count))))))) = h
  +k = String.length(s)
  +a = U32.to_nat(p)
  +e = Equal.trans(Nat, U32.to_nat(j), Nat.add(k, U32.to_nat(U32.add(p, 1))), 1n+Nat.add(k, a), es,
    Equal.trans(Nat, Nat.add(k, U32.to_nat(U32.add(p, 1))), Nat.add(k, 1n+a), 1n+Nat.add(k, a),
      Equal.cong(Nat, Nat, x => Nat.add(k, x), U32.to_nat(U32.add(p, 1)), 1n+a, eq), N.add_succ(k, a)))
  (j, (SCon{Chr{b}, s}, (ep, (ew, (e, (bound, (N.lt_of_succ_le(0n, 1n+k, N.succ_le_succ(0n, k, N.zero_le(k))), N.succ_le_succ(k, fuel, count))))))))

def extend_result(+fuel: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +i: U32, +w: P.Word64, +b: U32, r: V.Read,
    eq: {U32.to_nat(U32.add(p, 1)) == 1n+U32.to_nat(p) : Nat},
    h: Span(fuel, n, t, U32.add(p, 1), U32.add(i, 1), V.advance(w, i, b), r)) -> Span(1n+fuel, n, t, p, i, w, r):
  match r:
    case V.VFail{e}: Unit{}
    case V.VRead{end, v}: extend(fuel, n, t, p, i, w, b, end, v, eq, h)

def run(+fuel: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +i: U32, +last: U32, +max: U32, +w: P.Word64) -> V.Read:
  Read.run(fuel, i, last, max, w, Window.at(n, t, p))

def step(+fuel: Nat, overflow: Bool, done: Bool, +n: U32, +t: Tree.Tree<U32>, +p: U32, +i: U32, +last: U32, +max: U32,
    +w: P.Word64, +b: U32, +cap: N.le(1n+U32.to_nat(p), U32.to_nat(n)),
    rec: Unit -> Span(fuel, n, t, U32.add(p, 1), U32.add(i, 1), V.advance(w, i, b), run(fuel, n, t, U32.add(p, 1), U32.add(i, 1), last, max, V.advance(w, i, b)))) ->
    Span(1n+fuel, n, t, p, i, w, V.go(1n+fuel, (Window.at(n, t, U32.add(p, 1)), Some{P.VarintByte{overflow, done, b}}), i, last, max, w)):
  match overflow done:
    case True{} _: Unit{}
    case False{} True{}:
      +j = U32.add(p, 1)
      +s : String = SCon{Chr{b}, SNil{}}
      +e = next_nat(n, p, cap)
      (j, (s, ({==}, ({==}, (e,
        ((%Equal.sym(Nat, U32.to_nat(j), 1n+U32.to_nat(p), e) : N.le(_, U32.to_nat(n)); cap),
          ({==}, N.succ_le_succ(0n, fuel, N.zero_le(fuel)))))))))
    case False{} False{}:
      extend_result(fuel, n, t, p, i, w, b, run(fuel, n, t, U32.add(p, 1), U32.add(i, 1), last, max, V.advance(w, i, b)),
        next_nat(n, p, cap), rec(Unit{}))

def starts(+fuel: Nat, ok: Bool, +n: U32, +t: Tree.Tree<U32>, +p: U32, +i: U32, +last: U32, +max: U32, +w: P.Word64,
    e: {C.readable(n, p, 0, n) == ok : Bool},
    rec: Unit -> Span(fuel, n, t, U32.add(p, 1), U32.add(i, 1), V.advance(w, i, Packed.peek(t, p)),
      run(fuel, n, t, U32.add(p, 1), U32.add(i, 1), last, max, V.advance(w, i, Packed.peek(t, p))))) ->
    Span(1n+fuel, n, t, p, i, w, V.go(1n+fuel, C.classify(i, last, max, C.read_byte(ok, Window.at(n, t, p), p, Packed.peek(t, p))), i, last, max, w)):
  match ok:
    case False{}: Unit{}
    case True{}:
      +b = Packed.peek(t, p)
      step(fuel, Read.overflow(i, last, max, b), U32.is_lt(b, 128), n, t, p, i, last, max, w, b, inside(n, p, e), rec)

def scan(fuel: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +i: U32, +last: U32, +max: U32, +w: P.Word64) ->
    Span(fuel, n, t, p, i, w, run(fuel, n, t, p, i, last, max, w)):
  match fuel:
    case 0n: Unit{}
    case 1n+ +q:
      starts(q, C.readable(n, p, 0, n), n, t, p, i, last, max, w, {==},
        _ => scan(q, n, t, U32.add(p, 1), U32.add(i, 1), last, max, V.advance(w, i, Packed.peek(t, p))))

def Size(+n: U32, +t: Tree.Tree<U32>, +p: U32, r: V.Read) -> Type:
  match r:
    case V.VFail{e}: Unit
    case V.VRead{end, w}:
      &j: U32 -> {end == Window.at(n, t, j) : C.PbWindow} &
        N.lt(U32.to_nat(p), U32.to_nat(j)) & N.le(U32.to_nat(j), U32.to_nat(n)) &
        N.le(Nat.add(String.length(Varint.wire(w)), U32.to_nat(p)), U32.to_nat(j))

def measured(+fuel: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, r: V.Read, hf: N.le(fuel, 10n),
    span: Span(fuel, n, t, p, 0, P.Word64{0, 0}, r)) -> Size(n, t, p, r):
  match r:
    case V.VFail{e}: Unit{}
    case V.VRead{c, +w}:
      (+j, (+s, (window, (ew, (+es, (bound, (+positive, width))))))) = span
      +a = U32.to_nat(p)
      +b = U32.to_nat(j)
      +len = String.length(s)
      +sum = Nat.add(len, a)
      +capped = N.le_trans(len, fuel, 10n, width, hf)
      +lt : N.lt(a, b) = (%Equal.sym(Nat, b, sum, es) : N.lt(a, _); N.add_lt_add_right(0n, len, a, positive))
      +short : N.le(Nat.add(String.length(Varint.wire(w)), a), b) =
        %Equal.sym(Nat, b, sum, es) : N.le(Nat.add(String.length(Varint.wire(w)), a), _)
        %Equal.sym(P.Word64, w, Read.digits(s, 0, P.Word64{0, 0}), ew) : N.le(Nat.add(String.length(Varint.wire(_)), a), sum)
        N.add_le_add_right(String.length(Varint.wire(Read.digits(s, 0, P.Word64{0, 0}))), len, a, Norm.no_longer(s, capped, positive))
      (j, (window, (lt, (bound, short))))

def size(+fuel: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +last: U32, +max: U32, hf: N.le(fuel, 10n)) ->
    Size(n, t, p, run(fuel, n, t, p, 0, last, max, P.Word64{0, 0})):
  measured(fuel, n, t, p, run(fuel, n, t, p, 0, last, max, P.Word64{0, 0}), hf, scan(fuel, n, t, p, 0, last, max, P.Word64{0, 0}))
