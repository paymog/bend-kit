import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/canonical-model.bend as Model
import ./blob-normalize-proof.bend as Span
import ./protobuf.bend as P
import ./fixed-read-proof.bend as F
import ./cursor-proof.bend as C
import ./wire-cursor-proof.bend as Window

def Size(~A: Data, +width: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, r: F.Fixed<A>) -> Type:
  match r:
    case F.FixedFail{}: Unit
    case F.FixedRead{end, v}:
      &j: U32 -> {end == Window.at(n, t, j) : C.PbWindow} &
        {U32.to_nat(j) == Nat.add(U32.to_nat(p), width) : Nat} & N.le(U32.to_nat(j), U32.to_nat(n))

def ok(+n: U32, +p: U32) -> Bool:
  Bool.and(B.Cursor.fits(n, p, 0, n, 4), B.fits(n, p, 4))

def fixed32_fit(fits: Bool, +n: U32, +t: Tree.Tree<U32>, +p: U32, e: {ok(n, p) == fits : Bool}) ->
    Size(~U32, 4n, n, t, p, F.result(F.read_if(fits, Window.at(n, t, p)))):
  match fits:
    case False{}: Unit{}
    case True{}:
      +room = Span.fit(n, p, 4, Model.and_right(B.Cursor.fits(n, p, 0, n, 4), B.fits(n, p, 4), e))
      +j = U32.add(p, 4)
      +a = U32.to_nat(p)
      +eq = Span.plus(n, p, 4, room)
      (j, ({==}, (eq, (%Equal.sym(Nat, U32.to_nat(j), Nat.add(a, 4n), eq) : N.le(_, U32.to_nat(n)); room))))

def read32(+n: U32, +t: Tree.Tree<U32>, +p: U32) -> F.Fixed<U32>:
  F.result(F.read(Window.at(n, t, p)))

def size32(+n: U32, +t: Tree.Tree<U32>, +p: U32) -> Size(~U32, 4n, n, t, p, read32(n, t, p)):
  fixed32_fit(ok(n, p), n, t, p, {==})

def add_width(+a: Nat, +b: Nat, e: {b == Nat.add(a, 4n) : Nat}) -> {Nat.add(b, 4n) == Nat.add(a, 8n) : Nat}:
  %Equal.sym(Nat, b, Nat.add(a, 4n), e) : {Nat.add(_, 4n) == Nat.add(a, 8n) : Nat}
  N.add_assoc(a, 4n, 4n)

def upper(+lo: U32, +n: U32, +t: Tree.Tree<U32>, +p: U32, +q: U32, eq: {U32.to_nat(q) == Nat.add(U32.to_nat(p), 4n) : Nat},
    r: F.Fixed<U32>, h: Size(~U32, 4n, n, t, q, r)) -> Size(~P.Word64, 8n, n, t, p, F.high(lo, r)):
  match r:
    case F.FixedFail{}: Unit{}
    case F.FixedRead{end, hi}:
      (+j, (window, (eq2, room))) = h
      (j, (window, (Equal.trans(Nat, U32.to_nat(j), Nat.add(U32.to_nat(q), 4n), Nat.add(U32.to_nat(p), 8n), eq2,
        add_width(U32.to_nat(p), U32.to_nat(q), eq)), room)))

def whole(+n: U32, +t: Tree.Tree<U32>, +p: U32, r: F.Fixed<U32>, h: Size(~U32, 4n, n, t, p, r)) ->
    Size(~P.Word64, 8n, n, t, p, F.full(r)):
  match r:
    case F.FixedFail{}: Unit{}
    case F.FixedRead{+end, +lo}:
      (+q, (window, (eq, room))) = h
      %Equal.sym(C.PbWindow, end, Window.at(n, t, q), window) : Size(~P.Word64, 8n, n, t, p, F.high(lo, F.result(F.read(_))))
      upper(lo, n, t, p, q, eq, read32(n, t, q), size32(n, t, q))

def size64(+n: U32, +t: Tree.Tree<U32>, +p: U32) -> Size(~P.Word64, 8n, n, t, p, F.full(read32(n, t, p))):
  whole(n, t, p, read32(n, t, p), size32(n, t, p))
