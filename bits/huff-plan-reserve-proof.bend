import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./huff-canonical-entry-proof.bend as E
import ./huff-cursors-proof.bend as C
import ./huff-depth-proof.bend as D
import ./huff-plan-membership-proof.bend as M
import ./huff-prefix-width-proof.bend as Prefix
import ./huff-protected-root-fold-proof.bend as Plan
import ./huff-reserve-coverage-proof.bend as Cover
import ./huff-reserve-lookup-proof.bend as Lookup

def length_long(+root: U32, +len: U32, e: {U32.is_gt(len, root) == True{} : Bool}) -> N.lt(U32.to_nat(root), U32.to_nat(len)):
  %D.gt_lt(len, root) : {_ == True{} : Bool}
  e

def length_short(+root: U32, +len: U32, e: {U32.is_gt(len, root) == False{} : Bool}) -> N.le(U32.to_nat(len), U32.to_nat(root)):
  N.le_of_not_lt(U32.to_nat(root), U32.to_nat(len), (%D.gt_lt(len, root) : {_ == False{} : Bool}; e))

def prefix(long: Bool, +msb: Bool, +root: U32, +len: U32, +code: U32, +xs: List<&2, B.Code>, +rank: Nat,
    e: {U32.is_gt(len, root) == long : Bool}, cert: E.Entry<xs, len, code, rank>) -> Lookup.root_bound(long, U32.to_nat(root), B.prefix(msb, root, len, code)):
  match long:
    case False{}: Unit{}
    case True{}:
      E.Canonical{nz, max, width, bucket, ord, value} = cert
      Prefix.prefix(msb, root, len, code, N.le_of_lt(U32.to_nat(root), U32.to_nat(len), length_long(root, len, e)), value)

def all(tail: List<&2, B.Encoding>, +before: List<&2, B.Encoding>, +xs: List<&2, B.Code>, +cursor: A.Tree, +limit: Nat, +msb: Bool, +root: U32,
    +ok: Plan.Valid<xs, cursor, limit>, +total: {List.reverse.go(&2, B.Encoding, before, tail) == C.ordered(xs, cursor) : List<&2, B.Encoding>}) ->
    Lookup.bounded(tail, msb, root, U32.to_nat(root)):
  match tail:
    case Nil{}: Unit{}
    case Con{B.Encoding{+s, +l, +c}, +rest}:
      +i = List.length(&2, B.Encoding, before)
      +e : B.Encoding = B.Encoding{s, l, c}
      +rank = M.count_before(C.ordered(xs, cursor), i, l)
      (prefix(U32.is_gt(l, root), msb, root, l, c, xs, rank, {==}, Plan.in_plan(xs, cursor, limit, before, rest, s, l, c, ok, total)),
        all(rest, Con{e, before}, xs, cursor, limit, msb, root, ok, total))

def visit(es: List<&2, B.Encoding>, i: Nat, +msb: Bool, +root: U32, +sym: U32, +len: U32, +code: U32,
    h: M.At(~B.Encoding, es, i, B.Encoding{sym, len, code}), e: {U32.is_gt(len, root) == True{} : Bool}) ->
    Cover.visits(es, msb, root, B.prefix(msb, root, len, code)):
  match es i:
    case Nil{} _: h
    case Con{B.Encoding{+s, +l, +c}, +rest} 0n:
      %Equal.sym(B.Encoding, B.Encoding{s, l, c}, B.Encoding{sym, len, code}, h) : Cover.visits(Con{_, rest}, msb, root, B.prefix(msb, root, len, code))
      Done{(e, {==})}
    case Con{B.Encoding{s, l, c}, +rest} 1n+p: Fail{visit(rest, p, msb, root, sym, len, code, h, e)}
