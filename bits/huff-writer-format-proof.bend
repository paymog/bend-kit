import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./huff-canonical-entry-proof.bend as E
import ./huff-cursors-proof.bend as C
import ./huff-plan-membership-proof.bend as M
import ./huff-protected-root-fold-proof.bend as Valid
import ./huff-writer-sequence-proof.bend as Model
import ./huff-writer-wire-proof.bend as Writer

def field(+xs: List<&2, B.Code>, +len: U32, +code: U32, +rank: Nat, proof: E.Entry<xs, len, code, rank>) -> Writer.FormatField<len, code>:
  E.Canonical{nz, below, w, bucket, rank_eq, fits} = proof
  Writer.Field{nz, N.le_of_lt(U32.to_nat(len), 32n, N.lt_trans(U32.to_nat(len), 17n, 32n, w, {==})), fits}

def plan(es: List<&2, B.Encoding>, +before: List<&2, B.Encoding>, +xs: List<&2, B.Code>, +c: A.Tree, +limit: Nat, +valid: Valid.Valid<xs, c, limit>,
    +replay: {C.ordered(xs, c) == List.reverse.go(&2, B.Encoding, before, es) : List<&2, B.Encoding>}) -> Writer.Format(es):
  match es:
    case Nil{}: Unit{}
    case Con{B.Encoding{+sym, +len, +code}, +tail}:
      +e : B.Encoding = B.Encoding{sym, len, code}
      +i = List.length(&2, B.Encoding, before)
      at : M.At(~B.Encoding, C.ordered(xs, c), i, e) = (%Equal.sym(List<&2, B.Encoding>, C.ordered(xs, c), List.reverse.go(&2, B.Encoding, before, e <> tail), replay) :
        M.At(~B.Encoding, _, i, e); M.head_after(~B.Encoding, before, e, tail))
      (field(xs, len, code, M.count_before(C.ordered(xs, c), i, len), Valid.certificate(xs, c, limit, i, sym, len, code, valid, at)),
        plan(tail, e <> before, xs, c, limit, valid, replay))

def one(+len: U32, +code: U32, proof: Writer.FormatField<len, code>) -> N.le(U32.to_nat(len), 32n):
  Writer.Field{nz, w, fit} = proof
  w

def widths(es: List<&2, B.Encoding>, fmt: Writer.Format(es)) -> Model.widths(es):
  match es:
    case Nil{}: Unit{}
    case Con{B.Encoding{sym, +len, +code}, tail}:
      (h, t) = fmt
      (one(len, code, h), widths(tail, t))
