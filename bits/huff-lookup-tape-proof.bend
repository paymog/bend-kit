import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./bits.bend as B
import ./array-proof.bend as A
import ./writer-proof.bend as W
import ./huff-assign-proof.bend as Assign
import ./huff-build-proof.bend as Build
import ./huff-canonical-entry-proof.bend as E
import ./huff-cursors-proof.bend as C
import ./huff-decode-sequence-proof.bend as Seq
import ./huff-look-proof.bend as Look
import ./huff-lookup-plan-proof.bend as Lookup
import ./huff-plan-membership-proof.bend as M
import ./huff-protected-root-fold-proof.bend as Valid
import ./huff-short-index-proof.bend as Short

def Wire(+msb: Bool, +t: A.Tree, +p: Nat, es: List<&2, B.Encoding>) -> Type:
  match es:
    case Nil{}: Unit
    case Con{B.Encoding{sym, +len, +code}, tail}:
      {B.field(msb, len, W.window(msb, t, p)) == Short.wire(msb, len, code) : U32} & Wire(msb, t, Nat.add(p, U32.to_nat(len)), tail)

def Fits(es: List<&2, B.Encoding>) -> Type:
  match es:
    case Nil{}: Unit
    case Con{B.Encoding{+sym, len, code}, tail}: {U32.and(sym, B.mask(27)) == sym : U32} & Fits(tail)

def native_table(+msb: Bool, +xs: List<&2, B.Code>, +c: A.Tree) -> Assign.Tables:
  +max = B.lens.max(xs, 0)
  Build.tables(U32.is_le(max, 9), msb, max, xs, c)

def nonzero(+n: U32, yes: N.lt(0n, U32.to_nat(n))) -> {U32.is_ne(n, 0) == True{} : Bool}:
  match n:
    case U32{+w}:
      %Equal.sym(Bool, U32.is_zero(U32{w}), False{}, L.u32_nonzero(U32{w}, yes)) : {Bool.not(_) == True{} : Bool}
      {==}

def facts(+xs: List<&2, B.Code>, +sym: U32, +len: U32, +code: U32, +rank: Nat, cert: E.Entry<xs, len, code, rank>, fit: {U32.and(sym, B.mask(27)) == sym : U32}) ->
    N.lt(U32.to_nat(len), 32n) & ({U32.and(sym, B.mask(27)) == sym : U32} & {U32.is_ne(len, 0) == True{} : Bool}):
  E.Canonical{nz, below, width, bucket, ord, value} = cert
  (N.lt_trans(U32.to_nat(len), 17n, 32n, width, {==}), (fit, nonzero(len, nz)))

def current(+xs: List<&2, B.Code>, +c: A.Tree, +msb: Bool, +t: A.Tree, +p: Nat, +sym: U32, +len: U32, +code: U32, +index: Nat,
    +limit: Nat, +cap: Nat, +fuel_cap: Nat, +ptr: {L.pow2(U32.to_nat(27)) == cap : Nat}, +fuel: {L.pow2(16n) == fuel_cap : Nat},
    +valid: Valid.Valid<xs, c, limit>, positions: M.At(~B.Encoding, C.ordered(xs, c), index, B.Encoding{sym, len, code}) & M.At(~B.Encoding, C.ordered(xs, c), index, B.Encoding{sym, len, code}),
    field: {B.field(msb, len, W.window(msb, t, p)) == Short.wire(msb, len, code) : U32}, fit: {U32.and(sym, B.mask(27)) == sym : U32}) ->
    ({Look.entry(msb, B.lens.max(xs, 0), W.window(msb, t, p), Lookup.root(native_table(msb, xs, c)), Lookup.sub(native_table(msb, xs, c))) == Assign.pack(sym, len) : U32} &
      (N.lt(U32.to_nat(len), 32n) & ({U32.and(sym, B.mask(27)) == sym : U32} & {U32.is_ne(len, 0) == True{} : Bool}))):
  (before, at) = positions
  +cert = Valid.certificate(xs, c, limit, index, sym, len, code, valid, before)
  +max = B.lens.max(xs, 0)
  +w = W.window(msb, t, p)
  +ts = native_table(msb, xs, c)
  (Equal.trans(U32, Look.entry(msb, max, w, Lookup.root(ts), Lookup.sub(ts)), Lookup.read(msb, max, w, ts), Assign.pack(sym, len),
     Equal.sym(U32, Lookup.read(msb, max, w, ts), Look.entry(msb, max, w, Lookup.root(ts), Lookup.sub(ts)), Lookup.read_tuple(msb, max, w, ts)),
     Lookup.find(U32.is_le(max, 9), xs, c, msb, sym, len, code, index, w, limit, cap, fuel_cap, ptr, fuel, valid, {==}, field, at, cert)),
    facts(xs, sym, len, code, M.count_before(C.ordered(xs, c), index, len), cert, fit))

def run(es: List<&2, B.Encoding>, +before: List<&2, B.Encoding>, +xs: List<&2, B.Code>, +c: A.Tree, +msb: Bool, +t: A.Tree, +p: Nat,
    +limit: Nat, +cap: Nat, +fuel_cap: Nat, +ptr: {L.pow2(U32.to_nat(27)) == cap : Nat}, +fuel: {L.pow2(16n) == fuel_cap : Nat},
    +valid: Valid.Valid<xs, c, limit>, +replay: {C.ordered(xs, c) == List.reverse.go(&2, B.Encoding, before, es) : List<&2, B.Encoding>},
    wire: Wire(msb, t, p, es), fits: Fits(es)) ->
    Seq.Ready(msb, B.lens.max(xs, 0), t, Lookup.root(native_table(msb, xs, c)), Lookup.sub(native_table(msb, xs, c)), p, es):
  match es:
    case Nil{}: Unit{}
    case Con{B.Encoding{+sym, +len, +code}, +tail}:
      (field, rest) = wire
      (fit, remaining) = fits
      +e : B.Encoding = B.Encoding{sym, len, code}
      +index = List.length(&2, B.Encoding, before)
      at : M.At(~B.Encoding, C.ordered(xs, c), index, e) = (%Equal.sym(List<&2, B.Encoding>, C.ordered(xs, c), List.reverse.go(&2, B.Encoding, before, e <> tail), replay) :
        M.At(~B.Encoding, _, index, e); M.head_after(~B.Encoding, before, e, tail))
      (current(xs, c, msb, t, p, sym, len, code, index, limit, cap, fuel_cap, ptr, fuel, valid, M.copy(~B.Encoding, C.ordered(xs, c), index, e, at), field, fit),
       run(tail, e <> before, xs, c, msb, t, Nat.add(p, U32.to_nat(len)), limit, cap, fuel_cap, ptr, fuel, valid, replay, rest, remaining))
