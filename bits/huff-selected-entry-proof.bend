import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./huff-assign-proof.bend as Assign
import ./huff-count-proof.bend as Count
import ./huff-look-proof.bend as Look
import ./huff-pack-proof.bend as Pack
import ./huff-reserve-frame-proof.bend as RF
import ./huff-reserve-proof.bend as R
import ./huff-secondary-slot-proof.bend as Slot

def not_tag(test: Bool, +len: U32, h: {U32.is_eq(len, 31) == test : Bool}, fit: N.lt(U32.to_nat(len), 31n)) -> {test == False{} : Bool}:
  match test:
    case False{}: {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, N.lt_irrefl(31n)((%Count.same_index(len, 31, h) : N.lt(U32.to_nat(_), 31n); fit)))

def short_tag(+sym: U32, +len: U32, +fit: N.lt(U32.to_nat(len), 31n)) -> {U32.is_eq(Look.tag(Assign.pack(sym, len)), 31) == False{} : Bool}:
  %Equal.sym(U32, Look.tag(Assign.pack(sym, len)), len, Pack.length(sym, len, N.lt_trans(U32.to_nat(len), 31n, 32n, fit, {==}))) : {U32.is_eq(_, 31) == False{} : Bool}
  not_tag(U32.is_eq(len, 31), len, {==}, fit)

def short(+msb: Bool, +max: U32, +w: U32, +t: A.Tree, +sub: A.Tree, +sym: U32, +len: U32,
    found: {Look.root(msb, max, w, t) == Assign.pack(sym, len) : U32}, fit: N.lt(U32.to_nat(len), 31n)) ->
    {Look.entry(msb, max, w, t, sub) == Assign.pack(sym, len) : U32}:
  +e = Assign.pack(sym, len)
  %Equal.sym(U32, Look.root(msb, max, w, t), e, found) : {Look.select(U32.is_eq(Look.tag(_), 31), msb, max, w, _, sub) == e : U32}
  %Equal.sym(Bool, U32.is_eq(Look.tag(e), 31), False{}, short_tag(sym, len, fit)) : {Look.select(_, msb, max, w, e, sub) == e : U32}
  {==}

def long_tag(+e: U32, +base: U32, ptr: {e == R.pointer(base) : U32}) -> {U32.is_eq(Look.tag(e), 31) == True{} : Bool}:
  %Equal.sym(U32, e, R.pointer(base), ptr) : {U32.is_eq(Look.tag(_), 31) == True{} : Bool}
  %Equal.sym(U32, Look.tag(R.pointer(base)), 31, RF.tag(base)) : {U32.is_eq(_, 31) == True{} : Bool}
  {==}

def long(+msb: Bool, +max: U32, +w: U32, +t: A.Tree, +sub: A.Tree, +sym: U32, +len: U32, +e: U32, +base: U32,
    +found: {Look.root(msb, max, w, t) == e : U32}, ptr: {e == R.pointer(base) : U32},
    sub_found: {A.get(sub, Slot.slot(msb, 9, max, w, e)) == Assign.pack(sym, len) : U32}) ->
    {Look.entry(msb, max, w, t, sub) == Assign.pack(sym, len) : U32}:
  %Equal.sym(U32, Look.root(msb, max, w, t), e, found) : {Look.select(U32.is_eq(Look.tag(_), 31), msb, max, w, _, sub) == Assign.pack(sym, len) : U32}
  %Equal.sym(Bool, U32.is_eq(Look.tag(e), 31), True{}, long_tag(e, base, ptr)) : {Look.select(_, msb, max, w, e, sub) == Assign.pack(sym, len) : U32}
  sub_found
