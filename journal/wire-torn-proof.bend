import Base
import ./pure.bend as J
import ./wire-model.bend as W
import ./wire-proof.bend as Wire
import ./wire-frame-proof.bend as Frame
import ./wire-step-proof.bend as Step
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/list.bend as ListProof
import bend-mathlib@0.8.0.0/bool.bend as BoolProof

# A partial u32 has no symbolic full-word counterpart. Replay never reads it:
# below eight bytes it needs no fields, and below the frame size it needs no CRC.
def torn(+fuel: Nat, +xs: Step.Octets()) -> Step.Step():
  J.Short{W.lift(fuel, xs)}

def eq_refl(+v: U32) -> {U32.is_eq(v, v) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(v, v), Nat.is_eq(U32.to_nat(v), U32.to_nat(v)), L.u32_is_eq_nat(v, v)) : {_ == True{} : Bool}
  N.is_eq_refl(U32.to_nat(v))

def lt_not_le(+a: Nat, +b: Nat, h: N.lt(a, b)) -> {Nat.is_le(b, a) == False{} : Bool}:
  %BoolProof.not_not(Nat.is_le(b, a)) : {_ == False{} : Bool}
  %Equal.sym(Bool, Bool.not(Nat.is_le(b, a)), Nat.is_lt(a, b), N.not_is_le(b, a)) : {Bool.not(_) == False{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(a, b), True{}, h) : {Bool.not(_) == False{} : Bool}
  {==}

def not_gt(+n: U32, +max: U32, h: N.le(U32.to_nat(n), U32.to_nat(max))) -> {U32.is_gt(n, max) == False{} : Bool}:
  +a = U32.to_nat(n)
  +b = U32.to_nat(max)
  %Equal.sym(Cmp, U32.cmp(n, max), Nat.cmp(a, b), L.u32_cmp_nat(n, max)) : {Cmp.is_gt(_) == False{} : Bool}
  %Equal.sym(Bool, Nat.is_gt(a, b), Nat.is_lt(b, a), N.is_gt_eq_is_lt(a, b)) : {_ == False{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(b, a), Bool.not(Nat.is_le(a, b)), Equal.sym(Bool, Bool.not(Nat.is_le(a, b)), Nat.is_lt(b, a), N.not_is_le(a, b))) : {_ == False{} : Bool}
  %Equal.sym(Bool, Nat.is_le(a, b), True{}, h) : {Bool.not(_) == False{} : Bool}
  {==}

def torn_long(+fuel: Nat, +max: U32, +n: U32, +p: Step.Octets(), +k: Nat, small: N.le(U32.to_nat(n), U32.to_nat(max)),
    cut: N.lt(8n+k, Nat.add(12n, U32.to_nat(n)))) ->
    {Step.scan(fuel, max, W.take(Frame.raw(n, p), 8n+k)) == torn(fuel, W.take(Frame.raw(n, p), 8n+k)) : Step.Step()}:
  +xs = W.take(Frame.raw(n, p), 8n+k)
  +inv = U32.not(n)
  +tail = W.take(W.cat(Wire.octets(J.list.crc(p)), p), k)
  +z = W.len(tail)
  +x = W.field(xs)
  +y = W.field(W.drop(xs, 4n))
  +r = W.len(xs)
  +body = Nat.add(12n, U32.to_nat(n))
  +small_cut = N.lt_of_le_of_lt(r, 8n+k, body, ListProof.length_take_le(&2, U32, Frame.raw(n, p), 8n+k), cut)
  %Equal.sym(Bool, Nat.is_le(1n, r), True{}, N.zero_le(7n+z)) : {Step.any(_, fuel, max, xs) == torn(fuel, xs) : Step.Step()}
  %Equal.sym(Bool, Nat.is_le(8n, r), True{}, N.zero_le(z)) : {Step.start(_, fuel, max, xs) == torn(fuel, xs) : Step.Step()}
  %Equal.sym(U32, x, n, Wire.field_octets(n, W.cat(Wire.octets(inv), tail))) : {Step.head(U32.is_eq(y, U32.not(_)), fuel, max, xs) == torn(fuel, xs) : Step.Step()}
  %Equal.sym(U32, y, inv, Wire.field_octets(inv, tail)) : {Step.head(U32.is_eq(_, inv), fuel, max, xs) == torn(fuel, xs) : Step.Step()}
  %Equal.sym(Bool, U32.is_eq(inv, inv), True{}, eq_refl(inv)) : {Step.head(_, fuel, max, xs) == torn(fuel, xs) : Step.Step()}
  %Equal.sym(U32, x, n, Wire.field_octets(n, W.cat(Wire.octets(inv), tail))) : {Step.size(U32.is_gt(_, max), fuel, xs) == torn(fuel, xs) : Step.Step()}
  %Equal.sym(Bool, U32.is_gt(n, max), False{}, not_gt(n, max, small)) : {Step.size(_, fuel, xs) == torn(fuel, xs) : Step.Step()}
  %Equal.sym(U32, x, n, Wire.field_octets(n, W.cat(Wire.octets(inv), tail))) : {Step.whole(Nat.is_le(Nat.add(12n, U32.to_nat(_)), r), fuel, xs) == torn(fuel, xs) : Step.Step()}
  %Equal.sym(Bool, Nat.is_le(body, r), False{}, lt_not_le(r, body, small_cut)) : {Step.whole(_, fuel, xs) == torn(fuel, xs) : Step.Step()}
  {==}

def torn_raw(k: Nat, +fuel: Nat, +max: U32, +n: U32, +p: Step.Octets(), small: N.le(U32.to_nat(n), U32.to_nat(max)),
    cut: N.lt(1n+k, Nat.add(12n, U32.to_nat(n)))) ->
    {Step.scan(fuel, max, W.take(Frame.raw(n, p), 1n+k)) == torn(fuel, W.take(Frame.raw(n, p), 1n+k)) : Step.Step()}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n+m:
      torn_long(fuel, max, n, p, m, small, cut)

def torn_next(+k: Nat, +fuel: Nat, +max: U32, +n: U32, +p: Step.Octets(), small: N.le(U32.to_nat(n), U32.to_nat(max)),
    cut: N.lt(1n+k, Nat.add(12n, U32.to_nat(n)))) ->
    {J.list.next(max, W.lift(fuel, W.take(Frame.raw(n, p), 1n+k))) == torn(fuel, W.take(Frame.raw(n, p), 1n+k)) : Step.Step()}:
  +xs = W.take(Frame.raw(n, p), 1n+k)
  %Step.scan_step(fuel, max, xs) : {_ == torn(fuel, xs) : Step.Step()}
  torn_raw(k, fuel, max, n, p, small, cut)
