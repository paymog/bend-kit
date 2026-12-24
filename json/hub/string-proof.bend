# Generated from json/string-proof.bend by python3 scripts/gen-hub-proof.py.
import Base
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ../string-proof.bend as Shared

def emit.control.of(hex: Bool, code: U32, +c: U32, tail: List<&2, U32>) -> List<&2, U32>:
  match hex:
    case False{}:
      92 <> code <> tail
    case True{}:
      92 <> 117 <> 48 <> 48 <> Json.w.hex(U32.shrn(c, 4n)) <> Json.w.hex(U32.and(c, 15)) <> tail

def emit.control(+c: U32, tail: List<&2, U32>) -> List<&2, U32>:
  +code = Json.escape.control.code(c)
  emit.control.of(U32.is_eq(code, 117), code, c, tail)

def emit.of(r: Json.Escape, c: U32, tail: List<&2, U32>) -> List<&2, U32>:
  match r:
    case Json.Quote{}:
      92 <> 34 <> tail
    case Json.Backslash{}:
      92 <> 92 <> tail
    case Json.Control{}:
      emit.control(c, tail)
    case Json.Raw{}:
      c <> tail

def emit(+c: U32, tail: List<&2, U32>) -> List<&2, U32>:
  emit.of(Json.escape.role(c), c, tail)

def quoted.body(xs: List<&2, U32>, tail: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      34 <> tail
    case c <> t:
      emit(c, quoted.body(t, tail))

def quoted(xs: List<&2, U32>, tail: List<&2, U32>) -> List<&2, U32>:
  34 <> quoted.body(xs, tail)

def min.control(hex: Bool, code: U32, c: U32, +t: List<&2, U32>) -> MNat.le(1n+Shared.len(t), Shared.len(emit.control.of(hex, code, c, t))):
  match hex:
    case True{}:
      MNat.le_add_left(1n+Shared.len(t), 5n)
    case False{}:
      MNat.le_add_left(1n+Shared.len(t), 1n)

def min.emit(r: Json.Escape, +c: U32, +t: List<&2, U32>) -> MNat.le(1n+Shared.len(t), Shared.len(emit.of(r, c, t))):
  match r:
    case Json.Quote{}:
      MNat.le_add_left(1n+Shared.len(t), 1n)
    case Json.Backslash{}:
      MNat.le_add_left(1n+Shared.len(t), 1n)
    case Json.Control{}:
      min.control(U32.is_eq(Json.escape.control.code(c), 117), Json.escape.control.code(c), c, t)
    case Json.Raw{}:
      MNat.le_refl(1n+Shared.len(t))

def min.body(+xs: List<&2, U32>, +rest: List<&2, U32>) -> MNat.le(1n+Shared.len(xs), Shared.len(quoted.body(xs, rest))):
  match xs:
    case Nil{}:
      MNat.zero_le(Shared.len(rest))
    case +c <> +t:
      +out = quoted.body(t, rest)
      MNat.le_trans(2n+Shared.len(t), 1n+Shared.len(out), Shared.len(emit(c, out)), min.body(t, rest), min.emit(Json.escape.role(c), c, out))
