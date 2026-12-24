# Generated from json/value-step-proof.bend by python3 scripts/gen-hub-proof.py.
import Base
import ./string-proof.bend as Text
import bend-kit-json@0.7.3.3/json.bend as Json
import ../structure-proof.bend as Tr
import ./list-proof.bend as Wire
import bend-mathlib@0.8.0.0/list.bend as MList
import ../value-step-proof.bend as Shared
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ../scan-proof.bend as Scan
import ../../lemmas/array.bend as AT

def control.app(hex: Bool, +code: U32, +c: U32, +B: List<&2, U32>, +T: List<&2, U32>) -> {Text.emit.control.of(hex, code, c, List.append(&2, U32, B, T)) == List.append(&2, U32, Text.emit.control.of(hex, code, c, B), T) : List<&2, U32>}:
  match hex:
    case True{}:
      {==}
    case False{}:
      {==}

def esc.app(r: Json.Escape, +c: U32, +B: List<&2, U32>, +T: List<&2, U32>) -> {Text.emit.of(r, c, List.append(&2, U32, B, T)) == List.append(&2, U32, Text.emit.of(r, c, B), T) : List<&2, U32>}:
  match r:
    case Json.Quote{}:
      {==}
    case Json.Backslash{}:
      {==}
    case Json.Raw{}:
      {==}
    case Json.Control{}:
      control.app(U32.is_eq(Json.escape.control.code(c), 117), Json.escape.control.code(c), c, B, T)

def body.app(+S: List<&2, U32>, +T: List<&2, U32>) -> {Text.quoted.body(S, T) == List.append(&2, U32, Text.quoted.body(S, Nil{}), T) : List<&2, U32>}:
  match S:
    case Nil{}:
      {==}
    case +c <> +s:
      +B = Text.quoted.body(s, Nil{})
      %Equal.sym(List<&2, U32>, Text.quoted.body(s, T), List.append(&2, U32, B, T), body.app(s, T)) : {Text.emit(c, _) == List.append(&2, U32, Text.emit(c, B), T) : List<&2, U32>}
      esc.app(Json.escape.role(c), c, B, T)

def token.app(+tok: Tr.Token, +T: List<&2, U32>) -> {Wire.emit.token(tok, T) == List.append(&2, U32, Wire.emit.token(tok, Nil{}), T) : List<&2, U32>}:
  match tok:
    case Tr.ScalarOf{Tr.SNull{}}:
      {==}
    case Tr.ScalarOf{Tr.SFlag{True{}}}:
      {==}
    case Tr.ScalarOf{Tr.SFlag{False{}}}:
      {==}
    case Tr.ScalarOf{Tr.SNumber{+s}}:
      %Equal.sym(List<&2, U32>, List.append(&2, U32, s, Nil{}), s, MList.append_nil(&2, U32, s)) : {List.append(&2, U32, s, T) == List.append(&2, U32, _, T) : List<&2, U32>}
      {==}
    case Tr.ScalarOf{Tr.SText{+s}}:
      %body.app(s, T) : {34 <> Text.quoted.body(s, T) == 34 <> _ : List<&2, U32>}
      {==}
    case Tr.BeginArray{}:
      {==}
    case Tr.EndArray{}:
      {==}
    case Tr.BeginObject{}:
      {==}
    case Tr.EndObject{}:
      {==}
    case Tr.Comma{}:
      {==}
    case Tr.Colon{}:
      {==}

def render.app(+ts: List<&2, Tr.Token>, +us: List<&2, Tr.Token>) -> {Wire.render(List.append(&2, Tr.Token, ts, us)) == List.append(&2, U32, Wire.render(ts), Wire.render(us)) : List<&2, U32>}:
  match ts:
    case Nil{}:
      {==}
    case +tok <> +rest:
      +A = Wire.render(rest)
      +B = Wire.render(us)
      +P = Wire.emit.token(tok, Nil{})
      %Equal.sym(List<&2, U32>, Wire.render(List.append(&2, Tr.Token, rest, us)), List.append(&2, U32, A, B), render.app(rest, us)) : {Wire.emit.token(tok, _) == List.append(&2, U32, Wire.emit.token(tok, A), B) : List<&2, U32>}
      %Equal.sym(List<&2, U32>, Wire.emit.token(tok, List.append(&2, U32, A, B)), List.append(&2, U32, P, List.append(&2, U32, A, B)), token.app(tok, List.append(&2, U32, A, B))) : {_ == List.append(&2, U32, Wire.emit.token(tok, A), B) : List<&2, U32>}
      %Equal.sym(List<&2, U32>, Wire.emit.token(tok, A), List.append(&2, U32, P, A), token.app(tok, A)) : {List.append(&2, U32, P, List.append(&2, U32, A, B)) == List.append(&2, U32, _, B) : List<&2, U32>}
      Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, P, A), B), List.append(&2, U32, P, List.append(&2, U32, A, B)), MList.append_assoc(&2, U32, P, A, B))

def frag(+v: Tr.Value, +first: Bool, +tail: List<&2, Tr.Token>) -> {Wire.render(Tr.emit(v, first, tail)) == List.append(&2, U32, Wire.render(Tr.emit(v, first, Nil{})), Wire.render(tail)) : List<&2, U32>}:
  +E = Tr.emit(v, first, Nil{})
  %Equal.sym(List<&2, Tr.Token>, Tr.emit(v, first, tail), List.append(&2, Tr.Token, E, tail), Shared.tokens.app(v, first, tail)) : {Wire.render(_) == List.append(&2, U32, Wire.render(E), Wire.render(tail)) : List<&2, U32>}
  render.app(E, tail)

def quoted.app(+S: List<&2, U32>, +T: List<&2, U32>) -> {Text.quoted(S, T) == List.append(&2, U32, Text.quoted(S, Nil{}), T) : List<&2, U32>}:
  %body.app(S, T) : {34 <> Text.quoted.body(S, T) == 34 <> _ : List<&2, U32>}
  {==}

def grow.emit(+v: Tr.Value, +first: Bool, +tail: List<&2, Tr.Token>) -> MNat.le(Scan.len(Wire.render(tail)), Scan.len(Wire.render(Tr.emit(v, first, tail)))):
  +E = Wire.render(Tr.emit(v, first, Nil{}))
  %Equal.sym(List<&2, U32>, Wire.render(Tr.emit(v, first, tail)), List.append(&2, U32, E, Wire.render(tail)), frag(v, first, tail)) : MNat.le(Scan.len(Wire.render(tail)), Scan.len(_))
  Shared.grow.app(E, Wire.render(tail))

def grow.quoted(+S: List<&2, U32>, +T: List<&2, U32>) -> MNat.le(Scan.len(T), Scan.len(Text.quoted(S, T))):
  %Equal.sym(List<&2, U32>, Text.quoted(S, T), List.append(&2, U32, Text.quoted(S, Nil{}), T), quoted.app(S, T)) : MNat.le(Scan.len(T), Scan.len(_))
  Shared.grow.app(Text.quoted(S, Nil{}), T)

def len.quoted(+S: List<&2, U32>, +T: List<&2, U32>) -> MNat.le(Scan.len(S), Scan.len(Text.quoted(S, T))):
  +B = Scan.len(Text.quoted.body(S, T))
  MNat.le_trans(Scan.len(S), B, 1n+B, MNat.le_trans(Scan.len(S), 1n+Scan.len(S), B, MNat.le_succ(Scan.len(S)), Text.min.body(S, T)), MNat.le_succ(B))

def cur.after(+v: Tr.Value, +first: Bool, +tail: List<&2, Tr.Token>, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32,
  +cur: Scan.Cur(Wire.render(Tr.emit(v, first, tail)), t, n, i), +ej: {Nat.add(Scan.len(Wire.render(tail)), U32.to_nat(j)) == U32.to_nat(n) : Nat}) -> Scan.Cur(Wire.render(tail), t, n, j):
  Scan.cur.drop(Wire.render(Tr.emit(v, first, Nil{})), Wire.render(tail), t, n, i, j, (%frag(v, first, tail) : Scan.Cur(_, t, n, i); cur), ej)

def cur.quoted(+S: List<&2, U32>, +T: List<&2, U32>, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32,
  +cur: Scan.Cur(Text.quoted(S, T), t, n, i), +ej: {Nat.add(Scan.len(T), U32.to_nat(j)) == U32.to_nat(n) : Nat}) -> Scan.Cur(T, t, n, j):
  Scan.cur.drop(Text.quoted(S, Nil{}), T, t, n, i, j, (%quoted.app(S, T) : Scan.Cur(_, t, n, i); cur), ej)

# Positions
# ---------
