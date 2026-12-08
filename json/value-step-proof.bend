import Base
import ./json.bend as Json
import ./scan-proof.bend as Scan
import ./number-proof.bend as Num
import ./number-scan-proof.bend as NumScan
import ./string-proof.bend as Text
import ./list-proof.bend as Wire
import ./structure-proof.bend as Tr
import ./value-model.bend as Model
import ./parser-proof.bend as Parse
import ../lemmas/array.bend as AT
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/list.bend as MList

# Model encodings split at any token: a value's bytes come before its tail's.
# -------------------------------------------------------------------------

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

def close.app(first: Bool, +o: Tr.Token, +e: Tr.Token, +tail: List<&2, Tr.Token>) -> {Tr.close(first, o, e, tail) == List.append(&2, Tr.Token, Tr.close(first, o, e, Nil{}), tail) : List<&2, Tr.Token>}:
  match first:
    case True{}:
      {==}
    case False{}:
      {==}

# Items after the opening token: an item's tokens, then the rest.
def inner.app(+h: Tr.Value, +E: List<&2, Tr.Token>, +tail: List<&2, Tr.Token>,
  eh: {Tr.emit(h, True{}, List.append(&2, Tr.Token, E, tail)) == List.append(&2, Tr.Token, Tr.emit(h, True{}, Nil{}), List.append(&2, Tr.Token, E, tail)) : List<&2, Tr.Token>},
  eE: {Tr.emit(h, True{}, E) == List.append(&2, Tr.Token, Tr.emit(h, True{}, Nil{}), E) : List<&2, Tr.Token>}) ->
  {Tr.emit(h, True{}, List.append(&2, Tr.Token, E, tail)) == List.append(&2, Tr.Token, Tr.emit(h, True{}, E), tail) : List<&2, Tr.Token>}:
  +H = Tr.emit(h, True{}, Nil{})
  %Equal.sym(List<&2, Tr.Token>, Tr.emit(h, True{}, List.append(&2, Tr.Token, E, tail)), List.append(&2, Tr.Token, H, List.append(&2, Tr.Token, E, tail)), eh) : {_ == List.append(&2, Tr.Token, Tr.emit(h, True{}, E), tail) : List<&2, Tr.Token>}
  %Equal.sym(List<&2, Tr.Token>, Tr.emit(h, True{}, E), List.append(&2, Tr.Token, H, E), eE) : {List.append(&2, Tr.Token, H, List.append(&2, Tr.Token, E, tail)) == List.append(&2, Tr.Token, _, tail) : List<&2, Tr.Token>}
  Equal.sym(List<&2, Tr.Token>, List.append(&2, Tr.Token, List.append(&2, Tr.Token, H, E), tail), List.append(&2, Tr.Token, H, List.append(&2, Tr.Token, E, tail)), MList.append_assoc(&2, Tr.Token, H, E, tail))

def tokens.app(+v: Tr.Value, +first: Bool, +tail: List<&2, Tr.Token>) -> {Tr.emit(v, first, tail) == List.append(&2, Tr.Token, Tr.emit(v, first, Nil{}), tail) : List<&2, Tr.Token>}:
  match v:
    case Tr.Leaf{l}:
      {==}
    case Tr.ArrayOf{Nil{}}:
      close.app(first, Tr.BeginArray{}, Tr.EndArray{}, tail)
    case Tr.ArrayOf{+h <> +t}:
      +E = Tr.emit(Tr.ArrayOf{t}, False{}, Nil{})
      +p = Tr.punct(first, Tr.BeginArray{})
      %Equal.sym(List<&2, Tr.Token>, Tr.emit(Tr.ArrayOf{t}, False{}, tail), List.append(&2, Tr.Token, E, tail), tokens.app(Tr.ArrayOf{t}, False{}, tail)) : {p <> Tr.emit(h, True{}, _) == p <> List.append(&2, Tr.Token, Tr.emit(h, True{}, E), tail) : List<&2, Tr.Token>}
      %Equal.sym(List<&2, Tr.Token>, Tr.emit(h, True{}, List.append(&2, Tr.Token, E, tail)), List.append(&2, Tr.Token, Tr.emit(h, True{}, E), tail), inner.app(h, E, tail, tokens.app(h, True{}, List.append(&2, Tr.Token, E, tail)), tokens.app(h, True{}, E))) : {p <> _ == p <> List.append(&2, Tr.Token, Tr.emit(h, True{}, E), tail) : List<&2, Tr.Token>}
      {==}
    case Tr.ObjectOf{Nil{}}:
      close.app(first, Tr.BeginObject{}, Tr.EndObject{}, tail)
    case Tr.ObjectOf{Tr.Field{+k, +h} <> +t}:
      +E = Tr.emit(Tr.ObjectOf{t}, False{}, Nil{})
      +p = Tr.punct(first, Tr.BeginObject{})
      +key = {Tr.ScalarOf{Tr.SText{k}} : Tr.Token}
      %Equal.sym(List<&2, Tr.Token>, Tr.emit(Tr.ObjectOf{t}, False{}, tail), List.append(&2, Tr.Token, E, tail), tokens.app(Tr.ObjectOf{t}, False{}, tail)) : {p <> key <> Tr.Colon{} <> Tr.emit(h, True{}, _) == p <> key <> Tr.Colon{} <> List.append(&2, Tr.Token, Tr.emit(h, True{}, E), tail) : List<&2, Tr.Token>}
      %Equal.sym(List<&2, Tr.Token>, Tr.emit(h, True{}, List.append(&2, Tr.Token, E, tail)), List.append(&2, Tr.Token, Tr.emit(h, True{}, E), tail), inner.app(h, E, tail, tokens.app(h, True{}, List.append(&2, Tr.Token, E, tail)), tokens.app(h, True{}, E))) : {p <> key <> Tr.Colon{} <> _ == p <> key <> Tr.Colon{} <> List.append(&2, Tr.Token, Tr.emit(h, True{}, E), tail) : List<&2, Tr.Token>}
      {==}

# A value's bytes are a prefix of its encoding, whatever follows.
def frag(+v: Tr.Value, +first: Bool, +tail: List<&2, Tr.Token>) -> {Wire.render(Tr.emit(v, first, tail)) == List.append(&2, U32, Wire.render(Tr.emit(v, first, Nil{})), Wire.render(tail)) : List<&2, U32>}:
  +E = Tr.emit(v, first, Nil{})
  %Equal.sym(List<&2, Tr.Token>, Tr.emit(v, first, tail), List.append(&2, Tr.Token, E, tail), tokens.app(v, first, tail)) : {Wire.render(_) == List.append(&2, U32, Wire.render(E), Wire.render(tail)) : List<&2, U32>}
  render.app(E, tail)

def quoted.app(+S: List<&2, U32>, +T: List<&2, U32>) -> {Text.quoted(S, T) == List.append(&2, U32, Text.quoted(S, Nil{}), T) : List<&2, U32>}:
  %body.app(S, T) : {34 <> Text.quoted.body(S, T) == 34 <> _ : List<&2, U32>}
  {==}

def grow.app(+p: List<&2, U32>, +rest: List<&2, U32>) -> MNat.le(Scan.len(rest), Scan.len(List.append(&2, U32, p, rest))):
  %Equal.sym(Nat, Scan.len(List.append(&2, U32, p, rest)), Nat.add(Scan.len(p), Scan.len(rest)), Scan.len.append(p, rest)) : MNat.le(Scan.len(rest), _)
  MNat.le_add_left(Scan.len(rest), Scan.len(p))

def grow.pre(+p: List<&2, U32>, +rest: List<&2, U32>) -> MNat.le(Scan.len(p), Scan.len(List.append(&2, U32, p, rest))):
  %Equal.sym(Nat, Scan.len(List.append(&2, U32, p, rest)), Nat.add(Scan.len(p), Scan.len(rest)), Scan.len.append(p, rest)) : MNat.le(Scan.len(p), _)
  MNat.le_add_right(Scan.len(p), Scan.len(rest))

def grow.emit(+v: Tr.Value, +first: Bool, +tail: List<&2, Tr.Token>) -> MNat.le(Scan.len(Wire.render(tail)), Scan.len(Wire.render(Tr.emit(v, first, tail)))):
  +E = Wire.render(Tr.emit(v, first, Nil{}))
  %Equal.sym(List<&2, U32>, Wire.render(Tr.emit(v, first, tail)), List.append(&2, U32, E, Wire.render(tail)), frag(v, first, tail)) : MNat.le(Scan.len(Wire.render(tail)), Scan.len(_))
  grow.app(E, Wire.render(tail))

def grow.quoted(+S: List<&2, U32>, +T: List<&2, U32>) -> MNat.le(Scan.len(T), Scan.len(Text.quoted(S, T))):
  %Equal.sym(List<&2, U32>, Text.quoted(S, T), List.append(&2, U32, Text.quoted(S, Nil{}), T), quoted.app(S, T)) : MNat.le(Scan.len(T), Scan.len(_))
  grow.app(Text.quoted(S, Nil{}), T)

def len.quoted(+S: List<&2, U32>, +T: List<&2, U32>) -> MNat.le(Scan.len(S), Scan.len(Text.quoted(S, T))):
  +B = Scan.len(Text.quoted.body(S, T))
  MNat.le_trans(Scan.len(S), B, 1n+B, MNat.le_trans(Scan.len(S), 1n+Scan.len(S), B, MNat.le_succ(Scan.len(S)), Text.min.body(S, T)), MNat.le_succ(B))

def text.len(xs: List<&2, U32>) -> {String.length(Model.byte.text(xs)) == Scan.len(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case c <> t:
      Equal.cong(Nat, Nat, x => 1n+x, String.length(Model.byte.text(t)), Scan.len(t), text.len(t))

# The cursor after a value's bytes reads its tail.
def cur.after(+v: Tr.Value, +first: Bool, +tail: List<&2, Tr.Token>, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32,
  +cur: Scan.Cur(Wire.render(Tr.emit(v, first, tail)), t, n, i), +ej: {Nat.add(Scan.len(Wire.render(tail)), U32.to_nat(j)) == U32.to_nat(n) : Nat}) -> Scan.Cur(Wire.render(tail), t, n, j):
  Scan.cur.drop(Wire.render(Tr.emit(v, first, Nil{})), Wire.render(tail), t, n, i, j, (%frag(v, first, tail) : Scan.Cur(_, t, n, i); cur), ej)

def cur.quoted(+S: List<&2, U32>, +T: List<&2, U32>, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32,
  +cur: Scan.Cur(Text.quoted(S, T), t, n, i), +ej: {Nat.add(Scan.len(T), U32.to_nat(j)) == U32.to_nat(n) : Nat}) -> Scan.Cur(T, t, n, j):
  Scan.cur.drop(Text.quoted(S, Nil{}), T, t, n, i, j, (%quoted.app(S, T) : Scan.Cur(_, t, n, i); cur), ej)

# Positions
# ---------

# The offset whose remaining input is rest.
def pos(+n: U32, +rest: List<&2, U32>) -> U32:
  U32.from_nat(Nat.sub(U32.to_nat(n), Scan.len(rest)))

def pos.ok(+n: U32, +rest: List<&2, U32>, +h: MNat.le(Scan.len(rest), U32.to_nat(n))) -> {Nat.add(Scan.len(rest), U32.to_nat(pos(n, rest))) == U32.to_nat(n) : Nat}:
  +N = U32.to_nat(n)
  +L = Scan.len(rest)
  +fit : MNat.lt(Nat.sub(N, L), Lemmas.pow2(32n)) = MNat.lt_of_le_of_lt(Nat.sub(N, L), N, Lemmas.pow2(32n), MNat.sub_le(N, L), Lemmas.u32_to_nat_lt(n))
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(Nat.sub(N, L))), Nat.sub(N, L), Lemmas.u32_to_from_nat(Nat.sub(N, L), fit)) : {Nat.add(L, _) == N : Nat}
  MNat.add_sub_of_le(L, N, h)

# What remains of the input is at most the input.
def rem.le(+xs: List<&2, U32>, +t: AT.Tree<U32>, +n: U32, +i: U32, +cur: Scan.Cur(xs, t, n, i)) -> MNat.le(Scan.len(xs), U32.to_nat(n)):
  MNat.le_of_add_eq(Scan.len(xs), U32.to_nat(i), U32.to_nat(n), Scan.cur.len(xs, t, n, i, cur))

# Offsets grow as the remaining input shrinks.
def pos.mono(+i: U32, +j: U32, +n: U32, +X: Nat, +Y: Nat, +ei: {Nat.add(X, U32.to_nat(i)) == U32.to_nat(n) : Nat}, +ej: {Nat.add(Y, U32.to_nat(j)) == U32.to_nat(n) : Nat}, +h: MNat.le(Y, X)) -> MNat.le(U32.to_nat(i), U32.to_nat(j)):
  +I = U32.to_nat(i)
  +J = U32.to_nat(j)
  +b : MNat.le(Nat.add(Y, I), Nat.add(Y, J)) = (
    %Equal.sym(Nat, Nat.add(Y, J), U32.to_nat(n), ej) : MNat.le(Nat.add(Y, I), _)
    %ei : MNat.le(Nat.add(Y, I), _)
    MNat.add_le_add_right(Y, X, I, h))
  Equal.trans(Bool, Nat.is_le(I, J), Nat.is_le(Nat.add(Y, I), Nat.add(Y, J)), True{}, MNat.add_le_add_iff_left(Y, I, J), b)

# The next offset is one past i, for a byte at i.
def next.nat(+c: U32, +xs: List<&2, U32>, +t: AT.Tree<U32>, +n: U32, +i: U32, +cur: Scan.Cur(c <> xs, t, n, i)) -> {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}:
  Packed.add_one_nat(i, Scan.next.fits(i, n, Scan.len(xs), Scan.cur.len(c <> xs, t, n, i, cur)))

# Depth
# -----

def depth.lt(+d: U32, +c: U32, +xs: List<&2, U32>, +t: AT.Tree<U32>, +n: U32, +i: U32, +cur: Scan.Cur(c <> xs, t, n, i), +inv: MNat.le(U32.to_nat(d), U32.to_nat(i))) -> {U32.is_lt(d, n) == True{} : Bool}:
  +lt : MNat.lt(U32.to_nat(d), U32.to_nat(n)) = MNat.lt_of_le_of_lt(U32.to_nat(d), U32.to_nat(i), U32.to_nat(n), inv, Scan.lt.of.end(i, n, Scan.len(xs), Scan.cur.len(c <> xs, t, n, i, cur)))
  Equal.trans(Bool, U32.is_lt(d, n), Nat.is_lt(U32.to_nat(d), U32.to_nat(n)), True{}, Lemmas.u32_is_lt_nat(d, n), lt)

def depth.inc(+d: U32, +X: Nat, +h: MNat.le(1n+U32.to_nat(d), X), +fits: MNat.lt(X, Lemmas.pow2(32n))) -> {U32.to_nat(U32.add(d, 1)) == 1n+U32.to_nat(d) : Nat}:
  Packed.add_one_nat(d, MNat.lt_of_le_of_lt(1n+U32.to_nat(d), X, Lemmas.pow2(32n), h, fits))

def depth.down(+d: U32, +h: {U32.to_nat(U32.add(d, 1)) == 1n+U32.to_nat(d) : Nat}) -> {U32.sub(U32.add(d, 1), 1) == d : U32}:
  +D = U32.to_nat(d)
  +le1 : MNat.le(U32.to_nat(1), U32.to_nat(U32.add(d, 1))) = (%Equal.sym(Nat, U32.to_nat(U32.add(d, 1)), 1n+D, h) : MNat.le(1n, _); MNat.zero_le(D))
  Lemmas.u32_to_nat_inj(U32.sub(U32.add(d, 1), 1), d, (
    %Equal.sym(Nat, U32.to_nat(U32.sub(U32.add(d, 1), 1)), Nat.sub(U32.to_nat(U32.add(d, 1)), U32.to_nat(1)), Lemmas.u32_sub_nat(U32.add(d, 1), 1, le1)) : {_ == D : Nat}
    %Equal.sym(Nat, U32.to_nat(U32.add(d, 1)), 1n+D, h) : {Nat.sub(_, 1n) == D : Nat}
    MNat.sub_zero(D)))
