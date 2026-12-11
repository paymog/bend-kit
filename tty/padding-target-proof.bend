import Base
import ./tty.bend as Tty
import ./text.bend as T
import ./grapheme-proof.bend as G
import ./padding-proof.bend as P
import ./width-proof.bend as W
import bend-kit-unicode@0.1.0.0/unicode.bend as U
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def amount(need: Bool, split: Bool, +w: U32, +cols: U32) -> Nat:
  match need:
    case False{}: 0n
    case True{}:
      +n = U32.to_nat(U32.sub(cols, w))
      T.pad.adjust(split, n)

def count(+s: String, +cols: U32) -> Nat:
  +w = Tty.width(s)
  amount(U32.is_lt(w, cols), P.space_break(s), w, cols)

def gain_full(+n: Nat) -> {P.gain(n, True{}) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: {==}

def gain_amount(need: Bool, split: Bool, +w: U32, +cols: U32) ->
    {P.gain(amount(need, split, w, cols), split) == U32.to_nat(Bool.pick(U32, need, U32.sub(cols, w), 0)) : Nat}:
  match need split:
    case False{} True{}: {==}
    case False{} False{}: {==}
    case True{} True{}: gain_full(U32.to_nat(U32.sub(cols, w)))
    case True{} False{}: {==}

def at_zero(need: Bool, +cols: U32, e: {U32.is_lt(0, cols) == need : Bool}) ->
    {amount(need, True{}, 0, cols) == U32.to_nat(cols) : Nat}:
  match need:
    case False{}:
      +c = U32.to_nat(cols)
      +ne : {Nat.is_lt(0n, c) == False{} : Bool} = (%L.u32_is_lt_nat(0, cols) : {_ == False{} : Bool}; e)
      Equal.sym(Nat, c, 0n, N.le_zero_eq(c, N.le_of_not_lt(0n, c, ne)))
    case True{}:
      +c = U32.to_nat(cols)
      Equal.trans(Nat, U32.to_nat(U32.sub(cols, 0)), Nat.sub(c, 0n), c,
        L.u32_sub_nat(cols, 0, N.zero_le(c)), N.sub_zero(c))

def width_state(+z: U.Gr) -> {T.pad.width(z) == P.ended(z) : U32}:
  match z:
    case U.Gr{p, ri, ep, i, cur, out}: {==}

def count_state(need: Bool, +w: U32, +cols: U32, +z: U.Gr) ->
    {T.pad.count(need, w, cols, z) == amount(need, P.space_cut(z), w, cols) : Nat}:
  match need:
    case False{}: {==}
    case True{}: {==}

def finish_text(+s: String, +cols: U32, +z: U.Gr) ->
    {T.pad.finish(s, cols, z) == String.append(s, P.blanks(amount(U32.is_lt(P.ended(z), cols), P.space_cut(z), P.ended(z), cols))) : String}:
  +w = P.ended(z)
  +need = U32.is_lt(w, cols)
  %Equal.sym(U32, T.pad.width(z), w, width_state(z)) :
    {String.append(s, P.blanks(T.pad.count(U32.is_lt(_, cols), _, cols, z))) ==
      String.append(s, P.blanks(amount(need, P.space_cut(z), w, cols))) : String}
  Equal.cong(Nat, String, n => String.append(s, P.blanks(n)), T.pad.count(need, w, cols, z), amount(need, P.space_cut(z), w, cols), count_state(need, w, cols, z))

def text(+s: String, +cols: U32) -> {Tty.pad_right(s, cols) == String.append(s, P.blanks(count(s, cols))) : String}:
  match s:
    case SNil{}:
      Equal.cong(Nat, String, P.blanks, U32.to_nat(cols), amount(U32.is_lt(0, cols), True{}, 0, cols),
        Equal.sym(Nat, amount(U32.is_lt(0, cols), True{}, 0, cols), U32.to_nat(cols), at_zero(U32.is_lt(0, cols), cols, {==})))
    case SCon{Chr{+c}, +t}:
      +text0 : String = SCon{Chr{c}, t}
      +z = G.scan(t, G.seed(c))
      %Equal.sym(G.Clusters(), U.graphemes(text0), G.finish(z), G.opened(c, t)) :
        {T.pad.finish(text0, cols, z) == String.append(text0, P.blanks(amount(U32.is_lt(T.width.go(_, 0), cols), P.space_cut(z), T.width.go(_, 0), cols))) : String}
      finish_text(text0, cols, z)

def gap(+w: U32, +cols: U32, +h: N.le(U32.to_nat(w), U32.to_nat(cols))) ->
    {Nat.add(U32.to_nat(w), U32.to_nat(U32.sub(cols, w))) == U32.to_nat(cols) : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.sub(cols, w)), Nat.sub(U32.to_nat(cols), U32.to_nat(w)), L.u32_sub_nat(cols, w, h)) :
    {Nat.add(U32.to_nat(w), _) == U32.to_nat(cols) : Nat}
  N.add_sub_of_le(U32.to_nat(w), U32.to_nat(cols), h)

def add_exact(+w: U32, +d: U32, +out: U32, +e: {Nat.add(U32.to_nat(w), U32.to_nat(d)) == U32.to_nat(out) : Nat}) ->
    {U32.add(w, d) == out : U32}:
  +s = Nat.add(U32.to_nat(w), U32.to_nat(d))
  +bound : N.lt(s, L.pow2(32n)) = (%Equal.sym(Nat, s, U32.to_nat(out), e) : N.lt(_, L.pow2(32n)); L.u32_to_nat_lt(out))
  L.u32_to_nat_inj(U32.add(w, d), out, Equal.trans(Nat, U32.to_nat(U32.add(w, d)), s, U32.to_nat(out), L.u32_add_nat(w, d, bound), e))

def max_pick(+w: U32, +cols: U32) -> {Bool.pick(U32, U32.is_lt(w, cols), cols, w) == U32.max(w, cols) : U32}:
  match w cols:
    case U32{x} U32{y}: {==}

def arithmetic(need: Bool, +w: U32, +cols: U32, e: {U32.is_lt(w, cols) == need : Bool}) ->
    {U32.add(w, U32.from_nat(U32.to_nat(Bool.pick(U32, need, U32.sub(cols, w), 0)))) == Bool.pick(U32, need, cols, w) : U32}:
  match need:
    case False{}: W.add_zero(w)
    case True{}:
      +d = U32.sub(cols, w)
      +h : N.lt(U32.to_nat(w), U32.to_nat(cols)) = (%L.u32_is_lt_nat(w, cols) : {_ == True{} : Bool}; e)
      %Equal.sym(U32, U32.from_nat(U32.to_nat(d)), d, L.u32_from_to_nat(d)) : {U32.add(w, _) == cols : U32}
      add_exact(w, d, cols, gap(w, cols, N.le_of_lt(U32.to_nat(w), U32.to_nat(cols), h)))

def width(+s: String, +cols: U32) -> {Tty.width(Tty.pad_right(s, cols)) == U32.max(Tty.width(s), cols) : U32}:
  +w = Tty.width(s)
  +b = P.space_break(s)
  +need = U32.is_lt(w, cols)
  +n = count(s, cols)
  +k = U32.to_nat(Bool.pick(U32, need, U32.sub(cols, w), 0))
  %Equal.sym(String, Tty.pad_right(s, cols), String.append(s, P.blanks(n)), text(s, cols)) : {Tty.width(_) == U32.max(w, cols) : U32}
  %Equal.sym(U32, Tty.width(String.append(s, P.blanks(n))), U32.add(w, U32.from_nat(P.gain(n, b))), P.append_spaces(s, n)) :
    {_ == U32.max(w, cols) : U32}
  %Equal.sym(Nat, P.gain(n, b), k, gain_amount(need, b, w, cols)) : {U32.add(w, U32.from_nat(_)) == U32.max(w, cols) : U32}
  Equal.trans(U32, U32.add(w, U32.from_nat(k)), Bool.pick(U32, need, cols, w), U32.max(w, cols),
    arithmetic(need, w, cols, {==}), max_pick(w, cols))
