import Base
import ./tty.bend as Tty
import ./padding-proof.bend as P
import ./width-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def fill_count(+w: U32, +cols: U32) -> Nat:
  U32.to_nat(Bool.pick(U32, U32.is_lt(w, cols), U32.sub(cols, w), 0))

def wanted(need: Bool, split: Bool, w: U32, +cols: U32) -> U32:
  match need split:
    case False{} _: w
    case True{} True{}: cols
    case True{} False{}: U32.from_nat(Nat.sub(U32.to_nat(cols), 1n))

def target(+s: String, +cols: U32) -> U32:
  +w = Tty.width(s)
  wanted(U32.is_lt(w, cols), P.space_break(s), w, cols)

def gain_full(+n: Nat) -> {P.gain(n, True{}) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: {==}

def gain_missing(+n: Nat) -> {P.gain(n, False{}) == Nat.sub(n, 1n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: Equal.sym(Nat, Nat.sub(p, 0n), p, N.sub_zero(p))

def sum_pred(+d: Nat, +a: Nat, +c: Nat, e: {Nat.add(a, d) == c : Nat}, h: N.lt(a, c)) ->
    {Nat.add(a, Nat.sub(d, 1n)) == Nat.sub(c, 1n) : Nat}:
  match d:
    case 0n:
      Empty.absurd({Nat.add(a, 0n) == Nat.sub(c, 1n) : Nat},
        N.lt_irrefl(a)((%Equal.trans(Nat, c, Nat.add(a, 0n), a, Equal.sym(Nat, Nat.add(a, 0n), c, e), N.add_zero(a)) : N.lt(a, _); h)))
    case 1n+ +p:
      %e : {Nat.add(a, Nat.sub(p, 0n)) == Nat.sub(_, 1n) : Nat}
      %Equal.sym(Nat, Nat.add(a, 1n+p), 1n+Nat.add(a, p), N.add_succ(a, p)) : {Nat.add(a, Nat.sub(p, 0n)) == Nat.sub(_, 1n) : Nat}
      %Equal.sym(Nat, Nat.sub(p, 0n), p, N.sub_zero(p)) : {Nat.add(a, _) == Nat.sub(Nat.add(a, p), 0n) : Nat}
      Equal.sym(Nat, Nat.sub(Nat.add(a, p), 0n), Nat.add(a, p), N.sub_zero(Nat.add(a, p)))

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

def pad_full(+w: U32, +cols: U32, n: N.lt(U32.to_nat(w), U32.to_nat(cols))) ->
    {U32.add(w, U32.from_nat(P.gain(U32.to_nat(U32.sub(cols, w)), True{}))) == cols : U32}:
  +d = U32.sub(cols, w)
  %Equal.sym(Nat, P.gain(U32.to_nat(d), True{}), U32.to_nat(d), gain_full(U32.to_nat(d))) : {U32.add(w, U32.from_nat(_)) == cols : U32}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(d)), d, L.u32_from_to_nat(d)) : {U32.add(w, _) == cols : U32}
  add_exact(w, d, cols, gap(w, cols, N.le_of_lt(U32.to_nat(w), U32.to_nat(cols), n)))

def pred_bound(+d: U32) -> N.lt(Nat.sub(U32.to_nat(d), 1n), L.pow2(32n)):
  +n = U32.to_nat(d)
  N.lt_of_le_of_lt(Nat.sub(n, 1n), n, L.pow2(32n), N.sub_le(n, 1n), L.u32_to_nat_lt(d))

def pad_short(+w: U32, +cols: U32, +h: N.lt(U32.to_nat(w), U32.to_nat(cols))) ->
    {U32.add(w, U32.from_nat(P.gain(U32.to_nat(U32.sub(cols, w)), False{}))) == U32.from_nat(Nat.sub(U32.to_nat(cols), 1n)) : U32}:
  +d = U32.sub(cols, w)
  +p = Nat.sub(U32.to_nat(d), 1n)
  +m = Nat.sub(U32.to_nat(cols), 1n)
  +sum : {Nat.add(U32.to_nat(w), p) == m : Nat} = sum_pred(U32.to_nat(d), U32.to_nat(w), U32.to_nat(cols), gap(w, cols, N.le_of_lt(U32.to_nat(w), U32.to_nat(cols), h)), h)
  +matchd = L.u32_to_from_nat(p, pred_bound(d))
  +matchc = L.u32_to_from_nat(m, pred_bound(cols))
  +e : {Nat.add(U32.to_nat(w), U32.to_nat(U32.from_nat(p))) == U32.to_nat(U32.from_nat(m)) : Nat} = (
    %Equal.sym(Nat, U32.to_nat(U32.from_nat(p)), p, matchd) : {Nat.add(U32.to_nat(w), _) == U32.to_nat(U32.from_nat(m)) : Nat}
    %Equal.sym(Nat, U32.to_nat(U32.from_nat(m)), m, matchc) : {Nat.add(U32.to_nat(w), p) == _ : Nat}
    sum)
  %Equal.sym(Nat, P.gain(U32.to_nat(d), False{}), p, gain_missing(U32.to_nat(d))) : {U32.add(w, U32.from_nat(_)) == U32.from_nat(m) : U32}
  add_exact(w, U32.from_nat(p), U32.from_nat(m), e)

def arithmetic(need: Bool, split: Bool, +w: U32, +cols: U32, e: {U32.is_lt(w, cols) == need : Bool}) ->
    {U32.add(w, U32.from_nat(P.gain(U32.to_nat(Bool.pick(U32, need, U32.sub(cols, w), 0)), split))) == wanted(need, split, w, cols) : U32}:
  match need split:
    case False{} True{}: W.add_zero(w)
    case False{} False{}: W.add_zero(w)
    case True{} True{}:
      pad_full(w, cols, (%L.u32_is_lt_nat(w, cols) : {_ == True{} : Bool}; e))
    case True{} False{}:
      pad_short(w, cols, (%L.u32_is_lt_nat(w, cols) : {_ == True{} : Bool}; e))

def width(+s: String, +cols: U32) -> {Tty.width(Tty.pad_right(s, cols)) == target(s, cols) : U32}:
  +w = Tty.width(s)
  +b = P.space_break(s)
  +n = fill_count(w, cols)
  %Equal.sym(U32, Tty.width(String.append(s, P.blanks(n))), U32.add(w, U32.from_nat(P.gain(n, b))), P.append_spaces(s, n)) :
    {_ == target(s, cols) : U32}
  arithmetic(U32.is_lt(w, cols), b, w, cols, {==})

def wanted_full(need: Bool, w: U32, cols: U32) ->
    {wanted(need, True{}, w, cols) == Bool.pick(U32, need, cols, w) : U32}:
  match need:
    case True{}: {==}
    case False{}: {==}

def max_pick(+w: U32, +cols: U32) -> {Bool.pick(U32, U32.is_lt(w, cols), cols, w) == U32.max(w, cols) : U32}:
  match w cols:
    case U32{x} U32{y}: {==}

def width_at_break(+s: String, +cols: U32, e: {P.space_break(s) == True{} : Bool}) ->
    {Tty.width(Tty.pad_right(s, cols)) == U32.max(Tty.width(s), cols) : U32}:
  +w = Tty.width(s)
  +need = U32.is_lt(w, cols)
  %Equal.sym(U32, Tty.width(Tty.pad_right(s, cols)), target(s, cols), width(s, cols)) : {_ == U32.max(w, cols) : U32}
  %Equal.sym(Bool, P.space_break(s), True{}, e) : {wanted(need, _, w, cols) == U32.max(w, cols) : U32}
  Equal.trans(U32, wanted(need, True{}, w, cols), Bool.pick(U32, need, cols, w), U32.max(w, cols),
    wanted_full(need, w, cols), max_pick(w, cols))
