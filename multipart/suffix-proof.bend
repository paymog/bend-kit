import Base
import ./multipart.bend as Mp
import bend-mathlib@0.8.0.0/bool.bend as BoolProof
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ../bytes/canonical-model.bend as Model
import ../bytes/slice-proof.bend as Slice
import ../bytes/append-proof.bend as Packed
import ../bytes/lane-proof.bend as Lane
import ../bytes/copy-model.bend as Copy
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def Decided(+k: U32) -> Data:
  {U32.is_eq(k, 2) == False{} : Bool}

def impossible(-A: Type, h: Decided(2)) -> A:
  Empty.absurd(A, BoolProof.true_ne_false()(h))

def dash(s: String, +more: String, h: Decided(Mp.suffix.dash(s))) ->
    {Mp.suffix.dash(s ++ more) == Mp.suffix.dash(s) : U32}:
  match s:
    case SNil{}: impossible({Mp.suffix.dash(more) == 2 : U32}, h)
    case SCon{Chr{c}, tail}: {==}

def lf(s: String, +more: String, h: Decided(Mp.suffix.lf(s))) ->
    {Mp.suffix.lf(s ++ more) == Mp.suffix.lf(s) : U32}:
  match s:
    case SNil{}: impossible({Mp.suffix.lf(more) == 2 : U32}, h)
    case SCon{Chr{c}, tail}: {==}

def choose(dash: Bool, ws: Bool, cr: Bool, +s: String) -> U32:
  Bool.pick(U32, dash, Mp.suffix.dash(s), Bool.pick(U32, ws, Mp.suffix(s, False{}), Bool.pick(U32, cr, Mp.suffix.lf(s), 1)))

def choose_stable(d: Bool, w: Bool, c: Bool, +s: String, +more: String, h: Decided(choose(d, w, c, s)),
    rec: Decided(Mp.suffix(s, False{})) -> {Mp.suffix(s ++ more, False{}) == Mp.suffix(s, False{}) : U32}) ->
    {choose(d, w, c, s ++ more) == choose(d, w, c, s) : U32}:
  match d w c:
    case True{} _ _: dash(s, more, h)
    case False{} True{} _: rec(h)
    case False{} False{} True{}: lf(s, more, h)
    case False{} False{} False{}: {==}

# The suffix scanner asks for more bytes only while its current prefix can
# still become CRLF (after padding) or a closing double dash.
def decisive(s: String, +more: String, +first: Bool, h: Decided(Mp.suffix(s, first))) ->
    {Mp.suffix(s ++ more, first) == Mp.suffix(s, first) : U32}:
  match s:
    case SNil{}: impossible({Mp.suffix(more, first) == 2 : U32}, h)
    case SCon{Chr{+c}, +t}:
      +d = Bool.and(first, U32.is_eq(c, 45))
      +w = Bool.or(U32.is_eq(c, 32), U32.is_eq(c, 9))
      +r = U32.is_eq(c, 13)
      choose_stable(d, w, r, t, more, h, h2 => decisive(t, more, False{}, h2))

def window_of_decided(+s: String, h: Decided(Mp.suffix(s, True{}))) -> {Mp.suffix.win(s) == Mp.suffix(s, True{}) : U32}:
  +k = Mp.suffix(s, True{})
  %Equal.sym(Bool, U32.is_eq(k, 2), False{}, h) :
    {Bool.pick(U32, Bool.and(_, U32.is_eq(B.count(s, 0), 64)), 1, k) == k : U32}
  {==}

def take_more(+k: Nat, +s: String, +more: String, fits: N.le(String.length(s), k)) ->
    {String.take(s ++ more, k) == s ++ String.take(more, Nat.sub(k, String.length(s))) : String}:
  +left = Model.take_s(k, s)
  +remaining = Nat.sub(k, String.length(s))
  %Equal.sym(String, String.take(s ++ more, k), Model.take_s(k, s ++ more), Slice.take_bridge(s ++ more, k)) :
    {_ == s ++ String.take(more, remaining) : String}
  %Equal.sym(String, Model.take_s(k, s ++ more), left ++ Model.take_s(remaining, more), Model.take_append(k, s, more)) :
    {_ == s ++ String.take(more, remaining) : String}
  %Equal.sym(String, left, s, Model.take_past(k, s, fits)) :
    {_ ++ Model.take_s(remaining, more) == s ++ String.take(more, remaining) : String}
  %Slice.take_bridge(more, remaining) : {s ++ _ == s ++ String.take(more, remaining) : String}
  {==}

def window_ext(+s: String, +more: String, fits: N.le(String.length(s), 64n), +known: Decided(Mp.suffix(s, True{}))) ->
    {Mp.suffix.win(String.take(s ++ more, 64n)) == Mp.suffix.win(s) : U32}:
  +tail = String.take(more, Nat.sub(64n, String.length(s)))
  +e = decisive(s, tail, True{}, known)
  +keep : Decided(Mp.suffix(s ++ tail, True{})) =
    (%Equal.sym(U32, Mp.suffix(s ++ tail, True{}), Mp.suffix(s, True{}), e) : Decided(_); known)
  %Equal.sym(String, String.take(s ++ more, 64n), s ++ tail, take_more(64n, s, more, fits)) : {Mp.suffix.win(_) == Mp.suffix.win(s) : U32}
  %Equal.sym(U32, Mp.suffix.win(s ++ tail), Mp.suffix(s ++ tail, True{}), window_of_decided(s ++ tail, keep)) : {_ == Mp.suffix.win(s) : U32}
  %Equal.sym(U32, Mp.suffix.win(s), Mp.suffix(s, True{}), window_of_decided(s, known)) : {Mp.suffix(s ++ tail, True{}) == _ : U32}
  e

def clipped(+k: Nat, +s: String, +more: String, fits: N.le(k, String.length(s))) ->
    {String.take(s ++ more, k) == String.take(s, k) : String}:
  +end = Nat.sub(k, String.length(s))
  %Equal.sym(String, String.take(s ++ more, k), Model.take_s(k, s ++ more), Slice.take_bridge(s ++ more, k)) : {_ == String.take(s, k) : String}
  %Equal.sym(String, String.take(s, k), Model.take_s(k, s), Slice.take_bridge(s, k)) : {Model.take_s(k, s ++ more) == _ : String}
  %Equal.sym(String, Model.take_s(k, s ++ more), Model.take_s(k, s) ++ Model.take_s(end, more), Model.take_append(k, s, more)) :
    {_ == Model.take_s(k, s) : String}
  %Equal.sym(Nat, end, 0n, N.sub_eq_zero_of_le(k, String.length(s), fits)) :
    {Model.take_s(k, s) ++ Model.take_s(_, more) == Model.take_s(k, s) : String}
  Packed.append_nil(Model.take_s(k, s))

def dropped(+k: Nat, +s: String, +more: String, fits: N.le(k, String.length(s))) ->
    {String.drop(s ++ more, k) == String.drop(s, k) ++ more : String}:
  +end = Nat.sub(k, String.length(s))
  %Equal.sym(String, String.drop(s ++ more, k), Lane.drop_s(k, s ++ more), Slice.drop_bridge(s ++ more, k)) : {_ == String.drop(s, k) ++ more : String}
  %Equal.sym(String, String.drop(s, k), Lane.drop_s(k, s), Slice.drop_bridge(s, k)) : {Lane.drop_s(k, s ++ more) == _ ++ more : String}
  %Equal.sym(String, Lane.drop_s(k, s ++ more), Lane.drop_s(k, s) ++ Lane.drop_s(end, more), Model.drop_append(k, s, more)) :
    {_ == Lane.drop_s(k, s) ++ more : String}
  %Equal.sym(Nat, end, 0n, N.sub_eq_zero_of_le(k, String.length(s), fits)) :
    {Lane.drop_s(k, s) ++ Lane.drop_s(_, more) == Lane.drop_s(k, s) ++ more : String}
  {==}

def full_window(+s: String, +more: String, full: N.le(64n, String.length(s))) ->
    {Mp.suffix.win(String.take(s ++ more, 64n)) == Mp.suffix.win(String.take(s, 64n)) : U32}:
  %Equal.sym(String, String.take(s ++ more, 64n), String.take(s, 64n), clipped(64n, s, more, full)) :
    {Mp.suffix.win(_) == Mp.suffix.win(String.take(s, 64n)) : U32}
  {==}

def stable_span(+s: String, +more: String, +start: Nat, +width: Nat, +fit: N.le(Nat.add(start, width), String.length(s))) ->
    {String.take(String.drop(s ++ more, start), width) == String.take(String.drop(s, start), width) : String}:
  +n = String.length(s)
  +pre = String.drop(s, start)
  +start_fit = N.le_trans(start, Nat.add(start, width), n, N.le_add_right(start, width), fit)
  +inside : N.le(width, String.length(pre)) =
    %Equal.sym(String, pre, Lane.drop_s(start, s), Slice.drop_bridge(s, start)) : N.le(width, String.length(_))
    %Equal.sym(Nat, String.length(Lane.drop_s(start, s)), Nat.sub(n, start), Model.length_drop(start, s)) : N.le(width, _)
    Copy.le_sub_of_add_le(start, width, n, fit)
  %Equal.sym(String, String.drop(s ++ more, start), pre ++ more, dropped(start, s, more, start_fit)) :
    {String.take(_, width) == String.take(pre, width) : String}
  clipped(width, pre, more, inside)

def lt_ne_flag(flag: Bool, +x: Nat, +y: Nat, h: N.lt(x, y), e: {Nat.is_eq(x, y) == flag : Bool}) -> {flag == False{} : Bool}:
  match flag:
    case False{}: {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, N.lt_irrefl(y)(
        %N.eq_of_is_eq(x, y, e) : N.lt(_, y)
        h))

def and_false(flag: Bool) -> {Bool.and(flag, False{}) == False{} : Bool}:
  match flag:
    case True{}: {==}
    case False{}: {==}

def short_window(+s: String, +len: {U32.to_nat(B.count(s, 0)) == String.length(s) : Nat}, small: N.lt(String.length(s), 64n)) ->
    {Mp.suffix.win(s) == Mp.suffix(s, True{}) : U32}:
  +count = B.count(s, 0)
  +k = Mp.suffix(s, True{})
  +ne : {U32.is_eq(count, 64) == False{} : Bool} = (
    %Equal.sym(Bool, U32.is_eq(count, 64), Nat.is_eq(U32.to_nat(count), 64n), L.u32_is_eq_nat(count, 64)) : {_ == False{} : Bool}
    %Equal.sym(Nat, U32.to_nat(count), String.length(s), len) : {Nat.is_eq(_, 64n) == False{} : Bool}
    lt_ne_flag(Nat.is_eq(String.length(s), 64n), String.length(s), 64n, small, {==}))
  %Equal.sym(Bool, U32.is_eq(count, 64), False{}, ne) : {Bool.pick(U32, Bool.and(U32.is_eq(k, 2), _), 1, k) == k : U32}
  %Equal.sym(Bool, Bool.and(U32.is_eq(k, 2), False{}), False{}, and_false(U32.is_eq(k, 2))) : {Bool.pick(U32, _, 1, k) == k : U32}
  {==}

def short_ext(+s: String, +more: String, +small: N.lt(String.length(s), 64n),
    len: {U32.to_nat(B.count(s, 0)) == String.length(s) : Nat}, decided: Decided(Mp.suffix.win(String.take(s, 64n)))) ->
    {Mp.suffix.win(String.take(s ++ more, 64n)) == Mp.suffix.win(String.take(s, 64n)) : U32}:
  +fit = N.le_of_lt(String.length(s), 64n, small)
  +take : {String.take(s, 64n) == s : String} = Equal.trans(String, String.take(s, 64n), Model.take_s(64n, s), s, Slice.take_bridge(s, 64n), Model.take_past(64n, s, fit))
  +e = short_window(s, len, small)
  known : Decided(Mp.suffix(s, True{})) = (
    %e : Decided(_)
    %Equal.sym(String, s, String.take(s, 64n), Equal.sym(String, String.take(s, 64n), s, take)) : Decided(Mp.suffix.win(_))
    decided)
  %Equal.sym(String, String.take(s, 64n), s, take) : {Mp.suffix.win(String.take(s ++ more, 64n)) == Mp.suffix.win(_) : U32}
  window_ext(s, more, fit, known)

def clipped_ext(short: Bool, +s: String, +more: String,
    check: {Nat.is_lt(String.length(s), 64n) == short : Bool}, len: {U32.to_nat(B.count(s, 0)) == String.length(s) : Nat},
    decided: Decided(Mp.suffix.win(String.take(s, 64n)))) ->
    {Mp.suffix.win(String.take(s ++ more, 64n)) == Mp.suffix.win(String.take(s, 64n)) : U32}:
  match short:
    case True{}: short_ext(s, more, check, len, decided)
    case False{}: full_window(s, more, N.le_of_not_lt(String.length(s), 64n, check))
