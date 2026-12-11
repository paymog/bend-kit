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
