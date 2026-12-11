import Base
import ./multipart.bend as Mp
import bend-mathlib@0.8.0.0/bool.bend as BoolProof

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
