import Base
import ./pure.bend as O
import ./LAWS.bend as Laws
import bend-kit-url@0.4.1.0/url.bend as Url
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/u32.bend as MU32

def false_only(b: Bool) -> Type:
  match b:
    case False{}:
      Unit
    case True{}:
      Empty

def impossible_false(e: {False{} == True{} : Bool}) -> Empty:
  %e : false_only(_)
  Unit{}

def false_elim(-T: Type, e: {False{} == True{} : Bool}) -> T:
  Empty.absurd(T, impossible_false(e))

def and_left(a: Bool, b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      false_elim({False{} == True{} : Bool}, e)

def u32_equal(+a: U32, +b: U32, e: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  MU32.u32_to_nat_inj(a, b, MNat.eq_of_is_eq(U32.to_nat(a), U32.to_nat(b),
    (%MU32.u32_is_eq_to_nat(a, b) :
      {_ == True{} : Bool}
     e)))

def order.head(+a: U32, +b: U32, +s: String, +t: String,
    r: {s == t : String} & {U32.is_eq(a, b) == True{} : Bool}) ->
    {SCon{Chr{a}, s} == SCon{Chr{b}, t} : String} & {Cmp.is_eq(EQ{}) == True{} : Bool}:
  (hs, hc) = r
  ((%u32_equal(a, b, hc) : {SCon{Chr{a}, s} == SCon{Chr{_}, t} : String}
    %hs : {SCon{Chr{a}, s} == SCon{Chr{a}, _} : String}
    {==}), {==})

def order.eq(+a: String, +b: String, c: Cmp,
    h: {Cmp.is_eq(String.order.go(a, b, c)) == True{} : Bool}) ->
    {a == b : String} & {Cmp.is_eq(c) == True{} : Bool}:
  match a b c:
    case SNil{} SNil{} EQ{}:
      ({==}, {==})
    case SNil{} SCon{h2, t2} EQ{}:
      false_elim({SNil{} == SCon{h2, t2} : String} & {True{} == True{} : Bool}, h)
    case SCon{h1, t1} SNil{} EQ{}:
      false_elim({SCon{h1, t1} == SNil{} : String} & {True{} == True{} : Bool}, h)
    case SCon{Chr{+x}, +s} SCon{Chr{+y}, +t} EQ{}:
      order.head(x, y, s, t, order.eq(s, t, U32.cmp(x, y), h))
    case a1 b1 LT{}:
      false_elim({a1 == b1 : String} & {False{} == True{} : Bool}, h)
    case a1 b1 GT{}:
      false_elim({a1 == b1 : String} & {False{} == True{} : Bool}, h)

def state.lift(+got: String, +want: String, r: {got == want : String} & {True{} == True{} : Bool}) ->
    {Some{got} == Some{want} : Maybe<&2, String>}:
  (eq, unused) = r
  %eq : {Some{got} == Some{_} : Maybe<&2, String>}
  {==}

def state.eq(+m: Maybe<&2, String>, +want: String, h: {O.state.matches(m, want) == True{} : Bool}) ->
    {m == Some{want} : Maybe<&2, String>}:
  match m:
    case None{}:
      false_elim({None{} == Some{want} : Maybe<&2, String>}, h)
    case Some{+got}:
      state.lift(got, want, order.eq(got, want, EQ{}, h))

def callback.state.map(+state: String, +m: Maybe<&2, Url.Url>, h: {Laws.callback.want(state, m) == True{} : Bool}) ->
    {Laws.query_state(m) == Some{state} : Maybe<&2, String>}:
  match m:
    case None{}:
      false_elim({None{} == Some{state} : Maybe<&2, String>}, h)
    case Some{Url.Url{p, +q}}:
      +got = O.state.param(q)
      state.eq(got, state, and_left(O.state.matches(got, state),
        Bool.and(String.is_empty(O.param(q, "error")), Bool.not(String.is_empty(O.param(q, "code")))), h))
