import Base
import ./hpack.bend as Hp
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def word(+a: U32, +b: U32, e: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  Lemmas.u32_to_nat_inj(a, b, MNat.eq_of_is_eq(U32.to_nat(a), U32.to_nat(b),
    (%Lemmas.u32_is_eq_nat(a, b) : {_ == True{} : Bool}; e)))

def lt(+s: String, +r: String) -> {String.order.go(s, r, LT{}) == LT{} : Cmp}:
  match s r:
    case SNil{} SNil{}: {==}
    case SNil{} SCon{Chr{a}, b}: {==}
    case SCon{Chr{a}, b} SNil{}: {==}
    case SCon{Chr{a}, b} SCon{Chr{c}, d}: {==}

def gt(+s: String, +r: String) -> {String.order.go(s, r, GT{}) == GT{} : Cmp}:
  match s r:
    case SNil{} SNil{}: {==}
    case SNil{} SCon{Chr{a}, b}: {==}
    case SCon{Chr{a}, b} SNil{}: {==}
    case SCon{Chr{a}, b} SCon{Chr{c}, d}: {==}

def chars(c: Cmp, +a: U32, +b: U32, +s: String, +r: String,
    cmp: {U32.cmp(a, b) == c : Cmp}, yes: {Cmp.is_eq(String.order.go(s, r, c)) == True{} : Bool},
    recurse: {String.eq(s, r) == True{} : Bool} -> {s == r : String}) -> {SCon{Chr{a}, s} == SCon{Chr{b}, r} : String}:
  match c:
    case LT{}:
      Empty.absurd({SCon{Chr{a}, s} == SCon{Chr{b}, r} : String}, MBool.false_ne_true()((%lt(s, r) : {Cmp.is_eq(_) == True{} : Bool}; yes)))
    case GT{}:
      Empty.absurd({SCon{Chr{a}, s} == SCon{Chr{b}, r} : String}, MBool.false_ne_true()((%gt(s, r) : {Cmp.is_eq(_) == True{} : Bool}; yes)))
    case EQ{}:
      %word(a, b, (%Equal.sym(Cmp, U32.cmp(a, b), EQ{}, cmp) : {Cmp.is_eq(_) == True{} : Bool}; {==})) : {SCon{Chr{a}, s} == SCon{Chr{_}, r} : String}
      %recurse(yes) : {SCon{Chr{a}, s} == SCon{Chr{a}, _} : String}
      {==}

def string(+s: String, +r: String, yes: {String.eq(s, r) == True{} : Bool}) -> {s == r : String}:
  match s r:
    case SNil{} SNil{}: {==}
    case SNil{} SCon{Chr{h}, t}:
      Empty.absurd({s == r : String}, MBool.false_ne_true()(yes))
    case SCon{Chr{h}, t} SNil{}:
      Empty.absurd({s == r : String}, MBool.false_ne_true()(yes))
    case SCon{Chr{+a}, +as} SCon{Chr{+b}, +bs}:
      chars(U32.cmp(a, b), a, b, as, bs, {==}, yes, e => string(as, bs, e))

def name(f: Hp.Field) -> String:
  Hp.Field{n, v, mode} = f
  n

def value(f: Hp.Field) -> String:
  Hp.Field{n, v, mode} = f
  v

def mode(f: Hp.Field) -> U32:
  Hp.Field{n, v, m} = f
  m

def same.name(exact: Bool, +f: Hp.Field, +n: String, +v: String, yes: {Hp.field.matches(exact, f, n, v) == True{} : Bool}) -> {name(f) == n : String}:
  match exact f:
    case True{} Hp.Field{+fn, +fv, m}:
      string(fn, n, MBool.eq_true_of_and_left(String.eq(fn, n), String.eq(fv, v), yes))
    case False{} Hp.Field{+fn, fv, m}:
      string(fn, n, yes)

def same.field(+f: Hp.Field, +n: String, +v: String, zero: {mode(f) == 0 : U32}, +yes: {Hp.field.matches(True{}, f, n, v) == True{} : Bool}) -> {f == Hp.Field{n, v, 0} : Hp.Field}:
  match f:
    case Hp.Field{+fn, +fv, +m}:
      %same.name(True{}, f, n, v, yes) : {Hp.Field{fn, fv, m} == Hp.Field{_, v, 0} : Hp.Field}
      %string(fv, v, MBool.eq_true_of_and_right(String.eq(fn, n), String.eq(fv, v), yes)) : {Hp.Field{fn, fv, m} == Hp.Field{fn, _, 0} : Hp.Field}
      %zero : {Hp.Field{fn, fv, m} == Hp.Field{fn, fv, _} : Hp.Field}
      {==}
