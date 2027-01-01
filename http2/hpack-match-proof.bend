import Base
import ./hpack.bend as Hp
import ./hpack-field-proof.bend as Field
import bend-mathlib@0.8.0.0/string.bend as MStr
import bend-mathlib@0.8.0.0/bool.bend as MBool

def name(f: Hp.Field) -> String:
  Hp.Field{n, v, mode} = f
  n

def mode(f: Hp.Field) -> U32:
  Hp.Field{n, v, m} = f
  m

def same.name(exact: Bool, +f: Hp.Field, +n: String, +v: String, yes: {Hp.field.matches(exact, f, n, v) == True{} : Bool}) -> {name(f) == n : String}:
  match exact f:
    case True{} Hp.Field{+fn, +fv, m}:
      MStr.eq_of_eq_true(fn, n, MBool.eq_true_of_and_left(String.eq(fn, n), String.eq(fv, v), yes))
    case False{} Hp.Field{+fn, fv, m}:
      MStr.eq_of_eq_true(fn, n, yes)

def same.field(+f: Hp.Field, +n: String, +v: String, zero: {mode(f) == 0 : U32}, +yes: {Hp.field.matches(True{}, f, n, v) == True{} : Bool}) -> {f == Hp.Field{n, v, 0} : Hp.Field}:
  match f:
    case Hp.Field{+fn, +fv, +m}:
      %Equal.sym(U32, m, 0, zero) : {Hp.Field{fn, fv, _} == Hp.Field{n, v, 0} : Hp.Field}
      Field.exact(fn, fv, n, v, yes)
