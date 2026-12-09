import Base
import ./hpack.bend as Hp
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/bool.bend as MBool
import bend-mathlib@0.8.0.0/string.bend as MStr

def exact.conj(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) ->
    {a == True{} : Bool} & {b == True{} : Bool}:
  match a b:
    case True{} True{}: ({==}, {==})
    case True{} False{}: Empty.absurd({True{} == True{} : Bool} & {False{} == True{} : Bool}, MBool.false_ne_true()(h))
    case False{} True{}: Empty.absurd({False{} == True{} : Bool} & {True{} == True{} : Bool}, MBool.false_ne_true()(h))
    case False{} False{}: Empty.absurd({False{} == True{} : Bool} & {False{} == True{} : Bool}, MBool.false_ne_true()(h))

def exact.words(+n: String, +v: String, +name: String, +value: String,
    eqs: {String.eq(n, name) == True{} : Bool} & {String.eq(v, value) == True{} : Bool}) ->
    {Hp.Field{n, v, 0} == Hp.Field{name, value, 0} : Hp.Field}:
  (en, ev) = eqs
  %MStr.eq_of_eq_true(n, name, en) : {Hp.Field{n, v, 0} == Hp.Field{_, value, 0} : Hp.Field}
  %MStr.eq_of_eq_true(v, value, ev) : {Hp.Field{n, v, 0} == Hp.Field{n, _, 0} : Hp.Field}
  {==}

def exact(+n: String, +v: String, +name: String, +value: String,
    found: {Hp.field.matches(True{}, Hp.Field{n, v, 0}, name, value) == True{} : Bool}) ->
    {Hp.Field{n, v, 0} == Hp.Field{name, value, 0} : Hp.Field}:
  exact.words(n, v, name, value, exact.conj(String.eq(n, name), String.eq(v, value), found))

def indexed_name(+n: String, +v: String, +mode: U32, +name: String, +value: String, -c: Hp.Cursor,
    found: {Hp.field.matches(False{}, Hp.Field{n, v, mode}, name, value) == True{} : Bool}) ->
    {Hp.name.indexed(Some{Hp.Field{n, v, mode}}, c) == Some{(c, name)} : Maybe<&1, Hp.Cursor & String>}:
  %MStr.eq_of_eq_true(n, name, found) :
    {Some{(c, n)} == Some{(c, _)} : Maybe<&1, Hp.Cursor & String>}
  {==}

def finish(insert: Bool, +field: Hp.Field, +state: Hp.State, -enc: Bytes.Bytes, -c: Hp.Cursor) ->
    &next: Hp.State -> {Hp.encode.literal.done(insert, field, state, enc) == Some{(next, enc)} : Maybe<&1, Hp.State & Bytes.Bytes>}
      & {Hp.decode.literal.finish(insert, field, state, c) == Some{Hp.Step{next, c, Some{field}}} : Maybe<&1, Hp.Step>}:
  match insert:
    case True{}: (Hp.table.insert(field, state), ({==}, {==}))
    case False{}: (state, ({==}, {==}))
