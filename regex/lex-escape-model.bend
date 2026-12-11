import Base
import ./regex.bend as R

def Name() -> Data:
  +Sigma<String, _ => String>

# The category spelling ends at the first closing brace.
def braced(s: String, close: Bool, acc: String) -> Maybe<&2, Name()>:
  match s close:
    case SNil{} _:
      None{}
    case SCon{_, t} True{}:
      Some{(String.reverse(acc), t)}
    case SCon{c, +t} False{}:
      braced(t, R.head.is(125, t), SCon{c, acc})

def property.name(brace: Bool, c: Char, +t: String) -> Maybe<&2, Name()>:
  match brace:
    case True{}:
      braced(t, R.head.is(125, t), SNil{})
    case False{}:
      Some{(SCon{c, SNil{}}, t)}

def category(ok: Bool, neg: Bool, name: String, t: String) -> R.Esc:
  match ok:
    case False{}:
      R.EBad{}
    case True{}:
      R.EItems{[R.Prop{neg, name}], t}

def property(found: Maybe<&2, Name()>, neg: Bool) -> R.Esc:
  match found:
    case None{}:
      R.EBad{}
    case Some{(+name, t)}:
      category(List.contains(~String, ~String.eq, R.cats(), name), neg, name, t)

def prop(neg: Bool, s: String) -> R.Esc:
  match s:
    case SNil{}:
      R.EBad{}
    case SCon{Chr{+c}, t}:
      property(property.name(U32.is_eq(123, c), Chr{c}, t), neg)

def literal(allowed: Bool, c: U32, t: String) -> R.Esc:
  match allowed:
    case True{}:
      R.EPoint{c, t}
    case False{}:
      R.EBad{}

# The one-character alphabet and character sets are shared specification data.
# Bracing, suffix consumption, and error recognition do not call the lexer.
def decode(code: R.EscapeCode, +fold: Bool, +c: U32, t: String) -> R.Esc:
  match code:
    case R.Edigit{False{}}:
      R.EItems{R.perl.d(), t}
    case R.Edigit{True{}}:
      R.EItems{R.perl.D(), t}
    case R.Eword{False{}}:
      R.EItems{R.perl.w.f(fold), t}
    case R.Eword{True{}}:
      R.EItems{R.perl.W.f(fold), t}
    case R.Espace{False{}}:
      R.EItems{R.perl.s(), t}
    case R.Espace{True{}}:
      R.EItems{R.perl.S(), t}
    case R.Eproperty{neg}:
      R.prop.fold(fold, prop(neg, t))
    case R.Eboundary{k}:
      R.EAssert{k, t}
    case R.Econtrol{x}:
      R.EPoint{x, t}
    case R.Eother{}:
      literal(Bool.not(R.is_alnum(c)), c, t)

def escape(fold: Bool, s: String) -> R.Esc:
  match s:
    case SNil{}:
      R.EBad{}
    case SCon{Chr{+c}, t}:
      decode(R.esc.code(c), fold, c, t)

def category.agrees(ok: Bool, neg: Bool, name: String, t: String) ->
    {R.prop.if(ok, neg, name, t) == category(ok, neg, name, t) : R.Esc}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def short.agrees(+neg: Bool, +name: String, +t: String) -> {R.prop.ok(neg, name, t) == property(Some{(name, t)}, neg) : R.Esc}:
  category.agrees(List.contains(~String, ~String.eq, R.cats(), name), neg, name, t)

def brace.agrees(s: String, close: Bool, +neg: Bool, +acc: String) ->
    {R.prop.name.go(s, close, neg, acc) == property(braced(s, close, acc), neg) : R.Esc}:
  match s close:
    case SNil{} _:
      {==}
    case SCon{_, t} True{}:
      short.agrees(neg, String.reverse(acc), t)
    case SCon{c, +t} False{}:
      brace.agrees(t, R.head.is(125, t), neg, SCon{c, acc})

def form.agrees(form: Bool, +neg: Bool, +c: Char, +t: String) -> {R.prop.form(form, neg, c, t) == property(property.name(form, c, t), neg) : R.Esc}:
  match form:
    case True{}:
      brace.agrees(t, R.head.is(125, t), neg, SNil{})
    case False{}:
      short.agrees(neg, SCon{c, SNil{}}, t)

def prop.agrees(s: String, +neg: Bool) -> {R.prop(neg, s) == prop(neg, s) : R.Esc}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, t}:
      form.agrees(U32.is_eq(123, c), neg, Chr{c}, t)

def other.agrees(alnum: Bool, c: U32, t: String) -> {R.esc.other(alnum, c, t) == literal(Bool.not(alnum), c, t) : R.Esc}:
  match alnum:
    case True{}:
      {==}
    case False{}:
      {==}

def code.agrees(code: R.EscapeCode, +fold: Bool, +c: U32, +t: String) -> {R.esc.apply(code, fold, c, t) == decode(code, fold, c, t) : R.Esc}:
  match code:
    case R.Edigit{False{}}:
      {==}
    case R.Edigit{True{}}:
      {==}
    case R.Eword{False{}}:
      {==}
    case R.Eword{True{}}:
      {==}
    case R.Espace{False{}}:
      {==}
    case R.Espace{True{}}:
      {==}
    case R.Eproperty{+neg}:
      Equal.cong(R.Esc, R.Esc, e => R.prop.fold(fold, e), R.prop(neg, t), prop(neg, t), prop.agrees(t, neg))
    case R.Eboundary{_}:
      {==}
    case R.Econtrol{_}:
      {==}
    case R.Eother{}:
      other.agrees(R.is_alnum(c), c, t)

def agrees(s: String, +fold: Bool) -> {R.esc(fold, s) == escape(fold, s) : R.Esc}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, t}:
      code.agrees(R.esc.code(c), fold, c, t)
