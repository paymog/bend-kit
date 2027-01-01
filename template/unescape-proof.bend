import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./template.bend as T

# Inverse on strings produced by escape. Consume one reference at a time;
# its decoded character is never scanned a second time.
type Mode is Data:
  EscapeText{}
  Entity{}
  More{rest: String, decoded: Char}
  Bad{}

def entity_start(+c: U32) -> Mode:
  Bool.pick(Mode, U32.is_eq(c, 97), More{"mp;", Chr{38}},
    Bool.pick(Mode, U32.is_eq(c, 108), More{"t;", Chr{60}},
      Bool.pick(Mode, U32.is_eq(c, 103), More{"t;", Chr{62}},
        Bool.pick(Mode, U32.is_eq(c, 113), More{"uot;", Chr{34}},
          Bool.pick(Mode, U32.is_eq(c, 35), More{"39;", Chr{39}}, Bad{})))))

def expect(rest: String, +c: U32, +decoded: Char, next: Mode -> String) -> String:
  match rest:
    case SCon{Chr{k}, SNil{}}:
      T.when(String, U32.is_eq(c, k), u => SCon{decoded, next(EscapeText{})}, u => "")
    case SCon{Chr{k}, t}:
      T.when(String, U32.is_eq(c, k), u => next(More{t, decoded}), u => "")
    case SNil{}:
      ""

def text(amp: Bool, c: U32, next: Mode -> String) -> String:
  match amp:
    case True{}:
      next(Entity{})
    case False{}:
      SCon{Chr{c}, next(EscapeText{})}

def consume(mode: Mode, +c: U32, next: Mode -> String) -> String:
  match mode:
    case EscapeText{}:
      text(U32.is_eq(c, 38), c, next)
    case Entity{}:
      next(entity_start(c))
    case More{rest, decoded}:
      expect(rest, c, decoded, next)
    case Bad{}:
      ""

def decode(s: String, mode: Mode) -> String:
  match s:
    case SNil{}:
      ""
    case SCon{Chr{c}, t}:
      consume(mode, c, m => decode(t, m))

def unescape(s: String) -> String:
  decode(s, EscapeText{})

def eq_word(+a: U32, +b: U32, e: {True{} == U32.is_eq(a, b) : Bool}) -> {a == b : U32}:
  L.u32_to_nat_inj(a, b, N.eq_of_is_eq(U32.to_nat(a), U32.to_nat(b),
    (%L.u32_is_eq_nat(a, b) : {_ == True{} : Bool}; Equal.sym(Bool, True{}, U32.is_eq(a, b), e))))

def restored(+code: U32, +c: U32, +r: String, +t: String, e: {True{} == U32.is_eq(c, code) : Bool}, ih: {unescape(r) == t : String}) ->
    {SCon{Chr{code}, unescape(r)} == SCon{Chr{c}, t} : String}:
  %eq_word(c, code, e) : {SCon{Chr{_}, unescape(r)} == SCon{Chr{c}, t} : String}
  Equal.cong(String, String, x => SCon{Chr{c}, x}, unescape(r), t, ih)

def char(amp: Bool, lt: Bool, gt: Bool, quote: Bool, apos: Bool, +c: U32, +r: String, +t: String,
    ea: {amp == U32.is_eq(c, 38) : Bool}, el: {lt == U32.is_eq(c, 60) : Bool}, eg: {gt == U32.is_eq(c, 62) : Bool},
    eq: {quote == U32.is_eq(c, 34) : Bool}, ep: {apos == U32.is_eq(c, 39) : Bool}, ih: {unescape(r) == t : String}) ->
    {unescape(T.escape.pick(amp, lt, gt, quote, apos, Chr{c}, r)) == SCon{Chr{c}, t} : String}:
  match amp lt gt quote apos:
    case True{} _ _ _ _:
      restored(38, c, r, t, ea, ih)
    case False{} True{} _ _ _:
      restored(60, c, r, t, el, ih)
    case False{} False{} True{} _ _:
      restored(62, c, r, t, eg, ih)
    case False{} False{} False{} True{} _:
      restored(34, c, r, t, eq, ih)
    case False{} False{} False{} False{} True{}:
      restored(39, c, r, t, ep, ih)
    case False{} False{} False{} False{} False{}:
      %ea : {text(_, c, m => decode(r, m)) == SCon{Chr{c}, t} : String}
      Equal.cong(String, String, x => SCon{Chr{c}, x}, unescape(r), t, ih)

def roundtrip(s: String) -> {unescape(T.escape(s)) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      char(U32.is_eq(c, 38), U32.is_eq(c, 60), U32.is_eq(c, 62), U32.is_eq(c, 34), U32.is_eq(c, 39), c, T.escape(t), t,
        {==}, {==}, {==}, {==}, {==}, roundtrip(t))
