import Base
import ./netip.bend as Netip
import ./show-v4-proof.bend as V4
import ./show-digit-proof.bend as Digit
import ./show-string-proof.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/bool.bend as B

def text(+w: U32) -> String:
  "::ffff:" ++ Netip.v4.show(w)

def dots(+w: U32) -> {String.contains(Netip.v4.show(w), ".") == True{} : Bool}:
  +a = V4.left(w)
  +b = V4.middle.high(w)
  +c = V4.middle.low(w)
  +d = V4.right(w)
  %Equal.sym(String, Netip.v4.show(w), V4.fields(a, b, c, d), V4.display(w)) : {String.contains(_, ".") == True{} : Bool}
  S.contains.delimited(Chr{46}, U32.show(a), V4.add.field(b, V4.add.field(c, U32.show(d))),
    Digit.clean(a, 46, Inl{{==}}), {==})

def colon.fields(+w: U32) -> {String.split(text(w), ':') == ["", "", "ffff", Netip.v4.show(w)] : List<&2, String>}:
  Equal.cong(List<&2, String>, List<&2, String>, t => "" <> "" <> "ffff" <> t,
    String.split(Netip.v4.show(w), ':'), [Netip.v4.show(w)], S.split.one(Chr{58}, Netip.v4.show(w), V4.colon(w)))

def start() -> Netip.Walk:
  Netip.Gap{Nil{}, [65535]}

def done(+w: U32) -> Netip.Walk:
  Netip.Gap{Nil{}, [U32.mod(w, 65536), U32.div(w, 65536), 65535]}

def dotted.last(+s: String, +w: U32, dot: {String.contains(s, ".") == True{} : Bool}, r: {Netip.v4.word(s) == Some{w} : Maybe<&2, U32>}) ->
  {Netip.v6.last.seg(s, start()) == Some{done(w)} : Maybe<&2, Netip.Walk>}:
  match s:
    case SNil{}:
      Empty.absurd({Netip.v6.last.seg(SNil{}, start()) == Some{done(w)} : Maybe<&2, Netip.Walk>}, B.false_ne_true()(dot))
    case SCon{+c, +t}:
      +x : String = SCon{c, t}
      %Equal.sym(Bool, String.contains(x, "."), True{}, dot) : {Netip.v6.last.kind(_, start(), x) == Some{done(w)} : Maybe<&2, Netip.Walk>}
      Equal.cong(Maybe<&2, U32>, Maybe<&2, Netip.Walk>, m => Netip.v6.dot(start(), m), Netip.v4.word(x), Some{w}, r)

def joined(+w: U32) -> {Netip.v6.fill(done(w)) == Some{Netip.V6{0, 0, 65535, w}} : Maybe<&2, Netip.Addr>}:
  Equal.cong(U32, Maybe<&2, Netip.Addr>, d => Some{Netip.V6{0, 0, 65535, d}}, U32.add(U32.mul(U32.div(w, 65536), 65536), U32.mod(w, 65536)), w,
    L.u32_div_mul_add_mod(w, 65536, {==}))

def parse(+w: U32) -> {Netip.parse(text(w)) == Some{Netip.V6{0, 0, 65535, w}} : Maybe<&2, Netip.Addr>}:
  +s = Netip.v4.show(w)
  %Equal.sym(List<&2, String>, String.split(text(w), ':'), ["", "", "ffff", s], colon.fields(w)) :
    {Netip.v6(_) == Some{Netip.V6{0, 0, 65535, w}} : Maybe<&2, Netip.Addr>}
  %Equal.sym(Maybe<&2, Netip.Walk>, Netip.v6.last.seg(s, start()), Some{done(w)}, dotted.last(s, w, dots(w), V4.word(w))) :
    {Netip.v6.fin(_) == Some{Netip.V6{0, 0, 65535, w}} : Maybe<&2, Netip.Addr>}
  joined(w)

def clean(+w: U32) -> S.Clean(Chr{47}, text(w)):
  S.append.clean(Chr{47}, "::ffff:", Netip.v4.show(w), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), V4.slash(w))