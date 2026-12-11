import Base
import ../encoding/utf8-spec.bend as UTF8
import ./json-line-model.bend as M
import ../json/json.bend as Json
import ../json/writer-proof.bend as Writer
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def point3(small: Bool, +c: U32, +a: String, +b: String) ->
    {UTF8.point.three(small, c, a ++ b) == UTF8.point.three(small, c, a) ++ b : String}:
  match small:
    case True{}: {==}
    case False{}: {==}

def point2(small: Bool, +c: U32, +a: String, +b: String) ->
    {UTF8.point.two(small, c, a ++ b) == UTF8.point.two(small, c, a) ++ b : String}:
  match small:
    case True{}: {==}
    case False{}: point3(U32.is_lt(c, 65536), c, a, b)

def point(ascii: Bool, +c: U32, +a: String, +b: String) ->
    {UTF8.point(ascii, c, a ++ b) == UTF8.point(ascii, c, a) ++ b : String}:
  match ascii:
    case True{}: {==}
    case False{}: point2(U32.is_lt(c, 2048), c, a, b)

def encode(a: String, +b: String) -> {UTF8.encode(a ++ b) == UTF8.encode(a) ++ UTF8.encode(b) : String}:
  match a:
    case SNil{}: {==}
    case SCon{Chr{+c}, +tail}:
      +x = UTF8.encode(tail)
      +y = UTF8.encode(b)
      +flag = U32.is_lt(c, 128)
      +p = UTF8.point(flag, c, x)
      %Equal.sym(String, UTF8.encode(tail ++ b), x ++ y, encode(tail, b)) : {UTF8.point(flag, c, _) == p ++ y : String}
      point(flag, c, x, y)

def octets(a: String, +b: String) -> {M.octets(a ++ b) == List.append(&2, U32, M.octets(a), M.octets(b)) : List<&2, U32>}:
  match a:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}:
      %octets(t, b) : {Con{c, M.octets(t ++ b)} == Con{c, _} : List<&2, U32>}
      {==}

def append(+a: String, +b: String) -> {M.utf8(a ++ b) == List.append(&2, U32, M.utf8(a), M.utf8(b)) : List<&2, U32>}:
  %Equal.sym(String, UTF8.encode(a ++ b), UTF8.encode(a) ++ UTF8.encode(b), encode(a, b)) : {M.octets(_) == List.append(&2, U32, M.utf8(a), M.utf8(b)) : List<&2, U32>}
  octets(UTF8.encode(a), UTF8.encode(b))

def width(a: Bool, b: Bool, c: Bool) -> U32:
  Bool.pick(U32, a, 1, Bool.pick(U32, b, 2, Bool.pick(U32, c, 3, 4)))

def emit(a: Bool, b: Bool, d: Bool, +c: U32, +s: String) -> String:
  Bool.pick(String, a, UTF8.one(c, s), Bool.pick(String, b, UTF8.two(c, s), Bool.pick(String, d, UTF8.three(c, s), UTF8.four(c, s))))

def select(a: Bool, b: Bool, d: Bool, +c: U32, +s: String,
    eb: {U32.is_lt(c, 2048) == b : Bool}, ed: {U32.is_lt(c, 65536) == d : Bool}) ->
    {UTF8.point(a, c, s) == emit(a, b, d, c, s) : String}:
  match a b d:
    case True{} _ _: {==}
    case False{} True{} _:
      %Equal.sym(Bool, U32.is_lt(c, 2048), True{}, eb) : {UTF8.point.two(_, c, s) == UTF8.two(c, s) : String}
      {==}
    case False{} False{} True{}:
      %Equal.sym(Bool, U32.is_lt(c, 2048), False{}, eb) : {UTF8.point.two(_, c, s) == UTF8.three(c, s) : String}
      %Equal.sym(Bool, U32.is_lt(c, 65536), True{}, ed) : {UTF8.point.three(_, c, s) == UTF8.three(c, s) : String}
      {==}
    case False{} False{} False{}:
      %Equal.sym(Bool, U32.is_lt(c, 2048), False{}, eb) : {UTF8.point.two(_, c, s) == UTF8.four(c, s) : String}
      %Equal.sym(Bool, U32.is_lt(c, 65536), False{}, ed) : {UTF8.point.three(_, c, s) == UTF8.four(c, s) : String}
      {==}

def emit_feed(a: Bool, b: Bool, d: Bool, +c: U32, +s: String, -w: Json.W) ->
    {Writer.feed(M.octets(emit(a, b, d, c, s)), w) == Writer.feed(M.octets(s), Json.w.cp.of(width(a, b, d), c, w)) : Json.W}:
  match a b d:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def feed_point(+c: U32, +s: String, -w: Json.W) ->
    {Writer.feed(M.octets(UTF8.point(U32.is_lt(c, 128), c, s)), w) == Writer.feed(M.octets(s), Json.w.cp(c, w)) : Json.W}:
  +a = U32.is_lt(c, 128)
  +b = U32.is_lt(c, 2048)
  +d = U32.is_lt(c, 65536)
  %Equal.sym(String, UTF8.point(a, c, s), emit(a, b, d, c, s), select(a, b, d, c, s, {==}, {==})) :
    {Writer.feed(M.octets(_), w) == Writer.feed(M.octets(s), Json.w.cp(c, w)) : Json.W}
  emit_feed(a, b, d, c, s, w)

def feed_text(s: String, -w: Json.W) -> {Writer.feed(M.utf8(s), w) == Json.w.text(s, w) : Json.W}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}:
      -next = Json.w.cp(c, w)
      %Equal.sym(Json.W, Writer.feed(M.utf8(SCon{Chr{c}, t}), w), Writer.feed(M.utf8(t), next), feed_point(c, UTF8.encode(t), w)) :
        {_ == Json.w.text(t, next) : Json.W}
      feed_text(t, next)

def pack(+s: String) -> {Json.w.done(Writer.feed(M.utf8(s), Json.w.new())) == Json.utf8(s) : Bytes.Bytes}:
  Equal.cong(Json.W, Bytes.Bytes, w => Json.w.done(w), Writer.feed(M.utf8(s), Json.w.new()), Json.w.text(s, Json.w.new()), feed_text(s, Json.w.new()))

