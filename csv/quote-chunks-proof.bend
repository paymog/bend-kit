import Base
import ./roundtrip-model.bend as M
import ../bytes/append-proof.bend as P

def NoQuote(s: String) -> Data:
  match s:
    case SNil{}: Unit
    case SCon{Chr{+c}, t}: +Sigma<{U32.is_eq(c, 34) == False{} : Bool}, _ => NoQuote(t)>

def AllPlain(xs: List<&2, String>) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{h, t}: +Sigma<NoQuote(h), _ => AllPlain(t)>

def push.plain(+c: U32, xs: List<&2, String>, no: {U32.is_eq(c, 34) == False{} : Bool}, h: AllPlain(xs)) -> AllPlain(M.push(c, xs)):
  match xs:
    case Nil{}:
      ((no, Unit{}), Unit{})
    case Con{a, t}:
      (head, tail) = h
      ((no, head), tail)

def cut.plain(b: Bool, +c: U32, +xs: List<&2, String>, no: {U32.is_eq(c, 34) == b : Bool}, h: AllPlain(xs)) -> AllPlain(M.cut(b, c, xs)):
  match b:
    case True{}: (Unit{}, h)
    case False{}: push.plain(c, xs, no, h)

def plain(s: String) -> AllPlain(M.chunks(s)):
  match s:
    case SNil{}: (Unit{}, Unit{})
    case SCon{Chr{+c}, +t}: cut.plain(U32.is_eq(c, 34), c, M.chunks(t), {==}, plain(t))

def Nonempty(xs: List<&2, String>) -> Data:
  match xs:
    case Nil{}: Empty
    case Con{a, t}: Unit

def cut.nonempty(b: Bool, +c: U32, xs: List<&2, String>) -> Nonempty(M.cut(b, c, xs)):
  match b:
    case True{}: Unit{}
    case False{}:
      match xs:
        case Nil{}: Unit{}
        case Con{a, t}: Unit{}

def nonempty(s: String) -> Nonempty(M.chunks(s)):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+c}, +t}: cut.nonempty(U32.is_eq(c, 34), c, M.chunks(t))

def push.join(+c: U32, xs: List<&2, String>, +tail: String) ->
  {M.join("\"", M.push(c, xs), tail) == SCon{Chr{c}, M.join("\"", xs, tail)} : String}:
  match xs:
    case Nil{}: {==}
    case Con{a, t}: {==}

def quote.join(xs: List<&2, String>, +tail: String, h: Nonempty(xs)) ->
  {M.join("\"", SNil{} <> xs, tail) == SCon{Chr{34}, M.join("\"", xs, tail)} : String}:
  match xs:
    case Nil{}: Empty.absurd({tail == SCon{Chr{34}, tail} : String}, h)
    case Con{a, t}: {==}

def cut.join(b: Bool, +c: U32, +xs: List<&2, String>, +tail: String, e: {U32.is_eq(c, 34) == b : Bool}, h: Nonempty(xs)) ->
  {M.join("\"", M.cut(b, c, xs), tail) == SCon{Chr{c}, M.join("\"", xs, tail)} : String}:
  match b:
    case False{}:
      push.join(c, xs, tail)
    case True{}:
      %Equal.sym(U32, c, 34, P.u32_eq_true(c, 34, e)) : {M.join("\"", SNil{} <> xs, tail) == SCon{Chr{_}, M.join("\"", xs, tail)} : String}
      quote.join(xs, tail, h)

def reconstruct(+s: String, +tail: String) -> {M.join("\"", M.chunks(s), tail) == s ++ tail : String}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}:
      Equal.trans(String, M.join("\"", M.chunks(s), tail), SCon{Chr{c}, M.join("\"", M.chunks(t), tail)}, s ++ tail,
        cut.join(U32.is_eq(c, 34), c, M.chunks(t), tail, {==}, nonempty(t)),
        Equal.cong(String, String, rest => SCon{Chr{c}, rest}, M.join("\"", M.chunks(t), tail), t ++ tail, reconstruct(t, tail)))

def rest.append(+sep: String, xs: List<&2, String>, +tail: String) ->
  {M.join.rest(sep, xs, tail) == M.join.rest(sep, xs, SNil{}) ++ tail : String}:
  match xs:
    case Nil{}: {==}
    case Con{+h, +t}:
      +prefix = M.join.rest(sep, t, SNil{})
      %Equal.sym(String, M.join.rest(sep, t, tail), prefix ++ tail, rest.append(sep, t, tail)) :
        {sep ++ (h ++ _) == (sep ++ (h ++ prefix)) ++ tail : String}
      Equal.sym(String, (sep ++ (h ++ prefix)) ++ tail, sep ++ (h ++ (prefix ++ tail)),
        Equal.trans(String, (sep ++ (h ++ prefix)) ++ tail, sep ++ ((h ++ prefix) ++ tail), sep ++ (h ++ (prefix ++ tail)),
          P.append_assoc(sep, h ++ prefix, tail),
          Equal.cong(String, String, x => sep ++ x, (h ++ prefix) ++ tail, h ++ (prefix ++ tail), P.append_assoc(h, prefix, tail))))

def append(+sep: String, xs: List<&2, String>, +tail: String) ->
  {M.join(sep, xs, tail) == M.join(sep, xs, SNil{}) ++ tail : String}:
  match xs:
    case Nil{}: {==}
    case Con{+h, +t}:
      +prefix = M.join.rest(sep, t, SNil{})
      %Equal.sym(String, M.join.rest(sep, t, tail), prefix ++ tail, rest.append(sep, t, tail)) : {h ++ _ == (h ++ prefix) ++ tail : String}
      Equal.sym(String, (h ++ prefix) ++ tail, h ++ (prefix ++ tail), P.append_assoc(h, prefix, tail))
