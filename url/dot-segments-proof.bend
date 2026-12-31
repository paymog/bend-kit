import Base
import ./url.bend as Url
import ../netip/show-string-proof.bend as S
import ./split-proof.bend as Split

def Segments(segs: List<&2, String>) -> Data:
  match segs:
    case Nil{}: Unit
    case Con{+x, t}: +Sigma<S.Clean('/', x), _ => Segments(t)>

def Good(segs: List<&2, String>) -> Data:
  match segs:
    case Nil{}: Unit
    case Con{+x, t}:
      +Sigma<S.Clean('/', x), _ => +Sigma<{String.eq(x, ".") == False{} : Bool}, _ =>
        +Sigma<{String.eq(x, "..") == False{} : Bool}, _ => Good(t)>>>

def NoDots(+path: String) -> Data:
  Good(String.split(path, '/'))

def split.push(+h: Char, +xs: List<&2, String>, no: {Char.is_eq(h, '/') == False{} : Bool}, g: Segments(xs)) -> Segments(String.split.push(h, xs)):
  match xs:
    case Nil{}: ((no, Unit{}), Unit{})
    case Con{+x, +t}:
      (cx, ct) = g
      ((no, cx), ct)

def split.fin(+h: Char, +xs: List<&2, String>, cut: Bool, e: {Char.is_eq(h, '/') == cut : Bool}, g: Segments(xs)) -> Segments(String.split.fin(h, xs, cut)):
  match cut:
    case True{}: (Unit{}, g)
    case False{}: split.push(h, xs, e, g)

def split(+p: String) -> Segments(String.split(p, '/')):
  match p:
    case SNil{}: (Unit{}, Unit{})
    case SCon{+h, +t}: split.fin(h, String.split(t, '/'), Char.is_eq(h, '/'), {==}, split(t))

def pop(xs: List<&2, String>, g: Good(xs)) -> Good(Url.dots.pop(xs)):
  match xs:
    case Nil{}: Unit{}
    case Con{h, t}:
      (cx, dot, up, rest) = g
      rest

def push(+seg: String, +xs: List<&2, String>, dot: Bool, up: Bool, d: {String.eq(seg, ".") == dot : Bool}, u: {String.eq(seg, "..") == up : Bool}, clean: S.Clean('/', seg), g: Good(xs)) ->
  Good(Url.dots.push(seg, xs, dot, up)):
  match dot:
    case True{}: g
    case False{}:
      match up:
        case True{}: pop(xs, g)
        case False{}: (clean, d, u, g)

def add.field(+x: String, +after: String, +ys: List<&2, String>, +cx: S.Clean('/', x), d: {String.eq(x, ".") == False{} : Bool}, u: {String.eq(x, "..") == False{} : Bool},
  e: {String.split(after, '/') == ys : List<&2, String>}, clean: Good(ys)) -> Good(String.split(x ++ SCon{'/',after}, '/')):
  %Equal.sym(List<&2, String>, String.split(x ++ SCon{'/',after}, '/'), x <> ys, Split.split.field('/', x, after, ys, cx, {==}, e)) : Good(_)
  (cx, d, u, clean)

def empty.dot() -> Good([SNil{}]):
  (Unit{}, {==}, {==}, Unit{})

def whole.field(+x: String, +after: String, cx: S.Clean('/', x), d: {String.eq(x, ".") == False{} : Bool}, u: {String.eq(x, "..") == False{} : Bool}, good: NoDots(SCon{'/',after})) ->
  NoDots(SCon{'/',x ++ SCon{'/',after}}):
  (empty, dot, up, rest) = good
  (Unit{}, {==}, {==}, add.field(x, after, String.split(after, '/'), cx, d, u, {==}, rest))

def last.field(+x: String, +clean: S.Clean('/', x), d: {String.eq(x, ".") == False{} : Bool}, u: {String.eq(x, "..") == False{} : Bool}) ->
  NoDots(SCon{'/', x}):
  %Equal.sym(List<&2, String>, String.split(x, '/'), [x], Split.split.one('/', x, clean)) : Good(SNil{} <> _)
  (Unit{}, {==}, {==}, clean, d, u, Unit{})

def Joinable(acc: String) -> Data:
  match acc:
    case SNil{}: Unit
    case SCon{+h, +t}:
      +Sigma<{h == '/' : Char}, _ => NoDots(SCon{h,t})>

def prepend.slash(+x: String, +h: Char, +tail: String, clean: S.Clean('/', x), d: {String.eq(x, ".") == False{} : Bool}, u: {String.eq(x, "..") == False{} : Bool},
  +eq: {h == '/' : Char}, g: NoDots(SCon{h,tail})) -> NoDots(SCon{'/', x ++ SCon{h, tail}}):
  %Equal.sym(Char, h, '/', eq) : NoDots(SCon{'/', x ++ SCon{_, tail}})
  whole.field(x, tail, clean, d, u, (%eq : NoDots(SCon{_,tail}); g))

def prepend(+x: String, +acc: String, clean: S.Clean('/', x), d: {String.eq(x, ".") == False{} : Bool}, u: {String.eq(x, "..") == False{} : Bool}, g: Joinable(acc)) ->
  Joinable("/" ++ x ++ acc):
  match acc:
    case SNil{}:
      ({==}, (%Equal.sym(String, x ++ "", x, S.append.nil(x)) : NoDots(SCon{'/',_}); last.field(x, clean, d, u)))
    case SCon{+h, +t}:
      (e, good) = g
      ({==}, prepend.slash(x, h, t, clean, d, u, e, good))

def join(+xs: List<&2, String>, +acc: String, g: Good(xs), tail: Joinable(acc)) -> Joinable(Url.dots.join(xs, acc)):
  match xs:
    case Nil{}: tail
    case Con{+x, +t}:
      (c, d, u, rest) = g
      join(t, "/" ++ x ++ acc, rest, prepend(x, acc, c, d, u, tail))

def clean.path(path: String, g: Joinable(path)) -> NoDots(path):
  match path:
    case SNil{}: empty.dot()
    case SCon{h, t}:
      (e, good) = g
      good

def root() -> NoDots("/"):
  (Unit{}, {==}, {==}, empty.dot())

def join.slash(+xs: List<&2, String>, +acc: String) -> {Url.dots.join(xs, acc) ++ "/" == Url.dots.join(xs, acc ++ "/") : String}:
  match xs:
    case Nil{}: {==}
    case Con{+h, +t}:
      Equal.trans(String, Url.dots.join(t, "/" ++ h ++ acc) ++ "/", Url.dots.join(t, ("/" ++ h ++ acc) ++ "/"), Url.dots.join(t, "/" ++ h ++ (acc ++ "/")),
        join.slash(t, "/" ++ h ++ acc),
        Equal.cong(String, String, p => Url.dots.join(t, SCon{'/',p}), (h ++ acc) ++ "/", h ++ (acc ++ "/"), S.append.assoc(h, acc, "/")))

def finish.case(+out: String, trail: Bool, empty: Bool, plain: NoDots(out), slash: NoDots(out ++ "/")) ->
  NoDots(Bool.pick(String, Bool.and(trail, Bool.not(empty)), out ++ "/", Bool.pick(String, empty, "/", out))):
  match trail empty:
    case True{} True{}: root()
    case True{} False{}: slash
    case False{} True{}: root()
    case False{} False{}: plain

def finish(+xs: List<&2, String>, +trail: Bool, +g: Good(xs)) -> NoDots(Url.dots.go(Nil{}, xs, trail)):
  +out = Url.dots.join(xs, "")
  finish.case(out, trail, String.is_empty(out), clean.path(out, join(xs, "", g, Unit{})),
    (%Equal.sym(String, out ++ "/", Url.dots.join(xs, "/"), join.slash(xs, "")) : NoDots(_); clean.path(Url.dots.join(xs, "/"), join(xs, "/", g, ({==}, root())))))

def go(+xs: List<&2, String>, +stack: List<&2, String>, +trail: Bool, clean: Segments(xs), g: Good(stack)) -> NoDots(Url.dots.go(xs, stack, trail)):
  match xs:
    case Nil{}: finish(stack, trail, g)
    case Con{+x, +t}:
      (slash, rest) = clean
      +d = String.eq(x, ".")
      +u = String.eq(x, "..")
      go(t, Url.dots.push(x, stack, d, u), Bool.or(d,u), rest, push(x, stack, d, u, {==}, {==}, slash, g))

def abs(+segs: List<&2, String>, clean: Segments(segs)) -> NoDots(Url.dots.abs(segs)):
  match segs:
    case Nil{}: root()
    case Con{h, +t}:
      (first, rest) = clean
      go(t, Nil{}, False{}, rest, Unit{})

def remove(+path: String) -> NoDots(Url.remove_dots(path)):
  abs(String.split(path, '/'), split(path))
