import Base
import ./url.bend as U
import ./take-proof.bend as Take
import ../netip/show-string-proof.bend as S

def QueryClean(+s: String) -> Data:
  S.Clean('?', s)

def All(xs: List<&2, String>) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{+h, t}: +Sigma<QueryClean(h), _ => All(t)>

def split.push(+h: Char, xs: List<&2, String>, e: {Char.is_eq(h, '?') == False{} : Bool}, g: All(xs)) -> All(String.split.push(h, xs)):
  match xs:
    case Nil{}: ((e, Unit{}), Unit{})
    case Con{x, t}:
      (cx, ct) = g
      ((e, cx), ct)

def split.fin(+h: Char, +xs: List<&2, String>, cut: Bool, e: {Char.is_eq(h, '?') == False{} : Bool}, g: All(xs)) -> All(String.split.fin(h, xs, cut)):
  match cut:
    case True{}: (Unit{}, g)
    case False{}: split.push(h, xs, e, g)

def split(+p: String, clean: QueryClean(p)) -> All(String.split(p, '/')):
  match p:
    case SNil{}: (Unit{}, Unit{})
    case SCon{+h, +t}:
      (ok, rest) = clean
      split.fin(h, String.split(t, '/'), Char.is_eq(h, '/'), ok, split(t, rest))

def pop(xs: List<&2, String>, g: All(xs)) -> All(U.dots.pop(xs)):
  match xs:
    case Nil{}: Unit{}
    case Con{h, t}:
      (cx, ct) = g
      ct

def push(+x: String, +xs: List<&2, String>, d: Bool, u: Bool, hx: QueryClean(x), hs: All(xs)) -> All(U.dots.push(x, xs, d, u)):
  match d:
    case True{}: hs
    case False{}:
      match u:
        case True{}: pop(xs, hs)
        case False{}: (hx, hs)

def join(+xs: List<&2, String>, +acc: String, h: All(xs), ca: QueryClean(acc)) -> QueryClean(U.dots.join(xs, acc)):
  match xs:
    case Nil{}: ca
    case Con{+x, +t}:
      (cx, ct) = h
      join(t, "/" ++ x ++ acc, ct, ({==}, S.append.clean('?', x, acc, cx, ca)))

def finish(+out: String, trail: Bool, empty: Bool, +h: QueryClean(out)) ->
  QueryClean(Bool.pick(String, Bool.and(trail, Bool.not(empty)), out ++ "/", Bool.pick(String, empty, "/", out))):
  match trail empty:
    case False{} True{}: ({==}, Unit{})
    case True{} True{}: ({==}, Unit{})
    case False{} False{}: h
    case True{} False{}: S.append.clean('?', out, "/", h, ({==}, Unit{}))

def go(+xs: List<&2, String>, +stack: List<&2, String>, +trail: Bool, h: All(xs), st: All(stack)) -> QueryClean(U.dots.go(xs, stack, trail)):
  match xs:
    case Nil{}:
      +out = U.dots.join(stack, "")
      finish(out, trail, String.is_empty(out), join(stack, "", st, Unit{}))
    case Con{+x, +t}:
      (cx, ct) = h
      +d = String.eq(x, ".")
      +u = String.eq(x, "..")
      go(t, U.dots.push(x, stack, d, u), Bool.or(d, u), ct, push(x, stack, d, u, cx, st))

def abs(+xs: List<&2, String>, h: All(xs)) -> QueryClean(U.dots.abs(xs)):
  match xs:
    case Nil{}: ({==}, Unit{})
    case Con{lead, +t}:
      (first, rest) = h
      go(t, Nil{}, False{}, rest, Unit{})

def remove(+s: String, h: QueryClean(s)) -> QueryClean(U.remove_dots(s)):
  abs(String.split(s, '/'), split(s, h))

def pick(flag: Bool, +a: String, +b: String, ca: QueryClean(a), cb: QueryClean(b)) -> QueryClean(Bool.pick(String, flag, a, b)):
  match flag:
    case True{}: ca
    case False{}: cb

def dir.go(+s: String, +acc: String, +last: String, h: QueryClean(s), ca: QueryClean(acc), cl: QueryClean(last)) -> QueryClean(U.dir.go(s, acc, last)):
  match s:
    case SNil{}: Take.rev.clean('?', last, SNil{}, cl, Unit{})
    case SCon{Chr{+c}, +t}:
      (ok, rest) = h
      +acc2 : String = SCon{Chr{c}, acc}
      +a2 : QueryClean(acc2) = (ok, ca)
      +flag = U32.is_eq(c, 47)
      dir.go(t, acc2, Bool.pick(String, flag, acc2, last), rest, a2, pick(flag, acc2, last, a2, cl))

def dir(+s: String, h: QueryClean(s)) -> QueryClean(U.dir(s)):
  dir.go(s, SNil{}, SNil{}, h, Unit{}, Unit{})

def build.path(+path: String, +q: String, flag: Bool, h: QueryClean(path)) ->
  {U.abs.fst(U.take_to(U.with_q(path, q, flag), 63)) == path : String}:
  match flag:
    case False{}:
      Equal.cong(String & String, String, x => U.abs.fst(x), U.take_to(path, 63), (path, ""), Take.absent(path, 63, h))
    case True{}:
      Equal.cong(String & String, String, x => U.abs.fst(x), U.take_to(path ++ "?" ++ q, 63), (path, q), Take.given(path, q, 63, h, {==}))
