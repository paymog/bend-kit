import Base
import ./url.bend as U
import ../netip/show-string-proof.bend as S

def rev.go(+s: String, +a: String, +b: String) ->
  {String.reverse.go(String.reverse.go(s, a), b) == String.reverse.go(a, s ++ b) : String}:
  match s:
    case SNil{}: {==}
    case SCon{h, t}: rev.go(t, SCon{h, a}, b)

def rev.rev(+s: String) -> {String.reverse(String.reverse(s)) == s : String}:
  Equal.trans(String, String.reverse(String.reverse(s)), s ++ "", s, rev.go(s, "", ""), S.append.nil(s))

def rev.clean(+c: Char, +s: String, +acc: String, a: S.Clean(c, s), b: S.Clean(c, acc)) -> S.Clean(c, String.reverse.go(s, acc)):
  match s:
    case SNil{}: b
    case SCon{+h, +t}:
      (keep, rest) = a
      rev.clean(c, t, SCon{h, acc}, rest, (keep, b))

def zero.drop(s: String) -> {String.drop(s, 0n) == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{h, t}: {==}

def checked.ret(+s: String, +acc: String, +c: U32) -> {U.take.cut(SCon{Chr{c}, acc}, s) == (String.reverse(acc), s) : String & String}:
  %Equal.sym(String, String.drop(acc, 0n), acc, zero.drop(acc)) : {(String.reverse(_), s) == (String.reverse(acc), s) : String & String}
  {==}

def checked.cut(+s: String, +stop: U32, +acc: String, +c: U32) ->
  {U.take_to.go(s, stop, SCon{Chr{c}, acc}, True{}) == (String.reverse(acc), s) : String & String}:
  match s:
    case SNil{}: checked.ret(SNil{}, acc, c)
    case SCon{Chr{x}, t}: checked.ret(SCon{Chr{x}, t}, acc, c)

def peek.step(+s: String, +stop: U32, +acc: String, +c: U32, hit: Bool, e: {U32.is_eq(c, stop) == hit : Bool}, h: S.Clean(Chr{stop}, acc),
  k: @no:{U32.is_eq(c, stop) == False{} : Bool} -> S.Clean(Chr{stop}, U.abs.fst(U.take_to.go(s, stop, SCon{Chr{c}, acc}, False{})))) ->
  S.Clean(Chr{stop}, U.abs.fst(U.take_to.go(s, stop, SCon{Chr{c}, acc}, hit))):
  match hit:
    case False{}: k(e)
    case True{}:
      %Equal.sym(String & String, U.take_to.go(s, stop, SCon{Chr{c}, acc}, True{}), (String.reverse(acc), s), checked.cut(s, stop, acc, c)) : S.Clean(Chr{stop}, U.abs.fst(_))
      rev.clean(Chr{stop}, acc, SNil{}, h, Unit{})

def clean.go(+s: String, +stop: U32, +acc: String, +h: S.Clean(Chr{stop}, acc)) -> S.Clean(Chr{stop}, U.abs.fst(U.take_to.go(s, stop, acc, False{}))):
  match s:
    case SNil{}: rev.clean(Chr{stop}, acc, SNil{}, h, Unit{})
    case SCon{Chr{+c}, +tail}:
      peek.step(tail, stop, acc, c, U32.is_eq(c, stop), {==}, h, no => clean.go(tail, stop, SCon{Chr{c}, acc}, (no, h)))

def clean(+s: String, +stop: U32) -> S.Clean(Chr{stop}, U.abs.fst(U.take_to(s, stop))):
  clean.go(s, stop, SNil{}, Unit{})

def append.nohit(+pre: String, +tail: String, +stop: U32, +acc: String, clean: S.Clean(Chr{stop}, pre)) ->
  {U.take_to.go(pre ++ tail, stop, acc, False{}) == U.take_to.go(tail, stop, String.reverse.go(pre, acc), False{}) : String & String}:
  match pre:
    case SNil{}: {==}
    case SCon{Chr{+c}, +rest}:
      (no, h) = clean
      %Equal.sym(Bool, U32.is_eq(c, stop), False{}, no) :
        {U.take_to.go(rest ++ tail, stop, SCon{Chr{c}, acc}, _) == U.take_to.go(tail, stop, String.reverse.go(rest, SCon{Chr{c}, acc}), False{}) : String & String}
      append.nohit(rest, tail, stop, SCon{Chr{c}, acc}, h)

def given(+pre: String, +tail: String, +stop: U32, h: S.Clean(Chr{stop}, pre), e: {U32.is_eq(stop, stop) == True{} : Bool}) ->
  {U.take_to(pre ++ SCon{Chr{stop}, tail}, stop) == (pre, tail) : String & String}:
  +r = String.reverse(pre)
  %Equal.sym(String & String, U.take_to(pre ++ SCon{Chr{stop}, tail}, stop), U.take_to.go(SCon{Chr{stop}, tail}, stop, r, False{}),
    append.nohit(pre, SCon{Chr{stop}, tail}, stop, SNil{}, h)) : {_ == (pre, tail) : String & String}
  %Equal.sym(Bool, U32.is_eq(stop, stop), True{}, e) : {U.take_to.go(tail, stop, SCon{Chr{stop}, r}, _) == (pre, tail) : String & String}
  Equal.trans(String & String, U.take_to.go(tail, stop, SCon{Chr{stop}, r}, True{}), (String.reverse(r), tail), (pre, tail), checked.cut(tail, stop, r, stop),
    Equal.cong(String, String & String, s => (s, tail), String.reverse(r), pre, rev.rev(pre)))

def absent(+s: String, +stop: U32, h: S.Clean(Chr{stop}, s)) -> {U.take_to(s, stop) == (s, SNil{}) : String & String}:
  Equal.trans(String & String, U.take_to(s, stop), U.take_to(s ++ SNil{}, stop), (s, SNil{}),
    Equal.cong(String, String & String, text => U.take_to(text, stop), s, s ++ SNil{}, Equal.sym(String, s ++ SNil{}, s, S.append.nil(s))),
    Equal.trans(String & String, U.take_to(s ++ SNil{}, stop), (String.reverse(String.reverse(s)), SNil{}), (s, SNil{}),
      append.nohit(s, SNil{}, stop, SNil{}, h), Equal.cong(String, String & String, x => (x, SNil{}), String.reverse(String.reverse(s)), s, rev.rev(s))))
 
def no.has(+s: String, +stop: U32, clean: S.Clean(Chr{stop}, s)) -> {U.has(s, stop) == False{} : Bool}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}:
      (e, rest) = clean
      %Equal.sym(Bool, U32.is_eq(c, stop), False{}, e) : {Bool.or(_, U.has(t, stop)) == False{} : Bool}
      no.has(t, stop, rest)
 
def has.after(+pre: String, +s: String, +stop: U32, clean: S.Clean(Chr{stop}, pre), here: {U32.is_eq(stop, stop) == True{} : Bool}) ->
  {U.has(pre ++ SCon{Chr{stop}, s}, stop) == True{} : Bool}:
  match pre:
    case SNil{}:
      %Equal.sym(Bool, U32.is_eq(stop, stop), True{}, here) : {Bool.or(_, U.has(s, stop)) == True{} : Bool}
      {==}
    case SCon{Chr{+c}, +t}:
      (e, rest) = clean
      %Equal.sym(Bool, U32.is_eq(c, stop), False{}, e) : {Bool.or(_, U.has(t ++ SCon{Chr{stop}, s}, stop)) == True{} : Bool}
      has.after(t, s, stop, rest, here)

def bracket.host(+h: String, +ps: String, clean: S.Clean(']', h)) -> {U.has(h ++ SCon{']', ps}, 93) == True{} : Bool}:
  has.after(h, ps, 93, clean, {==})

