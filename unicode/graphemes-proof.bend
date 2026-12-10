import Base
import ./unicode.bend as U
import ./tables.bend as T

def concat(clusters: List<&2, String>) -> String:
  match clusters:
    case Nil{}:
      ""
    case Con{s, tail}:
      s ++ concat(tail)

def joined(out: List<&2, String>, tail: String) -> String:
  match out:
    case Nil{}:
      tail
    case Con{s, more}:
      joined(more, s ++ tail)

def reverse_concat(out: List<&2, String>, +acc: List<&2, String>) ->
    {concat(List.reverse.go(&2, String, out, acc)) == joined(out, concat(acc)) : String}:
  match out:
    case Nil{}:
      {==}
    case Con{s, more}:
      reverse_concat(more, Con{s, acc})

def append_nil(+s: String) -> {s ++ "" == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      Equal.cong(String, String, x => SCon{h, x}, t ++ "", t, append_nil(t))

def reverse_tail(+s: String, +a: String, +b: String) ->
    {String.reverse.go(s, a ++ b) == String.reverse.go(s, a) ++ b : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      reverse_tail(t, SCon{h, a}, b)

def content(st: U.Gr, remaining: String) -> String:
  U.Gr{p, ri, ep, incb, cur, out} = st
  joined(out, String.reverse.go(cur, remaining))

def cut(b: Bool, +q: U32, +ri: Bool, +ep: U32, +incb: U32, +c: U32, +cur: String, +out: List<&2, String>, +tail: String) ->
    {content(U.gr.cut(b, q, ri, ep, incb, c, cur, out), tail) == joined(out, String.reverse.go(cur, SCon{Chr{c}, tail})) : String}:
  match b:
    case False{}:
      {==}
    case True{}:
      Equal.cong(String, String, s => joined(out, s), String.reverse(cur) ++ SCon{Chr{c}, tail}, String.reverse.go(cur, SCon{Chr{c}, tail}),
        Equal.sym(String, String.reverse.go(cur, SCon{Chr{c}, tail}), String.reverse(cur) ++ SCon{Chr{c}, tail}, reverse_tail(cur, "", SCon{Chr{c}, tail})))

def step(st: U.Gr, +c: U32, +tail: String) ->
    {content(U.gr.step(st, c), tail) == content(st, SCon{Chr{c}, tail}) : String}:
  U.Gr{+p, +ri, +ep, +incb, cur, out} = st
  +q = T.gb(c)
  cut(U.brk(p, q, ri, ep, incb), q, U.next.ri(p, q, ri), U.next.ep(q, ep), U.next.incb(q, incb), c, cur, out, tail)

def finish(st: U.Gr) -> {concat(U.gr.go("", st)) == content(st, "") : String}:
  U.Gr{p, ri, ep, incb, +cur, +out} = st
  Equal.trans(String, concat(List.reverse(&2, String, Con{String.reverse(cur), out})), joined(out, String.reverse(cur) ++ ""), joined(out, String.reverse(cur)),
    reverse_concat(out, Con{String.reverse(cur), Nil{}}),
    Equal.cong(String, String, s => joined(out, s), String.reverse(cur) ++ "", String.reverse(cur), append_nil(String.reverse(cur))))

def walk(s: String, +st: U.Gr) -> {concat(U.gr.go(s, st)) == content(st, s) : String}:
  match s:
    case SNil{}:
      finish(st)
    case SCon{Chr{+c}, +tail}:
      Equal.trans(String, concat(U.gr.go(tail, U.gr.step(st, c))), content(U.gr.step(st, c), tail), content(st, SCon{Chr{c}, tail}),
        walk(tail, U.gr.step(st, c)), step(st, c, tail))

def exact(+s: String) -> {concat(U.graphemes(s)) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, t}:
      +q = T.gb(c)
      walk(t, U.Gr{q, U.next.ri(0, q, False{}), U.next.ep(q, 0), U.next.incb(q, 0), SCon{Chr{c}, SNil{}}, Nil{}})
