import Base
import bend-kit-unicode@0.1.0.0/unicode.bend as U
import bend-kit-unicode@0.1.0.0/tables.bend as G

def Clusters() -> Data:
  List<&2, String>

def cat(a: Clusters(), b: Clusters()) -> Clusters():
  List.append(&2, String, a, b)

def rev(xs: Clusters()) -> Clusters():
  List.reverse(&2, String, xs)

def cat_string_nil(+s: String) -> {String.append(s, "") == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{+h, +t}: Equal.cong(String, String, u => SCon{h, u}, String.append(t, ""), t, cat_string_nil(t))

def cat_nil(+xs: Clusters()) -> {cat(xs, Nil{}) == xs : Clusters()}:
  match xs:
    case Nil{}: {==}
    case Con{+h, +t}: Equal.cong(Clusters(), Clusters(), v => Con{h, v}, cat(t, Nil{}), t, cat_nil(t))

def rev_acc(+xs: Clusters(), +a: Clusters(), +b: Clusters()) ->
    {List.reverse.go(&2, String, xs, cat(a, b)) == cat(List.reverse.go(&2, String, xs, a), b) : Clusters()}:
  match xs:
    case Nil{}: {==}
    case Con{+h, +t}: rev_acc(t, Con{h, a}, b)

def rev_source(+a: Clusters(), +b: Clusters(), +acc: Clusters()) ->
    {List.reverse.go(&2, String, cat(a, b), acc) == List.reverse.go(&2, String, b, List.reverse.go(&2, String, a, acc)) : Clusters()}:
  match a:
    case Nil{}: {==}
    case Con{+h, +t}: rev_source(t, b, Con{h, acc})

def rev_cat(+a: Clusters(), +b: Clusters()) -> {rev(cat(a, b)) == cat(rev(b), rev(a)) : Clusters()}:
  Equal.trans(Clusters(), rev(cat(a, b)), List.reverse.go(&2, String, b, rev(a)), cat(rev(b), rev(a)),
    rev_source(a, b, Nil{}), rev_acc(b, Nil{}, rev(a)))

def seed(+c: U32) -> U.Gr:
  +q = G.gb(c)
  U.Gr{q, U.next.ri(0, q, False{}), U.next.ep(q, 0), U.next.incb(q, 0), SCon{Chr{c}, SNil{}}, Nil{}}

def scan(s: String, z: U.Gr) -> U.Gr:
  match s:
    case SNil{}: z
    case SCon{Chr{+c}, t}: scan(t, U.gr.step(z, c))

def scan_cat(+a: String, +b: String, +z: U.Gr) -> {scan(String.append(a, b), z) == scan(b, scan(a, z)) : U.Gr}:
  match a:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}: scan_cat(t, b, U.gr.step(z, c))

def closed(z: U.Gr) -> Clusters():
  match z:
    case U.Gr{p, ri, ep, i, cur, out}: Con{String.reverse(cur), out}

def finish(z: U.Gr) -> Clusters():
  rev(closed(z))

def go(+s: String, +z: U.Gr) -> {U.gr.go(s, z) == finish(scan(s, z)) : Clusters()}:
  match s:
    case SNil{}:
      match z:
        case U.Gr{p, ri, ep, i, cur, out}: {==}
    case SCon{Chr{+c}, +t}: go(t, U.gr.step(z, c))

def opened(+c: U32, +t: String) -> {U.graphemes(SCon{Chr{c}, t}) == finish(scan(t, seed(c))) : Clusters()}:
  go(t, seed(c))

def pushed(z: U.Gr, back: Clusters()) -> U.Gr:
  match z:
    case U.Gr{p, ri, ep, i, cur, out}: U.Gr{p, ri, ep, i, cur, cat(out, back)}

def step_push_at(b: Bool, +q: U32, +ri: Bool, +ep: U32, +i: U32, +c: U32,
    +cur: String, +out: Clusters(), +back: Clusters()) ->
    {U.gr.cut(b, q, ri, ep, i, c, cur, cat(out, back)) == pushed(U.gr.cut(b, q, ri, ep, i, c, cur, out), back) : U.Gr}:
  match b:
    case True{}: {==}
    case False{}: {==}

def step_push(+z: U.Gr, +c: U32, +back: Clusters()) -> {U.gr.step(pushed(z, back), c) == pushed(U.gr.step(z, c), back) : U.Gr}:
  match z:
    case U.Gr{+p, +ri, +ep, +i, +cur, +out}:
      +q = G.gb(c)
      step_push_at(U.brk(p, q, ri, ep, i), q, U.next.ri(p, q, ri), U.next.ep(q, ep), U.next.incb(q, i), c, cur, out, back)

def scan_push(+s: String, +z: U.Gr, +back: Clusters()) -> {scan(s, pushed(z, back)) == pushed(scan(s, z), back) : U.Gr}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}:
      %Equal.sym(U.Gr, U.gr.step(pushed(z, back), c), pushed(U.gr.step(z, c), back), step_push(z, c, back)) :
        {scan(t, _) == pushed(scan(t, U.gr.step(z, c)), back) : U.Gr}
      scan_push(t, U.gr.step(z, c), back)

def finish_push(+z: U.Gr, +back: Clusters()) -> {finish(pushed(z, back)) == cat(rev(back), finish(z)) : Clusters()}:
  match z:
    case U.Gr{p, ri, ep, i, +cur, +out}: rev_cat(Con{String.reverse(cur), out}, back)

def finish_scan_push(+s: String, +z: U.Gr, +back: Clusters()) ->
    {finish(scan(s, pushed(z, back))) == cat(rev(back), finish(scan(s, z))) : Clusters()}:
  %Equal.sym(U.Gr, scan(s, pushed(z, back)), pushed(scan(s, z), back), scan_push(s, z, back)) :
    {finish(_) == cat(rev(back), finish(scan(s, z))) : Clusters()}
  finish_push(scan(s, z), back)

# The first right character starts from the same state as a standalone string;
# the left state's completed cluster is committed before it.
def Cut(+z: U.Gr, +c: U32) -> Data:
  {U.gr.step(z, c) == pushed(seed(c), closed(z)) : U.Gr}

def Boundary(+a: String, +b: String) -> Data:
  match a b:
    case SCon{Chr{+c}, +t} SCon{Chr{+d}, rest}: Cut(scan(t, seed(c)), d)
    case _ _: Unit

def concatenate(+a: String, +b: String, e: Boundary(a, b)) ->
    {U.graphemes(String.append(a, b)) == cat(U.graphemes(a), U.graphemes(b)) : Clusters()}:
  match a b:
    case SNil{} _: {==}
    case SCon{Chr{+c}, +t} SNil{}:
      %Equal.sym(String, String.append(t, ""), t, cat_string_nil(t)) :
        {U.graphemes(SCon{Chr{c}, _}) == cat(U.graphemes(SCon{Chr{c}, t}), Nil{}) : Clusters()}
      Equal.sym(Clusters(), cat(U.graphemes(SCon{Chr{c}, t}), Nil{}), U.graphemes(SCon{Chr{c}, t}), cat_nil(U.graphemes(SCon{Chr{c}, t})))
    case SCon{Chr{+c}, +s} SCon{Chr{+d}, +t}:
      +z = scan(s, seed(c))
      +b1 : String = SCon{Chr{d}, t}
      %Equal.sym(Clusters(), U.graphemes(SCon{Chr{c}, String.append(s, b1)}), finish(scan(String.append(s, b1), seed(c))), opened(c, String.append(s, b1))) :
        {_ == cat(U.graphemes(SCon{Chr{c}, s}), U.graphemes(b1)) : Clusters()}
      %Equal.sym(U.Gr, scan(String.append(s, b1), seed(c)), scan(b1, z), scan_cat(s, b1, seed(c))) :
        {finish(_) == cat(U.graphemes(SCon{Chr{c}, s}), U.graphemes(b1)) : Clusters()}
      %Equal.sym(U.Gr, U.gr.step(z, d), pushed(seed(d), closed(z)), e) :
        {finish(scan(t, _)) == cat(U.graphemes(SCon{Chr{c}, s}), U.graphemes(b1)) : Clusters()}
      %Equal.sym(Clusters(), U.graphemes(SCon{Chr{c}, s}), finish(z), opened(c, s)) :
        {finish(scan(t, pushed(seed(d), closed(z)))) == cat(_, U.graphemes(b1)) : Clusters()}
      %Equal.sym(Clusters(), U.graphemes(b1), finish(scan(t, seed(d))), opened(d, t)) :
        {finish(scan(t, pushed(seed(d), closed(z)))) == cat(finish(z), _) : Clusters()}
      finish_scan_push(t, seed(d), closed(z))

# An independent boundary preserves the grapheme lists of both pieces.
def Split(+a: String, +b: String) -> Data:
  {U.graphemes(String.append(a, b)) == cat(U.graphemes(a), U.graphemes(b)) : Clusters()}
