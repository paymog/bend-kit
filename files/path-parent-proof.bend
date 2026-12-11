import Base
import ./files.bend as F
import ./path-segments-proof.bend as S
import ./path-stack-proof.bend as K
import ./path-render-proof.bend as R
import ./path-join-proof.bend as J

def rev(xs: S.Parts()) -> S.Parts():
  List.reverse(&2, String, xs)

def rev_acc(+xs: S.Parts(), +a: S.Parts(), +b: S.Parts()) ->
    {List.reverse.go(&2, String, xs, S.cat_parts(a, b)) == S.cat_parts(List.reverse.go(&2, String, xs, a), b) : S.Parts()}:
  match xs:
    case Nil{}: {==}
    case Con{+h, +t}: rev_acc(t, Con{h, a}, b)

def rev_source(+a: S.Parts(), +b: S.Parts(), +acc: S.Parts()) ->
    {List.reverse.go(&2, String, S.cat_parts(a, b), acc) == List.reverse.go(&2, String, b, List.reverse.go(&2, String, a, acc)) : S.Parts()}:
  match a:
    case Nil{}: {==}
    case Con{+h, +t}: rev_source(t, b, Con{h, acc})

def rev_cat(+a: S.Parts(), +b: S.Parts()) -> {rev(S.cat_parts(a, b)) == S.cat_parts(rev(b), rev(a)) : S.Parts()}:
  Equal.trans(S.Parts(), rev(S.cat_parts(a, b)), List.reverse.go(&2, String, b, rev(a)), S.cat_parts(rev(b), rev(a)),
    rev_source(a, b, Nil{}), rev_acc(b, Nil{}, rev(a)))

def rev_back(+xs: S.Parts()) -> {rev(rev(xs)) == xs : S.Parts()}:
  match xs:
    case Nil{}: {==}
    case Con{+h, +t}:
      %Equal.sym(S.Parts(), List.reverse.go(&2, String, t, [h]), S.cat_parts(rev(t), [h]), rev_acc(t, Nil{}, [h])) :
        {rev(_) == Con{h, t} : S.Parts()}
      %Equal.sym(S.Parts(), rev(S.cat_parts(rev(t), [h])), Con{h, rev(rev(t))}, rev_cat(rev(t), [h])) :
        {_ == Con{h, t} : S.Parts()}
      Equal.cong(S.Parts(), S.Parts(), ys => Con{h, ys}, rev(rev(t)), t, rev_back(t))

def last_go(+xs: S.Parts(), +h: String, prev: String) ->
    {List.last.go(&2, String, S.cat_parts(xs, [h]), prev) == h : String}:
  match xs:
    case Nil{}: {==}
    case Con{c, t}: last_go(t, h, c)

def last_cat(+xs: S.Parts(), +h: String) -> {List.last(&2, String, S.cat_parts(xs, [h])) == Some{h} : Maybe<&2, String>}:
  match xs:
    case Nil{}: {==}
    case Con{+c, +t}:
      Equal.cong(String, Maybe<&2, String>, z => Some{z}, List.last.go(&2, String, S.cat_parts(t, [h]), c), h, last_go(t, h, c))

def last_rev(+h: String, +t: S.Parts()) -> {List.last(&2, String, rev(Con{h, t})) == Some{h} : Maybe<&2, String>}:
  %Equal.sym(S.Parts(), List.reverse.go(&2, String, t, [h]), S.cat_parts(rev(t), [h]), rev_acc(t, Nil{}, [h])) :
    {List.last(&2, String, _) == Some{h} : Maybe<&2, String>}
  last_cat(rev(t), h)

def last_rev_abs(+h: String, +t: S.Parts()) -> {List.last(&2, String, Con{"", rev(Con{h, t})}) == Some{h} : Maybe<&2, String>}:
  %Equal.sym(S.Parts(), List.reverse.go(&2, String, t, [h]), S.cat_parts(rev(t), [h]), rev_acc(t, Nil{}, [h])) :
    {Some{List.last.go(&2, String, _, "")} == Some{h} : Maybe<&2, String>}
  Equal.cong(String, Maybe<&2, String>, z => Some{z}, List.last.go(&2, String, S.cat_parts(rev(t), [h]), ""), h, last_go(rev(t), h, ""))

def no_dot_aux(a: Bool, b: Bool, e: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a b:
    case _ False{}: {==}
    case True{} True{}: e
    case False{} True{}: e

def no_dot(+abs: Bool, +h: String, +t: S.Parts(), e: K.Entry<abs, h, t>) -> {String.eq(h, ".") == False{} : Bool}:
  match e:
    case K.PathOrdinary{k, d}: no_dot_aux(String.eq(h, ""), String.eq(h, "."), k)
    case K.PathAbove{r, p, ts}:
      %Equal.sym(String, h, "..", p) : {String.eq(_, ".") == False{} : Bool}
      {==}

def named(+abs: Bool, +h: String, +t: S.Parts(), e: K.Entry<abs, h, t>) -> {F.path.file_name.fin(Some{h}) == h : String}:
  %Equal.sym(Bool, String.eq(h, "."), False{}, no_dot(abs, h, t, e)) : {Bool.pick(String, _, "", h) == h : String}
  {==}

def part_abs(+h: String, a: R.Part(h)) -> {F.path.is_absolute(h) == False{} : Bool}:
  match h:
    case SNil{}: {==}
    case SCon{+c, +s}:
      %Equal.sym(Bool, Char.is_eq(c, '/'), False{}, R.head_free(c, s, a)) : {String.starts_with.go.if("", s, _) == False{} : Bool}
      {==}

def combine(+par: String, +abs: Bool, +h: String, +t: S.Parts(), +ec: K.Entry<abs, h, t>,
    +hf: S.SlashFree(h), ea: {F.path.is_absolute(par) == abs : Bool}, es: {K.run(S.split(par), Nil{}, abs) == t : S.Parts()}) ->
    {F.path.normalize(F.path.join(par, h)) == R.final(abs, Con{h, t}) : String}:
  %Equal.sym(String, F.path.normalize(F.path.join(par, h)), J.resolve(par, h), J.joined(par, h)) :
    {_ == R.final(abs, Con{h, t}) : String}
  %Equal.sym(Bool, F.path.is_absolute(h), False{}, part_abs(h, R.part(abs, h, t, ec, hf))) :
    {J.resolve_if(_, par, h) == R.final(abs, Con{h, t}) : String}
  %Equal.sym(Bool, F.path.is_absolute(par), abs, ea) :
    {R.final(_, K.run(S.split(h), K.run(S.split(par), Nil{}, _), _)) == R.final(abs, Con{h, t}) : String}
  %Equal.sym(S.Parts(), K.run(S.split(par), Nil{}, abs), t, es) :
    {R.final(abs, K.run(S.split(h), _, abs)) == R.final(abs, Con{h, t}) : String}
  %Equal.sym(S.Parts(), S.split(h), [h], S.singleton(h, hf)) :
    {R.final(abs, K.run(_, t, abs)) == R.final(abs, Con{h, t}) : String}
  Equal.cong(S.Parts(), String, ys => R.final(abs, ys), K.step(h, t, abs), Con{h, t}, K.accepted(abs, h, t, ec))

def canonical_parent(+abs: Bool, +h: String, +t: S.Parts(), ec: K.Entry<abs, h, t>, hf: S.SlashFree(h),
    tc: K.Canonical(abs, t), vw: {F.path.is_absolute(R.final(abs, t)) == abs : Bool} &
      {S.split(R.final(abs, t)) == R.segments_flag(abs, rev(t)) : S.Parts()}) ->
    {F.path.normalize(F.path.join(R.final(abs, t), h)) == R.final(abs, Con{h, t}) : String}:
  (ea, er) = vw
  +p = R.final(abs, t)
  +xs = rev(t)
  +e : {K.run(S.split(p), Nil{}, abs) == t : S.Parts()} = (
    %Equal.sym(S.Parts(), S.split(p), R.segments_flag(abs, xs), er) : {K.run(_, Nil{}, abs) == t : S.Parts()}
    Equal.trans(S.Parts(), K.run(R.segments_flag(abs, xs), Nil{}, abs), K.run(xs, Nil{}, abs), t,
      R.ignore_sentinels(abs, xs), K.replay(t, Nil{}, abs, tc)))
  combine(p, abs, h, t, ec, hf, ea, e)

# The basename still comes from the original split; the parent drops its root sentinel.
def parent_of(+abs: Bool, xs: S.Parts()) -> String:
  R.render(abs, rev(List.tail(&2, String, rev(F.path.parent.parts(abs, xs)))))

def from_parts(+abs: Bool, +h: String, +t: S.Parts(), +raw: S.Parts(), +ec: K.Entry<abs, h, t>, hf: S.SlashFree(h), +tc: K.Canonical(abs, t),
    name: {List.last(&2, String, raw) == Some{h} : Maybe<&2, String>}) ->
    {F.path.normalize(F.path.join(R.render(abs, rev(List.tail(&2, String, rev(rev(Con{h, t}))))),
      F.path.file_name.fin(List.last(&2, String, raw)))) == R.final(abs, Con{h, t}) : String}:
  %Equal.sym(S.Parts(), rev(rev(Con{h, t})), Con{h, t}, rev_back(Con{h, t})) :
    {F.path.normalize(F.path.join(R.render(abs, rev(List.tail(&2, String, _))),
      F.path.file_name.fin(List.last(&2, String, raw)))) == R.final(abs, Con{h, t}) : String}
  %Equal.sym(Maybe<&2, String>, List.last(&2, String, raw), Some{h}, name) :
    {F.path.normalize(F.path.join(R.final(abs, t), F.path.file_name.fin(_))) == R.final(abs, Con{h, t}) : String}
  %Equal.sym(String, F.path.file_name.fin(Some{h}), h, named(abs, h, t, ec)) :
    {F.path.normalize(F.path.join(R.final(abs, t), _)) == R.final(abs, Con{h, t}) : String}
  canonical_parent(abs, h, t, ec, hf, tc, R.view(abs, rev(t), R.reverse_ok(t, Nil{}, abs, tc, Unit{})))

def absolute_empty(abs: Bool, xs: S.Parts()) -> S.Parts():
  match abs:
    case True{}: Con{"", xs}
    case False{}: xs

def flag_rev(+t: S.Parts(), +h: String, +rest: S.Parts(), +abs: Bool) ->
    {R.segments_flag(abs, List.reverse.go(&2, String, t, Con{h, rest})) ==
      absolute_empty(abs, List.reverse.go(&2, String, t, Con{h, rest})) : S.Parts()}:
  match t:
    case Nil{}:
      match abs:
        case True{}: {==}
        case False{}: {==}
    case Con{+c, +cs}: flag_rev(cs, c, Con{h, rest}, abs)

def from_stack(+abs: Bool, +xs: S.Parts(), c: K.Canonical(abs, xs)) ->
    {F.path.normalize(F.path.join(parent_of(abs, R.segments_flag(abs, rev(xs))),
      F.path.file_name.fin(List.last(&2, String, R.segments_flag(abs, rev(xs)))))) == R.final(abs, xs) : String}:
  match abs xs:
    case True{} Nil{}: {==}
    case False{} Nil{}: {==}
    case True{} Con{+h, +t}:
      (hc, hf, tc) = c
      %Equal.sym(S.Parts(), R.segments_flag(True{}, rev(Con{h, t})), Con{"", rev(Con{h, t})}, flag_rev(t, h, Nil{}, True{})) :
        {F.path.normalize(F.path.join(parent_of(True{}, _),
          F.path.file_name.fin(List.last(&2, String, _)))) == R.final(True{}, Con{h, t}) : String}
      from_parts(True{}, h, t, Con{"", rev(Con{h, t})}, hc, hf, tc, last_rev_abs(h, t))
    case False{} Con{+h, +t}:
      (hc, hf, tc) = c
      %Equal.sym(S.Parts(), R.segments_flag(False{}, rev(Con{h, t})), rev(Con{h, t}), flag_rev(t, h, Nil{}, False{})) :
        {F.path.normalize(F.path.join(parent_of(False{}, _),
          F.path.file_name.fin(List.last(&2, String, _)))) == R.final(False{}, Con{h, t}) : String}
      from_parts(False{}, h, t, rev(Con{h, t}), hc, hf, tc, last_rev(h, t))

def bridge(+abs: Bool, +xs: S.Parts(), c: K.Canonical(abs, xs),
    v: {F.path.is_absolute(R.final(abs, xs)) == abs : Bool} & {S.split(R.final(abs, xs)) == R.segments_flag(abs, rev(xs)) : S.Parts()}) ->
    {F.path.normalize(F.path.join(parent_of(F.path.is_absolute(R.final(abs, xs)), S.split(R.final(abs, xs))),
      F.path.file_name.fin(List.last(&2, String, S.split(R.final(abs, xs)))))) == R.final(abs, xs) : String}:
  (ae, se) = v
  +n = R.final(abs, xs)
  %Equal.sym(Bool, F.path.is_absolute(n), abs, ae) :
    {F.path.normalize(F.path.join(parent_of(_, S.split(n)),
      F.path.file_name.fin(List.last(&2, String, S.split(n))))) == n : String}
  %Equal.sym(S.Parts(), S.split(n), R.segments_flag(abs, rev(xs)), se) :
    {F.path.normalize(F.path.join(parent_of(abs, _),
      F.path.file_name.fin(List.last(&2, String, _)))) == n : String}
  from_stack(abs, xs, c)

def reconstruct(+p: String) -> {F.path.normalize(F.path.join(F.path.parent(p), F.path.file_name(p))) == F.path.normalize(p) : String}:
  +abs = F.path.is_absolute(p)
  +xs = K.run(S.split(p), Nil{}, abs)
  +c = R.normalized(p)
  bridge(abs, xs, c, R.view(abs, rev(xs), R.reverse_ok(xs, Nil{}, abs, c, Unit{})))
