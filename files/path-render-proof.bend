import Base
import ./files.bend as F
import ./path-segments-proof.bend as S
import ./path-stack-proof.bend as K
import bend-mathlib@0.8.0.0/bool.bend as BoolP

def Part(+s: String) -> Data:
  match s:
    case SNil{}: Empty
    case SCon{h, t}: S.SlashFree(SCon{h, t})

def PartsOk(+xs: S.Parts()) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{+h, +t}: +Sigma<Part(h), _ => PartsOk(t)>

def ordinary(+s: String, sf: S.SlashFree(s), k: {K.skip(s) == False{} : Bool}) -> Part(s):
  match s:
    case SNil{}: BoolP.true_ne_false()(k)
    case SCon{h, t}: sf

def part(+abs: Bool, +s: String, +t: S.Parts(), e: K.Entry<abs, s, t>, sf: S.SlashFree(s)) -> Part(s):
  match e:
    case K.PathOrdinary{k, d}: ordinary(s, sf, k)
    case K.PathAbove{r, p, a}:
      %Equal.sym(String, s, "..", p) : Part(_)
      ({==}, {==}, Unit{})

def reverse_ok(+xs: S.Parts(), +acc: S.Parts(), +abs: Bool, c: K.Canonical(abs, xs), a: PartsOk(acc)) ->
    PartsOk(List.reverse.go(&2, String, xs, acc)):
  match xs:
    case Nil{}: a
    case Con{+h, +t}:
      (e, hf, tc) = c
      reverse_ok(t, Con{h, acc}, abs, tc, (part(abs, h, t, e, hf), a))

def free_part(+s: String, p: Part(s)) -> S.SlashFree(s):
  match s:
    case SNil{}: Unit{}
    case SCon{h, t}: p

def free(+xs: S.Parts(), a: PartsOk(xs)) -> S.AllFree(xs):
  match xs:
    case Nil{}: Unit{}
    case Con{+h, +t}:
      (p, tail) = a
      (free_part(h, p), free(t, tail))

def render(abs: Bool, xs: S.Parts()) -> String:
  F.path.norm.fin(abs, String.join(xs, "/"))

def final(+abs: Bool, xs: S.Parts()) -> String:
  render(abs, List.reverse(&2, String, xs))

def segments_flag(abs: Bool, +xs: S.Parts()) -> S.Parts():
  match abs xs:
    case True{} Nil{}: ["", ""]
    case True{} Con{h, t}: Con{"", Con{h, t}}
    case False{} Nil{}: ["."]
    case False{} Con{h, t}: Con{h, t}

def join_head(+xs: S.Parts(), +c: Char, +s: String) ->
    {String.join(Con{SCon{c, s}, xs}, "/") == SCon{c, String.join(Con{s, xs}, "/")} : String}:
  match xs:
    case Nil{}: {==}
    case Con{h, t}: {==}

def head_free(+c: Char, +s: String, p: S.SlashFree(SCon{c, s})) -> {Char.is_eq(c, '/') == False{} : Bool}:
  (e, t) = p
  e

def relative_parts(+h: String, +t: S.Parts(), +hf: Part(h), tf: PartsOk(t)) ->
    {F.path.is_absolute(render(False{}, Con{h, t})) == False{} : Bool} &
    {S.split(render(False{}, Con{h, t})) == Con{h, t} : S.Parts()}:
  match h:
    case SNil{}:
      Empty.absurd({F.path.is_absolute(render(False{}, Con{"", t})) == False{} : Bool} &
        {S.split(render(False{}, Con{"", t})) == Con{"", t} : S.Parts()}, hf)
    case SCon{+c, +s}:
      +u : String = SCon{c, String.join(Con{s, t}, "/")}
      +eq = join_head(t, c, s)
      +parts : S.Parts() = Con{SCon{c, s}, t}
      +hit : {S.split(String.join(parts, "/")) == parts : S.Parts()} = S.join_head(t, SCon{c, s}, hf, free(t, tf))
      %Equal.sym(String, String.join(parts, "/"), u, eq) :
        {F.path.is_absolute(F.path.norm.fin(False{}, _)) == False{} : Bool} &
        {S.split(F.path.norm.fin(False{}, _)) == parts : S.Parts()}
      ((%Equal.sym(Bool, Char.is_eq(c, '/'), False{}, head_free(c, s, hf)) :
        {String.starts_with.go.if("", String.join(Con{s, t}, "/"), _) == False{} : Bool}; {==}),
       (%eq : {S.split(_) == parts : S.Parts()}; hit))

def absolute_parts(+h: String, +t: S.Parts(), hf: Part(h), tf: PartsOk(t)) ->
    {S.split(render(True{}, Con{h, t})) == Con{"", Con{h, t}} : S.Parts()}:
  %Equal.sym(S.Parts(), S.split(String.join(Con{h, t}, "/")), Con{h, t}, S.join_head(t, h, free_part(h, hf), free(t, tf))) :
    {Con{"", _} == Con{"", Con{h, t}} : S.Parts()}
  {==}

def view(+abs: Bool, +xs: S.Parts(), ok: PartsOk(xs)) ->
    {F.path.is_absolute(render(abs, xs)) == abs : Bool} &
    {S.split(render(abs, xs)) == segments_flag(abs, xs) : S.Parts()}:
  match abs xs:
    case True{} Nil{}: ({==}, {==})
    case False{} Nil{}: ({==}, {==})
    case True{} Con{+h, +t}:
      (hf, tf) = ok
      ({==}, absolute_parts(h, t, hf, tf))
    case False{} Con{+h, +t}:
      (hf, tf) = ok
      relative_parts(h, t, hf, tf)

def ignore_sentinels(+abs: Bool, +xs: S.Parts()) ->
    {K.run(segments_flag(abs, xs), Nil{}, abs) == K.run(xs, Nil{}, abs) : S.Parts()}:
  match abs xs:
    case True{} Nil{}: {==}
    case False{} Nil{}: {==}
    case True{} Con{h, t}: {==}
    case False{} Con{h, t}: {==}

def normal_render(+abs: Bool, +xs: S.Parts(), v: {F.path.is_absolute(render(abs, xs)) == abs : Bool} &
    {S.split(render(abs, xs)) == segments_flag(abs, xs) : S.Parts()}) ->
    {F.path.normalize(render(abs, xs)) == final(abs, K.run(xs, Nil{}, abs)) : String}:
  (a, b) = v
  %Equal.sym(Bool, F.path.is_absolute(render(abs, xs)), abs, a) :
    {final(_, K.run(S.split(render(abs, xs)), Nil{}, _)) == final(abs, K.run(xs, Nil{}, abs)) : String}
  %Equal.sym(S.Parts(), S.split(render(abs, xs)), segments_flag(abs, xs), b) :
    {final(abs, K.run(_, Nil{}, abs)) == final(abs, K.run(xs, Nil{}, abs)) : String}
  Equal.cong(S.Parts(), String, ys => final(abs, ys), K.run(segments_flag(abs, xs), Nil{}, abs), K.run(xs, Nil{}, abs), ignore_sentinels(abs, xs))

def stable(+abs: Bool, +xs: S.Parts(), +ok: K.Canonical(abs, xs)) -> {F.path.normalize(final(abs, xs)) == final(abs, xs) : String}:
  +ys = List.reverse(&2, String, xs)
  Equal.trans(String, F.path.normalize(final(abs, xs)), final(abs, K.run(ys, Nil{}, abs)), final(abs, xs),
    normal_render(abs, ys, view(abs, ys, reverse_ok(xs, Nil{}, abs, ok, Unit{}))),
    Equal.cong(S.Parts(), String, zs => final(abs, zs), K.run(ys, Nil{}, abs), xs, K.replay(xs, Nil{}, abs, ok)))

def normalized(+p: String) -> K.Canonical(F.path.is_absolute(p), K.run(S.split(p), Nil{}, F.path.is_absolute(p))):
  K.run_ok(S.split(p), Nil{}, F.path.is_absolute(p), S.no_slashes(p), Unit{})

def idem(+p: String) -> {F.path.normalize(F.path.normalize(p)) == F.path.normalize(p) : String}:
  +abs = F.path.is_absolute(p)
  stable(abs, K.run(S.split(p), Nil{}, abs), normalized(p))
