import Base
import ./files.bend as F
import ./path-segments-proof.bend as S

def skip(+s: String) -> Bool:
  Bool.or(String.eq(s, ""), String.eq(s, "."))

def up(s: String) -> Bool:
  String.eq(s, "..")

def step(+s: String, xs: S.Parts(), abs: Bool) -> S.Parts():
  F.path.norm.step(skip(s), up(s), s, xs, abs)

def run(input: S.Parts(), stack: S.Parts(), abs: Bool) -> S.Parts():
  F.path.norm.go(input, stack, abs)

def Parents(+xs: S.Parts()) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{+h, +t}: +Sigma<{h == ".." : String}, _ => Parents(t)>

type Entry<-abs: Bool, -s: String, -t: S.Parts()> is Data:
  PathOrdinary{kept: {skip(s) == False{} : Bool}, down: {up(s) == False{} : Bool}}
  PathAbove{rel: {abs == False{} : Bool}, dotdot: {s == ".." : String}, parents: Parents(t)}

def Canonical(+abs: Bool, +xs: S.Parts()) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{+h, +t}: +Sigma<Entry<abs, h, t>, _ => +Sigma<S.SlashFree(h), _ => Canonical(abs, t)>>

def above(+xs: S.Parts(), p: Parents(xs), ok: Canonical(False{}, xs)) -> Canonical(False{}, Con{"..", xs}):
  (PathAbove{{==}, {==}, p}, ({==}, {==}, Unit{}), ok)

def pop_nil(abs: Bool) -> Canonical(abs, F.path.norm.pop(Nil{}, abs)):
  match abs:
    case True{}: Unit{}
    case False{}: above(Nil{}, Unit{}, Unit{})

def pop_cons(+abs: Bool, +h: String, +t: S.Parts(), c: Entry<abs, h, t>, sf: S.SlashFree(h), tc: Canonical(abs, t)) ->
    Canonical(abs, F.path.norm.pop(Con{h, t}, abs)):
  match c:
    case PathOrdinary{kept, down}:
      %Equal.sym(Bool, up(h), False{}, down) : Canonical(abs, F.path.norm.pop.if(_, h, t))
      tc
    case PathAbove{+rel, dotdot, +p}:
      %Equal.sym(Bool, abs, False{}, rel) : Canonical(_, F.path.norm.pop(Con{h, t}, _))
      %Equal.sym(String, h, "..", dotdot) : Canonical(False{}, F.path.norm.pop(Con{_, t}, False{}))
      above(Con{"..", t}, ({==}, p), above(t, p, (%rel : Canonical(_, t); tc)))

def pop(+abs: Bool, +xs: S.Parts(), c: Canonical(abs, xs)) -> Canonical(abs, F.path.norm.pop(xs, abs)):
  match xs:
    case Nil{}: pop_nil(abs)
    case Con{+h, +t}:
      (hc, hf, tc) = c
      pop_cons(abs, h, t, hc, hf, tc)

def step_case(skip0: Bool, up0: Bool, +s: String, +xs: S.Parts(), +abs: Bool,
    k: {skip(s) == skip0 : Bool}, d: {up(s) == up0 : Bool}, sf: S.SlashFree(s), c: Canonical(abs, xs)) ->
    Canonical(abs, F.path.norm.step(skip0, up0, s, xs, abs)):
  match skip0 up0:
    case True{} _: c
    case False{} True{}: pop(abs, xs, c)
    case False{} False{}: (PathOrdinary{k, d}, sf, c)

def run_ok(+input: S.Parts(), +xs: S.Parts(), +abs: Bool, sf: S.AllFree(input), c: Canonical(abs, xs)) -> Canonical(abs, run(input, xs, abs)):
  match input:
    case Nil{}: c
    case Con{+s, +t}:
      (hf, tf) = sf
      run_ok(t, step(s, xs, abs), abs, tf, step_case(skip(s), up(s), s, xs, abs, {==}, {==}, hf, c))

def slash_free(+xs: S.Parts(), +abs: Bool, c: Canonical(abs, xs)) -> S.AllFree(xs):
  match xs:
    case Nil{}: Unit{}
    case Con{+h, +t}:
      (hc, hf, tc) = c
      (hf, slash_free(t, abs, tc))

def up_prev(+xs: S.Parts(), p: Parents(xs)) -> {F.path.norm.pop(xs, False{}) == Con{"..", xs} : S.Parts()}:
  match xs:
    case Nil{}: {==}
    case Con{+h, +t}:
      (e, tail) = p
      %Equal.sym(String, h, "..", e) : {F.path.norm.pop(Con{_, t}, False{}) == Con{"..", Con{_, t}} : S.Parts()}
      {==}

def accepted(+abs: Bool, +s: String, +xs: S.Parts(), c: Entry<abs, s, xs>) -> {step(s, xs, abs) == Con{s, xs} : S.Parts()}:
  match c:
    case PathOrdinary{k, d}:
      %Equal.sym(Bool, skip(s), False{}, k) : {F.path.norm.step(_, up(s), s, xs, abs) == Con{s, xs} : S.Parts()}
      %Equal.sym(Bool, up(s), False{}, d) : {F.path.norm.step(False{}, _, s, xs, abs) == Con{s, xs} : S.Parts()}
      {==}
    case PathAbove{rel, dotdot, p}:
      %Equal.sym(Bool, abs, False{}, rel) : {step(s, xs, _) == Con{s, xs} : S.Parts()}
      %Equal.sym(String, s, "..", dotdot) : {step(_, xs, False{}) == Con{_, xs} : S.Parts()}
      up_prev(xs, p)

def replay(+xs: S.Parts(), +acc: S.Parts(), +abs: Bool, c: Canonical(abs, xs)) ->
    {run(List.reverse.go(&2, String, xs, acc), Nil{}, abs) == run(acc, xs, abs) : S.Parts()}:
  match xs:
    case Nil{}: {==}
    case Con{+h, +t}:
      (hc, hf, tc) = c
      %accepted(abs, h, t, hc) : {run(List.reverse.go(&2, String, t, Con{h, acc}), Nil{}, abs) == run(acc, _, abs) : S.Parts()}
      replay(t, Con{h, acc}, abs, tc)

def append(+a: S.Parts(), +b: S.Parts(), +xs: S.Parts(), +abs: Bool) ->
    {run(List.append(&2, String, a, b), xs, abs) == run(b, run(a, xs, abs), abs) : S.Parts()}:
  match a:
    case Nil{}: {==}
    case Con{+h, +t}: append(t, b, step(h, xs, abs), abs)
