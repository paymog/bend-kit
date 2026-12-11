import Base
import ./files.bend as F
import ./path-segments-proof.bend as S
import ./path-stack-proof.bend as K
import ./path-render-proof.bend as R
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as BoolP

def reverse_acc(+s: String, +a: String, +b: String) ->
    {String.reverse.go(s, String.append(a, b)) == String.append(String.reverse.go(s, a), b) : String}:
  match s:
    case SNil{}: {==}
    case SCon{+h, +t}: reverse_acc(t, SCon{h, a}, b)

def reverse_source(+a: String, +b: String, +acc: String) ->
    {String.reverse.go(String.append(a, b), acc) == String.reverse.go(b, String.reverse.go(a, acc)) : String}:
  match a:
    case SNil{}: {==}
    case SCon{+h, +t}: reverse_source(t, b, SCon{h, acc})

def reverse_cat(+a: String, +b: String) ->
    {String.reverse(String.append(a, b)) == String.append(String.reverse(b), String.reverse(a)) : String}:
  Equal.trans(String, String.reverse(String.append(a, b)), String.reverse.go(b, String.reverse(a)), String.append(String.reverse(b), String.reverse(a)),
    reverse_source(a, b, ""), reverse_acc(b, "", String.reverse(a)))

def reverse_back(+s: String) -> {String.reverse(String.reverse(s)) == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{+c, +t}:
      +one : String = SCon{c, SNil{}}
      %Equal.sym(String, String.reverse.go(t, one), String.append(String.reverse(t), one), reverse_acc(t, "", one)) :
        {String.reverse(_) == SCon{c, t} : String}
      %Equal.sym(String, String.reverse(String.append(String.reverse(t), one)), SCon{c, String.reverse(String.reverse(t))}, reverse_cat(String.reverse(t), one)) :
        {_ == SCon{c, t} : String}
      Equal.cong(String, String, u => SCon{c, u}, String.reverse(String.reverse(t)), t, reverse_back(t))

def Ends(-s: String) -> Type:
  &pre: String -> {s == S.insert(pre, "") : String} & Unit

def uchar(+x: U32, h: {U32.is_eq(x, 47) == True{} : Bool}) -> {x == 47 : U32}:
  L.u32_to_nat_inj(x, 47, N.eq_of_is_eq(U32.to_nat(x), 47n,
    (%L.u32_is_eq_nat(x, 47) : {_ == True{} : Bool}; h)))

def end_view(+rev: String, +s: String, e: {String.reverse(rev) == s : String}, h: {F.path.is_absolute(rev) == True{} : Bool}) -> Ends(s):
  match rev:
    case SNil{}: Empty.absurd(Ends(s), BoolP.false_ne_true()(h))
    case SCon{Chr{+x}, +t}:
      +pre = String.reverse(t)
      +flag = U32.is_eq(x, 47)
      +test = Equal.trans(Bool, flag, F.path.is_absolute(SCon{Chr{x}, t}), True{},
        Equal.sym(Bool, F.path.is_absolute(SCon{Chr{x}, t}), flag, S.first_matches(flag, t)), h)
      (pre, (%e : {_ == S.insert(pre, "") : String};
        %Equal.sym(U32, x, 47, uchar(x, test)) : {String.reverse.go(t, SCon{Chr{_}, SNil{}}) == S.insert(pre, "") : String};
        reverse_acc(t, "", "/")), Unit{})

def ends(+s: String, h: {String.ends_with(s, "/") == True{} : Bool}) -> Ends(s):
  end_view(String.reverse(s), s, reverse_back(s), h)

def input_abs(+a: String, +b: String, h: {String.is_empty(a) == False{} : Bool}) ->
    {F.path.is_absolute(String.append(a, b)) == F.path.is_absolute(a) : Bool}:
  match a:
    case SNil{}:
      Empty.absurd({F.path.is_absolute(b) == False{} : Bool}, BoolP.true_ne_false()(h))
    case SCon{+c, +t}:
      +flag = Char.is_eq(c, '/')
      Equal.trans(Bool, F.path.is_absolute(SCon{c, String.append(t, b)}), flag, F.path.is_absolute(SCon{c, t}),
        S.first_matches(flag, String.append(t, b)), Equal.sym(Bool, F.path.is_absolute(SCon{c, t}), flag, S.first_matches(flag, t)))

def after_sep(+a: String, +b: String, +abs: Bool) ->
    {K.run(S.split(S.insert(a, b)), Nil{}, abs) == K.run(S.split(b), K.run(S.split(a), Nil{}, abs), abs) : S.Parts()}:
  %Equal.sym(S.Parts(), S.split(S.insert(a, b)), S.cat_parts(S.split(a), S.split(b)), S.split_cat(a, b)) :
    {K.run(_, Nil{}, abs) == K.run(S.split(b), K.run(S.split(a), Nil{}, abs), abs) : S.Parts()}
  K.append(S.split(a), S.split(b), Nil{}, abs)

def trailing_noop(+a: String, +abs: Bool) -> {K.run(S.split(S.insert(a, "")), Nil{}, abs) == K.run(S.split(a), Nil{}, abs) : S.Parts()}:
  after_sep(a, "", abs)

def adjacent(+pre: String, +b: String, +abs: Bool) ->
    {K.run(S.split(String.append(S.insert(pre, ""), b)), Nil{}, abs) == K.run(S.split(b), K.run(S.split(S.insert(pre, "")), Nil{}, abs), abs) : S.Parts()}:
  %Equal.sym(String, String.append(S.insert(pre, ""), b), S.insert(pre, b), S.cat_assoc(pre, "/", b)) :
    {K.run(S.split(_), Nil{}, abs) == K.run(S.split(b), K.run(S.split(S.insert(pre, "")), Nil{}, abs), abs) : S.Parts()}
  %Equal.sym(S.Parts(), K.run(S.split(S.insert(pre, "")), Nil{}, abs), K.run(S.split(pre), Nil{}, abs), trailing_noop(pre, abs)) :
    {K.run(S.split(S.insert(pre, b)), Nil{}, abs) == K.run(S.split(b), _, abs) : S.Parts()}
  after_sep(pre, b, abs)

def trailing(+a: String, +b: String, +abs: Bool, e: Ends(a)) ->
    {K.run(S.split(String.append(a, b)), Nil{}, abs) == K.run(S.split(b), K.run(S.split(a), Nil{}, abs), abs) : S.Parts()}:
  match e:
    case Tuple{+pre, Tuple{eq, u}}:
      %Equal.sym(String, a, S.insert(pre, ""), eq) :
        {K.run(S.split(String.append(_, b)), Nil{}, abs) == K.run(S.split(b), K.run(S.split(_), Nil{}, abs), abs) : S.Parts()}
      adjacent(pre, b, abs)

def resolve_rel(+a: String, +b: String) -> String:
  +abs = F.path.is_absolute(a)
  R.final(abs, K.run(S.split(b), K.run(S.split(a), Nil{}, abs), abs))

def resolve_if(abs: Bool, +a: String, +b: String) -> String:
  match abs:
    case True{}: F.path.normalize(b)
    case False{}: resolve_rel(a, b)

def resolve(+a: String, +b: String) -> String:
  resolve_if(F.path.is_absolute(b), a, b)

def rel_nonempty(ending: Bool, +a: String, +b: String, ae: {String.is_empty(a) == False{} : Bool},
    he: {String.ends_with(a, "/") == ending : Bool}) -> {F.path.normalize(F.path.join.rel(ending, a, b)) == resolve_rel(a, b) : String}:
  match ending:
    case True{}:
      +abs = F.path.is_absolute(a)
      +s = String.append(a, b)
      %Equal.sym(Bool, F.path.is_absolute(s), abs, input_abs(a, b, ae)) :
        {R.final(_, K.run(S.split(s), Nil{}, _)) == resolve_rel(a, b) : String}
      Equal.cong(S.Parts(), String, xs => R.final(abs, xs), K.run(S.split(s), Nil{}, abs), K.run(S.split(b), K.run(S.split(a), Nil{}, abs), abs),
        trailing(a, b, abs, ends(a, he)))
    case False{}:
      +abs = F.path.is_absolute(a)
      +s = S.insert(a, b)
      %Equal.sym(Bool, F.path.is_absolute(s), abs, input_abs(a, SCon{'/', b}, ae)) :
        {R.final(_, K.run(S.split(s), Nil{}, _)) == resolve_rel(a, b) : String}
      Equal.cong(S.Parts(), String, xs => R.final(abs, xs), K.run(S.split(s), Nil{}, abs), K.run(S.split(b), K.run(S.split(a), Nil{}, abs), abs),
        after_sep(a, b, abs))

def rel(+a: String, +b: String, h: {F.path.is_absolute(b) == False{} : Bool}) ->
    {F.path.normalize(F.path.join.if(False{}, a, b)) == resolve_rel(a, b) : String}:
  match a:
    case SNil{}:
      %Equal.sym(Bool, F.path.is_absolute(b), False{}, h) : {R.final(_, K.run(S.split(b), Nil{}, _)) == resolve_rel("", b) : String}
      {==}
    case SCon{+c, +t}:
      +s : String = SCon{c, t}
      rel_nonempty(String.ends_with(s, "/"), s, b, {==}, {==})

def resolve_at(abs: Bool, +a: String, +b: String, h: {F.path.is_absolute(b) == abs : Bool}) ->
    {F.path.normalize(F.path.join.if(abs, a, b)) == resolve_if(abs, a, b) : String}:
  match abs:
    case True{}: {==}
    case False{}: rel(a, b, h)

def joined(+a: String, +b: String) -> {F.path.normalize(F.path.join(a, b)) == resolve(a, b) : String}:
  resolve_at(F.path.is_absolute(b), a, b, {==})
