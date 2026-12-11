import Base

def Parts() -> Data:
  List<&2, String>

def split(s: String) -> Parts():
  String.split(s, '/')

def SlashFree(+s: String) -> Data:
  match s:
    case SNil{}: Unit
    case SCon{+c, +t}: +Sigma<{Char.is_eq(c, '/') == False{} : Bool}, _ => SlashFree(t)>

def AllFree(+xs: Parts()) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{+s, +t}: +Sigma<SlashFree(s), _ => AllFree(t)>

def Decomposed(-s: String) -> Type:
  &h: String -> &t: Parts() -> {split(s) == Con{h, t} : Parts()} & SlashFree(h) & AllFree(t)

def cut(+c: Char, +s: String, +h: String, +t: Parts(), e: {split(s) == Con{h, t} : Parts()},
    yes: {Char.is_eq(c, '/') == True{} : Bool}, hf: SlashFree(h), tf: AllFree(t)) -> Decomposed(SCon{c, s}):
  (SNil{}, Con{h, t},
   (%Equal.sym(Bool, Char.is_eq(c, '/'), True{}, yes) : {String.split.fin(c, split(s), _) == Con{SNil{}, Con{h, t}} : Parts()};
    %Equal.sym(Parts(), split(s), Con{h, t}, e) : {Con{SNil{}, _} == Con{SNil{}, Con{h, t}} : Parts()}; {==}),
   Unit{}, (hf, tf))

def push(+c: Char, +s: String, +h: String, +t: Parts(), e: {split(s) == Con{h, t} : Parts()},
    +no: {Char.is_eq(c, '/') == False{} : Bool}, hf: SlashFree(h), tf: AllFree(t)) -> Decomposed(SCon{c, s}):
  (SCon{c, h}, t,
   (%Equal.sym(Bool, Char.is_eq(c, '/'), False{}, no) : {String.split.fin(c, split(s), _) == Con{SCon{c, h}, t} : Parts()};
    %Equal.sym(Parts(), split(s), Con{h, t}, e) : {String.split.push(c, _) == Con{SCon{c, h}, t} : Parts()}; {==}),
   (no, hf), tf)

def decompose_step(cut0: Bool, +c: Char, +s: String, e: {Char.is_eq(c, '/') == cut0 : Bool}, prev: Decomposed(s)) -> Decomposed(SCon{c, s}):
  match cut0 prev:
    case True{} Tuple{+h, Tuple{+t, Tuple{split0, Tuple{hf, tf}}}}:
      cut(c, s, h, t, split0, e, hf, tf)
    case False{} Tuple{+h, Tuple{+t, Tuple{split0, Tuple{hf, tf}}}}:
      push(c, s, h, t, split0, e, hf, tf)

def decompose(+s: String) -> Decomposed(s):
  match s:
    case SNil{}: (SNil{}, Nil{}, {==}, Unit{}, Unit{})
    case SCon{+c, +t}: decompose_step(Char.is_eq(c, '/'), c, t, {==}, decompose(t))

def raw_free(+s: String, p: Decomposed(s)) -> AllFree(split(s)):
  match p:
    case Tuple{+h, Tuple{+t, Tuple{e, Tuple{hf, tf}}}}:
      %Equal.sym(Parts(), split(s), Con{h, t}, e) : AllFree(_)
      (hf, tf)

def no_slashes(+s: String) -> AllFree(split(s)):
  raw_free(s, decompose(s))

def prefix_step(+c: Char, +a: String, +b: String, +h: String, +t: Parts(), no: {Char.is_eq(c, '/') == False{} : Bool},
    rec: {split(String.append(a, b)) == Con{String.append(a, h), t} : Parts()}) ->
    {split(String.append(SCon{c, a}, b)) == Con{SCon{c, String.append(a, h)}, t} : Parts()}:
  %Equal.sym(Bool, Char.is_eq(c, '/'), False{}, no) :
    {String.split.fin(c, split(String.append(a, b)), _) == Con{SCon{c, String.append(a, h)}, t} : Parts()}
  %Equal.sym(Parts(), split(String.append(a, b)), Con{String.append(a, h), t}, rec) :
    {String.split.push(c, _) == Con{SCon{c, String.append(a, h)}, t} : Parts()}
  {==}

def prefix(+a: String, +b: String, +h: String, +t: Parts(), af: SlashFree(a), e: {split(b) == Con{h, t} : Parts()}) ->
    {split(String.append(a, b)) == Con{String.append(a, h), t} : Parts()}:
  match a:
    case SNil{}: e
    case SCon{+c, +u}:
      (no, uf) = af
      prefix_step(c, u, b, h, t, no, prefix(u, b, h, t, uf, e))

def cat_nil(+s: String) -> {String.append(s, "") == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{+c, +t}:
      Equal.cong(String, String, u => SCon{c, u}, String.append(t, ""), t, cat_nil(t))

def singleton(+s: String, sf: SlashFree(s)) -> {split(s) == Con{s, Nil{}} : Parts()}:
  %cat_nil(s) : {split(_) == Con{s, Nil{}} : Parts()}
  %cat_nil(s) : {split(String.append(s, "")) == Con{_, Nil{}} : Parts()}
  prefix(s, "", "", Nil{}, sf, {==})

def join_head(+t: Parts(), +h: String, hf: SlashFree(h), tf: AllFree(t)) ->
    {split(String.join(Con{h, t}, "/")) == Con{h, t} : Parts()}:
  match t:
    case Nil{}: singleton(h, hf)
    case Con{+x, +xs}:
      (xf, xsf) = tf
      +end = String.join(Con{x, xs}, "/")
      +e : {split(SCon{'/', end}) == Con{SNil{}, Con{x, xs}} : Parts()} =
        (%Equal.sym(Parts(), split(end), Con{x, xs}, join_head(xs, x, xf, xsf)) : {Con{SNil{}, _} == Con{SNil{}, Con{x, xs}} : Parts()}; {==})
      %cat_nil(h) : {split(String.append(h, SCon{'/', end})) == Con{_, Con{x, xs}} : Parts()}
      prefix(h, SCon{'/', end}, "", Con{x, xs}, hf, e)

def cat_assoc(+a: String, +b: String, +c: String) ->
    {String.append(String.append(a, b), c) == String.append(a, String.append(b, c)) : String}:
  match a:
    case SNil{}: {==}
    case SCon{+h, +t}:
      Equal.cong(String, String, u => SCon{h, u}, String.append(String.append(t, b), c), String.append(t, String.append(b, c)), cat_assoc(t, b, c))

def cat_parts(+a: Parts(), +b: Parts()) -> Parts():
  List.append(&2, String, a, b)

def insert(+a: String, +b: String) -> String:
  String.append(a, SCon{'/', b})

def split_distrib(flag: Bool, +c: Char, +h: String, +t: Parts(), +b: Parts()) ->
    {String.split.fin(c, cat_parts(Con{h, t}, b), flag) == cat_parts(String.split.fin(c, Con{h, t}, flag), b) : Parts()}:
  match flag:
    case True{}: {==}
    case False{}: {==}

def split_cat_step(flag: Bool, +c: Char, +a: String, +b: String, +h: String, +t: Parts(),
    e: {Char.is_eq(c, '/') == flag : Bool}, ea: {split(a) == Con{h, t} : Parts()},
    eb: {split(insert(a, b)) == cat_parts(split(a), split(b)) : Parts()}) ->
    {split(insert(SCon{c, a}, b)) == cat_parts(split(SCon{c, a}), split(b)) : Parts()}:
  %Equal.sym(Bool, Char.is_eq(c, '/'), flag, e) :
    {String.split.fin(c, split(insert(a, b)), _) == cat_parts(String.split.fin(c, split(a), _), split(b)) : Parts()}
  %Equal.sym(Parts(), split(insert(a, b)), cat_parts(split(a), split(b)), eb) :
    {String.split.fin(c, _, flag) == cat_parts(String.split.fin(c, split(a), flag), split(b)) : Parts()}
  %Equal.sym(Parts(), split(a), Con{h, t}, ea) :
    {String.split.fin(c, cat_parts(_, split(b)), flag) == cat_parts(String.split.fin(c, _, flag), split(b)) : Parts()}
  split_distrib(flag, c, h, t, split(b))

def split_cat_head(+c: Char, +a: String, +b: String, d: Decomposed(a),
    eb: {split(insert(a, b)) == cat_parts(split(a), split(b)) : Parts()}) ->
    {split(insert(SCon{c, a}, b)) == cat_parts(split(SCon{c, a}), split(b)) : Parts()}:
  match d:
    case Tuple{+h, Tuple{+t, Tuple{ea, Tuple{hf, tf}}}}:
      split_cat_step(Char.is_eq(c, '/'), c, a, b, h, t, {==}, ea, eb)

def split_cat(+a: String, +b: String) -> {split(insert(a, b)) == cat_parts(split(a), split(b)) : Parts()}:
  match a:
    case SNil{}: {==}
    case SCon{+c, +t}: split_cat_head(c, t, b, decompose(t), split_cat(t, b))

def first_matches(flag: Bool, t: String) -> {String.starts_with.go.if("", t, flag) == flag : Bool}:
  match flag:
    case True{}: {==}
    case False{}: {==}
