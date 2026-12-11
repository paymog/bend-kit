import Base
import ./url.bend as U
import ./take-proof.bend as Take
import ./authority-proof.bend as Auth
import ./absolute-host-proof.bend as H
import ../netip/show-string-proof.bend as S

def Scheme(s: String) -> Data:
  Either<&2, &2, {s == "http" : String}, {s == "https" : String}>

def Shape(+s: String, +h: String, +p: U32, +t: String) -> Data:
  +Sigma<Scheme(s), _ => +Sigma<H.Host(h), _ => +Sigma<{U32.is_le(p, 65535) == True{} : Bool}, _ => S.Clean('#', SCon{'/', t})>>>

def Valid(a: U.Abs) -> Data:
  match a:
    case U.Abs{+s, +h, +p, +target}:
      +Sigma<String, t => +Sigma<{target == SCon{'/', t} : String}, _ => Shape(s, h, p, t)>>

def parse.auth(+s: String, +h: String, +p: U32, +t: String, +clean: Auth.Clean(H.authority(h, p)), read: H.ReadAuthority(s, h, p, t)) ->
  {U.abs.auth(s, U.take_auth.go(H.authority(h, p) ++ SCon{'/',t}, "", False{})) == Some{U.Abs{s, h, p, SCon{'/', t}}} : Maybe<&2, U.Abs>}:
  +a = H.authority(h, p)
  +target : String = SCon{'/', t}
  %Equal.sym(String & String, U.take_auth.go(a ++ target, "", False{}), (a, target), Auth.cut(a, t, clean)) :
    {U.abs.auth(s, _) == Some{U.Abs{s, h, p, target}} : Maybe<&2, U.Abs>}
  %Equal.sym(Bool, U.has(a, 64), False{}, Auth.no.user(a, clean)) :
    {U.abs.auth.if(s, a, target, _) == Some{U.Abs{s, h, p, target}} : Maybe<&2, U.Abs>}
  read

def scheme.http(+h: String, +p: U32, +t: String, +clean: Auth.Clean(H.authority(h, p)), read: H.ReadAuthority("http", h, p, t)) ->
  {U.absolute(U.show(U.Abs{"http", h, p, SCon{'/', t}})) == Some{U.Abs{"http", h, p, SCon{'/', t}}} : Maybe<&2, U.Abs>}:
  +body = H.authority(h, p) ++ SCon{'/', t}
  %Equal.sym(String & String, U.take_to("http://" ++ body, 58), ("http", "//" ++ body), Take.given("http", "//" ++ body, 58, ({==}, {==}, {==}, {==}, Unit{}), {==})) :
    {U.abs.scheme(_) == Some{U.Abs{"http", h, p, SCon{'/', t}}} : Maybe<&2, U.Abs>}
  %Equal.sym(String, String.drop(body, 0n), body, Take.zero.drop(body)) :
    {U.abs.auth("http", U.take_auth.go(_, "", False{})) == Some{U.Abs{"http", h, p, SCon{'/', t}}} : Maybe<&2, U.Abs>}
  parse.auth("http", h, p, t, clean, read)

def scheme.https(+h: String, +p: U32, +t: String, +clean: Auth.Clean(H.authority(h, p)), read: H.ReadAuthority("https", h, p, t)) ->
  {U.absolute(U.show(U.Abs{"https", h, p, SCon{'/', t}})) == Some{U.Abs{"https", h, p, SCon{'/', t}}} : Maybe<&2, U.Abs>}:
  +body = H.authority(h, p) ++ SCon{'/', t}
  %Equal.sym(String & String, U.take_to("https://" ++ body, 58), ("https", "//" ++ body), Take.given("https", "//" ++ body, 58, ({==}, {==}, {==}, {==}, {==}, Unit{}), {==})) :
    {U.abs.scheme(_) == Some{U.Abs{"https", h, p, SCon{'/', t}}} : Maybe<&2, U.Abs>}
  %Equal.sym(String, String.drop(body, 0n), body, Take.zero.drop(body)) :
    {U.abs.auth("https", U.take_auth.go(_, "", False{})) == Some{U.Abs{"https", h, p, SCon{'/', t}}} : Maybe<&2, U.Abs>}
  parse.auth("https", h, p, t, clean, read)

def parse.case(+s: String, +h: String, +p: U32, +t: String, scheme: Scheme(s), auth: Auth.Clean(H.authority(h,p)), read: H.ReadAuthority(s,h,p,t)) ->
  {U.absolute(U.show(U.Abs{s, h, p, SCon{'/', t}})) == Some{U.Abs{s, h, p, SCon{'/', t}}} : Maybe<&2, U.Abs>}:
  match scheme:
    case Inl{+e}:
      %Equal.sym(String, s, "http", e) : {U.absolute(U.show(U.Abs{_, h, p, SCon{'/', t}})) == Some{U.Abs{_, h, p, SCon{'/', t}}} : Maybe<&2, U.Abs>}
      scheme.http(h, p, t, auth, (%e : H.ReadAuthority(_, h, p, t); read))
    case Inr{+e}:
      %Equal.sym(String, s, "https", e) : {U.absolute(U.show(U.Abs{_, h, p, SCon{'/', t}})) == Some{U.Abs{_, h, p, SCon{'/', t}}} : Maybe<&2, U.Abs>}
      scheme.https(h, p, t, auth, (%e : H.ReadAuthority(_, h, p, t); read))

def parse.scheme(+s: String, +h: String, +p: U32, +t: String, scheme: Scheme(s), +host: H.Host(h),
  bound: {U32.is_le(p, 65535) == True{} : Bool}, clean: S.Clean('#', SCon{'/', t})) ->
  {U.absolute(U.show(U.Abs{s, h, p, SCon{'/', t}})) == Some{U.Abs{s, h, p, SCon{'/', t}}} : Maybe<&2, U.Abs>}:
  (auth, lower, kind) = host
  parse.case(s, h, p, t, scheme, H.clean.auth(h, p, auth), H.read.auth(s, h, p, t, (auth, lower, kind), bound, clean))

def parse.shape(+s: String, +h: String, +p: U32, +t: String, valid: Shape(s, h, p, t)) ->
  {U.absolute(U.show(U.Abs{s, h, p, SCon{'/', t}})) == Some{U.Abs{s, h, p, SCon{'/', t}}} : Maybe<&2, U.Abs>}:
  (scheme, host, bound, clean) = valid
  parse.scheme(s, h, p, t, scheme, host, bound, clean)

def parse(+a: U.Abs, valid: Valid(a)) -> {U.absolute(U.show(a)) == Some{a} : Maybe<&2, U.Abs>}:
  U.Abs{+s, +h, +p, +target} = a
  (+t, e, shape) = valid
  %Equal.sym(String, target, SCon{'/',t}, e) : {U.absolute(U.show(U.Abs{s,h,p,_})) == Some{U.Abs{s,h,p,_}} : Maybe<&2, U.Abs>}
  parse.shape(s, h, p, t, shape)

def http.prefix(body: String) ->
  {Bool.or(String.starts_with(String.to_lower("http://" ++ body), "http://"), String.starts_with(String.to_lower("http://" ++ body), "https://")) == True{} : Bool}:
  match body:
    case SNil{}: {==}
    case SCon{h, t}: {==}

def https.prefix(body: String) ->
  {Bool.or(String.starts_with(String.to_lower("https://" ++ body), "http://"), String.starts_with(String.to_lower("https://" ++ body), "https://")) == True{} : Bool}:
  match body:
    case SNil{}: {==}
    case SCon{h, t}: {==}

def scheme.prefix(+s: String, +body: String, hs: Scheme(s)) ->
  {Bool.or(String.starts_with(String.to_lower(s ++ "://" ++ body), "http://"), String.starts_with(String.to_lower(s ++ "://" ++ body), "https://")) == True{} : Bool}:
  match hs:
    case Inl{e}:
      %Equal.sym(String, s, "http", e) : {Bool.or(String.starts_with(String.to_lower(_ ++ "://" ++ body), "http://"), String.starts_with(String.to_lower(_ ++ "://" ++ body), "https://")) == True{} : Bool}
      http.prefix(body)
    case Inr{e}:
      %Equal.sym(String, s, "https", e) : {Bool.or(String.starts_with(String.to_lower(_ ++ "://" ++ body), "http://"), String.starts_with(String.to_lower(_ ++ "://" ++ body), "https://")) == True{} : Bool}
      https.prefix(body)

def resolves(+base: U.Abs, +a: U.Abs, +valid: Valid(a)) -> {U.resolve(base, U.show(a)) == Some{a} : Maybe<&2, U.Abs>}:
  U.Abs{+s, +h, +p, +target} = a
  (+t, e, shape) = valid
  (+hs, host, bound, clean) = shape
  +r = U.show(U.Abs{s,h,p,target})
  +flag = Bool.or(String.starts_with(String.to_lower(r), "http://"), String.starts_with(String.to_lower(r), "https://"))
  %Equal.sym(Bool, flag, True{}, scheme.prefix(s, H.authority(h,p) ++ target, hs)) :
    {Bool.pick(Maybe<&2, U.Abs>, _, U.absolute(r), Bool.pick(Maybe<&2, U.Abs>, U.abs.has_scheme(U.abs.fst(U.take_to(r, 58)), U.has(r, 58)), None{}, U.res.net(r, base, String.starts_with(r, "//")))) == Some{U.Abs{s,h,p,target}} : Maybe<&2, U.Abs>}
  parse(U.Abs{s,h,p,target}, (t, e, (hs, host, bound, clean)))
