import Base
import ./url.bend as U
import ./take-proof.bend as Take
import ./authority-proof.bend as Auth
import ../netip/show-string-proof.bend as S
import ./split-proof.bend as Split
import ../netip/show-octet-proof.bend as Port
import ../text/patch-decimal-proof.bend as Patch
import ../bytes/decimal-proof.bend as Dec
import bend-mathlib@0.8.0.0/bool.bend as B

# Ordinary registered hosts have no colon; bracketed literals use the
# parser's literal alphabet and contain at least one colon.
def HostKind(+h: String, ipv6: Bool) -> Data:
  match ipv6:
    case True{}: +Sigma<{U.abs.ipv6.chars(h) == True{} : Bool}, _ => S.Clean(']', h)>
    case False{}: +Sigma<{String.is_empty(h) == False{} : Bool}, _ =>
      +Sigma<{String.starts_with(h, "[") == False{} : Bool}, _ => S.Clean(':', h)>>

def Host(+h: String) -> Data:
  +Sigma<Auth.Clean(h), _ => +Sigma<{String.to_lower(h) == h : String}, _ => HostKind(h, U.has(h, 58))>>

def target(+t: String) -> Data:
  S.Clean('#', t)

def shell(+h: String, ipv6: Bool, clean: Auth.Clean(h)) -> Auth.Clean(U.host_field.wrap(h, ipv6)):
  match ipv6:
    case False{}: clean
    case True{}: ({==}, Auth.append(h, "]", clean, ({==}, Unit{})))

def colon(+s: String) -> String:
  SCon{':', s}

def authority(+h: String, +p: U32) -> String:
  U.abs.authority(h, p)

def clean.auth(+h: String, +p: U32, clean: Auth.Clean(h)) -> Auth.Clean(authority(h, p)):
  Auth.append(U.host_field.wrap(h, U.has(h, 58)), colon(U32.show(p)), shell(h, U.has(h, 58), clean), ({==}, Auth.digits(p)))

def some(m: Maybe<&2, U32>) -> Bool:
  match m:
    case None{}: False{}
    case Some{p}: True{}

def present(+p: U32, s: String, e: {U32.read(s) == Some{p} : Maybe<&2, U32>}) -> {String.is_empty(s) == False{} : Bool}:
  match s:
    case SNil{}:
      Empty.absurd({True{} == False{} : Bool}, B.false_ne_true(
        Equal.cong(Maybe<&2, U32>, Bool, m => some(m), None{}, Some{p}, e)))
    case SCon{c,t}: {==}

def read.head(+n: U32, +s: String, h: {Port.head(s) == True{} : Bool}, read: {U32.read.go(s, 0) == Some{n} : Maybe<&2, U32>}) ->
  {U32.read(s) == Some{n} : Maybe<&2, U32>}:
  match s:
    case SNil{}:
      Empty.absurd({U32.read(SNil{}) == Some{n} : Maybe<&2, U32>}, B.false_ne_true()(h))
    case SCon{c, t}:
      read

def read.show(+n: U32, z: Bool, e: {U32.is_zero(n) == z : Bool},
  read: {U32.read.go(U32.show.if(n, z), 0) == Some{n} : Maybe<&2, U32>}) -> {U32.read(U32.show.if(n, z)) == Some{n} : Maybe<&2, U32>}:
  match z:
    case True{}:
      read
    case False{}:
      read.head(n, U32.show.go(10n, n, SNil{}), Port.head.go(10n, n, SNil{}, Dec.zero_of_le(Dec.divide(10n, n), Dec.divide_zero(n)), e), read)

def number(+n: U32) -> {U32.read(U32.show(n)) == Some{n} : Maybe<&2, U32>}:
  read.show(n, U32.is_zero(n), {==}, Patch.shown(n))

def port(+p: U32, +d: Maybe<&2, U32>, h: {U32.is_le(p, 65535) == True{} : Bool}) ->
  {U.abs.port(U32.show(p), d) == Some{p} : Maybe<&2, U32>}:
  +ps = U32.show(p)
  +read = number(p)
  %Equal.sym(Bool, String.is_empty(ps), False{}, present(p, ps, read)) : {Bool.pick(Maybe<&2, U32>, _, d, U.abs.port.num(U32.read(ps))) == Some{p} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, U32.read(ps), Some{p}, read) : {U.abs.port.num(_) == Some{p} : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_le(p, 65535), True{}, h) : {Bool.pick(Maybe<&2, U32>, _, Some{p}, None{}) == Some{p} : Maybe<&2, U32>}
  {==}

def slash.starts(t: String) -> {String.starts_with(SCon{'/', t}, "/") == True{} : Bool}:
  match t:
    case SNil{}: {==}
    case SCon{h, tail}: {==}

def build(+scheme: String, +h: String, +p: U32, +t: String, clean: S.Clean('#', SCon{'/',t})) ->
  {U.abs.build(scheme, h, Some{p}, SCon{'/', t}) == Some{U.Abs{scheme, h, p, SCon{'/', t}}} : Maybe<&2, U.Abs>}:
  +s : String = SCon{'/', t}
  %Equal.sym(String & String, U.take_to(s, 35), (s, SNil{}), Take.absent(s, 35, clean)) :
    {Some{U.Abs{scheme, h, p, U.abs.target(U.abs.fst(_))}} == Some{U.Abs{scheme, h, p, s}} : Maybe<&2, U.Abs>}
  %Equal.sym(Bool, String.starts_with(s, "/"), True{}, slash.starts(t)) :
    {Some{U.Abs{scheme, h, p, Bool.pick(String, _, s, "/" ++ s)}} == Some{U.Abs{scheme, h, p, s}} : Maybe<&2, U.Abs>}
  {==}

def plain.cut(+h: String, +p: U32, +scheme: String, +t: String, cl: S.Clean(':', h), nonempty: {String.is_empty(h) == False{} : Bool},
  no.bracket: {String.starts_with(h, "[") == False{} : Bool}, lower: {String.to_lower(h) == h : String},
  bound: {U32.is_le(p, 65535) == True{} : Bool}, clean: S.Clean('#', SCon{'/',t})) ->
  {U.abs.hostport(scheme, U.default_port(scheme), U.take_to(h ++ colon(U32.show(p)), 58), SCon{'/', t}) == Some{U.Abs{scheme, h, p, SCon{'/', t}}} : Maybe<&2, U.Abs>}:
  +ps = U32.show(p)
  +d = U.default_port(scheme)
  +s : String = SCon{'/', t}
  %Equal.sym(String & String, U.take_to(h ++ colon(ps), 58), (h, ps), Take.given(h, ps, 58, cl, {==})) :
    {U.abs.hostport(scheme, d, _, s) == Some{U.Abs{scheme, h, p, s}} : Maybe<&2, U.Abs>}
  %Equal.sym(Bool, String.is_empty(h), False{}, nonempty) :
    {U.abs.hostok(scheme, String.to_lower(h), U.abs.port(ps, d), s, Bool.not(Bool.or(_, String.starts_with(h, "[")))) == Some{U.Abs{scheme, h, p, s}} : Maybe<&2, U.Abs>}
  %Equal.sym(Bool, String.starts_with(h, "["), False{}, no.bracket) :
    {U.abs.hostok(scheme, String.to_lower(h), U.abs.port(ps, d), s, Bool.not(_)) == Some{U.Abs{scheme, h, p, s}} : Maybe<&2, U.Abs>}
  %Equal.sym(String, String.to_lower(h), h, lower) : {U.abs.build(scheme, _, U.abs.port(ps, d), s) == Some{U.Abs{scheme, h, p, s}} : Maybe<&2, U.Abs>}
  %Equal.sym(Maybe<&2, U32>, U.abs.port(ps, d), Some{p}, port(p, d, bound)) : {U.abs.build(scheme, h, _, s) == Some{U.Abs{scheme, h, p, s}} : Maybe<&2, U.Abs>}
  build(scheme, h, p, t, clean)

def bracket.read(+h: String, +p: U32, +scheme: String, +t: String, +cl: S.Clean(']', h),
  colon.present: {U.has(h, 58) == True{} : Bool}, chars: {U.abs.ipv6.chars(h) == True{} : Bool}, lower: {String.to_lower(h) == h : String},
  bound: {U32.is_le(p, 65535) == True{} : Bool}, clean: S.Clean('#', SCon{'/', t})) ->
  {U.abs.auth.addr("[" ++ (h ++ "]") ++ colon(U32.show(p)), scheme, SCon{'/',t}) == Some{U.Abs{scheme, h, p, SCon{'/', t}}} : Maybe<&2, U.Abs>}:
  +ps = U32.show(p)
  +d = U.default_port(scheme)
  +suffix = colon(ps)
  +s : String = SCon{'/', t}
  +a = h ++ SCon{']', suffix}
  %Equal.sym(String, (h ++ "]") ++ suffix, a, S.append.assoc(h, "]", suffix)) : {U.abs.ipv6.auth(scheme, _, s, U.has(_, 93)) == Some{U.Abs{scheme, h, p, s}} : Maybe<&2, U.Abs>}
  %Equal.sym(Bool, U.has(a, 93), True{}, Take.bracket.host(h, suffix, cl)) : {U.abs.ipv6.auth(scheme, a, s, _) == Some{U.Abs{scheme, h, p, s}} : Maybe<&2, U.Abs>}
  %Equal.sym(String & String, U.take_to(a, 93), (h, suffix), Take.given(h, suffix, 93, cl, {==})) : {U.abs.ipv6.split(scheme, d, _, s) == Some{U.Abs{scheme, h, p, s}} : Maybe<&2, U.Abs>}
  %Equal.sym(Bool, U.has(h, 58), True{}, colon.present) : {U.abs.hostok(scheme, String.to_lower(h), U.abs.port(ps, d), s, Bool.and(_, U.abs.ipv6.chars(h))) == Some{U.Abs{scheme, h, p, s}} : Maybe<&2, U.Abs>}
  %Equal.sym(Bool, U.abs.ipv6.chars(h), True{}, chars) : {U.abs.hostok(scheme, String.to_lower(h), U.abs.port(ps, d), s, _) == Some{U.Abs{scheme, h, p, s}} : Maybe<&2, U.Abs>}
  %Equal.sym(String, String.to_lower(h), h, lower) : {U.abs.build(scheme, _, U.abs.port(ps, d), s) == Some{U.Abs{scheme, h, p, s}} : Maybe<&2, U.Abs>}
  %Equal.sym(Maybe<&2, U32>, U.abs.port(ps, d), Some{p}, port(p, d, bound)) : {U.abs.build(scheme, h, _, s) == Some{U.Abs{scheme, h, p, s}} : Maybe<&2, U.Abs>}
  build(scheme, h, p, t, clean)

def plain.head(+c: U32, +tail: String, m: Bool, +e: {U32.is_eq(c, 91) == m : Bool}, no: {String.starts_with(SCon{Chr{c}, tail}, "[") == False{} : Bool}) ->
  {U32.is_eq(c, 91) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(c, 91), m, False{}, e,
    Equal.trans(Bool, m, String.starts_with(SCon{Chr{c}, tail}, "["), False{},
      Equal.sym(Bool, String.starts_with(SCon{Chr{c}, tail}, "["), m, Split.starts.char('[', Chr{c}, tail, m, e)), no))

def plain.addr(+h: String, +p: U32, +scheme: String, +t: String, cl: S.Clean(':', h), ne: {String.is_empty(h) == False{} : Bool},
  +no: {String.starts_with(h, "[") == False{} : Bool}, lower: {String.to_lower(h) == h : String},
  bound: {U32.is_le(p, 65535) == True{} : Bool}, clean: S.Clean('#', SCon{'/', t})) ->
  {U.abs.auth.addr(h ++ colon(U32.show(p)), scheme, SCon{'/',t}) == Some{U.Abs{scheme, h, p, SCon{'/', t}}} : Maybe<&2, U.Abs>}:
  match h:
    case SNil{}:
      Empty.absurd({U.abs.auth.addr(colon(U32.show(p)), scheme, SCon{'/',t}) == Some{U.Abs{scheme, "", p, SCon{'/', t}}} : Maybe<&2, U.Abs>}, B.true_ne_false(ne))
    case SCon{Chr{+c}, +tail}:
      +e = plain.head(c, tail, U32.is_eq(c, 91), {==}, no)
      %Equal.sym(Bool, U32.is_eq(c, 91), False{}, e) :
        {U.abs.auth.addr.go(c, tail ++ colon(U32.show(p)), scheme, SCon{'/',t}, _) == Some{U.Abs{scheme, SCon{Chr{c},tail}, p, SCon{'/', t}}} : Maybe<&2, U.Abs>}
      plain.cut(SCon{Chr{c},tail}, p, scheme, t, cl, ne, no, lower, bound, clean)

def ReadAuthority(+s: String, +h: String, +p: U32, +t: String) -> Data:
  {U.abs.auth.addr(authority(h, p), s, SCon{'/',t}) == Some{U.Abs{s, h, p, SCon{'/', t}}} : Maybe<&2, U.Abs>}

def addr.case(+s: String, +h: String, +p: U32, +t: String, ipv6: Bool, +eq: {U.has(h, 58) == ipv6 : Bool},
  hk: HostKind(h, ipv6), lower: {String.to_lower(h) == h : String},
  bound: {U32.is_le(p, 65535) == True{} : Bool}, clean: S.Clean('#', SCon{'/', t})) -> ReadAuthority(s, h, p, t):
  match ipv6:
    case False{}:
      (ne, nb, cl) = hk
      +target : String = SCon{'/',t}
      %Equal.sym(Bool, U.has(h, 58), False{}, eq) : {U.abs.auth.addr(U.host_field.wrap(h, _) ++ colon(U32.show(p)), s, target) == Some{U.Abs{s, h, p, target}} : Maybe<&2, U.Abs>}
      plain.addr(h, p, s, t, cl, ne, nb, lower, bound, clean)
    case True{}:
      (chars, cl) = hk
      +target : String = SCon{'/',t}
      %Equal.sym(Bool, U.has(h, 58), True{}, eq) : {U.abs.auth.addr(U.host_field.wrap(h, _) ++ colon(U32.show(p)), s, target) == Some{U.Abs{s, h, p, target}} : Maybe<&2, U.Abs>}
      bracket.read(h, p, s, t, cl, eq, chars, lower, bound, clean)

def read.auth(+s: String, +h: String, +p: U32, +t: String, valid: Host(h),
  bound: {U32.is_le(p, 65535) == True{} : Bool}, clean: S.Clean('#', SCon{'/', t})) -> ReadAuthority(s, h, p, t):
  (auth, lower, kind) = valid
  addr.case(s, h, p, t, U.has(h, 58), {==}, kind, lower, bound, clean)
