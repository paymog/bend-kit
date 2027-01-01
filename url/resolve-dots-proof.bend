import Base
import ./url.bend as U
import ./take-proof.bend as Take
import ./dot-segments-proof.bend as D
import ./query-boundary-proof.bend as Q
import ../netip/show-string-proof.bend as S

def path(+s: String) -> String:
  U.abs.fst(U.take_to(s, 63))

def fragmentless(+s: String) -> String:
  U.abs.fst(U.take_to(s, 35))

def http.ref(+s: String) -> Bool:
  Bool.or(String.starts_with(String.to_lower(s), "http://"), String.starts_with(String.to_lower(s), "https://"))

def has.scheme(+s: String) -> Bool:
  U.abs.has_scheme(U.abs.fst(U.take_to(s, 58)), U.has(s, 58))

def local.source(+base: String, empty: Bool) -> Data:
  match empty:
    case False{}: Unit
    case True{}: D.NoDots(base)

def BasePath(a: U.Abs) -> String:
  U.Abs{scheme, host, port, target} = a
  path(target)

# A local reference either contributes a new path, or inherits a clean
# base path. Absolute and network-path references bypass local resolution.
def LocalPath(+r: String, +a: U.Abs) -> Data:
  +Sigma<{http.ref(r) == False{} : Bool}, _ => +Sigma<{has.scheme(r) == False{} : Bool}, _ =>
    +Sigma<{String.starts_with(r, "//") == False{} : Bool}, _ => local.source(BasePath(a), String.is_empty(path(fragmentless(r))))>>>

def CleanResult(out: Maybe<&2, U.Abs>) -> Data:
  match out:
    case None{}: Empty
    case Some{U.Abs{scheme, host, port, target}}: D.NoDots(path(target))

def build(+scheme: String, +host: String, +port: U32, +p: String, +q: String, flag: Bool, noquery: Q.QueryClean(p), good: D.NoDots(p)) ->
  CleanResult(U.res.build(scheme, host, port, p, q, flag)):
  %Equal.sym(String, path(U.with_q(p, q, flag)), p, Q.build.path(p, q, flag, noquery)) : D.NoDots(_)
  good

def merged(+base: String, +rp: String, cb: Q.QueryClean(base), +cr: Q.QueryClean(rp)) ->
  Q.QueryClean(Bool.pick(String, String.starts_with(rp, "/"), rp, U.dir(base) ++ rp)):
  Q.pick(String.starts_with(rp, "/"), rp, U.dir(base) ++ rp, cr, S.append.clean('?', U.dir(base), rp, Q.dir(base, cb), cr))

def inherited(+scheme: String, +host: String, +port: U32, +base: String, +bq: String, +bh: Bool, +q: String, flag: Bool,
  h: Q.QueryClean(base), good: D.NoDots(base)) ->
  CleanResult(Bool.pick(Maybe<&2, U.Abs>, flag, U.res.build(scheme, host, port, base, q, True{}), U.res.build(scheme, host, port, base, bq, bh))):
  match flag:
    case True{}: build(scheme, host, port, base, q, True{}, h, good)
    case False{}: build(scheme, host, port, base, bq, bh, h, good)

def relative.case(+scheme: String, +host: String, +port: U32, +base: String, +bq: String, +bh: Bool, +rp: String, +q: String, +flag: Bool,
  cb: Q.QueryClean(base), cr: Q.QueryClean(rp), empty: Bool, good: local.source(base, empty)) ->
  CleanResult(Bool.pick(Maybe<&2, U.Abs>, empty,
    Bool.pick(Maybe<&2, U.Abs>, flag, U.res.build(scheme, host, port, base, q, True{}), U.res.build(scheme, host, port, base, bq, bh)),
    U.res.build(scheme, host, port, U.remove_dots(Bool.pick(String, String.starts_with(rp, "/"), rp, U.dir(base) ++ rp)), q, flag))):
  match empty:
    case True{}: inherited(scheme, host, port, base, bq, bh, q, flag, cb, good)
    case False{}:
      +path0 = Bool.pick(String, String.starts_with(rp, "/"), rp, U.dir(base) ++ rp)
      build(scheme, host, port, U.remove_dots(path0), q, flag, Q.remove(path0, merged(base, rp, cb, cr)), D.remove(path0))

def relative.parts(+scheme: String, +host: String, +port: U32, +base: String, +bq: String, +bh: Bool, ref: String & String, +flag: Bool,
  cb: Q.QueryClean(base), cr: Q.QueryClean(U.abs.fst(ref)), good: local.source(base, String.is_empty(U.abs.fst(ref)))) ->
  CleanResult(U.res.rel(scheme, host, port, base, bq, bh, U.res.pq(ref, flag))):
  (+rp, rq) = ref
  relative.case(scheme, host, port, base, bq, bh, rp, rq, flag, cb, cr, String.is_empty(rp), good)

def local.parts(+r: String, +a: U.Abs, b: String & String, +bh: Bool, cb: Q.QueryClean(U.abs.fst(b)), good: local.source(U.abs.fst(b), String.is_empty(path(fragmentless(r))))) ->
  CleanResult(U.res.base(r, U.res.pq(b, bh), a)):
  U.Abs{scheme, host, port, target} = a
  (bp, bq) = b
  +s = fragmentless(r)
  relative.parts(scheme, host, port, bp, bq, bh, U.take_to(s, 63), U.has(s, 63), cb, Take.clean(s, 63), good)

def local(+r: String, +a: U.Abs, good: local.source(BasePath(a), String.is_empty(path(fragmentless(r))))) -> CleanResult(U.res.local(r, a)):
  U.Abs{+scheme, +host, +port, +target} = a
  local.parts(r, U.Abs{scheme, host, port, target}, U.take_to(target, 63), U.has(target, 63), Take.clean(target, 63), good)

def resolve(+r: String, +a: U.Abs, h: LocalPath(r, a)) -> CleanResult(U.resolve(a, r)):
  (http, scheme, network, source) = h
  %Equal.sym(Bool, http.ref(r), False{}, http) : CleanResult(Bool.pick(Maybe<&2, U.Abs>, _, U.absolute(r), Bool.pick(Maybe<&2, U.Abs>, has.scheme(r), None{}, U.res.net(r, a, String.starts_with(r, "//")))))
  %Equal.sym(Bool, has.scheme(r), False{}, scheme) : CleanResult(Bool.pick(Maybe<&2, U.Abs>, _, None{}, U.res.net(r, a, String.starts_with(r, "//"))))
  %Equal.sym(Bool, String.starts_with(r, "//"), False{}, network) : CleanResult(U.res.net(r, a, _))
  local(r, a, source)
