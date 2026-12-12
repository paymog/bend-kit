import Base
import ./multipart.bend as Mp

type Parsed<-r: Result<&1, &1, String, Mp.Item>> is Type:
  Opened{+name: String, +filename: Maybe<&2, String>, +ctype: Maybe<&2, String>, eq: {r == Done{Mp.Head{name, filename, ctype}} : Result<&1, &1, String, Mp.Item>}}
  Malformed{+error: String, eq: {r == Fail{error} : Result<&1, &1, String, Mp.Item>}}

def named(n: Maybe<&2, String>, +f: Maybe<&2, String>, +ct: Maybe<&2, String>) -> Parsed<Mp.head.named(n, f, ct)>:
  match n:
    case None{}: Malformed{"multipart: part has no name", {==}}
    case Some{+v}: Opened{Mp.unesc(v), Mp.unesc.m(f), ct, {==}}

def form(yes: Bool, +params: List<&2, Mp.Param>, +ct: Maybe<&2, String>) -> Parsed<Mp.head.form(yes, params, ct)>:
  match yes:
    case False{}: Malformed{"multipart: Content-Disposition is not form-data", {==}}
    case True{}: named(Mp.lookup(params, "name"), Mp.lookup(params, "filename"), ct)

def disposition(p: String & String, +ct: Maybe<&2, String>) -> Parsed<Mp.head.disp(p, ct)>:
  (ty, tail) = p
  form(String.eq(String.to_lower(String.trim(ty)), "form-data"), Mp.params(tail), ct)

def meta(p: Maybe<&2, String> & Maybe<&2, String>) -> Parsed<Mp.head.meta(p)>:
  match p:
    case Tuple{None{}, ct}: Malformed{"multipart: part has no Content-Disposition", {==}}
    case Tuple{Some{v}, ct}: disposition(Mp.split1(v, 59), ct)

def parse(s: String) -> Parsed<Mp.head.parse(s)>:
  meta(Mp.meta.go(String.split(s, Chr{10}), (None{}, None{})))
