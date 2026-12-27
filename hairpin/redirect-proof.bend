import Base
import bend-kit-http@0.49.0.0/pure.bend as Http
import bend-kit-url@0.4.2.0/url.bend as Url
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes

def Headers() -> Data:
  Http.Headers

def clean.fields(xs: List<&2,Http.Field>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{Http.Field{k,v},t}:
      +lower = String.to_lower(k)
      Bool.and(Bool.not(Bool.or(String.eq(lower,"authorization"),Bool.or(String.eq(lower,"cookie"),String.eq(lower,"proxy-authorization")))),clean.fields(t))

def clean(h: Headers) -> Bool:
  clean.fields(Http.list(h))

def and_true(+a: Bool, +b: Bool, l: {a == True{} : Bool}, r: {b == True{} : Bool}) ->
    {Bool.and(a,b) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},l) : {Bool.and(_,b) == True{} : Bool}
  %Equal.sym(Bool,b,True{},r) : {Bool.and(True{},_) == True{} : Bool}
  {==}

def own_clean(d: Bool, +tag: U32, +name: String, +value: String, +t: Headers,
    e: {d == Http.redirect.credential(String.to_lower(name)) : Bool}, ih: {clean(t) == True{} : Bool}) ->
    {clean(Http.redirect.own(d,tag,name,value,t)) == True{} : Bool}:
  match d:
    case True{}: ih
    case False{}:
      and_true(Bool.not(Http.redirect.credential(String.to_lower(name))),clean(t),(%e : {Bool.not(_) == True{} : Bool}; {==}),ih)

def raw_clean(d: Bool, +tag: U32, +src: Http.Block, +at: U32, +n: U32, +val: U32, +vlen: U32, +t: Headers,
    e: {d == Http.redirect.credential(String.to_lower(Http.block.text(src,at,n))) : Bool}, ih: {clean(t) == True{} : Bool}) ->
    {clean(Http.redirect.raw(d,tag,src,at,n,val,vlen,t)) == True{} : Bool}:
  match d:
    case True{}: ih
    case False{}:
      and_true(Bool.not(Http.redirect.credential(String.to_lower(Http.block.text(src,at,n)))),clean(t),(%e : {Bool.not(_) == True{} : Bool}; {==}),ih)

def strip_clean(+h: Headers) -> {clean(Http.redirect.strip(h)) == True{} : Bool}:
  match h:
    case Http.HEnd{}: {==}
    case Http.HOwn{tag,+name,value,t}:
      own_clean(Http.redirect.credential(String.to_lower(name)),tag,name,value,Http.redirect.strip(t),{==},strip_clean(t))
    case Http.HRaw{tag,+src,+at,+n,val,vlen,t}:
      raw_clean(Http.redirect.credential(String.to_lower(Http.block.text(src,at,n))),tag,src,at,n,val,vlen,Http.redirect.strip(t),{==},strip_clean(t))

def cert_absent(c: Maybe<&2,Http.Cert>) -> Bool:
  match c:
    case None{}: True{}
    case Some{v}: False{}

def safe(same: Bool, h: Headers, c: Maybe<&2,Http.Cert>) -> Bool:
  Bool.or(same,Bool.and(clean(h),cert_absent(c)))

type Route is Data:
  Route{left: Nat, method: String, url: Url.Abs, headers: Headers, cert: Maybe<&2,Http.Cert>, ca: String}

def route(x: Http.Next & Maybe<&2,Http.Cert> & String) -> Maybe<&2,Route>:
  match x:
    case Tuple{Http.NGo{left,Http.Hop{m,to,h,b}},Tuple{cert,ca}}: Some{Route{left,m,to,h,cert,ca}}
    case _: None{}

def safe_route(+origin: String, r: Maybe<&2,Route>) -> Bool:
  match r:
    case Some{Route{left,m,to,h,c,ca}}: safe(String.eq(origin,Http.redirect.origin(to)),h,c)
    case None{}: True{}

def safe_next(+from: String, x: Http.Next & Maybe<&2,Http.Cert> & String) -> Bool:
  safe_route(from,route(x))

def cross_safe(same: Bool, +h: Headers, cert: Maybe<&2,Http.Cert>) ->
    {safe(same,Http.redirect.cross(Bool.not(same),h),Bool.pick(Maybe<&2,Http.Cert>,same,cert,None{})) == True{} : Bool}:
  match same:
    case True{}: {==}
    case False{}:
      and_true(clean(Http.redirect.strip(h)),True{},strip_clean(h),{==})

def next_safe(+from: String, left: Nat, m: String, +to: Url.Abs, +h: Headers, body: Bytes.Bytes,
    cert: Maybe<&2,Http.Cert>, ca: String, drop: Bool) ->
    {safe_next(from,Http.next.trust(from,cert,ca,Http.fetch.hop(left,
      Http.Hop{m,to,Http.redirect.hdrs(h,drop,Bool.not(String.eq(from,Http.redirect.origin(to)))),body}))) == True{} : Bool}:
  match left:
    case 0n: {==}
    case 1n+k:
      cross_safe(String.eq(from,Http.redirect.origin(to)),
        Bool.pick(Headers,drop,Http.redirect.del(["content-type","content-encoding","content-language","content-location"],h),h),cert)

def resolved(dst: Maybe<&2,Url.Abs>, +s: U32, +method: String, +from: Url.Abs, h: Headers, b: Bytes.Bytes,
    res: Http.Res, left: Nat, cert: Maybe<&2,Http.Cert>, ca: String) ->
    {safe_next(Http.redirect.origin(from),Http.next.trust(Http.redirect.origin(from),cert,ca,
      Http.fetch.decide.r(left,res,Http.redirect.to(s,method,from,h,b,dst)))) == True{} : Bool}:
  match dst:
    case None{}: {==}
    case Some{to}:
      +drop = Bool.or(Bool.and(U32.is_eq(s,303),Bool.not(String.eq(method,"HEAD"))),Bool.and(Bool.or(U32.is_eq(s,301),U32.is_eq(s,302)),String.eq(method,"POST")))
      next_safe(Http.redirect.origin(from),left,Bool.pick(String,drop,"GET",method),to,h,Http.redirect.body(drop,b),cert,ca,drop)

def redirecting(ok: Bool, loc: String, s: U32, method: String, +from: Url.Abs, h: Headers, b: Bytes.Bytes,
    res: Http.Res, left: Nat, cert: Maybe<&2,Http.Cert>, ca: String) ->
    {safe_next(Http.redirect.origin(from),Http.next.trust(Http.redirect.origin(from),cert,ca,
      Http.fetch.decide.r(left,res,Http.redirect.if(s,Http.Hop{method,from,h,b},loc,ok)))) == True{} : Bool}:
  match ok:
    case False{}: {==}
    case True{}: resolved(Url.resolve(from,loc),s,method,from,h,b,res,left,cert,ca)

def step(+mode: Http.Mode, left: Nat, method: String, +from: Url.Abs, h: Headers, b: Bytes.Bytes,
    result: Result<&1,&1,Http.Err,Http.Res>, cert: Maybe<&2,Http.Cert>, ca: String) -> Http.Next & Maybe<&2,Http.Cert> & String:
  Http.next.trust(Http.redirect.origin(from),cert,ca,Http.fetch.policy(mode,left,Http.Hop{method,from,h,b},result))

def error_safe(bad: Bool, +from: Url.Abs, cert: Maybe<&2,Http.Cert>, ca: String, res: Http.Res) ->
    {safe_next(Http.redirect.origin(from),Http.next.trust(Http.redirect.origin(from),cert,ca,Http.fetch.error.res(res,bad))) == True{} : Bool}:
  match bad:
    case True{}: {==}
    case False{}: {==}

def step_safe(mode: Http.Mode, left: Nat, method: String, +from: Url.Abs, h: Headers, b: Bytes.Bytes,
    result: Result<&1,&1,Http.Err,Http.Res>, cert: Maybe<&2,Http.Cert>, ca: String) ->
    {safe_next(Http.redirect.origin(from),step(mode,left,method,from,h,b,result,cert,ca)) == True{} : Bool}:
  match mode result:
    case Http.ModeFollow{} Fail{e}: {==}
    case Http.ModeFollow{} Done{Http.Res{+s,+hr,br}}:
      redirecting(Bool.and(Http.redirect.code(s),Http.has_header(hr,"location")),Http.header(hr,"location"),s,method,from,h,b,Http.Res{s,hr,br},left,cert,ca)
    case Http.ModeManual{} _: {==}
    case Http.ModeError{} Fail{e}: {==}
    case Http.ModeError{} Done{Http.Res{+s,+hr,br}}:
      error_safe(Bool.and(Http.redirect.code(s),Http.has_header(hr,"location")),from,cert,ca,Http.Res{s,hr,br})

# Only response metadata drives redirects; step_safe above covers all request and response bodies.
type Response is Data:
  NoResponse{err: Http.Err}
  Received{status: U32, headers: Headers}

def response(r: Response) -> Result<&1,&1,Http.Err,Http.Res>:
  match r:
    case NoResponse{err}: Fail{err}
    case Received{s,h}: Done{Http.Res{s,h,Bytes.new(0)}}

def route_step(mode: Http.Mode, left: Nat, method: String, from: Url.Abs, h: Headers,
    r: Response, cert: Maybe<&2,Http.Cert>, ca: String) -> Maybe<&2,Route>:
  route(step(mode,left,method,from,h,Bytes.new(0),response(r),cert,ca))

def observe(result: Result<&1,&1,Http.Err,Http.Res>) -> Response:
  match result:
    case Fail{err}: NoResponse{err}
    case Done{Http.Res{s,h,b}}: Received{s,h}

def route_hop_body(left: Nat, +origin: String, +m: String, +to: Url.Abs, +h: Headers,
    b: Bytes.Bytes, b0: Bytes.Bytes, +c: Maybe<&2,Http.Cert>, +ca: String) ->
    {route(Http.next.trust(origin,c,ca,Http.fetch.hop(left,Http.Hop{m,to,h,b}))) ==
      route(Http.next.trust(origin,c,ca,Http.fetch.hop(left,Http.Hop{m,to,h,b0}))) : Maybe<&2,Route>}:
  match left:
    case 0n: {==}
    case 1n+k: {==}

def route_resolve_body(dst: Maybe<&2,Url.Abs>, +s: U32, +m: String, +from: Url.Abs, +h: Headers,
    b: Bytes.Bytes, body: Bytes.Bytes, +rh: Headers, left: Nat, +c: Maybe<&2,Http.Cert>, +ca: String) ->
    {route(Http.next.trust(Http.redirect.origin(from),c,ca,Http.fetch.decide.r(left,Http.Res{s,rh,body},Http.redirect.to(s,m,from,h,b,dst)))) ==
      route(Http.next.trust(Http.redirect.origin(from),c,ca,Http.fetch.decide.r(left,Http.Res{s,rh,Bytes.new(0)},Http.redirect.to(s,m,from,h,Bytes.new(0),dst)))) : Maybe<&2,Route>}:
  match dst:
    case None{}: {==}
    case Some{+to}:
      +origin = Http.redirect.origin(from)
      +drop = Bool.or(Bool.and(U32.is_eq(s,303),Bool.not(String.eq(m,"HEAD"))),Bool.and(Bool.or(U32.is_eq(s,301),U32.is_eq(s,302)),String.eq(m,"POST")))
      route_hop_body(left,origin,Bool.pick(String,drop,"GET",m),to,
        Http.redirect.hdrs(h,drop,Bool.not(String.eq(origin,Http.redirect.origin(to)))),
        Http.redirect.body(drop,b),Http.redirect.body(drop,Bytes.new(0)),c,ca)

def route_redirect_body(ok: Bool, +s: U32, +m: String, +from: Url.Abs, +h: Headers,
    b: Bytes.Bytes, body: Bytes.Bytes, +rh: Headers, left: Nat, +c: Maybe<&2,Http.Cert>, +ca: String) ->
    {route(Http.next.trust(Http.redirect.origin(from),c,ca,Http.fetch.decide.r(left,Http.Res{s,rh,body},Http.redirect.if(s,Http.Hop{m,from,h,b},Http.header(rh,"location"),ok)))) ==
      route(Http.next.trust(Http.redirect.origin(from),c,ca,Http.fetch.decide.r(left,Http.Res{s,rh,Bytes.new(0)},Http.redirect.if(s,Http.Hop{m,from,h,Bytes.new(0)},Http.header(rh,"location"),ok)))) : Maybe<&2,Route>}:
  match ok:
    case False{}: {==}
    case True{}: route_resolve_body(Url.resolve(from,Http.header(rh,"location")),s,m,from,h,b,body,rh,left,c,ca)

def route_error_body(bad: Bool, +origin: String, +c: Maybe<&2,Http.Cert>, +ca: String,
    +s: U32, +rh: Headers, b: Bytes.Bytes) ->
    {route(Http.next.trust(origin,c,ca,Http.fetch.error.res(Http.Res{s,rh,b},bad))) ==
      route(Http.next.trust(origin,c,ca,Http.fetch.error.res(Http.Res{s,rh,Bytes.new(0)},bad))) : Maybe<&2,Route>}:
  match bad:
    case True{}: {==}
    case False{}: {==}

def route_only_metadata(+mode: Http.Mode, +left: Nat, +m: String, +from: Url.Abs, +h: Headers,
    b: Bytes.Bytes, r: Result<&1,&1,Http.Err,Http.Res>, +c: Maybe<&2,Http.Cert>, +ca: String) ->
    {route(step(mode,left,m,from,h,b,r,c,ca)) == route_step(mode,left,m,from,h,observe(r),c,ca) : Maybe<&2,Route>}:
  match mode r:
    case Http.ModeFollow{} Fail{e}: {==}
    case Http.ModeFollow{} Done{Http.Res{+s,+rh,body}}:
      route_redirect_body(Bool.and(Http.redirect.code(s),Http.has_header(rh,"location")),s,m,from,h,b,body,rh,left,c,ca)
    case Http.ModeManual{} Fail{e}: {==}
    case Http.ModeManual{} Done{Http.Res{s,rh,body}}: {==}
    case Http.ModeError{} Fail{e}: {==}
    case Http.ModeError{} Done{Http.Res{+s,+rh,body}}:
      route_error_body(Bool.and(Http.redirect.code(s),Http.has_header(rh,"location")),Http.redirect.origin(from),c,ca,s,rh,body)

def trace_safe(trace: List<&2,Response>, +mode: Http.Mode, +origin: String, x: Maybe<&2,Route>) -> Bool:
  match trace x:
    case Nil{} _: safe_route(origin,x)
    case Con{r,tail} Some{Route{left,m,+from,+h,+cert,ca}}:
      Bool.and(safe(String.eq(origin,Http.redirect.origin(from)),h,cert),
        trace_safe(tail,mode,Http.redirect.origin(from),route_step(mode,left,m,from,h,r,cert,ca)))
    case Con{r,tail} None{}: True{}

def trace_sound(trace: List<&2,Response>, +mode: Http.Mode, +origin: String, x: Maybe<&2,Route>,
    p: {safe_route(origin,x) == True{} : Bool}) -> {trace_safe(trace,mode,origin,x) == True{} : Bool}:
  match trace x:
    case Nil{} _: p
    case Con{+r,+tail} Some{Route{+left,+m,+from,+h,+cert,+ca}}:
      +here = Http.redirect.origin(from)
      +next = route_step(mode,left,m,from,h,r,cert,ca)
      and_true(safe(String.eq(origin,here),h,cert),trace_safe(tail,mode,here,next),p,
        trace_sound(tail,mode,here,next,step_safe(mode,left,m,from,h,Bytes.new(0),response(r),cert,ca)))
    case Con{r,tail} None{}: {==}
