import Base
import ./LAWS.bend as Laws
import ./pure.bend as O
import bend-kit-time@0.3.0.6/pure.bend as Time
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-url@0.4.1.0/url.bend as Url
import bend-kit-json@0.7.3.2/json.bend as Json
import ./state-proof.bend as State
import ./base64-proof.bend as B64
import ./hub-proof.bend as Hub
import ../lemmas/array.bend as Tree

def callback.accepts.pick(ok: Bool, +err: String, desc: String, +code: String) ->
    {Laws.callback.ok(O.callback.pick(ok, err, desc, code)) ==
      Bool.and(ok, Bool.and(String.is_empty(err), Bool.not(String.is_empty(code)))) : Bool}:
  match ok err code:
    case False{} e c:
      {==}
    case True{} SCon{h, t} c:
      {==}
    case True{} SNil{} SNil{}:
      {==}
    case True{} SNil{} SCon{h, t}:
      {==}

def callback.accepts.map(+state: String, m: Maybe<&2, Url.Url>) ->
    {Laws.callback.ok(O.callback.m(state, m)) == Laws.callback.want(state, m) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{Url.Url{p, +q}}:
      +err = O.param(q, "error")
      +code = O.param(q, "code")
      callback.accepts.pick(O.state.matches(O.state.param(q), state), err, O.param(q, "error_description"), code)

def callback.query.part(r: String & String) ->
    {O.callback.query.part(r) == Laws.query.pair(r) : Maybe<&2, Url.Url>}:
  (path, query) = r
  {==}

def callback.query.prefix(r: String & String) ->
    {O.callback.query.unfragmented(r) == Laws.query.prefix(r) : Maybe<&2, Url.Url>}:
  (prefix, fragment) = r
  callback.query.part(Url.take_to(prefix, 63))

def callback.query(+url: String) -> {O.callback.query(url) == Laws.callback.query(url) : Maybe<&2, Url.Url>}:
  callback.query.prefix(Url.take_to(url, 35))

def Laws.callback_acceptance(url, state):
  %callback.query(url) : {Laws.callback.ok(O.callback(url, state)) == Laws.callback.want(state, _) : Bool}
  callback.accepts.map(state, O.callback.query(url))

def Laws.callback_state(url, expected, code, accepted):
  State.callback.state.map(expected, Laws.callback.query(url),
    (%Laws.callback_acceptance(url, expected) : {_ == True{} : Bool}
     %Equal.sym(Result<&1, &1, O.Err, String>, O.callback(url, expected), Done{code}, accepted) :
       {Laws.callback.ok(_) == True{} : Bool}
     {==}))

def Laws.b64url_uses_url_alphabet(body):
  B64.alphabet(body)

def parse.accepts.pick(ok: Bool, +status: U32, +old: String, now: Time.Instant, body: Bytes.Bytes, g: O.Got) ->
    {Laws.parse.ok(O.token.pick(ok, status, old, now, body, g)) == ok : Bool}:
  match ok g:
    case True{} O.Got{a, k, r, s, e, er, d}:
      {==}
    case False{} O.Got{a, k, r, s, e, er, d}:
      {==}

def fields.of(g: O.Got) -> Laws.ReplyFields:
  O.Got{a, k, r, s, e, er, d} = g
  Laws.ReplyFields{a, k}

def fields.update(g: O.Got, +key: String, +value: String) ->
    {fields.of(O.got.put(g, key, value)) == Laws.fields.put(fields.of(g), key, value) : Laws.ReplyFields}:
  O.Got{a, k, r, s, e, er, d} = g
  {==}

def parse.accepts.fields(entries: List<&1, Bytes.Bytes & Json.Val>, +g: O.Got,
    +status: U32, +old: String, now: Time.Instant, body: Bytes.Bytes) ->
    {Laws.parse.ok(O.token.of(status, old, now, body, Some{O.got.go(entries, g)})) ==
      Laws.parse.want(status, Some{Laws.fields.scan(entries, fields.of(g))}) : Bool}:
  match entries g:
    case Nil{} O.Got{+a, +k, +r, +s, +e, +er, +d}:
      +current : O.Got = O.Got{a, k, r, s, e, er, d}
      parse.accepts.pick(O.good(status, current), status, old, now, body, current)
    case Con{(k, v), tail} +current:
      +key = Bytes.to_string(k)
      +value = O.got.text(v)
      %fields.update(current, key, value) :
        {Laws.parse.ok(O.token.of(status, old, now, body, Some{O.got.go(tail, O.got.put(current, key, value))})) ==
         Laws.parse.want(status, Some{Laws.fields.scan(tail, _)}) : Bool}
      parse.accepts.fields(tail, O.got.put(current, key, value), status, old, now, body)

def parse.accepts.obj(v: Json.Val, +status: U32, +old: String, now: Time.Instant, body: Bytes.Bytes) ->
    {Laws.parse.ok(O.token.of(status, old, now, body, O.got.obj(v))) ==
      Laws.parse.want(status, Laws.fields.object(v)) : Bool}:
  match v:
    case Json.Obj{entries}:
      parse.accepts.fields(entries, O.Got{"", "", "", "", "", "", ""}, status, old, now, body)
    case Json.Null{}:
      {==}
    case Json.Flag{on}:
      {==}
    case Json.Num{s}:
      {==}
    case Json.Str{s}:
      {==}
    case Json.Arr{xs}:
      {==}

def parse.accepts.json(m: Maybe<&1, Json.Val>, +status: U32, +old: String, now: Time.Instant, body: Bytes.Bytes) ->
    {Laws.parse.ok(O.token.of(status, old, now, body, O.got(m))) ==
      Laws.parse.want(status, Laws.fields.json(m)) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{obj}:
      parse.accepts.obj(obj, status, old, now, body)

def parse.accepts.copy(+status: U32, +old: String, now: Time.Instant, r: Bytes.Bytes & Bytes.Bytes) ->
    {Laws.parse.ok(O.parse.copy(status, old, now, r)) == Laws.parse.want(status, Laws.parse.fields(r)) : Bool}:
  (body, copy) = r
  parse.accepts.json(Json.parse.bytes(copy), status, old, now, body)

def Laws.parse_acceptance(status, old, now, body):
  parse.accepts.copy(status, old, now, Bytes.slice(body, 0, 4294967295))

def Laws.b64url_roundtrip(len, buf, valid, limit, bound, fits):
  Hub.b64url.snapshot(len, buf, valid, limit, bound, fits, Tree.snapshot(U32, buf))

def Laws.basic_credentials(id, secret):
  {==}

def basic.token(+x: String) -> {x == String.drop("Basic " ++ x, 6n) : String}:
  match x:
    case SNil{}:
      {==}
    case SCon{h, t}:
      {==}

def Laws.basic_roundtrip(id, secret, limit, bound, fits):
  +c = Laws.credentials(id, secret)
  +x = Bytes.to_base64(Bytes.from_string(c))
  %basic.token(x) : {Bytes.from_base64(_) == Some{Bytes.from_string(c)} : Maybe<&1, Bytes.Bytes>}
  Hub.basic(c, limit, bound, fits)

def expiring.cmp(c: Cmp) -> {Bool.not(Cmp.is_lt(c)) == Cmp.is_ge(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def expiring.due(expires: Maybe<&2, Time.Instant>, now: Time.Instant, +skew: U32) ->
    {O.expiring.at(expires, now, skew) == Laws.due(expires, now, skew) : Bool}:
  match expires:
    case None{}:
      {==}
    case Some{at}:
      expiring.cmp(Time.Instant.cmp(Time.Instant.add(now, Time.Duration.of_secs(Time.i64(skew))), at))

def Laws.expiring_threshold(tok, now, skew):
  O.Token{a, k, r, s, e} = tok
  expiring.due(e, now, skew)

def Laws.pkce_verifier_rfc7636():
  {==}

def Laws.pkce_challenge_rfc7636():
  {==}

def Laws.basic_rfc6749():
  {==}

def Laws.callback_error():
  {==}

def Laws.parse_token():
  {==}

def Laws.parse_keeps_refresh():
  {==}

def Laws.parse_expires():
  {==}

def Laws.parse_expires_string():
  {==}

def Laws.parse_error():
  {==}

def Laws.parse_not_json():
  {==}

