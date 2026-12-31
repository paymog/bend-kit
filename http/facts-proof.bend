# The one pass over the fields agrees with one lookup for each fact.
import Base
import ./pure.bend as Http
import ../bytes/decimal-proof.bend as Decimal
import ../bytes/lane-proof.bend as Lane

def some(h: Http.Headers, +t: U32, +k: String, +x: String) -> {Http.header.go(h, t, k, Some{x}) == x : String}:
  match h:
    case Http.HEnd{}:
      {==}
    case Http.HOwn{tag, name, value, rest}:
      {==}
    case Http.HRaw{tag, src, at, n, val, vlen, rest}:
      {==}

# A field whose tag differs changes no lookup.
def count_off(+tag: U32, +src: Http.Block, +at: U32, +n: U32, +val: U32, +vlen: U32, +t: Http.Headers, +g: U32, +k: String, +acc: U32, e: {U32.is_eq(tag, g) == False{} : Bool}) ->
    {Http.headers.count(Http.HRaw{tag, src, at, n, val, vlen, t}, g, k, acc) == Http.headers.count(t, g, k, acc) : U32}:
  %Equal.sym(Bool, U32.is_eq(tag, g), False{}, e) :
    {Http.headers.count(t, g, k, (Bool.to_u32(Http.name.hit.raw(_, src, at, n, k)) + acc : U32)) == Http.headers.count(t, g, k, acc) : U32}
  Equal.cong(U32, U32, x => Http.headers.count(t, g, k, x), (0 + acc : U32), acc, Decimal.add_zero(acc))

def count_on(+tag: U32, +src: Http.Block, +at: U32, +n: U32, +val: U32, +vlen: U32, +t: Http.Headers, +g: U32, +k: String, +acc: U32, e: {U32.is_eq(tag, g) == True{} : Bool}) ->
    {Http.headers.count(Http.HRaw{tag, src, at, n, val, vlen, t}, g, k, acc) == Http.headers.count(t, g, k, (Bool.to_u32(Http.block.eq(src, at, n, k)) + acc : U32)) : U32}:
  %Equal.sym(Bool, U32.is_eq(tag, g), True{}, e) :
    {Http.headers.count(t, g, k, (Bool.to_u32(Http.name.hit.raw(_, src, at, n, k)) + acc : U32)) ==
      Http.headers.count(t, g, k, (Bool.to_u32(Http.block.eq(src, at, n, k)) + acc : U32)) : U32}
  {==}

def take(v: Maybe<&2, String>, hit: Bool, src: Http.Block, val: U32, vlen: U32) -> Maybe<&2, String>:
  match v:
    case Some{x}:
      Some{x}
    case None{}:
      Http.field.raw(hit, src, val, vlen)

def header_off(+tag: U32, +src: Http.Block, +at: U32, +n: U32, +val: U32, +vlen: U32, +t: Http.Headers, +g: U32, +k: String, v: Maybe<&2, String>, e: {U32.is_eq(tag, g) == False{} : Bool}) ->
    {Http.header.go(Http.HRaw{tag, src, at, n, val, vlen, t}, g, k, v) == Http.header.go(t, g, k, v) : String}:
  match v:
    case Some{+x}:
      Equal.sym(String, Http.header.go(t, g, k, Some{x}), x, some(t, g, k, x))
    case None{}:
      %Equal.sym(Bool, U32.is_eq(tag, g), False{}, e) :
        {Http.header.go(t, g, k, Http.field.raw(Http.name.hit.raw(_, src, at, n, k), src, val, vlen)) == Http.header.go(t, g, k, None{}) : String}
      {==}

def header_on(+tag: U32, +src: Http.Block, +at: U32, +n: U32, +val: U32, +vlen: U32, +t: Http.Headers, +g: U32, +k: String, v: Maybe<&2, String>, e: {U32.is_eq(tag, g) == True{} : Bool}) ->
    {Http.header.go(Http.HRaw{tag, src, at, n, val, vlen, t}, g, k, v) == Http.header.go(t, g, k, take(v, Http.block.eq(src, at, n, k), src, val, vlen)) : String}:
  match v:
    case Some{+x}:
      Equal.sym(String, Http.header.go(t, g, k, Some{x}), x, some(t, g, k, x))
    case None{}:
      %Equal.sym(Bool, U32.is_eq(tag, g), True{}, e) :
        {Http.header.go(t, g, k, Http.field.raw(Http.name.hit.raw(_, src, at, n, k), src, val, vlen)) ==
          Http.header.go(t, g, k, Http.field.raw(Http.block.eq(src, at, n, k), src, val, vlen)) : String}
      {==}

def fields_off(+tag: U32, +src: Http.Block, +at: U32, +n: U32, +val: U32, +vlen: U32, +t: Http.Headers, +g: U32, +k: String, +c: String, e: {U32.is_eq(tag, g) == False{} : Bool}) ->
    {Http.facts.last(Http.fields.go(Http.HRaw{tag, src, at, n, val, vlen, t}, g, k), c) == Http.facts.last(Http.fields.go(t, g, k), c) : String}:
  %Equal.sym(Bool, U32.is_eq(tag, g), False{}, e) :
    {Http.facts.last(Http.fields.cons(Http.field.raw(Http.name.hit.raw(_, src, at, n, k), src, val, vlen), Http.fields.go(t, g, k)), c) ==
      Http.facts.last(Http.fields.go(t, g, k), c) : String}
  {==}

def fields_on(+tag: U32, +src: Http.Block, +at: U32, +n: U32, +val: U32, +vlen: U32, +t: Http.Headers, +g: U32, +k: String, +c: String, e: {U32.is_eq(tag, g) == True{} : Bool}) ->
    {Http.facts.last(Http.fields.go(Http.HRaw{tag, src, at, n, val, vlen, t}, g, k), c) ==
      Http.facts.last(Http.fields.cons(Http.field.raw(Http.block.eq(src, at, n, k), src, val, vlen), Http.fields.go(t, g, k)), c) : String}:
  %Equal.sym(Bool, U32.is_eq(tag, g), True{}, e) :
    {Http.facts.last(Http.fields.cons(Http.field.raw(Http.name.hit.raw(_, src, at, n, k), src, val, vlen), Http.fields.go(t, g, k)), c) ==
      Http.facts.last(Http.fields.cons(Http.field.raw(Http.block.eq(src, at, n, k), src, val, vlen), Http.fields.go(t, g, k)), c) : String}
  {==}

# Two names with different tags never share a field.
def other(+tag: U32, +g: U32, +o: U32, e: {U32.is_eq(tag, g) == True{} : Bool}, d: {U32.is_eq(g, o) == False{} : Bool}) ->
    {U32.is_eq(tag, o) == False{} : Bool}:
  %Equal.sym(U32, tag, g, Lane.is_eq_true(tag, g, e)) : {U32.is_eq(_, o) == False{} : Bool}
  d

def six(-a: U32, -b: U32, -c: U32, -d: String, -e: String, -f: String, -u: U32, -v: U32, -w: U32, -x: String, -y: String, -z: String,
    p: {a == u : U32}, q: {b == v : U32}, r: {c == w : U32}, s: {d == x : String}, t: {e == y : String}, o: {f == z : String}) ->
    {Http.Facts{a, b, c, Some{d}, e, Some{f}} == Http.Facts{u, v, w, Some{x}, y, Some{z}} : Http.Facts}:
  %p : {Http.Facts{a, b, c, Some{d}, e, Some{f}} == Http.Facts{_, v, w, Some{x}, y, Some{z}} : Http.Facts}
  %q : {Http.Facts{a, b, c, Some{d}, e, Some{f}} == Http.Facts{a, _, w, Some{x}, y, Some{z}} : Http.Facts}
  %r : {Http.Facts{a, b, c, Some{d}, e, Some{f}} == Http.Facts{a, b, _, Some{x}, y, Some{z}} : Http.Facts}
  %s : {Http.Facts{a, b, c, Some{d}, e, Some{f}} == Http.Facts{a, b, c, Some{_}, y, Some{z}} : Http.Facts}
  %t : {Http.Facts{a, b, c, Some{d}, e, Some{f}} == Http.Facts{a, b, c, Some{d}, _, Some{z}} : Http.Facts}
  %o : {Http.Facts{a, b, c, Some{d}, e, Some{f}} == Http.Facts{a, b, c, Some{d}, e, Some{_}} : Http.Facts}
  {==}

def host_hit(hit: Bool, +tag: U32, +src: Http.Block, +at: U32, +n: U32, +val: U32, +vlen: U32, +t: Http.Headers, +hosts: U32, +lengths: U32, +codings: U32, +length: Maybe<&2, String>, +coding: String, +expect: Maybe<&2, String>) ->
    {Http.Facts{Http.headers.count(t, 2024704428, "host", (Bool.to_u32(hit) + hosts : U32)), Http.headers.count(t, 2808531149, "content-length", lengths), Http.headers.count(t, 2177787573, "transfer-encoding", codings), Some{Http.header.go(t, 2808531149, "content-length", length)}, Http.facts.last(Http.fields.go(t, 2177787573, "transfer-encoding"), coding), Some{Http.header.go(t, 3040649795, "expect", expect)}} == Http.facts.slow(t, Http.facts.host(hit, Http.Facts{hosts, lengths, codings, length, coding, expect})) : Http.Facts}:
  match hit:
    case False{}:
      %Equal.sym(U32, (0 + hosts : U32), hosts, Decimal.add_zero(hosts)) :
        {Http.Facts{Http.headers.count(t, 2024704428, "host", _), Http.headers.count(t, 2808531149, "content-length", lengths), Http.headers.count(t, 2177787573, "transfer-encoding", codings), Some{Http.header.go(t, 2808531149, "content-length", length)}, Http.facts.last(Http.fields.go(t, 2177787573, "transfer-encoding"), coding), Some{Http.header.go(t, 3040649795, "expect", expect)}} == Http.facts.slow(t, Http.facts.host(False{}, Http.Facts{hosts, lengths, codings, length, coding, expect})) : Http.Facts}
      {==}
    case True{}:
      {==}

def length_hit(hit: Bool, +tag: U32, +src: Http.Block, +at: U32, +n: U32, +val: U32, +vlen: U32, +t: Http.Headers, +hosts: U32, +lengths: U32, +codings: U32, +length: Maybe<&2, String>, +coding: String, +expect: Maybe<&2, String>) ->
    {Http.Facts{Http.headers.count(t, 2024704428, "host", hosts), Http.headers.count(t, 2808531149, "content-length", (Bool.to_u32(hit) + lengths : U32)), Http.headers.count(t, 2177787573, "transfer-encoding", codings), Some{Http.header.go(t, 2808531149, "content-length", take(length, hit, src, val, vlen))}, Http.facts.last(Http.fields.go(t, 2177787573, "transfer-encoding"), coding), Some{Http.header.go(t, 3040649795, "expect", expect)}} == Http.facts.slow(t, Http.facts.length(hit, src, val, vlen, Http.Facts{hosts, lengths, codings, length, coding, expect})) : Http.Facts}:
  match hit length:
    case False{} None{}:
      %Equal.sym(U32, (0 + lengths : U32), lengths, Decimal.add_zero(lengths)) :
        {Http.Facts{Http.headers.count(t, 2024704428, "host", hosts), Http.headers.count(t, 2808531149, "content-length", _), Http.headers.count(t, 2177787573, "transfer-encoding", codings), Some{Http.header.go(t, 2808531149, "content-length", take(None{}, False{}, src, val, vlen))}, Http.facts.last(Http.fields.go(t, 2177787573, "transfer-encoding"), coding), Some{Http.header.go(t, 3040649795, "expect", expect)}} == Http.facts.slow(t, Http.facts.length(False{}, src, val, vlen, Http.Facts{hosts, lengths, codings, None{}, coding, expect})) : Http.Facts}
      {==}
    case False{} Some{+x}:
      %Equal.sym(U32, (0 + lengths : U32), lengths, Decimal.add_zero(lengths)) :
        {Http.Facts{Http.headers.count(t, 2024704428, "host", hosts), Http.headers.count(t, 2808531149, "content-length", _), Http.headers.count(t, 2177787573, "transfer-encoding", codings), Some{Http.header.go(t, 2808531149, "content-length", take(Some{x}, False{}, src, val, vlen))}, Http.facts.last(Http.fields.go(t, 2177787573, "transfer-encoding"), coding), Some{Http.header.go(t, 3040649795, "expect", expect)}} == Http.facts.slow(t, Http.facts.length(False{}, src, val, vlen, Http.Facts{hosts, lengths, codings, Some{x}, coding, expect})) : Http.Facts}
      {==}
    case True{} None{}:
      {==}
    case True{} Some{+x}:
      {==}

def coding_hit(hit: Bool, +tag: U32, +src: Http.Block, +at: U32, +n: U32, +val: U32, +vlen: U32, +t: Http.Headers, +hosts: U32, +lengths: U32, +codings: U32, +length: Maybe<&2, String>, +coding: String, +expect: Maybe<&2, String>) ->
    {Http.Facts{Http.headers.count(t, 2024704428, "host", hosts), Http.headers.count(t, 2808531149, "content-length", lengths), Http.headers.count(t, 2177787573, "transfer-encoding", (Bool.to_u32(hit) + codings : U32)), Some{Http.header.go(t, 2808531149, "content-length", length)}, Http.facts.last(Http.fields.cons(Http.field.raw(hit, src, val, vlen), Http.fields.go(t, 2177787573, "transfer-encoding")), coding), Some{Http.header.go(t, 3040649795, "expect", expect)}} == Http.facts.slow(t, Http.facts.coding(hit, src, val, vlen, Http.Facts{hosts, lengths, codings, length, coding, expect})) : Http.Facts}:
  match hit:
    case False{}:
      %Equal.sym(U32, (0 + codings : U32), codings, Decimal.add_zero(codings)) :
        {Http.Facts{Http.headers.count(t, 2024704428, "host", hosts), Http.headers.count(t, 2808531149, "content-length", lengths), Http.headers.count(t, 2177787573, "transfer-encoding", _), Some{Http.header.go(t, 2808531149, "content-length", length)}, Http.facts.last(Http.fields.cons(Http.field.raw(False{}, src, val, vlen), Http.fields.go(t, 2177787573, "transfer-encoding")), coding), Some{Http.header.go(t, 3040649795, "expect", expect)}} == Http.facts.slow(t, Http.facts.coding(False{}, src, val, vlen, Http.Facts{hosts, lengths, codings, length, coding, expect})) : Http.Facts}
      {==}
    case True{}:
      {==}

def expect_hit(hit: Bool, +tag: U32, +src: Http.Block, +at: U32, +n: U32, +val: U32, +vlen: U32, +t: Http.Headers, +hosts: U32, +lengths: U32, +codings: U32, +length: Maybe<&2, String>, +coding: String, +expect: Maybe<&2, String>) ->
    {Http.Facts{Http.headers.count(t, 2024704428, "host", hosts), Http.headers.count(t, 2808531149, "content-length", lengths), Http.headers.count(t, 2177787573, "transfer-encoding", codings), Some{Http.header.go(t, 2808531149, "content-length", length)}, Http.facts.last(Http.fields.go(t, 2177787573, "transfer-encoding"), coding), Some{Http.header.go(t, 3040649795, "expect", take(expect, hit, src, val, vlen))}} == Http.facts.slow(t, Http.facts.expect(hit, src, val, vlen, Http.Facts{hosts, lengths, codings, length, coding, expect})) : Http.Facts}:
  match hit expect:
    case False{} None{}:
      {==}
    case False{} Some{+x}:
      {==}
    case True{} None{}:
      {==}
    case True{} Some{+x}:
      {==}

def host_step(+tag: U32, +src: Http.Block, +at: U32, +n: U32, +val: U32, +vlen: U32, +t: Http.Headers, +hosts: U32, +lengths: U32, +codings: U32, +length: Maybe<&2, String>, +coding: String, +expect: Maybe<&2, String>, +eH: {U32.is_eq(tag, 2024704428) == True{} : Bool}, +eL: {U32.is_eq(tag, 2808531149) == False{} : Bool}, +eT: {U32.is_eq(tag, 2177787573) == False{} : Bool}, +eE: {U32.is_eq(tag, 3040649795) == False{} : Bool}) ->
    {Http.facts.slow(Http.HRaw{tag, src, at, n, val, vlen, t}, Http.Facts{hosts, lengths, codings, length, coding, expect}) == Http.facts.slow(t, Http.facts.host(Http.block.eq(src, at, n, "host"), Http.Facts{hosts, lengths, codings, length, coding, expect})) : Http.Facts}:
  Equal.trans(Http.Facts, Http.facts.slow(Http.HRaw{tag, src, at, n, val, vlen, t}, Http.Facts{hosts, lengths, codings, length, coding, expect}), Http.Facts{Http.headers.count(t, 2024704428, "host", (Bool.to_u32(Http.block.eq(src, at, n, "host")) + hosts : U32)), Http.headers.count(t, 2808531149, "content-length", lengths), Http.headers.count(t, 2177787573, "transfer-encoding", codings), Some{Http.header.go(t, 2808531149, "content-length", length)}, Http.facts.last(Http.fields.go(t, 2177787573, "transfer-encoding"), coding), Some{Http.header.go(t, 3040649795, "expect", expect)}},
    Http.facts.slow(t, Http.facts.host(Http.block.eq(src, at, n, "host"), Http.Facts{hosts, lengths, codings, length, coding, expect})),
    six(Http.headers.count(Http.HRaw{tag, src, at, n, val, vlen, t}, 2024704428, "host", hosts), Http.headers.count(Http.HRaw{tag, src, at, n, val, vlen, t}, 2808531149, "content-length", lengths), Http.headers.count(Http.HRaw{tag, src, at, n, val, vlen, t}, 2177787573, "transfer-encoding", codings), Http.header.go(Http.HRaw{tag, src, at, n, val, vlen, t}, 2808531149, "content-length", length), Http.facts.last(Http.fields.go(Http.HRaw{tag, src, at, n, val, vlen, t}, 2177787573, "transfer-encoding"), coding), Http.header.go(Http.HRaw{tag, src, at, n, val, vlen, t}, 3040649795, "expect", expect),
    Http.headers.count(t, 2024704428, "host", (Bool.to_u32(Http.block.eq(src, at, n, "host")) + hosts : U32)), Http.headers.count(t, 2808531149, "content-length", lengths), Http.headers.count(t, 2177787573, "transfer-encoding", codings), Http.header.go(t, 2808531149, "content-length", length), Http.facts.last(Http.fields.go(t, 2177787573, "transfer-encoding"), coding), Http.header.go(t, 3040649795, "expect", expect),
    count_on(tag, src, at, n, val, vlen, t, 2024704428, "host", hosts, eH),
    count_off(tag, src, at, n, val, vlen, t, 2808531149, "content-length", lengths, eL),
    count_off(tag, src, at, n, val, vlen, t, 2177787573, "transfer-encoding", codings, eT),
    header_off(tag, src, at, n, val, vlen, t, 2808531149, "content-length", length, eL),
    fields_off(tag, src, at, n, val, vlen, t, 2177787573, "transfer-encoding", coding, eT),
    header_off(tag, src, at, n, val, vlen, t, 3040649795, "expect", expect, eE)),
    host_hit(Http.block.eq(src, at, n, "host"), tag, src, at, n, val, vlen, t, hosts, lengths, codings, length, coding, expect))

def length_step(+tag: U32, +src: Http.Block, +at: U32, +n: U32, +val: U32, +vlen: U32, +t: Http.Headers, +hosts: U32, +lengths: U32, +codings: U32, +length: Maybe<&2, String>, +coding: String, +expect: Maybe<&2, String>, +eH: {U32.is_eq(tag, 2024704428) == False{} : Bool}, +eL: {U32.is_eq(tag, 2808531149) == True{} : Bool}, +eT: {U32.is_eq(tag, 2177787573) == False{} : Bool}, +eE: {U32.is_eq(tag, 3040649795) == False{} : Bool}) ->
    {Http.facts.slow(Http.HRaw{tag, src, at, n, val, vlen, t}, Http.Facts{hosts, lengths, codings, length, coding, expect}) == Http.facts.slow(t, Http.facts.length(Http.block.eq(src, at, n, "content-length"), src, val, vlen, Http.Facts{hosts, lengths, codings, length, coding, expect})) : Http.Facts}:
  Equal.trans(Http.Facts, Http.facts.slow(Http.HRaw{tag, src, at, n, val, vlen, t}, Http.Facts{hosts, lengths, codings, length, coding, expect}), Http.Facts{Http.headers.count(t, 2024704428, "host", hosts), Http.headers.count(t, 2808531149, "content-length", (Bool.to_u32(Http.block.eq(src, at, n, "content-length")) + lengths : U32)), Http.headers.count(t, 2177787573, "transfer-encoding", codings), Some{Http.header.go(t, 2808531149, "content-length", take(length, Http.block.eq(src, at, n, "content-length"), src, val, vlen))}, Http.facts.last(Http.fields.go(t, 2177787573, "transfer-encoding"), coding), Some{Http.header.go(t, 3040649795, "expect", expect)}},
    Http.facts.slow(t, Http.facts.length(Http.block.eq(src, at, n, "content-length"), src, val, vlen, Http.Facts{hosts, lengths, codings, length, coding, expect})),
    six(Http.headers.count(Http.HRaw{tag, src, at, n, val, vlen, t}, 2024704428, "host", hosts), Http.headers.count(Http.HRaw{tag, src, at, n, val, vlen, t}, 2808531149, "content-length", lengths), Http.headers.count(Http.HRaw{tag, src, at, n, val, vlen, t}, 2177787573, "transfer-encoding", codings), Http.header.go(Http.HRaw{tag, src, at, n, val, vlen, t}, 2808531149, "content-length", length), Http.facts.last(Http.fields.go(Http.HRaw{tag, src, at, n, val, vlen, t}, 2177787573, "transfer-encoding"), coding), Http.header.go(Http.HRaw{tag, src, at, n, val, vlen, t}, 3040649795, "expect", expect),
    Http.headers.count(t, 2024704428, "host", hosts), Http.headers.count(t, 2808531149, "content-length", (Bool.to_u32(Http.block.eq(src, at, n, "content-length")) + lengths : U32)), Http.headers.count(t, 2177787573, "transfer-encoding", codings), Http.header.go(t, 2808531149, "content-length", take(length, Http.block.eq(src, at, n, "content-length"), src, val, vlen)), Http.facts.last(Http.fields.go(t, 2177787573, "transfer-encoding"), coding), Http.header.go(t, 3040649795, "expect", expect),
    count_off(tag, src, at, n, val, vlen, t, 2024704428, "host", hosts, eH),
    count_on(tag, src, at, n, val, vlen, t, 2808531149, "content-length", lengths, eL),
    count_off(tag, src, at, n, val, vlen, t, 2177787573, "transfer-encoding", codings, eT),
    header_on(tag, src, at, n, val, vlen, t, 2808531149, "content-length", length, eL),
    fields_off(tag, src, at, n, val, vlen, t, 2177787573, "transfer-encoding", coding, eT),
    header_off(tag, src, at, n, val, vlen, t, 3040649795, "expect", expect, eE)),
    length_hit(Http.block.eq(src, at, n, "content-length"), tag, src, at, n, val, vlen, t, hosts, lengths, codings, length, coding, expect))

def coding_step(+tag: U32, +src: Http.Block, +at: U32, +n: U32, +val: U32, +vlen: U32, +t: Http.Headers, +hosts: U32, +lengths: U32, +codings: U32, +length: Maybe<&2, String>, +coding: String, +expect: Maybe<&2, String>, +eH: {U32.is_eq(tag, 2024704428) == False{} : Bool}, +eL: {U32.is_eq(tag, 2808531149) == False{} : Bool}, +eT: {U32.is_eq(tag, 2177787573) == True{} : Bool}, +eE: {U32.is_eq(tag, 3040649795) == False{} : Bool}) ->
    {Http.facts.slow(Http.HRaw{tag, src, at, n, val, vlen, t}, Http.Facts{hosts, lengths, codings, length, coding, expect}) == Http.facts.slow(t, Http.facts.coding(Http.block.eq(src, at, n, "transfer-encoding"), src, val, vlen, Http.Facts{hosts, lengths, codings, length, coding, expect})) : Http.Facts}:
  Equal.trans(Http.Facts, Http.facts.slow(Http.HRaw{tag, src, at, n, val, vlen, t}, Http.Facts{hosts, lengths, codings, length, coding, expect}), Http.Facts{Http.headers.count(t, 2024704428, "host", hosts), Http.headers.count(t, 2808531149, "content-length", lengths), Http.headers.count(t, 2177787573, "transfer-encoding", (Bool.to_u32(Http.block.eq(src, at, n, "transfer-encoding")) + codings : U32)), Some{Http.header.go(t, 2808531149, "content-length", length)}, Http.facts.last(Http.fields.cons(Http.field.raw(Http.block.eq(src, at, n, "transfer-encoding"), src, val, vlen), Http.fields.go(t, 2177787573, "transfer-encoding")), coding), Some{Http.header.go(t, 3040649795, "expect", expect)}},
    Http.facts.slow(t, Http.facts.coding(Http.block.eq(src, at, n, "transfer-encoding"), src, val, vlen, Http.Facts{hosts, lengths, codings, length, coding, expect})),
    six(Http.headers.count(Http.HRaw{tag, src, at, n, val, vlen, t}, 2024704428, "host", hosts), Http.headers.count(Http.HRaw{tag, src, at, n, val, vlen, t}, 2808531149, "content-length", lengths), Http.headers.count(Http.HRaw{tag, src, at, n, val, vlen, t}, 2177787573, "transfer-encoding", codings), Http.header.go(Http.HRaw{tag, src, at, n, val, vlen, t}, 2808531149, "content-length", length), Http.facts.last(Http.fields.go(Http.HRaw{tag, src, at, n, val, vlen, t}, 2177787573, "transfer-encoding"), coding), Http.header.go(Http.HRaw{tag, src, at, n, val, vlen, t}, 3040649795, "expect", expect),
    Http.headers.count(t, 2024704428, "host", hosts), Http.headers.count(t, 2808531149, "content-length", lengths), Http.headers.count(t, 2177787573, "transfer-encoding", (Bool.to_u32(Http.block.eq(src, at, n, "transfer-encoding")) + codings : U32)), Http.header.go(t, 2808531149, "content-length", length), Http.facts.last(Http.fields.cons(Http.field.raw(Http.block.eq(src, at, n, "transfer-encoding"), src, val, vlen), Http.fields.go(t, 2177787573, "transfer-encoding")), coding), Http.header.go(t, 3040649795, "expect", expect),
    count_off(tag, src, at, n, val, vlen, t, 2024704428, "host", hosts, eH),
    count_off(tag, src, at, n, val, vlen, t, 2808531149, "content-length", lengths, eL),
    count_on(tag, src, at, n, val, vlen, t, 2177787573, "transfer-encoding", codings, eT),
    header_off(tag, src, at, n, val, vlen, t, 2808531149, "content-length", length, eL),
    fields_on(tag, src, at, n, val, vlen, t, 2177787573, "transfer-encoding", coding, eT),
    header_off(tag, src, at, n, val, vlen, t, 3040649795, "expect", expect, eE)),
    coding_hit(Http.block.eq(src, at, n, "transfer-encoding"), tag, src, at, n, val, vlen, t, hosts, lengths, codings, length, coding, expect))

def expect_step(+tag: U32, +src: Http.Block, +at: U32, +n: U32, +val: U32, +vlen: U32, +t: Http.Headers, +hosts: U32, +lengths: U32, +codings: U32, +length: Maybe<&2, String>, +coding: String, +expect: Maybe<&2, String>, +eH: {U32.is_eq(tag, 2024704428) == False{} : Bool}, +eL: {U32.is_eq(tag, 2808531149) == False{} : Bool}, +eT: {U32.is_eq(tag, 2177787573) == False{} : Bool}, +eE: {U32.is_eq(tag, 3040649795) == True{} : Bool}) ->
    {Http.facts.slow(Http.HRaw{tag, src, at, n, val, vlen, t}, Http.Facts{hosts, lengths, codings, length, coding, expect}) == Http.facts.slow(t, Http.facts.expect(Http.block.eq(src, at, n, "expect"), src, val, vlen, Http.Facts{hosts, lengths, codings, length, coding, expect})) : Http.Facts}:
  Equal.trans(Http.Facts, Http.facts.slow(Http.HRaw{tag, src, at, n, val, vlen, t}, Http.Facts{hosts, lengths, codings, length, coding, expect}), Http.Facts{Http.headers.count(t, 2024704428, "host", hosts), Http.headers.count(t, 2808531149, "content-length", lengths), Http.headers.count(t, 2177787573, "transfer-encoding", codings), Some{Http.header.go(t, 2808531149, "content-length", length)}, Http.facts.last(Http.fields.go(t, 2177787573, "transfer-encoding"), coding), Some{Http.header.go(t, 3040649795, "expect", take(expect, Http.block.eq(src, at, n, "expect"), src, val, vlen))}},
    Http.facts.slow(t, Http.facts.expect(Http.block.eq(src, at, n, "expect"), src, val, vlen, Http.Facts{hosts, lengths, codings, length, coding, expect})),
    six(Http.headers.count(Http.HRaw{tag, src, at, n, val, vlen, t}, 2024704428, "host", hosts), Http.headers.count(Http.HRaw{tag, src, at, n, val, vlen, t}, 2808531149, "content-length", lengths), Http.headers.count(Http.HRaw{tag, src, at, n, val, vlen, t}, 2177787573, "transfer-encoding", codings), Http.header.go(Http.HRaw{tag, src, at, n, val, vlen, t}, 2808531149, "content-length", length), Http.facts.last(Http.fields.go(Http.HRaw{tag, src, at, n, val, vlen, t}, 2177787573, "transfer-encoding"), coding), Http.header.go(Http.HRaw{tag, src, at, n, val, vlen, t}, 3040649795, "expect", expect),
    Http.headers.count(t, 2024704428, "host", hosts), Http.headers.count(t, 2808531149, "content-length", lengths), Http.headers.count(t, 2177787573, "transfer-encoding", codings), Http.header.go(t, 2808531149, "content-length", length), Http.facts.last(Http.fields.go(t, 2177787573, "transfer-encoding"), coding), Http.header.go(t, 3040649795, "expect", take(expect, Http.block.eq(src, at, n, "expect"), src, val, vlen)),
    count_off(tag, src, at, n, val, vlen, t, 2024704428, "host", hosts, eH),
    count_off(tag, src, at, n, val, vlen, t, 2808531149, "content-length", lengths, eL),
    count_off(tag, src, at, n, val, vlen, t, 2177787573, "transfer-encoding", codings, eT),
    header_off(tag, src, at, n, val, vlen, t, 2808531149, "content-length", length, eL),
    fields_off(tag, src, at, n, val, vlen, t, 2177787573, "transfer-encoding", coding, eT),
    header_on(tag, src, at, n, val, vlen, t, 3040649795, "expect", expect, eE)),
    expect_hit(Http.block.eq(src, at, n, "expect"), tag, src, at, n, val, vlen, t, hosts, lengths, codings, length, coding, expect))

def none_step(+tag: U32, +src: Http.Block, +at: U32, +n: U32, +val: U32, +vlen: U32, +t: Http.Headers, +hosts: U32, +lengths: U32, +codings: U32, +length: Maybe<&2, String>, +coding: String, +expect: Maybe<&2, String>, +eH: {U32.is_eq(tag, 2024704428) == False{} : Bool}, +eL: {U32.is_eq(tag, 2808531149) == False{} : Bool}, +eT: {U32.is_eq(tag, 2177787573) == False{} : Bool}, +eE: {U32.is_eq(tag, 3040649795) == False{} : Bool}) ->
    {Http.facts.slow(Http.HRaw{tag, src, at, n, val, vlen, t}, Http.Facts{hosts, lengths, codings, length, coding, expect}) == Http.facts.slow(t, Http.Facts{hosts, lengths, codings, length, coding, expect}) : Http.Facts}:
  six(Http.headers.count(Http.HRaw{tag, src, at, n, val, vlen, t}, 2024704428, "host", hosts), Http.headers.count(Http.HRaw{tag, src, at, n, val, vlen, t}, 2808531149, "content-length", lengths), Http.headers.count(Http.HRaw{tag, src, at, n, val, vlen, t}, 2177787573, "transfer-encoding", codings), Http.header.go(Http.HRaw{tag, src, at, n, val, vlen, t}, 2808531149, "content-length", length), Http.facts.last(Http.fields.go(Http.HRaw{tag, src, at, n, val, vlen, t}, 2177787573, "transfer-encoding"), coding), Http.header.go(Http.HRaw{tag, src, at, n, val, vlen, t}, 3040649795, "expect", expect),
    Http.headers.count(t, 2024704428, "host", hosts), Http.headers.count(t, 2808531149, "content-length", lengths), Http.headers.count(t, 2177787573, "transfer-encoding", codings), Http.header.go(t, 2808531149, "content-length", length), Http.facts.last(Http.fields.go(t, 2177787573, "transfer-encoding"), coding), Http.header.go(t, 3040649795, "expect", expect),
    count_off(tag, src, at, n, val, vlen, t, 2024704428, "host", hosts, eH),
    count_off(tag, src, at, n, val, vlen, t, 2808531149, "content-length", lengths, eL),
    count_off(tag, src, at, n, val, vlen, t, 2177787573, "transfer-encoding", codings, eT),
    header_off(tag, src, at, n, val, vlen, t, 2808531149, "content-length", length, eL),
    fields_off(tag, src, at, n, val, vlen, t, 2177787573, "transfer-encoding", coding, eT),
    header_off(tag, src, at, n, val, vlen, t, 3040649795, "expect", expect, eE))

def step(bH: Bool, bL: Bool, bT: Bool, bE: Bool, +tag: U32, +src: Http.Block, +at: U32, +n: U32, +val: U32, +vlen: U32, +t: Http.Headers, +hosts: U32, +lengths: U32, +codings: U32, +length: Maybe<&2, String>, +coding: String, +expect: Maybe<&2, String>,
    +eH: {U32.is_eq(tag, 2024704428) == bH : Bool},
    +eL: {U32.is_eq(tag, 2808531149) == bL : Bool},
    +eT: {U32.is_eq(tag, 2177787573) == bT : Bool},
    +eE: {U32.is_eq(tag, 3040649795) == bE : Bool}) ->
    {Http.facts.slow(Http.HRaw{tag, src, at, n, val, vlen, t}, Http.Facts{hosts, lengths, codings, length, coding, expect}) == Http.facts.slow(t, Http.facts.raw(bH, bL, bT, bE, src, at, n, val, vlen, Http.Facts{hosts, lengths, codings, length, coding, expect})) : Http.Facts}:
  match bH bL bT bE:
    case True{} _ _ _:
      host_step(tag, src, at, n, val, vlen, t, hosts, lengths, codings, length, coding, expect, eH, other(tag, 2024704428, 2808531149, eH, {==}), other(tag, 2024704428, 2177787573, eH, {==}), other(tag, 2024704428, 3040649795, eH, {==}))
    case False{} True{} _ _:
      length_step(tag, src, at, n, val, vlen, t, hosts, lengths, codings, length, coding, expect, eH, eL, other(tag, 2808531149, 2177787573, eL, {==}), other(tag, 2808531149, 3040649795, eL, {==}))
    case False{} False{} True{} _:
      coding_step(tag, src, at, n, val, vlen, t, hosts, lengths, codings, length, coding, expect, eH, eL, eT, other(tag, 2177787573, 3040649795, eT, {==}))
    case False{} False{} False{} True{}:
      expect_step(tag, src, at, n, val, vlen, t, hosts, lengths, codings, length, coding, expect, eH, eL, eT, eE)
    case False{} False{} False{} False{}:
      none_step(tag, src, at, n, val, vlen, t, hosts, lengths, codings, length, coding, expect, eH, eL, eT, eE)

# The fields come back, with the facts that the lookups give.
def fold(h: Http.Headers, +f: Http.Facts) -> {Http.facts.go(h, f) == (h, Http.facts.slow(h, f)) : Http.Headers & Http.Facts}:
  match h f:
    case Http.HEnd{} _:
      {==}
    case Http.HOwn{tag, name, value, t} _:
      {==}
    case Http.HRaw{+tag, +src, +at, +n, +val, +vlen, +t} Http.Facts{+hosts, +lengths, +codings, +length, +coding, +expect}:
      +next = Http.facts.raw(U32.is_eq(tag, 2024704428), U32.is_eq(tag, 2808531149), U32.is_eq(tag, 2177787573), U32.is_eq(tag, 3040649795), src, at, n, val, vlen, Http.Facts{hosts, lengths, codings, length, coding, expect})
      %Equal.sym(Http.Headers & Http.Facts, Http.facts.go(t, next), (t, Http.facts.slow(t, next)), fold(t, next)) :
        {Http.facts.cons(tag, src, at, n, val, vlen, _) == (Http.HRaw{tag, src, at, n, val, vlen, t}, Http.facts.slow(Http.HRaw{tag, src, at, n, val, vlen, t}, Http.Facts{hosts, lengths, codings, length, coding, expect})) : Http.Headers & Http.Facts}
      Equal.cong(Http.Facts, Http.Headers & Http.Facts, x => (Http.HRaw{tag, src, at, n, val, vlen, t}, x), Http.facts.slow(t, next), Http.facts.slow(Http.HRaw{tag, src, at, n, val, vlen, t}, Http.Facts{hosts, lengths, codings, length, coding, expect}),
        Equal.sym(Http.Facts, Http.facts.slow(Http.HRaw{tag, src, at, n, val, vlen, t}, Http.Facts{hosts, lengths, codings, length, coding, expect}), Http.facts.slow(t, next),
          step(U32.is_eq(tag, 2024704428), U32.is_eq(tag, 2808531149), U32.is_eq(tag, 2177787573), U32.is_eq(tag, 3040649795), tag, src, at, n, val, vlen, t, hosts, lengths, codings, length, coding, expect, {==}, {==}, {==}, {==})))
