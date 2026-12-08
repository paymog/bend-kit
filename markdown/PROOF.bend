import Base
import bend-mathlib@0.8.0.0/string.bend as S
import ./markdown.bend as M
import ./LAWS.bend as Laws

# ---- basics

def never(-P: Type, x: Empty) -> P:
  match x:

def absurd(-P: Type, e: {False{} == True{} : Bool}) -> P:
  never(P, S.internal_false_ne_true(e))

def and_l(x: Bool, -y: Bool, h: {Bool.and(x, y) == True{} : Bool}) -> {x == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      absurd({False{} == True{} : Bool}, h)

def and_r(x: Bool, -y: Bool, h: {Bool.and(x, y) == True{} : Bool}) -> {y == True{} : Bool}:
  match x:
    case True{}:
      h
    case False{}:
      absurd({y == True{} : Bool}, h)

def and_intro(x: Bool, -y: Bool, hx: {x == True{} : Bool}, hy: {y == True{} : Bool}) -> {Bool.and(x, y) == True{} : Bool}:
  match x:
    case True{}:
      hy
    case False{}:
      absurd({Bool.and(False{}, y) == True{} : Bool}, hx)

# Reading a ++ b reads a, then b.
def run_app(a: String, -b: String, q: Laws.Q) -> {Laws.run(b, Laws.run(a, q)) == Laws.run(a ++ b, q) : Laws.Q}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{+y}, t}:
      run_app(t, b, Laws.step(q, y))

# A piece that reads from text back to text can sit in front of any text.
def cont(x: String, -k: String, h: {Laws.run(x, Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(k, Laws.QText{}) == Laws.run(x ++ k, Laws.QText{}) : Laws.Q}:
  %h : {Laws.run(k, _) == Laws.run(x ++ k, Laws.QText{}) : Laws.Q}
  run_app(x, k, Laws.QText{})

# ---- escaped text

def text.pick(
  b1: Bool, b2: Bool, b3: Bool, b4: Bool, +c: U32, -r: String, -k: String,
  e1: {b1 == U32.is_eq(c, 38) : Bool}, e2: {b2 == U32.is_eq(c, 60) : Bool}, e3: {b3 == U32.is_eq(c, 62) : Bool}, e4: {b4 == U32.is_eq(c, 34) : Bool},
  ih: {Laws.run(k, Laws.QText{}) == Laws.run(r ++ k, Laws.QText{}) : Laws.Q}
) -> {Laws.run(k, Laws.QText{}) == Laws.run(M.esc.pick(b1, b2, b3, b4, Chr{c}, r) ++ k, Laws.QText{}) : Laws.Q}:
  match b1 b2 b3 b4:
    case True{} _ _ _:
      ih
    case False{} True{} _ _:
      ih
    case False{} False{} True{} _:
      ih
    case False{} False{} False{} True{}:
      ih
    case False{} False{} False{} False{}:
      %e2 : {Laws.run(k, Laws.QText{}) == Laws.run(r ++ k, Laws.text.step(_, U32.is_eq(c, 38), U32.is_eq(c, 62), U32.is_eq(c, 34))) : Laws.Q}
      %e1 : {Laws.run(k, Laws.QText{}) == Laws.run(r ++ k, Laws.text.step(False{}, _, U32.is_eq(c, 62), U32.is_eq(c, 34))) : Laws.Q}
      %e3 : {Laws.run(k, Laws.QText{}) == Laws.run(r ++ k, Laws.text.step(False{}, False{}, _, U32.is_eq(c, 34))) : Laws.Q}
      %e4 : {Laws.run(k, Laws.QText{}) == Laws.run(r ++ k, Laws.text.step(False{}, False{}, False{}, _)) : Laws.Q}
      ih

# Escaped text reads from text back to text.
def text_k(s: String, -k: String) -> {Laws.run(k, Laws.QText{}) == Laws.run(M.esc(s) ++ k, Laws.QText{}) : Laws.Q}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+y}, t}:
      text.pick(U32.is_eq(y, 38), U32.is_eq(y, 60), U32.is_eq(y, 62), U32.is_eq(y, 34), y, M.esc(t), k, {==}, {==}, {==}, {==}, text_k(t, k))

def attr.pick(
  b1: Bool, b2: Bool, b3: Bool, b4: Bool, +c: U32, -r: String, -k: String, -tag: String,
  e1: {b1 == U32.is_eq(c, 38) : Bool}, e2: {b2 == U32.is_eq(c, 60) : Bool}, e3: {b3 == U32.is_eq(c, 62) : Bool}, e4: {b4 == U32.is_eq(c, 34) : Bool},
  ih: {Laws.run(k, Laws.QAttr{tag}) == Laws.run(r ++ k, Laws.QAttr{tag}) : Laws.Q}
) -> {Laws.run(k, Laws.QAttr{tag}) == Laws.run(M.esc.pick(b1, b2, b3, b4, Chr{c}, r) ++ k, Laws.QAttr{tag}) : Laws.Q}:
  match b1 b2 b3 b4:
    case True{} _ _ _:
      ih
    case False{} True{} _ _:
      ih
    case False{} False{} True{} _:
      ih
    case False{} False{} False{} True{}:
      ih
    case False{} False{} False{} False{}:
      %e1 : {Laws.run(k, Laws.QAttr{tag}) == Laws.run(r ++ k, Laws.attr.step(_, U32.is_eq(c, 34), U32.is_eq(c, 60), U32.is_eq(c, 62), tag)) : Laws.Q}
      %e4 : {Laws.run(k, Laws.QAttr{tag}) == Laws.run(r ++ k, Laws.attr.step(False{}, _, U32.is_eq(c, 60), U32.is_eq(c, 62), tag)) : Laws.Q}
      %e2 : {Laws.run(k, Laws.QAttr{tag}) == Laws.run(r ++ k, Laws.attr.step(False{}, False{}, _, U32.is_eq(c, 62), tag)) : Laws.Q}
      %e3 : {Laws.run(k, Laws.QAttr{tag}) == Laws.run(r ++ k, Laws.attr.step(False{}, False{}, False{}, _, tag)) : Laws.Q}
      ih

# Escaped text stays inside a quoted attribute value.
def attr_k(s: String, -tag: String, -k: String) -> {Laws.run(k, Laws.QAttr{tag}) == Laws.run(M.esc(s) ++ k, Laws.QAttr{tag}) : Laws.Q}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+y}, t}:
      attr.pick(U32.is_eq(y, 38), U32.is_eq(y, 60), U32.is_eq(y, 62), U32.is_eq(y, 34), y, M.esc(t), k, tag, {==}, {==}, {==}, {==}, attr_k(t, tag, k))

# ---- URL values

def pch.go(amp: Bool, ok: Bool) -> Bool:
  match amp:
    case True{}:
      False{}
    case False{}:
      ok

# c may stand raw in an href or src value.
def pch(+c: U32) -> Bool:
  pch.go(U32.is_eq(c, 38), Laws.url_char(c))

def uplain(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{y}, t}:
      pch(y) && uplain(t)

def uplain_app(a: String, -b: String, +ha: {uplain(a) == True{} : Bool}, hb: {uplain(b) == True{} : Bool}) -> {uplain(a ++ b) == True{} : Bool}:
  match a:
    case SNil{}:
      hb
    case SCon{Chr{+y}, t}:
      and_intro(pch(y), uplain(t ++ b), and_l(pch(y), uplain(t), ha), uplain_app(t, b, and_r(pch(y), uplain(t), ha), hb))

def when_pch(b: Bool, -y: U32, -r: U32, hy: {pch(y) == True{} : Bool}, hr: {pch(r) == True{} : Bool}) -> {pch(M.when(U32, b, u => y, u => r)) == True{} : Bool}:
  match b:
    case True{}:
      hy
    case False{}:
      hr

def hexd.go_ok(s: String, +n: U32, +i: U32, +hs: {uplain(s) == True{} : Bool}) -> {pch(M.hexd.go(s, n, i)) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+y}, t}:
      when_pch(M.eq(n, i), y, M.hexd.go(t, n, (i + 1 : U32)), and_l(pch(y), uplain(t), hs), hexd.go_ok(t, n, (i + 1 : U32), and_r(pch(y), uplain(t), hs)))

def hexd_ok(+n: U32) -> {pch(M.hexd(n)) == True{} : Bool}:
  hexd.go_ok("0123456789ABCDEF", n, 0, {==})

def uplain_pct(+b: U32) -> {uplain(M.pct(b)) == True{} : Bool}:
  and_intro(pch(M.hexd((b >> 4n : U32))), uplain(SCon{Chr{M.hexd((b .&. 15 : U32))}, SNil{}}), hexd_ok((b >> 4n : U32)), and_intro(pch(M.hexd((b .&. 15 : U32))), True{}, hexd_ok((b .&. 15 : U32)), {==}))

def when_up(b: Bool, -x: String, -y: String, hx: {uplain(x) == True{} : Bool}, hy: {uplain(y) == True{} : Bool}) -> {uplain(M.when(String, b, u => x, u => y)) == True{} : Bool}:
  match b:
    case True{}:
      hx
    case False{}:
      hy

# Each UTF-8 octet as %XX is plain URL text.
def uplain_utf8(+c: U32) -> {uplain(M.pct_utf8(c)) == True{} : Bool}:
  when_up(U32.is_lt(c, 128), M.pct(c), M.when(String, U32.is_lt(c, 2048), v => M.pct((192 + (c >> 6n) : U32)) ++ M.pct((128 + (c .&. 63) : U32)), v => M.when(String, U32.is_lt(c, 65536), w => M.pct((224 + (c >> 12n) : U32)) ++ M.pct((128 + ((c >> 6n) .&. 63) : U32)) ++ M.pct((128 + (c .&. 63) : U32)), w => M.pct((240 + (c >> 18n) : U32)) ++ M.pct((128 + ((c >> 12n) .&. 63) : U32)) ++ M.pct((128 + ((c >> 6n) .&. 63) : U32)) ++ M.pct((128 + (c .&. 63) : U32)))), uplain_pct(c),
    when_up(U32.is_lt(c, 2048), M.pct((192 + (c >> 6n) : U32)) ++ M.pct((128 + (c .&. 63) : U32)), M.when(String, U32.is_lt(c, 65536), w => M.pct((224 + (c >> 12n) : U32)) ++ M.pct((128 + ((c >> 6n) .&. 63) : U32)) ++ M.pct((128 + (c .&. 63) : U32)), w => M.pct((240 + (c >> 18n) : U32)) ++ M.pct((128 + ((c >> 12n) .&. 63) : U32)) ++ M.pct((128 + ((c >> 6n) .&. 63) : U32)) ++ M.pct((128 + (c .&. 63) : U32))), uplain_app(M.pct((192 + (c >> 6n) : U32)), M.pct((128 + (c .&. 63) : U32)), uplain_pct((192 + (c >> 6n) : U32)), uplain_pct((128 + (c .&. 63) : U32))),
      when_up(U32.is_lt(c, 65536), M.pct((224 + (c >> 12n) : U32)) ++ M.pct((128 + ((c >> 6n) .&. 63) : U32)) ++ M.pct((128 + (c .&. 63) : U32)), M.pct((240 + (c >> 18n) : U32)) ++ M.pct((128 + ((c >> 12n) .&. 63) : U32)) ++ M.pct((128 + ((c >> 6n) .&. 63) : U32)) ++ M.pct((128 + (c .&. 63) : U32)), uplain_app(M.pct((224 + (c >> 12n) : U32)), M.pct((128 + ((c >> 6n) .&. 63) : U32)) ++ M.pct((128 + (c .&. 63) : U32)), uplain_pct((224 + (c >> 12n) : U32)), uplain_app(M.pct((128 + ((c >> 6n) .&. 63) : U32)), M.pct((128 + (c .&. 63) : U32)), uplain_pct((128 + ((c >> 6n) .&. 63) : U32)), uplain_pct((128 + (c .&. 63) : U32)))), uplain_app(M.pct((240 + (c >> 18n) : U32)), M.pct((128 + ((c >> 12n) .&. 63) : U32)) ++ M.pct((128 + ((c >> 6n) .&. 63) : U32)) ++ M.pct((128 + (c .&. 63) : U32)), uplain_pct((240 + (c >> 18n) : U32)), uplain_app(M.pct((128 + ((c >> 12n) .&. 63) : U32)), M.pct((128 + ((c >> 6n) .&. 63) : U32)) ++ M.pct((128 + (c .&. 63) : U32)), uplain_pct((128 + ((c >> 12n) .&. 63) : U32)), uplain_app(M.pct((128 + ((c >> 6n) .&. 63) : U32)), M.pct((128 + (c .&. 63) : U32)), uplain_pct((128 + ((c >> 6n) .&. 63) : U32)), uplain_pct((128 + (c .&. 63) : U32))))))))

def revapp_app(a: String, -b: String, -acc: String) -> {M.revapp(b, M.revapp(a, acc)) == M.revapp(a ++ b, acc) : String}:
  match a:
    case SNil{}:
      {==}
    case SCon{h, t}:
      revapp_app(t, b, SCon{h, acc})

def plain.go(
  b1: Bool, b2: Bool, +c: U32, -t: String, -k: String, -tag: String, acc: String,
  e1: {b1 == U32.is_eq(c, 38) : Bool}, e2: {b2 == Laws.url_char(c) : Bool},
  hv: {Bool.and(pch.go(b1, b2), uplain(t)) == True{} : Bool},
  ih: @a: String -> {uplain(t) == True{} : Bool} -> {Laws.run(k, Laws.QUrl{tag, M.revapp(t, a)}) == Laws.run(t ++ k, Laws.QUrl{tag, a}) : Laws.Q}
) -> {Laws.run(k, Laws.QUrl{tag, M.revapp(t, SCon{Chr{c}, acc})}) == Laws.run(SCon{Chr{c}, t ++ k}, Laws.QUrl{tag, acc}) : Laws.Q}:
  match b1 b2:
    case True{} _:
      absurd({Laws.run(k, Laws.QUrl{tag, M.revapp(t, SCon{Chr{c}, acc})}) == Laws.run(SCon{Chr{c}, t ++ k}, Laws.QUrl{tag, acc}) : Laws.Q}, hv)
    case False{} True{}:
      %e1 : {Laws.run(k, Laws.QUrl{tag, M.revapp(t, SCon{Chr{c}, acc})}) == Laws.run(t ++ k, Laws.url.step(_, Laws.url_char(c), U32.is_eq(c, 34), c, tag, acc)) : Laws.Q}
      %e2 : {Laws.run(k, Laws.QUrl{tag, M.revapp(t, SCon{Chr{c}, acc})}) == Laws.run(t ++ k, Laws.url.step(False{}, _, U32.is_eq(c, 34), c, tag, acc)) : Laws.Q}
      ih(SCon{Chr{c}, acc}, hv)
    case False{} False{}:
      absurd({Laws.run(k, Laws.QUrl{tag, M.revapp(t, SCon{Chr{c}, acc})}) == Laws.run(SCon{Chr{c}, t ++ k}, Laws.QUrl{tag, acc}) : Laws.Q}, hv)

# Plain URL text stays inside an href or src value, which keeps it.
def plain_k(v: String, -k: String, -tag: String, acc: String, hv: {uplain(v) == True{} : Bool}) -> {Laws.run(k, Laws.QUrl{tag, M.revapp(v, acc)}) == Laws.run(v ++ k, Laws.QUrl{tag, acc}) : Laws.Q}:
  match v:
    case SNil{}:
      {==}
    case SCon{Chr{+y}, t}:
      plain.go(U32.is_eq(y, 38), Laws.url_char(y), y, t, k, tag, acc, {==}, {==}, hv, a => h => plain_k(t, k, tag, a, h))

def href.go(
  b1: Bool, b2: Bool, b3: Bool, +c: U32, -t: String, -k: String, -tag: String, +acc: String,
  e1: {b1 == U32.is_eq(c, 38) : Bool}, e3: {b3 == M.href_safe(c) : Bool},
  ih: @a: String -> {Laws.run(k, Laws.QUrl{tag, M.revapp(M.href(t), a)}) == Laws.run(M.href(t) ++ k, Laws.QUrl{tag, a}) : Laws.Q}
) -> {Laws.run(k, Laws.QUrl{tag, M.revapp(M.href.pick(b1, b2, b3, c, M.href(t)), acc)}) == Laws.run(M.href.pick(b1, b2, b3, c, M.href(t)) ++ k, Laws.QUrl{tag, acc}) : Laws.Q}:
  match b1 b2 b3:
    case True{} _ _:
      ih(M.revapp("&amp;", acc))
    case False{} True{} _:
      ih(M.revapp("&#x27;", acc))
    case False{} False{} True{}:
      %e1 : {Laws.run(k, Laws.QUrl{tag, M.revapp(M.href(t), SCon{Chr{c}, acc})}) == Laws.run(M.href(t) ++ k, Laws.url.step(_, Laws.url_char(c), U32.is_eq(c, 34), c, tag, acc)) : Laws.Q}
      %e3 : {Laws.run(k, Laws.QUrl{tag, M.revapp(M.href(t), SCon{Chr{c}, acc})}) == Laws.run(M.href(t) ++ k, Laws.url.step(False{}, _, U32.is_eq(c, 34), c, tag, acc)) : Laws.Q}
      ih(SCon{Chr{c}, acc})
    case False{} False{} False{}:
      %S.internal_append_assoc(M.pct_utf8(c), M.href(t), k) : {Laws.run(k, Laws.QUrl{tag, M.revapp(M.pct_utf8(c) ++ M.href(t), acc)}) == Laws.run(_, Laws.QUrl{tag, acc}) : Laws.Q}
      %revapp_app(M.pct_utf8(c), M.href(t), acc) : {Laws.run(k, Laws.QUrl{tag, _}) == Laws.run(M.pct_utf8(c) ++ M.href(t) ++ k, Laws.QUrl{tag, acc}) : Laws.Q}
      %plain_k(M.pct_utf8(c), M.href(t) ++ k, tag, acc, uplain_utf8(c)) : {Laws.run(k, Laws.QUrl{tag, M.revapp(M.href(t), M.revapp(M.pct_utf8(c), acc))}) == _ : Laws.Q}
      ih(M.revapp(M.pct_utf8(c), acc))

# An encoded URL stays inside an href or src value, which keeps it.
def href_k(d: String, -k: String, -tag: String, acc: String) -> {Laws.run(k, Laws.QUrl{tag, M.revapp(M.href(d), acc)}) == Laws.run(M.href(d) ++ k, Laws.QUrl{tag, acc}) : Laws.Q}:
  match d:
    case SNil{}:
      {==}
    case SCon{Chr{+y}, t}:
      href.go(U32.is_eq(y, 38), U32.is_eq(y, 39), M.href_safe(y), y, t, k, tag, acc, {==}, {==}, a => href_k(t, k, tag, a))

def revapp_go(a: String, -acc: String) -> {String.reverse.go(a, acc) == M.revapp(a, acc) : String}:
  match a:
    case SNil{}:
      {==}
    case SCon{h, t}:
      revapp_go(t, SCon{h, acc})

def rev_revapp(+h: String) -> {h == String.reverse(M.revapp(h, SNil{})) : String}:
  %revapp_go(h, SNil{}) : {h == String.reverse(_) : String}
  S.internal_reverse_reverse(h)

def ci_eq(p: String, s: String) -> {M.pre_ci(p, s) == Laws.starts_ci(p, s) : Bool}:
  match p:
    case SNil{}:
      {==}
    case SCon{Chr{+a}, pt}:
      match s:
        case SNil{}:
          {==}
        case SCon{Chr{+b}, st}:
          %ci_eq(pt, st) : {Bool.and(M.eq(M.lower(b), a), M.pre_ci(pt, st)) == Bool.and(U32.is_eq(Laws.lower(b), a), _) : Bool}
          {==}

def bad.of(i1: Bool, i2: Bool, i3: Bool, i4: Bool, j1: Bool, j2: Bool, j3: Bool, j4: Bool) -> Bool:
  Bool.not(i1 || i2 || i3 || i4) && (j1 || j2 || j3 || j4)

# The renderer refuses exactly the URLs the law refuses.
def bad_eq(+v: String) -> {M.url.bad(v) == Laws.bad_url(v) : Bool}:
  %ci_eq("data:image/png", v) : {M.url.bad(v) == bad.of(_, Laws.starts_ci("data:image/gif", v), Laws.starts_ci("data:image/jpeg", v), Laws.starts_ci("data:image/webp", v), Laws.starts_ci("javascript:", v), Laws.starts_ci("vbscript:", v), Laws.starts_ci("file:", v), Laws.starts_ci("data:", v)) : Bool}
  %ci_eq("data:image/gif", v) : {M.url.bad(v) == bad.of(M.pre_ci("data:image/png", v), _, Laws.starts_ci("data:image/jpeg", v), Laws.starts_ci("data:image/webp", v), Laws.starts_ci("javascript:", v), Laws.starts_ci("vbscript:", v), Laws.starts_ci("file:", v), Laws.starts_ci("data:", v)) : Bool}
  %ci_eq("data:image/jpeg", v) : {M.url.bad(v) == bad.of(M.pre_ci("data:image/png", v), M.pre_ci("data:image/gif", v), _, Laws.starts_ci("data:image/webp", v), Laws.starts_ci("javascript:", v), Laws.starts_ci("vbscript:", v), Laws.starts_ci("file:", v), Laws.starts_ci("data:", v)) : Bool}
  %ci_eq("data:image/webp", v) : {M.url.bad(v) == bad.of(M.pre_ci("data:image/png", v), M.pre_ci("data:image/gif", v), M.pre_ci("data:image/jpeg", v), _, Laws.starts_ci("javascript:", v), Laws.starts_ci("vbscript:", v), Laws.starts_ci("file:", v), Laws.starts_ci("data:", v)) : Bool}
  %ci_eq("javascript:", v) : {M.url.bad(v) == bad.of(M.pre_ci("data:image/png", v), M.pre_ci("data:image/gif", v), M.pre_ci("data:image/jpeg", v), M.pre_ci("data:image/webp", v), _, Laws.starts_ci("vbscript:", v), Laws.starts_ci("file:", v), Laws.starts_ci("data:", v)) : Bool}
  %ci_eq("vbscript:", v) : {M.url.bad(v) == bad.of(M.pre_ci("data:image/png", v), M.pre_ci("data:image/gif", v), M.pre_ci("data:image/jpeg", v), M.pre_ci("data:image/webp", v), M.pre_ci("javascript:", v), _, Laws.starts_ci("file:", v), Laws.starts_ci("data:", v)) : Bool}
  %ci_eq("file:", v) : {M.url.bad(v) == bad.of(M.pre_ci("data:image/png", v), M.pre_ci("data:image/gif", v), M.pre_ci("data:image/jpeg", v), M.pre_ci("data:image/webp", v), M.pre_ci("javascript:", v), M.pre_ci("vbscript:", v), _, Laws.starts_ci("data:", v)) : Bool}
  %ci_eq("data:", v) : {M.url.bad(v) == bad.of(M.pre_ci("data:image/png", v), M.pre_ci("data:image/gif", v), M.pre_ci("data:image/jpeg", v), M.pre_ci("data:image/webp", v), M.pre_ci("javascript:", v), M.pre_ci("vbscript:", v), M.pre_ci("file:", v), _) : Bool}
  {==}

def keep.go(b: Bool, +d: String, -tag: String, -k: String, e: {b == M.url.bad(M.href(d)) : Bool}) -> {Laws.run(k, Laws.QTag{tag ++ "\""}) == Laws.run(Bool.pick(String, b, SNil{}, M.href(d)) ++ SCon{'"', k}, Laws.QUrl{tag, SNil{}}) : Laws.Q}:
  match b:
    case True{}:
      {==}
    case False{}:
      %href_k(d, SCon{'"', k}, tag, SNil{}) : {Laws.run(k, Laws.QTag{tag ++ "\""}) == _ : Laws.Q}
      %rev_revapp(M.href(d)) : {Laws.run(k, Laws.QTag{tag ++ "\""}) == Laws.run(k, Laws.url.close(Laws.bad_url(_), tag)) : Laws.Q}
      %bad_eq(M.href(d)) : {Laws.run(k, Laws.QTag{tag ++ "\""}) == Laws.run(k, Laws.url.close(_, tag)) : Laws.Q}
      %e : {Laws.run(k, Laws.QTag{tag ++ "\""}) == Laws.run(k, Laws.url.close(_, tag)) : Laws.Q}
      {==}

# A safe-mode URL value passes the URL rule and closes its quote.
def url_k(+d: String, -tag: String, -k: String) -> {Laws.run(k, Laws.QTag{tag ++ "\""}) == Laws.run(M.url(True{}, d) ++ SCon{'"', k}, Laws.QUrl{tag, SNil{}}) : Laws.Q}:
  keep.go(M.url.bad(M.href(d)), d, tag, k, {==})

# ---- inline HTML

def br_k(h: Bool, -k: String, hk: {Laws.run(k, Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(Bool.pick(String, h, "<br />\n", "\n") ++ k, Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match h:
    case True{}:
      hk
    case False{}:
      hk

def brack_k(img: Bool, -k: String, hk: {Laws.run(k, Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(Bool.pick(String, img, "![", "[") ++ k, Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match img:
    case True{}:
      hk
    case False{}:
      hk

def pick_k(c: Bool, a: String, b: String, -k: String, ha: {Laws.run(a, Laws.QText{}) == Laws.QText{} : Laws.Q}, hb: {Laws.run(b, Laws.QText{}) == Laws.QText{} : Laws.Q}, hk: {Laws.run(k, Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(Bool.pick(String, c, a, b) ++ k, Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match c:
    case True{}:
      %cont(a, k, ha) : {_ == Laws.QText{} : Laws.Q}
      hk
    case False{}:
      %cont(b, k, hb) : {_ == Laws.QText{} : Laws.Q}
      hk

def wrap_k(tag: M.Tag, body: String, h: {Laws.run(body, Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run("<" ++ M.tag.name(tag) ++ ">" ++ body ++ "</" ++ M.tag.name(tag) ++ ">", Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match tag:
    case M.TEm{}:
      %cont(body, "</em>", h) : {_ == Laws.QText{} : Laws.Q}
      {==}
    case M.TStrong{}:
      %cont(body, "</strong>", h) : {_ == Laws.QText{} : Laws.Q}
      {==}
    case M.TDel{}:
      %cont(body, "</del>", h) : {_ == Laws.QText{} : Laws.Q}
      {==}

def img_title(t: Maybe<&2, String>, -k: String, hk: {Laws.run(k, Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(M.title_attr(t) ++ " />" ++ k, Laws.QTag{"img src=\"\" alt=\"\""}) == Laws.QText{} : Laws.Q}:
  match t:
    case None{}:
      hk
    case Some{+x}:
      %S.internal_append_assoc(M.esc(x), "\"", " />" ++ k) : {Laws.run(_, Laws.QAttr{"img src=\"\" alt=\"\" title=\""}) == Laws.QText{} : Laws.Q}
      %attr_k(x, "img src=\"\" alt=\"\" title=\"", "\" />" ++ k) : {_ == Laws.QText{} : Laws.Q}
      hk

def link_title(t: Maybe<&2, String>, +kids: String, -k: String, hi: {Laws.run(kids, Laws.QText{}) == Laws.QText{} : Laws.Q}, hk: {Laws.run(k, Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(M.title_attr(t) ++ ">" ++ kids ++ "</a>" ++ k, Laws.QTag{"a href=\"\""}) == Laws.QText{} : Laws.Q}:
  match t:
    case None{}:
      %cont(kids, "</a>" ++ k, hi) : {_ == Laws.QText{} : Laws.Q}
      hk
    case Some{+x}:
      %S.internal_append_assoc(M.esc(x), "\"", ">" ++ kids ++ "</a>" ++ k) : {Laws.run(_, Laws.QAttr{"a href=\"\" title=\""}) == Laws.QText{} : Laws.Q}
      %attr_k(x, "a href=\"\" title=\"", "\">" ++ kids ++ "</a>" ++ k) : {_ == Laws.QText{} : Laws.Q}
      %cont(kids, "</a>" ++ k, hi) : {_ == Laws.QText{} : Laws.Q}
      hk

# Every inline list renders, in safe mode, to HTML that reads from text back to text.
def inl_ok(xs: List<&2, M.Inl>, +g: Bool, +st: Bool) -> {Laws.run(M.r.inl(xs, M.Opts{True{}, g}, st), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match xs:
    case Nil{}:
      {==}
    case Con{M.IText{+s}, +rest}:
      %text_k(s, M.r.inl(rest, M.Opts{True{}, g}, st)) : {_ == Laws.QText{} : Laws.Q}
      inl_ok(rest, g, st)
    case Con{M.ICode{+x}, +rest}:
      %text_k(x, "</code>" ++ M.r.inl(rest, M.Opts{True{}, g}, st)) : {_ == Laws.QText{} : Laws.Q}
      inl_ok(rest, g, st)
    case Con{M.IRaw{+x}, +rest}:
      inl_ok(rest, g, st)
    case Con{M.IBr{+h}, +rest}:
      br_k(h, M.r.inl(rest, M.Opts{True{}, g}, st), inl_ok(rest, g, st))
    case Con{M.IAuto{+h, +x}, +rest}:
      %url_k(h, "a href=\"", ">" ++ M.esc(x) ++ "</a>" ++ M.r.inl(rest, M.Opts{True{}, g}, st)) : {_ == Laws.QText{} : Laws.Q}
      %text_k(x, "</a>" ++ M.r.inl(rest, M.Opts{True{}, g}, st)) : {_ == Laws.QText{} : Laws.Q}
      inl_ok(rest, g, st)
    case Con{M.IImg{+d, +t, +x}, +rest}:
      %url_k(d, "img src=\"", " alt=\"" ++ M.esc(x) ++ "\"" ++ M.title_attr(t) ++ " />" ++ M.r.inl(rest, M.Opts{True{}, g}, st)) : {_ == Laws.QText{} : Laws.Q}
      %attr_k(x, "img src=\"\" alt=\"", "\"" ++ M.title_attr(t) ++ " />" ++ M.r.inl(rest, M.Opts{True{}, g}, st)) : {_ == Laws.QText{} : Laws.Q}
      img_title(t, M.r.inl(rest, M.Opts{True{}, g}, st), inl_ok(rest, g, st))
    case Con{M.ILink{+d, +t, +kids, +x}, +rest}:
      %url_k(d, "a href=\"", M.title_attr(t) ++ ">" ++ M.r.inl(kids, M.Opts{True{}, g}, False{}) ++ "</a>" ++ M.r.inl(rest, M.Opts{True{}, g}, st)) : {_ == Laws.QText{} : Laws.Q}
      link_title(t, M.r.inl(kids, M.Opts{True{}, g}, False{}), M.r.inl(rest, M.Opts{True{}, g}, st), inl_ok(kids, g, False{}), inl_ok(rest, g, st))
    case Con{M.IEmph{+tag, +kids}, +rest}:
      +hk = inl_ok(kids, g, M.tag.strong(tag))
      +body = M.r.inl(kids, M.Opts{True{}, g}, M.tag.strong(tag))
      pick_k(g && st && M.tag.strong(tag), body, "<" ++ M.tag.name(tag) ++ ">" ++ body ++ "</" ++ M.tag.name(tag) ++ ">", M.r.inl(rest, M.Opts{True{}, g}, st), hk, wrap_k(tag, body, hk), inl_ok(rest, g, st))
    case Con{M.IDelim{+c, +n, +og, +op, +cl}, +rest}:
      %text_k(M.rep(c, n), M.r.inl(rest, M.Opts{True{}, g}, st)) : {_ == Laws.QText{} : Laws.Q}
      inl_ok(rest, g, st)
    case Con{M.IBrack{+img, +a, +af, +m}, +rest}:
      brack_k(img, M.r.inl(rest, M.Opts{True{}, g}, st), inl_ok(rest, g, st))
    case Con{M.IMark{}, +rest}:
      inl_ok(rest, g, st)

def inline_ok(+s: String, +refs: List<&2, M.Ref>, +g: Bool) -> {Laws.run(M.inline(s, refs, M.Opts{True{}, g}), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  inl_ok(M.inl.nodes(s, refs, g), g, False{})

# ---- block HTML, written reversed

def rev_put(+s: String, +out: String) -> {String.reverse(out) ++ s == String.reverse(M.revapp(s, out)) : String}:
  %revapp_go(s, out) : {String.reverse(out) ++ s == String.reverse(_) : String}
  %S.internal_reverse_go_spec(s, out) : {String.reverse(out) ++ s == String.reverse(_) : String}
  %S.internal_reverse_append(String.reverse(s), out) : {String.reverse(out) ++ s == _ : String}
  %S.internal_reverse_reverse(s) : {String.reverse(out) ++ s == String.reverse(out) ++ _ : String}
  {==}

def put_ok(+s: String, +out: String, hs: {Laws.run(s, Laws.QText{}) == Laws.QText{} : Laws.Q}, +ho: {Laws.run(String.reverse(out), Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(String.reverse(M.put(s, out)), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  %rev_put(s, out) : {Laws.run(_, Laws.QText{}) == Laws.QText{} : Laws.Q}
  %run_app(String.reverse(out), s, Laws.QText{}) : {_ == Laws.QText{} : Laws.Q}
  %Equal.sym(Laws.Q, Laws.run(String.reverse(out), Laws.QText{}), Laws.QText{}, ho) : {Laws.run(s, _) == Laws.QText{} : Laws.Q}
  hs

def cr.go(b: Bool, +out: String, +ho: {Laws.run(String.reverse(out), Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(String.reverse(Bool.pick(String, b, out, SCon{'\n', out})), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match b:
    case True{}:
      ho
    case False{}:
      put_ok("\n", out, {==}, ho)

def cr_ok(+out: String, +ho: {Laws.run(String.reverse(out), Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(String.reverse(M.cr(out)), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  cr.go(String.is_empty(out) || M.eq(M.hd(out), 10), out, ho)

def when_inv(b: Bool, -x: String, -y: String, hx: {Laws.run(String.reverse(x), Laws.QText{}) == Laws.QText{} : Laws.Q}, hy: {Laws.run(String.reverse(y), Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(String.reverse(M.when(String, b, u => x, u => y)), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match b:
    case True{}:
      hx
    case False{}:
      hy

def esc_ok(+s: String) -> {Laws.run(M.esc(s), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  %S.append_nil(M.esc(s)) : {Laws.run(_, Laws.QText{}) == Laws.QText{} : Laws.Q}
  Equal.sym(Laws.Q, Laws.QText{}, Laws.run(M.esc(s) ++ SNil{}, Laws.QText{}), text_k(s, SNil{}))

def pre_ok(+pre: String, +t: String, +refs: List<&2, M.Ref>, +g: Bool, hp: {Laws.run(pre, Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(pre ++ M.inline(t, refs, M.Opts{True{}, g}), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  %cont(pre, M.inline(t, refs, M.Opts{True{}, g}), hp) : {_ == Laws.QText{} : Laws.Q}
  inline_ok(t, refs, g)

def text_ok(tight: Bool, +t: String, +refs: List<&2, M.Ref>, +g: Bool, +pre: String, +out: String, +hp: {Laws.run(pre, Laws.QText{}) == Laws.QText{} : Laws.Q}, +ho: {Laws.run(String.reverse(out), Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(String.reverse(M.r.text(t, tight, refs, M.Opts{True{}, g}, pre, out)), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match tight:
    case True{}:
      put_ok(pre ++ M.inline(t, refs, M.Opts{True{}, g}), out, pre_ok(pre, t, refs, g, hp), ho)
    case False{}:
      +h = pre ++ M.inline(t, refs, M.Opts{True{}, g})
      put_ok("</p>\n", M.put(h, M.put("<p>", M.cr(out))), {==}, put_ok(h, M.put("<p>", M.cr(out)), pre_ok(pre, t, refs, g, hp), put_ok("<p>", M.cr(out), {==}, cr_ok(out, ho))))

def cell_empty(th: Bool, l: Bool, r: Bool, -k: String, hr: {Laws.run(k, Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run("<" ++ Bool.pick(String, th, "th", "td") ++ Bool.pick(String, l && r, " align=\"center\"", Bool.pick(String, r, " align=\"right\"", Bool.pick(String, l, " align=\"left\"", ""))) ++ "></" ++ Bool.pick(String, th, "th", "td") ++ ">\n" ++ k, Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match th l r:
    case True{} True{} True{}:
      hr
    case True{} True{} False{}:
      hr
    case True{} False{} True{}:
      hr
    case True{} False{} False{}:
      hr
    case False{} True{} True{}:
      hr
    case False{} True{} False{}:
      hr
    case False{} False{} True{}:
      hr
    case False{} False{} False{}:
      hr

def cell_full(th: Bool, l: Bool, r: Bool, i: String, -k: String, +hi: {Laws.run(i, Laws.QText{}) == Laws.QText{} : Laws.Q}, hr: {Laws.run(k, Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run("<" ++ Bool.pick(String, th, "th", "td") ++ Bool.pick(String, l && r, " align=\"center\"", Bool.pick(String, r, " align=\"right\"", Bool.pick(String, l, " align=\"left\"", ""))) ++ ">" ++ i ++ "</" ++ Bool.pick(String, th, "th", "td") ++ ">\n" ++ k, Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match th l r:
    case True{} True{} True{}:
      %cont(i, "</th>\n" ++ k, hi) : {_ == Laws.QText{} : Laws.Q}
      hr
    case True{} True{} False{}:
      %cont(i, "</th>\n" ++ k, hi) : {_ == Laws.QText{} : Laws.Q}
      hr
    case True{} False{} True{}:
      %cont(i, "</th>\n" ++ k, hi) : {_ == Laws.QText{} : Laws.Q}
      hr
    case True{} False{} False{}:
      %cont(i, "</th>\n" ++ k, hi) : {_ == Laws.QText{} : Laws.Q}
      hr
    case False{} True{} True{}:
      %cont(i, "</td>\n" ++ k, hi) : {_ == Laws.QText{} : Laws.Q}
      hr
    case False{} True{} False{}:
      %cont(i, "</td>\n" ++ k, hi) : {_ == Laws.QText{} : Laws.Q}
      hr
    case False{} False{} True{}:
      %cont(i, "</td>\n" ++ k, hi) : {_ == Laws.QText{} : Laws.Q}
      hr
    case False{} False{} False{}:
      %cont(i, "</td>\n" ++ k, hi) : {_ == Laws.QText{} : Laws.Q}
      hr

def row_ok(delims: List<&2, String>, cs: List<&2, String>, +th: Bool, +refs: List<&2, M.Ref>, +g: Bool) -> {Laws.run(M.tbl.row(M.tbl.aligns(delims), cs, th, refs, M.Opts{True{}, g}), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match delims:
    case Nil{}:
      {==}
    case Con{+c, +dr}:
      match cs:
        case Nil{}:
          cell_empty(th, String.starts_with(c, ":"), String.ends_with(c, ":"), M.tbl.row(M.tbl.aligns(dr), Nil{}, th, refs, M.Opts{True{}, g}), row_ok(dr, Nil{}, th, refs, g))
        case Con{+x, +cr}:
          cell_full(th, String.starts_with(c, ":"), String.ends_with(c, ":"), M.inline(x, refs, M.Opts{True{}, g}), M.tbl.row(M.tbl.aligns(dr), cr, th, refs, M.Opts{True{}, g}), inline_ok(x, refs, g), row_ok(dr, cr, th, refs, g))

def rows_ok(rows: List<&2, String>, +delims: List<&2, String>, +refs: List<&2, M.Ref>, +g: Bool) -> {Laws.run(M.tbl.rows(rows, M.tbl.aligns(delims), refs, M.Opts{True{}, g}), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match rows:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      %cont(M.tbl.row(M.tbl.aligns(delims), M.tbl.cells(r), False{}, refs, M.Opts{True{}, g}), "</tr>\n" ++ M.tbl.rows(rest, M.tbl.aligns(delims), refs, M.Opts{True{}, g}), row_ok(delims, M.tbl.cells(r), False{}, refs, g)) : {_ == Laws.QText{} : Laws.Q}
      rows_ok(rest, delims, refs, g)

def tbody_ok(+rows: List<&2, String>, +delims: List<&2, String>, +refs: List<&2, M.Ref>, +g: Bool) -> {Laws.run("<tbody>\n" ++ M.tbl.rows(rows, M.tbl.aligns(delims), refs, M.Opts{True{}, g}) ++ "</tbody>\n", Laws.QText{}) == Laws.QText{} : Laws.Q}:
  %cont(M.tbl.rows(rows, M.tbl.aligns(delims), refs, M.Opts{True{}, g}), "</tbody>\n", rows_ok(rows, delims, refs, g)) : {_ == Laws.QText{} : Laws.Q}
  {==}

def tbl_html_ok(+head: List<&2, String>, +delims: List<&2, String>, +rows: List<&2, String>, +refs: List<&2, M.Ref>, +g: Bool) -> {Laws.run(M.tbl.html(head, M.tbl.aligns(delims), rows, refs, M.Opts{True{}, g}), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  +body = Bool.pick(String, List.is_empty(&2, String, rows), "", "<tbody>\n" ++ M.tbl.rows(rows, M.tbl.aligns(delims), refs, M.Opts{True{}, g}) ++ "</tbody>\n")
  %cont(M.tbl.row(M.tbl.aligns(delims), head, True{}, refs, M.Opts{True{}, g}), "</tr>\n</thead>\n" ++ body ++ "</table>\n", row_ok(delims, head, True{}, refs, g)) : {_ == Laws.QText{} : Laws.Q}
  pick_k(List.is_empty(&2, String, rows), "", "<tbody>\n" ++ M.tbl.rows(rows, M.tbl.aligns(delims), refs, M.Opts{True{}, g}) ++ "</tbody>\n", "</table>\n", {==}, tbody_ok(rows, delims, refs, g), {==})

def tbl_ok(m: Maybe<&2, M.Tb>, +g: Bool, +t: String, +tight: Bool, +refs: List<&2, M.Ref>, +out: String, +ho: {Laws.run(String.reverse(out), Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(String.reverse(M.r.tbl(m, t, tight, refs, M.Opts{True{}, g}, out)), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match m:
    case None{}:
      text_ok(tight, t, refs, g, "", out, {==}, ho)
    case Some{M.Tb{+before, +head, +delims, +rows}}:
      +o1 = M.when(String, List.is_empty(&2, String, before), u => out, u => M.r.text(String.join(before, "\n"), tight, refs, M.Opts{True{}, g}, "", out))
      put_ok(M.tbl.html(head, M.tbl.aligns(delims), rows, refs, M.Opts{True{}, g}), M.cr(o1), tbl_html_ok(head, delims, rows, refs, g), cr_ok(o1, when_inv(List.is_empty(&2, String, before), out, M.r.text(String.join(before, "\n"), tight, refs, M.Opts{True{}, g}, "", out), ho, text_ok(tight, String.join(before, "\n"), refs, g, "", out, {==}, ho))))

def para_ok(g: Bool, +t: String, +tight: Bool, +refs: List<&2, M.Ref>, +out: String, +ho: {Laws.run(String.reverse(out), Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(String.reverse(M.r.para(g, t, tight, refs, M.Opts{True{}, g}, out)), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match g:
    case False{}:
      text_ok(tight, t, refs, False{}, "", out, {==}, ho)
    case True{}:
      tbl_ok(M.when(Maybe<&2, M.Tb>, String.contains(t, "|"), u => M.tbl.find(String.split(t, '\n'), Nil{}), u => None{}), True{}, t, tight, refs, out, ho)

def box_ok(b: Bool) -> {Laws.run(Bool.pick(String, b, "<input checked=\"\" disabled=\"\" type=\"checkbox\">", "<input disabled=\"\" type=\"checkbox\">"), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def first_ok(task: Bool, +k: U32, +t: String, +tight: Bool, +refs: List<&2, M.Ref>, +g: Bool, +out: String, +ho: {Laws.run(String.reverse(out), Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(String.reverse(M.r.first(task, k, t, tight, refs, M.Opts{True{}, g}, out)), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match task:
    case False{}:
      para_ok(g, t, tight, refs, out, ho)
    case True{}:
      text_ok(tight, " " ++ M.wsp(String.drop(t, 3n)), refs, g, Bool.pick(String, M.eq(k, 2), "<input checked=\"\" disabled=\"\" type=\"checkbox\">", "<input disabled=\"\" type=\"checkbox\">"), out, box_ok(M.eq(k, 2)), ho)

def hn.open(b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool) -> {Laws.run("<h" ++ Bool.pick(String, b1, "1", Bool.pick(String, b2, "2", Bool.pick(String, b3, "3", Bool.pick(String, b4, "4", Bool.pick(String, b5, "5", "6"))))) ++ ">", Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match b1 b2 b3 b4 b5:
    case True{} _ _ _ _:
      {==}
    case False{} True{} _ _ _:
      {==}
    case False{} False{} True{} _ _:
      {==}
    case False{} False{} False{} True{} _:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{}:
      {==}

def hn.close(b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool) -> {Laws.run("</h" ++ Bool.pick(String, b1, "1", Bool.pick(String, b2, "2", Bool.pick(String, b3, "3", Bool.pick(String, b4, "4", Bool.pick(String, b5, "5", "6"))))) ++ ">\n", Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match b1 b2 b3 b4 b5:
    case True{} _ _ _ _:
      {==}
    case False{} True{} _ _ _:
      {==}
    case False{} False{} True{} _ _:
      {==}
    case False{} False{} False{} True{} _:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{}:
      {==}

def code.go(b: Bool, +lang: String) -> {Laws.run(Bool.pick(String, b, "<pre><code>", "<pre><code class=\"language-" ++ M.esc(lang) ++ "\">"), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match b:
    case True{}:
      {==}
    case False{}:
      %attr_k(lang, "code class=\"", "\">") : {_ == Laws.QText{} : Laws.Q}
      {==}

def lo.go(ord: Bool, b: Bool, +n: String) -> {Laws.run(Bool.pick(String, ord, Bool.pick(String, b, "<ol>\n", "<ol start=\"" ++ M.esc(n) ++ "\">\n"), "<ul>\n"), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match ord b:
    case False{} _:
      {==}
    case True{} True{}:
      {==}
    case True{} False{}:
      %attr_k(n, "ol start=\"", "\">\n") : {_ == Laws.QText{} : Laws.Q}
      {==}

def lc.go(ord: Bool) -> {Laws.run(Bool.pick(String, ord, "</ol>\n", "</ul>\n"), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match ord:
    case True{}:
      {==}
    case False{}:
      {==}

# Every block list renders, in safe mode, so that the HTML so far still reads from text back to text.
def go_ok(ks: List<&2, M.Kid>, +tight: Bool, +refs: List<&2, M.Ref>, +g: Bool, +out: String, +ho: {Laws.run(String.reverse(out), Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(String.reverse(M.r.go(ks, tight, refs, M.Opts{True{}, g}, out)), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match ks:
    case Nil{}:
      ho
    case Con{M.Kid{+l, M.BPara{+t}}, +rest}:
      go_ok(rest, tight, refs, g, M.r.para(g, t, tight, refs, M.Opts{True{}, g}, out), para_ok(g, t, tight, refs, out, ho))
    case Con{M.Kid{+l, M.BHead{+lv, +t}}, +rest}:
      +o1 = M.put("<h" ++ M.h.num(lv) ++ ">", M.cr(out))
      +o2 = M.put(M.inline(t, refs, M.Opts{True{}, g}), o1)
      +h1 = put_ok("<h" ++ M.h.num(lv) ++ ">", M.cr(out), hn.open(M.eq(lv, 1), M.eq(lv, 2), M.eq(lv, 3), M.eq(lv, 4), M.eq(lv, 5)), cr_ok(out, ho))
      +h2 = put_ok(M.inline(t, refs, M.Opts{True{}, g}), o1, inline_ok(t, refs, g), h1)
      go_ok(rest, tight, refs, g, M.put("</h" ++ M.h.num(lv) ++ ">\n", o2), put_ok("</h" ++ M.h.num(lv) ++ ">\n", o2, hn.close(M.eq(lv, 1), M.eq(lv, 2), M.eq(lv, 3), M.eq(lv, 4), M.eq(lv, 5)), h2))
    case Con{M.Kid{+l, M.BCode{+info, +t}}, +rest}:
      +o1 = M.put(M.code_open(info), M.cr(out))
      +h1 = put_ok(M.code_open(info), M.cr(out), code.go(String.is_empty(info), M.code_lang(info)), cr_ok(out, ho))
      +h2 = put_ok(M.esc(t), o1, esc_ok(t), h1)
      go_ok(rest, tight, refs, g, M.put("</code></pre>\n", M.put(M.esc(t), o1)), put_ok("</code></pre>\n", M.put(M.esc(t), o1), {==}, h2))
    case Con{M.Kid{+l, M.BHtml{+t}}, +rest}:
      +o1 = M.put(M.html_out(M.Opts{True{}, g}, t), M.cr(out))
      go_ok(rest, tight, refs, g, M.cr(o1), cr_ok(o1, put_ok(M.html_out(M.Opts{True{}, g}, t), M.cr(out), {==}, cr_ok(out, ho))))
    case Con{M.Kid{+l, M.BRule{}}, +rest}:
      go_ok(rest, tight, refs, g, M.put("<hr />\n", M.cr(out)), put_ok("<hr />\n", M.cr(out), {==}, cr_ok(out, ho)))
    case Con{M.Kid{+l, M.BQuote{+inner}}, +rest}:
      +o1 = M.put("<blockquote>\n", M.cr(out))
      +o2 = M.r.go(inner, False{}, refs, M.Opts{True{}, g}, o1)
      +h2 = go_ok(inner, False{}, refs, g, o1, put_ok("<blockquote>\n", M.cr(out), {==}, cr_ok(out, ho)))
      go_ok(rest, tight, refs, g, M.put("</blockquote>\n", M.cr(o2)), put_ok("</blockquote>\n", M.cr(o2), {==}, cr_ok(o2, h2)))
    case Con{M.Kid{+l, M.BList{+ord, +start, +lt, +items}}, +rest}:
      +o1 = M.put(M.list_open(ord, start), M.cr(out))
      +o2 = M.r.go(items, lt, refs, M.Opts{True{}, g}, o1)
      +h2 = go_ok(items, lt, refs, g, o1, put_ok(M.list_open(ord, start), M.cr(out), lo.go(ord, M.eq(start, 1), U32.show(start)), cr_ok(out, ho)))
      go_ok(rest, tight, refs, g, M.put(Bool.pick(String, ord, "</ol>\n", "</ul>\n"), o2), put_ok(Bool.pick(String, ord, "</ol>\n", "</ul>\n"), o2, lc.go(ord), h2))
    case Con{M.Kid{+l, M.BItem{+k, +s, Con{M.Kid{+l2, M.BPara{+t}}, +more}}}, +rest}:
      +tk = M.task.kind(g, t)
      +o1 = M.put("<li>", M.cr(out))
      +first = M.r.first(Bool.not(M.eq(tk, 0)), tk, t, tight, refs, M.Opts{True{}, g}, o1)
      +hf = first_ok(Bool.not(M.eq(tk, 0)), tk, t, tight, refs, g, o1, put_ok("<li>", M.cr(out), {==}, cr_ok(out, ho)))
      +o2 = M.r.go(more, tight, refs, M.Opts{True{}, g}, first)
      go_ok(rest, tight, refs, g, M.put("</li>\n", o2), put_ok("</li>\n", o2, {==}, go_ok(more, tight, refs, g, first, hf)))
    case Con{M.Kid{+l, M.BItem{+k, +s, Nil{}}}, +rest}:
      +o1 = M.put("<li>", M.cr(out))
      +o2 = M.r.go(Nil{}, tight, refs, M.Opts{True{}, g}, o1)
      go_ok(rest, tight, refs, g, M.put("</li>\n", o2), put_ok("</li>\n", o2, {==}, go_ok(Nil{}, tight, refs, g, o1, put_ok("<li>", M.cr(out), {==}, cr_ok(out, ho)))))
    case Con{M.Kid{+l, M.BItem{+k, +s, Con{M.Kid{+l2, M.BHead{+lv, +t}}, +more}}}, +rest}:
      +o1 = M.put("<li>", M.cr(out))
      +o2 = M.r.go(Con{M.Kid{l2, M.BHead{lv, t}}, more}, tight, refs, M.Opts{True{}, g}, o1)
      go_ok(rest, tight, refs, g, M.put("</li>\n", o2), put_ok("</li>\n", o2, {==}, go_ok(Con{M.Kid{l2, M.BHead{lv, t}}, more}, tight, refs, g, o1, put_ok("<li>", M.cr(out), {==}, cr_ok(out, ho)))))
    case Con{M.Kid{+l, M.BItem{+k, +s, Con{M.Kid{+l2, M.BCode{+info, +t}}, +more}}}, +rest}:
      +o1 = M.put("<li>", M.cr(out))
      +o2 = M.r.go(Con{M.Kid{l2, M.BCode{info, t}}, more}, tight, refs, M.Opts{True{}, g}, o1)
      go_ok(rest, tight, refs, g, M.put("</li>\n", o2), put_ok("</li>\n", o2, {==}, go_ok(Con{M.Kid{l2, M.BCode{info, t}}, more}, tight, refs, g, o1, put_ok("<li>", M.cr(out), {==}, cr_ok(out, ho)))))
    case Con{M.Kid{+l, M.BItem{+k, +s, Con{M.Kid{+l2, M.BHtml{+t}}, +more}}}, +rest}:
      +o1 = M.put("<li>", M.cr(out))
      +o2 = M.r.go(Con{M.Kid{l2, M.BHtml{t}}, more}, tight, refs, M.Opts{True{}, g}, o1)
      go_ok(rest, tight, refs, g, M.put("</li>\n", o2), put_ok("</li>\n", o2, {==}, go_ok(Con{M.Kid{l2, M.BHtml{t}}, more}, tight, refs, g, o1, put_ok("<li>", M.cr(out), {==}, cr_ok(out, ho)))))
    case Con{M.Kid{+l, M.BItem{+k, +s, Con{M.Kid{+l2, M.BRule{}}, +more}}}, +rest}:
      +o1 = M.put("<li>", M.cr(out))
      +o2 = M.r.go(Con{M.Kid{l2, M.BRule{}}, more}, tight, refs, M.Opts{True{}, g}, o1)
      go_ok(rest, tight, refs, g, M.put("</li>\n", o2), put_ok("</li>\n", o2, {==}, go_ok(Con{M.Kid{l2, M.BRule{}}, more}, tight, refs, g, o1, put_ok("<li>", M.cr(out), {==}, cr_ok(out, ho)))))
    case Con{M.Kid{+l, M.BItem{+k, +s, Con{M.Kid{+l2, M.BQuote{+ks2}}, +more}}}, +rest}:
      +o1 = M.put("<li>", M.cr(out))
      +o2 = M.r.go(Con{M.Kid{l2, M.BQuote{ks2}}, more}, tight, refs, M.Opts{True{}, g}, o1)
      go_ok(rest, tight, refs, g, M.put("</li>\n", o2), put_ok("</li>\n", o2, {==}, go_ok(Con{M.Kid{l2, M.BQuote{ks2}}, more}, tight, refs, g, o1, put_ok("<li>", M.cr(out), {==}, cr_ok(out, ho)))))
    case Con{M.Kid{+l, M.BItem{+k, +s, Con{M.Kid{+l2, M.BItem{+k2, +s2, +ks2}}, +more}}}, +rest}:
      +o1 = M.put("<li>", M.cr(out))
      +o2 = M.r.go(Con{M.Kid{l2, M.BItem{k2, s2, ks2}}, more}, tight, refs, M.Opts{True{}, g}, o1)
      go_ok(rest, tight, refs, g, M.put("</li>\n", o2), put_ok("</li>\n", o2, {==}, go_ok(Con{M.Kid{l2, M.BItem{k2, s2, ks2}}, more}, tight, refs, g, o1, put_ok("<li>", M.cr(out), {==}, cr_ok(out, ho)))))
    case Con{M.Kid{+l, M.BItem{+k, +s, Con{M.Kid{+l2, M.BList{+od, +s2, +t2, +ks2}}, +more}}}, +rest}:
      +o1 = M.put("<li>", M.cr(out))
      +o2 = M.r.go(Con{M.Kid{l2, M.BList{od, s2, t2, ks2}}, more}, tight, refs, M.Opts{True{}, g}, o1)
      go_ok(rest, tight, refs, g, M.put("</li>\n", o2), put_ok("</li>\n", o2, {==}, go_ok(Con{M.Kid{l2, M.BList{od, s2, t2, ks2}}, more}, tight, refs, g, o1, put_ok("<li>", M.cr(out), {==}, cr_ok(out, ho)))))

def render_ok(+g: Bool, r: List<&2, M.Kid> & List<&2, M.Ref>) -> {Laws.html_ok(M.render(M.Opts{True{}, g}, r)) == True{} : Bool}:
  match r:
    case (ks, refs):
      %Equal.sym(Laws.Q, Laws.run(String.reverse(M.r.go(ks, False{}, refs, M.Opts{True{}, g}, SNil{})), Laws.QText{}), Laws.QText{}, go_ok(ks, False{}, refs, g, SNil{}, {==})) : {Laws.is_text(_) == True{} : Bool}
      {==}

def Laws.safe_html(gfm, s):
  match gfm:
    case True{}:
      render_ok(True{}, M.blocks(s, True{}))
    case False{}:
      render_ok(False{}, M.blocks(s, False{}))

# ---- fixtures

def Laws.escape_text():
  {==}

def Laws.escape_code_span():
  {==}

def Laws.escape_code_block():
  {==}

def Laws.escape_title_quote():
  {==}

def Laws.escape_href():
  {==}

def Laws.escape_alt():
  {==}

def Laws.alt_line_breaks():
  {==}

def Laws.escape_entity_kept():
  {==}

def Laws.raw_html_kept():
  {==}

def Laws.gfm_table():
  {==}

def Laws.gfm_table_off():
  {==}

def Laws.gfm_task_list():
  {==}

def Laws.gfm_strikethrough():
  {==}

def Laws.gfm_strikethrough_off():
  {==}

def Laws.gfm_autolink():
  {==}

def Laws.gfm_autolink_safe():
  {==}

def Laws.gfm_tagfilter():
  {==}

def Laws.safe_data_png_kept():
  {==}

def Laws.safe_plain_link_kept():
  {==}

def Laws.spec_1():
  {==}

def Laws.spec_12():
  {==}

def Laws.spec_25():
  {==}

def Laws.spec_43():
  {==}

def Laws.spec_62():
  {==}

def Laws.spec_80():
  {==}

def Laws.spec_107():
  {==}

def Laws.spec_119():
  {==}

def Laws.spec_148():
  {==}

def Laws.spec_192():
  {==}

def Laws.spec_219():
  {==}

def Laws.spec_228():
  {==}

def Laws.spec_253():
  {==}

def Laws.spec_301():
  {==}

def Laws.spec_328():
  {==}

def Laws.spec_360():
  {==}

def Laws.spec_402():
  {==}

def Laws.spec_426():
  {==}

def Laws.spec_482():
  {==}

def Laws.spec_504():
  {==}

def Laws.spec_526():
  {==}

def Laws.spec_572():
  {==}

def Laws.spec_594():
  {==}

def Laws.spec_613():
  {==}

def Laws.spec_633():
  {==}
