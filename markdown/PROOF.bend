import Base
import ./output.bend as O
import ./output-proof.bend as B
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

# Reference escape used only to check the byte writer.
def esc.pick(amp: Bool, lt: Bool, gt: Bool, quot: Bool, c: Char, rest: String) -> String:
  match amp:
    case True{}:
      "&amp;" ++ rest
    case False{}:
      match lt:
        case True{}:
          "&lt;" ++ rest
        case False{}:
          match gt:
            case True{}:
              "&gt;" ++ rest
            case False{}:
              match quot:
                case True{}:
                  "&quot;" ++ rest
                case False{}:
                  SCon{c, rest}

def esc(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{Chr{y}, t}:
      +c = {y : U32}
      esc.pick(M.eq(c, 38), M.eq(c, 60), M.eq(c, 62), M.eq(c, 34), Chr{c}, esc(t))

# ---- escaped text

def text.pick(
  b1: Bool, b2: Bool, b3: Bool, b4: Bool, +c: U32, -r: String, -k: String,
  e1: {b1 == U32.is_eq(c, 38) : Bool}, e2: {b2 == U32.is_eq(c, 60) : Bool}, e3: {b3 == U32.is_eq(c, 62) : Bool}, e4: {b4 == U32.is_eq(c, 34) : Bool},
  ih: {Laws.run(k, Laws.QText{}) == Laws.run(r ++ k, Laws.QText{}) : Laws.Q}
) -> {Laws.run(k, Laws.QText{}) == Laws.run(esc.pick(b1, b2, b3, b4, Chr{c}, r) ++ k, Laws.QText{}) : Laws.Q}:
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
def text_k(s: String, -k: String) -> {Laws.run(k, Laws.QText{}) == Laws.run(esc(s) ++ k, Laws.QText{}) : Laws.Q}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+y}, t}:
      text.pick(U32.is_eq(y, 38), U32.is_eq(y, 60), U32.is_eq(y, 62), U32.is_eq(y, 34), y, esc(t), k, {==}, {==}, {==}, {==}, text_k(t, k))

def attr.pick(
  b1: Bool, b2: Bool, b3: Bool, b4: Bool, +c: U32, -r: String, -k: String, -tag: String,
  e1: {b1 == U32.is_eq(c, 38) : Bool}, e2: {b2 == U32.is_eq(c, 60) : Bool}, e3: {b3 == U32.is_eq(c, 62) : Bool}, e4: {b4 == U32.is_eq(c, 34) : Bool},
  ih: {Laws.run(k, Laws.QAttr{tag}) == Laws.run(r ++ k, Laws.QAttr{tag}) : Laws.Q}
) -> {Laws.run(k, Laws.QAttr{tag}) == Laws.run(esc.pick(b1, b2, b3, b4, Chr{c}, r) ++ k, Laws.QAttr{tag}) : Laws.Q}:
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
def attr_k(s: String, -tag: String, -k: String) -> {Laws.run(k, Laws.QAttr{tag}) == Laws.run(esc(s) ++ k, Laws.QAttr{tag}) : Laws.Q}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+y}, t}:
      attr.pick(U32.is_eq(y, 38), U32.is_eq(y, 60), U32.is_eq(y, 62), U32.is_eq(y, 34), y, esc(t), k, tag, {==}, {==}, {==}, {==}, attr_k(t, tag, k))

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

# The automaton after draining a packed prefix.
def state(out: O.Out) -> Laws.Q:
  Laws.run(O.finish(out), Laws.QText{})

def suffix(+out: O.Out, -k: String, -q: Laws.Q, h: {state(out) == q : Laws.Q}) -> {Laws.run(k, q) == Laws.run(O.drain(out, k), Laws.QText{}) : Laws.Q}:
  %h : {Laws.run(k, _) == Laws.run(O.drain(out, k), Laws.QText{}) : Laws.Q}
  %Equal.sym(String, O.drain(out, k), O.finish(out) ++ k, B.append(out, SNil{}, k)) : {Laws.run(k, state(out)) == Laws.run(_, Laws.QText{}) : Laws.Q}
  run_app(O.finish(out), k, Laws.QText{})

def advance(+s: String, +out: O.Out, -q: Laws.Q, h: {state(out) == q : Laws.Q}) -> {state(O.put(s, out)) == Laws.run(s, q) : Laws.Q}:
  %Equal.sym(Laws.Q, Laws.run(s, q), Laws.run(O.drain(out, s), Laws.QText{}), suffix(out, s, q, h)) : {state(O.put(s, out)) == _ : Laws.Q}
  %S.append_nil(s) : {state(O.put(s, out)) == Laws.run(O.drain(out, _), Laws.QText{}) : Laws.Q}
  %B.put(s, out, SNil{}) : {state(O.put(s, out)) == Laws.run(_, Laws.QText{}) : Laws.Q}
  {==}

def put_ok(+s: String, +out: O.Out, hs: {Laws.run(s, Laws.QText{}) == Laws.QText{} : Laws.Q}, ho: {state(out) == Laws.QText{} : Laws.Q}) -> {state(O.put(s, out)) == Laws.QText{} : Laws.Q}:
  %hs : {state(O.put(s, out)) == _ : Laws.Q}
  advance(s, out, Laws.QText{}, ho)

def escaped.pick(a: Bool, b: Bool, c: Bool, d: Bool, +v: U32, out: O.Out, -r: String, -k: String) -> {O.drain(M.escaped.pick(a, b, c, d, v, out), r ++ k) == O.drain(out, esc.pick(a, b, c, d, Chr{v}, r) ++ k) : String}:
  match a b c d:
    case True{} _ _ _:
      B.put("&amp;", out, r ++ k)
    case False{} True{} _ _:
      B.put("&lt;", out, r ++ k)
    case False{} False{} True{} _:
      B.put("&gt;", out, r ++ k)
    case False{} False{} False{} True{}:
      B.put("&quot;", out, r ++ k)
    case False{} False{} False{} False{}:
      B.emit(U32.is_lt(v, 256), v, out, r ++ k, {==})

def escaped(s: String, +out: O.Out, -k: String) -> {O.drain(M.escaped(s, out), k) == O.drain(out, esc(s) ++ k) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      %escaped.pick(M.eq(c, 38), M.eq(c, 60), M.eq(c, 62), M.eq(c, 34), c, out, esc(t), k) : {O.drain(M.escaped(SCon{Chr{c}, t}, out), k) == _ : String}
      escaped(t, M.escaped.pick(M.eq(c, 38), M.eq(c, 60), M.eq(c, 62), M.eq(c, 34), c, out), k)

def escaped_ok(+s: String, +out: O.Out, h: {state(out) == Laws.QText{} : Laws.Q}) -> {state(M.escaped(s, out)) == Laws.QText{} : Laws.Q}:
  %Equal.sym(Laws.Q, Laws.QText{}, Laws.run(O.drain(out, esc(s) ++ ""), Laws.QText{}), Equal.trans(Laws.Q, Laws.QText{}, Laws.run(esc(s) ++ "", Laws.QText{}), Laws.run(O.drain(out, esc(s) ++ ""), Laws.QText{}), text_k(s, ""), suffix(out, esc(s) ++ "", Laws.QText{}, h))) : {state(M.escaped(s, out)) == _ : Laws.Q}
  %escaped(s, out, "") : {state(M.escaped(s, out)) == Laws.run(_, Laws.QText{}) : Laws.Q}
  {==}

def attr_ok(+s: String, +out: O.Out, -tag: String, h: {state(out) == Laws.QAttr{tag} : Laws.Q}) -> {state(M.escaped(s, out)) == Laws.QAttr{tag} : Laws.Q}:
  %Equal.sym(Laws.Q, Laws.QAttr{tag}, Laws.run(O.drain(out, esc(s) ++ ""), Laws.QText{}), Equal.trans(Laws.Q, Laws.QAttr{tag}, Laws.run(esc(s) ++ "", Laws.QAttr{tag}), Laws.run(O.drain(out, esc(s) ++ ""), Laws.QText{}), attr_k(s, tag, ""), suffix(out, esc(s) ++ "", Laws.QAttr{tag}, h))) : {state(M.escaped(s, out)) == _ : Laws.Q}
  %escaped(s, out, "") : {state(M.escaped(s, out)) == Laws.run(_, Laws.QText{}) : Laws.Q}
  {==}

def url_ok(+d: String, +out: O.Out, -tag: String, h: {state(out) == Laws.QUrl{tag, ""} : Laws.Q}) -> {state(O.push(34, O.put(M.url(True{}, d), out))) == Laws.QTag{tag ++ "\""} : Laws.Q}:
  %Equal.sym(Laws.Q, Laws.QTag{tag ++ "\""}, Laws.run(O.drain(out, M.url(True{}, d) ++ "\""), Laws.QText{}), Equal.trans(Laws.Q, Laws.QTag{tag ++ "\""}, Laws.run(M.url(True{}, d) ++ "\"", Laws.QUrl{tag, ""}), Laws.run(O.drain(out, M.url(True{}, d) ++ "\""), Laws.QText{}), url_k(d, tag, ""), suffix(out, M.url(True{}, d) ++ "\"", Laws.QUrl{tag, ""}, h))) : {state(O.push(34, O.put(M.url(True{}, d), out))) == _ : Laws.Q}
  %B.put(M.url(True{}, d), out, "\"") : {state(O.push(34, O.put(M.url(True{}, d), out))) == Laws.run(_, Laws.QText{}) : Laws.Q}
  %B.put("\"", O.put(M.url(True{}, d), out), "") : {state(O.push(34, O.put(M.url(True{}, d), out))) == Laws.run(_, Laws.QText{}) : Laws.Q}
  {==}

def br_k(h: Bool) -> {Laws.run(Bool.pick(String, h, "<br />\n", "\n"), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match h:
    case True{}:
      {==}
    case False{}:
      {==}

def brack_k(img: Bool) -> {Laws.run(Bool.pick(String, img, "![", "["), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match img:
    case True{}:
      {==}
    case False{}:
      {==}

def img_title(t: Maybe<&2, String>, +out: O.Out, h: {state(out) == Laws.QTag{"img src=\"\" alt=\"\""} : Laws.Q}) -> {state(O.put(" />", M.title.put(t, out))) == Laws.QText{} : Laws.Q}:
  match t:
    case None{}:
      advance(" />", out, Laws.QTag{"img src=\"\" alt=\"\""}, h)
    case Some{+x}:
      +a = O.put(" title=\"", out)
      ha = advance(" title=\"", out, Laws.QTag{"img src=\"\" alt=\"\""}, h)
      advance("\" />", M.escaped(x, a), Laws.QAttr{"img src=\"\" alt=\"\" title=\""}, attr_ok(x, a, "img src=\"\" alt=\"\" title=\"", ha))

def link_title(t: Maybe<&2, String>, +out: O.Out, h: {state(out) == Laws.QTag{"a href=\"\""} : Laws.Q}) -> {state(O.put(">", M.title.put(t, out))) == Laws.QText{} : Laws.Q}:
  match t:
    case None{}:
      advance(">", out, Laws.QTag{"a href=\"\""}, h)
    case Some{+x}:
      +a = O.put(" title=\"", out)
      ha = advance(" title=\"", out, Laws.QTag{"a href=\"\""}, h)
      advance("\">", M.escaped(x, a), Laws.QAttr{"a href=\"\" title=\""}, attr_ok(x, a, "a href=\"\" title=\"", ha))

def tag.open(skip: Bool, tag: M.Tag, +out: O.Out, h: {state(out) == Laws.QText{} : Laws.Q}) -> {state(M.tag.open(skip, tag, out)) == Laws.QText{} : Laws.Q}:
  match skip tag:
    case True{} _:
      h
    case False{} M.TEm{}:
      put_ok("<em>", out, {==}, h)
    case False{} M.TStrong{}:
      put_ok("<strong>", out, {==}, h)
    case False{} M.TDel{}:
      put_ok("<del>", out, {==}, h)

def tag.close(skip: Bool, tag: M.Tag, +out: O.Out, h: {state(out) == Laws.QText{} : Laws.Q}) -> {state(M.tag.close(skip, tag, out)) == Laws.QText{} : Laws.Q}:
  match skip tag:
    case True{} _:
      h
    case False{} M.TEm{}:
      put_ok("</em>", out, {==}, h)
    case False{} M.TStrong{}:
      put_ok("</strong>", out, {==}, h)
    case False{} M.TDel{}:
      put_ok("</del>", out, {==}, h)

def inl_ok(xs: List<&2, M.Inl>, +g: Bool, +st: Bool, +out: O.Out, ho: {state(out) == Laws.QText{} : Laws.Q}) -> {state(M.r.inl(xs, M.Opts{True{}, g}, st, out)) == Laws.QText{} : Laws.Q}:
  match xs:
    case Nil{}:
      ho
    case Con{M.IText{+s}, rest}:
      inl_ok(rest, g, st, M.escaped(s, out), escaped_ok(s, out, ho))
    case Con{M.ICode{+x}, rest}:
      +a = O.put("<code>", out)
      h = escaped_ok(x, a, put_ok("<code>", out, {==}, ho))
      inl_ok(rest, g, st, O.put("</code>", M.escaped(x, a)), put_ok("</code>", M.escaped(x, a), {==}, h))
    case Con{M.IRaw{x}, rest}:
      inl_ok(rest, g, st, O.put("<!-- raw HTML omitted -->", out), put_ok("<!-- raw HTML omitted -->", out, {==}, ho))
    case Con{M.IBr{+h}, rest}:
      +s = Bool.pick(String, h, "<br />\n", "\n")
      inl_ok(rest, g, st, O.put(s, out), put_ok(s, out, br_k(h), ho))
    case Con{M.IAuto{+d, +x}, rest}:
      +a = O.put("<a href=\"", out)
      +b = O.put("\">", O.put(M.url(True{}, d), a))
      h = url_ok(d, a, "a href=\"", advance("<a href=\"", out, Laws.QText{}, ho))
      hb = advance(">", O.push(34, O.put(M.url(True{}, d), a)), Laws.QTag{"a href=\"\""}, h)
      inl_ok(rest, g, st, O.put("</a>", M.escaped(x, b)), put_ok("</a>", M.escaped(x, b), {==}, escaped_ok(x, b, hb)))
    case Con{M.IImg{+d, +t, +x}, rest}:
      +a = O.put("<img src=\"", out)
      +b = O.push(34, O.put(M.url(True{}, d), a))
      +c = O.put(" alt=\"", b)
      +e = O.push(34, M.escaped(x, c))
      hb = url_ok(d, a, "img src=\"", advance("<img src=\"", out, Laws.QText{}, ho))
      hc = advance(" alt=\"", b, Laws.QTag{"img src=\"\""}, hb)
      he = advance("\"", M.escaped(x, c), Laws.QAttr{"img src=\"\" alt=\""}, attr_ok(x, c, "img src=\"\" alt=\"", hc))
      inl_ok(rest, g, st, O.put(" />", M.title.put(t, e)), img_title(t, e, he))
    case Con{M.ILink{+d, +t, +kids, x}, rest}:
      +a = O.put("<a href=\"", out)
      +b = O.push(34, O.put(M.url(True{}, d), a))
      +c = O.push(62, M.title.put(t, b))
      +e = M.r.inl(kids, M.Opts{True{}, g}, False{}, c)
      hb = url_ok(d, a, "a href=\"", advance("<a href=\"", out, Laws.QText{}, ho))
      he = inl_ok(kids, g, False{}, c, link_title(t, b, hb))
      inl_ok(rest, g, st, O.put("</a>", e), put_ok("</a>", e, {==}, he))
    case Con{M.IEmph{+tag, +kids}, rest}:
      +strong = M.tag.strong(tag)
      +skip = g && st && strong
      +a = M.tag.open(skip, tag, out)
      +b = M.r.inl(kids, M.Opts{True{}, g}, strong, a)
      h = inl_ok(kids, g, strong, a, tag.open(skip, tag, out, ho))
      inl_ok(rest, g, st, M.tag.close(skip, tag, b), tag.close(skip, tag, b, h))
    case Con{M.IDelim{+c, +n, og, op, cl}, rest}:
      inl_ok(rest, g, st, M.escaped(M.rep(c, n), out), escaped_ok(M.rep(c, n), out, ho))
    case Con{M.IBrack{+img, a, af, m}, rest}:
      +s = Bool.pick(String, img, "![", "[")
      inl_ok(rest, g, st, O.put(s, out), put_ok(s, out, brack_k(img), ho))
    case Con{M.IMark{}, rest}:
      inl_ok(rest, g, st, out, ho)

def inline_ok(+s: String, +refs: List<&2, M.Ref>, +g: Bool, out: O.Out, ho: {state(out) == Laws.QText{} : Laws.Q}) -> {state(M.inline(s, refs, M.Opts{True{}, g}, out)) == Laws.QText{} : Laws.Q}:
  inl_ok(M.inl.nodes(s, refs, g), g, False{}, out, ho)

def cr.go(b: Bool, +out: O.Out, h: {state(out) == Laws.QText{} : Laws.Q}) -> {state(O.cr.go(b, out)) == Laws.QText{} : Laws.Q}:
  match b:
    case True{}:
      h
    case False{}:
      put_ok("\n", out, {==}, h)

def cr_ok(out: O.Out, h: {state(out) == Laws.QText{} : Laws.Q}) -> {state(O.cr(out)) == Laws.QText{} : Laws.Q}:
  match out:
    case O.Empty{}:
      h
    case O.One{+w, t}:
      cr.go(M.eq(O.lane(w, 0n), 10), O.One{w, t}, h)
    case O.Two{+w, t}:
      cr.go(M.eq(O.lane(w, 1n), 10), O.Two{w, t}, h)
    case O.Three{+w, t}:
      cr.go(M.eq(O.lane(w, 2n), 10), O.Three{w, t}, h)
    case O.Four{+w, t}:
      cr.go(M.eq(O.lane(w, 3n), 10), O.Four{w, t}, h)
    case O.Wide{+w, t}:
      cr.go(M.eq(w, 10), O.Wide{w, t}, h)

def when_inv(b: Bool, -x: O.Out, -y: O.Out, hx: {Laws.run(O.finish(x), Laws.QText{}) == Laws.QText{} : Laws.Q}, hy: {Laws.run(O.finish(y), Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(O.finish(M.when(O.Out, b, u => x, u => y)), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match b:
    case True{}:
      hx
    case False{}:
      hy

def text_ok(tight: Bool, +t: String, +refs: List<&2, M.Ref>, +g: Bool, +pre: String, +out: O.Out, +hp: {Laws.run(pre, Laws.QText{}) == Laws.QText{} : Laws.Q}, +ho: {Laws.run(O.finish(out), Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(O.finish(M.r.text(t, tight, refs, M.Opts{True{}, g}, pre, out)), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match tight:
    case True{}:
      inline_ok(t, refs, g, O.put(pre, out), put_ok(pre, out, hp, ho))
    case False{}:
      +a = O.put("<p>", O.cr(out))
      +b = O.put(pre, a)
      h = put_ok(pre, a, hp, put_ok("<p>", O.cr(out), {==}, cr_ok(out, ho)))
      put_ok("</p>\n", M.inline(t, refs, M.Opts{True{}, g}, b), {==}, inline_ok(t, refs, g, b, h))

def cell_open(th: Bool, l: Bool, r: Bool, +out: O.Out, h: {state(out) == Laws.QText{} : Laws.Q}) -> {state(M.tbl.open(th, Bool.pick(String, l && r, " align=\"center\"", Bool.pick(String, r, " align=\"right\"", Bool.pick(String, l, " align=\"left\"", ""))), out)) == Laws.QText{} : Laws.Q}:
  match th l r:
    case True{} True{} True{}:
      put_ok("<th align=\"center\">", out, {==}, h)
    case True{} True{} False{}:
      put_ok("<th align=\"left\">", out, {==}, h)
    case True{} False{} True{}:
      put_ok("<th align=\"right\">", out, {==}, h)
    case True{} False{} False{}:
      put_ok("<th>", out, {==}, h)
    case False{} True{} True{}:
      put_ok("<td align=\"center\">", out, {==}, h)
    case False{} True{} False{}:
      put_ok("<td align=\"left\">", out, {==}, h)
    case False{} False{} True{}:
      put_ok("<td align=\"right\">", out, {==}, h)
    case False{} False{} False{}:
      put_ok("<td>", out, {==}, h)

def cell_close(th: Bool, +out: O.Out, h: {state(out) == Laws.QText{} : Laws.Q}) -> {state(M.tbl.close(th, out)) == Laws.QText{} : Laws.Q}:
  match th:
    case True{}:
      put_ok("</th>\n", out, {==}, h)
    case False{}:
      put_ok("</td>\n", out, {==}, h)

def row_ok(delims: List<&2, String>, cs: List<&2, String>, +th: Bool, +refs: List<&2, M.Ref>, +g: Bool, +out: O.Out, h: {state(out) == Laws.QText{} : Laws.Q}) -> {state(M.tbl.row(M.tbl.aligns(delims), cs, th, refs, M.Opts{True{}, g}, out)) == Laws.QText{} : Laws.Q}:
  match delims cs:
    case Nil{} _:
      h
    case Con{+c, dr} Nil{}:
      +a = M.tbl.open(th, M.tbl.align(c), out)
      ha = cell_open(th, String.starts_with(c, ":"), String.ends_with(c, ":"), out, h)
      row_ok(dr, Nil{}, th, refs, g, M.tbl.close(th, a), cell_close(th, a, ha))
    case Con{+c, dr} Con{+x, cr}:
      +a = M.tbl.open(th, M.tbl.align(c), out)
      +b = M.inline(x, refs, M.Opts{True{}, g}, a)
      ha = cell_open(th, String.starts_with(c, ":"), String.ends_with(c, ":"), out, h)
      row_ok(dr, cr, th, refs, g, M.tbl.close(th, b), cell_close(th, b, inline_ok(x, refs, g, a, ha)))

def rows_ok(rows: List<&2, String>, +ds: List<&2, String>, +refs: List<&2, M.Ref>, +g: Bool, +out: O.Out, h: {state(out) == Laws.QText{} : Laws.Q}) -> {state(M.tbl.rows(rows, M.tbl.aligns(ds), refs, M.Opts{True{}, g}, out)) == Laws.QText{} : Laws.Q}:
  match rows:
    case Nil{}:
      put_ok("</tbody>\n", out, {==}, h)
    case Con{+r, rest}:
      +a = O.put("<tr>\n", out)
      +b = M.tbl.row(M.tbl.aligns(ds), M.tbl.cells(r), False{}, refs, M.Opts{True{}, g}, a)
      hb = row_ok(ds, M.tbl.cells(r), False{}, refs, g, a, put_ok("<tr>\n", out, {==}, h))
      rows_ok(rest, ds, refs, g, O.put("</tr>\n", b), put_ok("</tr>\n", b, {==}, hb))

def body_ok(rows: List<&2, String>, ds: List<&2, String>, refs: List<&2, M.Ref>, g: Bool, +out: O.Out, h: {state(out) == Laws.QText{} : Laws.Q}) -> {state(M.tbl.body(rows, M.tbl.aligns(ds), refs, M.Opts{True{}, g}, out)) == Laws.QText{} : Laws.Q}:
  match rows:
    case Nil{}:
      h
    case Con{r, rest}:
      rows_ok(r <> rest, ds, refs, g, O.put("<tbody>\n", out), put_ok("<tbody>\n", out, {==}, h))

def tbl_html_ok(+head: List<&2, String>, +ds: List<&2, String>, +rows: List<&2, String>, +refs: List<&2, M.Ref>, +g: Bool, +out: O.Out, h: {state(out) == Laws.QText{} : Laws.Q}) -> {state(M.tbl.html(head, M.tbl.aligns(ds), rows, refs, M.Opts{True{}, g}, out)) == Laws.QText{} : Laws.Q}:
  +a = O.put("<table>\n<thead>\n<tr>\n", out)
  +b = M.tbl.row(M.tbl.aligns(ds), head, True{}, refs, M.Opts{True{}, g}, a)
  +c = O.put("</tr>\n</thead>\n", b)
  hb = row_ok(ds, head, True{}, refs, g, a, put_ok("<table>\n<thead>\n<tr>\n", out, {==}, h))
  hc = put_ok("</tr>\n</thead>\n", b, {==}, hb)
  put_ok("</table>\n", M.tbl.body(rows, M.tbl.aligns(ds), refs, M.Opts{True{}, g}, c), {==}, body_ok(rows, ds, refs, g, c, hc))

def tbl_ok(m: Maybe<&2, M.Tb>, +g: Bool, +t: String, +tight: Bool, +refs: List<&2, M.Ref>, +out: O.Out, +ho: {Laws.run(O.finish(out), Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(O.finish(M.r.tbl(m, t, tight, refs, M.Opts{True{}, g}, out)), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match m:
    case None{}:
      text_ok(tight, t, refs, g, "", out, {==}, ho)
    case Some{M.Tb{+before, +head, +delims, +rows}}:
      +o1 = M.when(O.Out, List.is_empty(&2, String, before), u => out, u => M.r.text(String.join(before, "\n"), tight, refs, M.Opts{True{}, g}, "", out))
      tbl_html_ok(head, delims, rows, refs, g, O.cr(o1), cr_ok(o1, when_inv(List.is_empty(&2, String, before), out, M.r.text(String.join(before, "\n"), tight, refs, M.Opts{True{}, g}, "", out), ho, text_ok(tight, String.join(before, "\n"), refs, g, "", out, {==}, ho))))

def para_ok(g: Bool, +t: String, +tight: Bool, +refs: List<&2, M.Ref>, +out: O.Out, +ho: {Laws.run(O.finish(out), Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(O.finish(M.r.para(g, t, tight, refs, M.Opts{True{}, g}, out)), Laws.QText{}) == Laws.QText{} : Laws.Q}:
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

def first_ok(task: Bool, +k: U32, +t: String, +tight: Bool, +refs: List<&2, M.Ref>, +g: Bool, +out: O.Out, +ho: {Laws.run(O.finish(out), Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(O.finish(M.r.first(task, k, t, tight, refs, M.Opts{True{}, g}, out)), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match task:
    case False{}:
      para_ok(g, t, tight, refs, out, ho)
    case True{}:
      text_ok(tight, " " ++ M.wsp(String.drop(t, 3n)), refs, g, Bool.pick(String, M.eq(k, 2), "<input checked=\"\" disabled=\"\" type=\"checkbox\">", "<input disabled=\"\" type=\"checkbox\">"), out, box_ok(M.eq(k, 2)), ho)

def hn.open(b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool) -> {Laws.run(M.h.open(b1, b2, b3, b4, b5), Laws.QText{}) == Laws.QText{} : Laws.Q}:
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

def hn.close(b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool) -> {Laws.run(M.h.close(b1, b2, b3, b4, b5), Laws.QText{}) == Laws.QText{} : Laws.Q}:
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

def code.go(empty: Bool, +info: String, +out: O.Out, h: {state(out) == Laws.QText{} : Laws.Q}) -> {state(M.code_open(empty, info, out)) == Laws.QText{} : Laws.Q}:
  match empty:
    case True{}:
      put_ok("<pre><code>", out, {==}, h)
    case False{}:
      +a = O.put("<pre><code class=\"language-", out)
      ha = advance("<pre><code class=\"language-", out, Laws.QText{}, h)
      advance("\">", M.escaped(M.code_lang(info), a), Laws.QAttr{"code class=\""}, attr_ok(M.code_lang(info), a, "code class=\"", ha))

def lo.go(ord: Bool, first: Bool, +n: U32, +out: O.Out, h: {state(out) == Laws.QText{} : Laws.Q}) -> {state(M.list_open(ord, first, n, out)) == Laws.QText{} : Laws.Q}:
  match ord first:
    case False{} _:
      put_ok("<ul>\n", out, {==}, h)
    case True{} True{}:
      put_ok("<ol>\n", out, {==}, h)
    case True{} False{}:
      +a = O.put("<ol start=\"", out)
      ha = advance("<ol start=\"", out, Laws.QText{}, h)
      advance("\">\n", M.escaped(U32.show(n), a), Laws.QAttr{"ol start=\""}, attr_ok(U32.show(n), a, "ol start=\"", ha))

def lc.go(ord: Bool) -> {Laws.run(Bool.pick(String, ord, "</ol>\n", "</ul>\n"), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match ord:
    case True{}:
      {==}
    case False{}:
      {==}

# Every block list renders, in safe mode, so that the HTML so far still reads from text back to text.
def go_ok(ks: List<&2, M.Kid>, +tight: Bool, +refs: List<&2, M.Ref>, +g: Bool, +out: O.Out, +ho: {Laws.run(O.finish(out), Laws.QText{}) == Laws.QText{} : Laws.Q}) -> {Laws.run(O.finish(M.r.go(ks, tight, refs, M.Opts{True{}, g}, out)), Laws.QText{}) == Laws.QText{} : Laws.Q}:
  match ks:
    case Nil{}:
      ho
    case Con{M.Kid{+l, M.BPara{+t}}, +rest}:
      go_ok(rest, tight, refs, g, M.r.para(g, t, tight, refs, M.Opts{True{}, g}, out), para_ok(g, t, tight, refs, out, ho))
    case Con{M.Kid{+l, M.BHead{+lv, +t}}, +rest}:
      +o1 = O.put(M.h.open(M.eq(lv, 1), M.eq(lv, 2), M.eq(lv, 3), M.eq(lv, 4), M.eq(lv, 5)), O.cr(out))
      +o2 = M.inline(t, refs, M.Opts{True{}, g}, o1)
      +h1 = put_ok(M.h.open(M.eq(lv, 1), M.eq(lv, 2), M.eq(lv, 3), M.eq(lv, 4), M.eq(lv, 5)), O.cr(out), hn.open(M.eq(lv, 1), M.eq(lv, 2), M.eq(lv, 3), M.eq(lv, 4), M.eq(lv, 5)), cr_ok(out, ho))
      +h2 = inline_ok(t, refs, g, o1, h1)
      go_ok(rest, tight, refs, g, O.put(M.h.close(M.eq(lv, 1), M.eq(lv, 2), M.eq(lv, 3), M.eq(lv, 4), M.eq(lv, 5)), o2), put_ok(M.h.close(M.eq(lv, 1), M.eq(lv, 2), M.eq(lv, 3), M.eq(lv, 4), M.eq(lv, 5)), o2, hn.close(M.eq(lv, 1), M.eq(lv, 2), M.eq(lv, 3), M.eq(lv, 4), M.eq(lv, 5)), h2))
    case Con{M.Kid{+l, M.BCode{+info, +t}}, +rest}:
      +o1 = M.code_open(String.is_empty(info), info, O.cr(out))
      +h1 = code.go(String.is_empty(info), info, O.cr(out), cr_ok(out, ho))
      +h2 = escaped_ok(t, o1, h1)
      go_ok(rest, tight, refs, g, O.put("</code></pre>\n", M.escaped(t, o1)), put_ok("</code></pre>\n", M.escaped(t, o1), {==}, h2))
    case Con{M.Kid{+l, M.BHtml{+t}}, +rest}:
      +o1 = O.put(M.html_out(M.Opts{True{}, g}, t), O.cr(out))
      go_ok(rest, tight, refs, g, O.cr(o1), cr_ok(o1, put_ok(M.html_out(M.Opts{True{}, g}, t), O.cr(out), {==}, cr_ok(out, ho))))
    case Con{M.Kid{+l, M.BRule{}}, +rest}:
      go_ok(rest, tight, refs, g, O.put("<hr />\n", O.cr(out)), put_ok("<hr />\n", O.cr(out), {==}, cr_ok(out, ho)))
    case Con{M.Kid{+l, M.BQuote{+inner}}, +rest}:
      +o1 = O.put("<blockquote>\n", O.cr(out))
      +o2 = M.r.go(inner, False{}, refs, M.Opts{True{}, g}, o1)
      +h2 = go_ok(inner, False{}, refs, g, o1, put_ok("<blockquote>\n", O.cr(out), {==}, cr_ok(out, ho)))
      go_ok(rest, tight, refs, g, O.put("</blockquote>\n", O.cr(o2)), put_ok("</blockquote>\n", O.cr(o2), {==}, cr_ok(o2, h2)))
    case Con{M.Kid{+l, M.BList{+ord, +start, +lt, +items}}, +rest}:
      +o1 = M.list_open(ord, M.eq(start, 1), start, O.cr(out))
      +o2 = M.r.go(items, lt, refs, M.Opts{True{}, g}, o1)
      +h2 = go_ok(items, lt, refs, g, o1, lo.go(ord, M.eq(start, 1), start, O.cr(out), cr_ok(out, ho)))
      go_ok(rest, tight, refs, g, O.put(Bool.pick(String, ord, "</ol>\n", "</ul>\n"), o2), put_ok(Bool.pick(String, ord, "</ol>\n", "</ul>\n"), o2, lc.go(ord), h2))
    case Con{M.Kid{+l, M.BItem{+k, +s, Con{M.Kid{+l2, M.BPara{+t}}, +more}}}, +rest}:
      +tk = M.task.kind(g, t)
      +o1 = O.put("<li>", O.cr(out))
      +first = M.r.first(Bool.not(M.eq(tk, 0)), tk, t, tight, refs, M.Opts{True{}, g}, o1)
      +hf = first_ok(Bool.not(M.eq(tk, 0)), tk, t, tight, refs, g, o1, put_ok("<li>", O.cr(out), {==}, cr_ok(out, ho)))
      +o2 = M.r.go(more, tight, refs, M.Opts{True{}, g}, first)
      go_ok(rest, tight, refs, g, O.put("</li>\n", o2), put_ok("</li>\n", o2, {==}, go_ok(more, tight, refs, g, first, hf)))
    case Con{M.Kid{+l, M.BItem{+k, +s, Nil{}}}, +rest}:
      +o1 = O.put("<li>", O.cr(out))
      +o2 = M.r.go(Nil{}, tight, refs, M.Opts{True{}, g}, o1)
      go_ok(rest, tight, refs, g, O.put("</li>\n", o2), put_ok("</li>\n", o2, {==}, go_ok(Nil{}, tight, refs, g, o1, put_ok("<li>", O.cr(out), {==}, cr_ok(out, ho)))))
    case Con{M.Kid{+l, M.BItem{+k, +s, Con{M.Kid{+l2, M.BHead{+lv, +t}}, +more}}}, +rest}:
      +o1 = O.put("<li>", O.cr(out))
      +o2 = M.r.go(Con{M.Kid{l2, M.BHead{lv, t}}, more}, tight, refs, M.Opts{True{}, g}, o1)
      go_ok(rest, tight, refs, g, O.put("</li>\n", o2), put_ok("</li>\n", o2, {==}, go_ok(Con{M.Kid{l2, M.BHead{lv, t}}, more}, tight, refs, g, o1, put_ok("<li>", O.cr(out), {==}, cr_ok(out, ho)))))
    case Con{M.Kid{+l, M.BItem{+k, +s, Con{M.Kid{+l2, M.BCode{+info, +t}}, +more}}}, +rest}:
      +o1 = O.put("<li>", O.cr(out))
      +o2 = M.r.go(Con{M.Kid{l2, M.BCode{info, t}}, more}, tight, refs, M.Opts{True{}, g}, o1)
      go_ok(rest, tight, refs, g, O.put("</li>\n", o2), put_ok("</li>\n", o2, {==}, go_ok(Con{M.Kid{l2, M.BCode{info, t}}, more}, tight, refs, g, o1, put_ok("<li>", O.cr(out), {==}, cr_ok(out, ho)))))
    case Con{M.Kid{+l, M.BItem{+k, +s, Con{M.Kid{+l2, M.BHtml{+t}}, +more}}}, +rest}:
      +o1 = O.put("<li>", O.cr(out))
      +o2 = M.r.go(Con{M.Kid{l2, M.BHtml{t}}, more}, tight, refs, M.Opts{True{}, g}, o1)
      go_ok(rest, tight, refs, g, O.put("</li>\n", o2), put_ok("</li>\n", o2, {==}, go_ok(Con{M.Kid{l2, M.BHtml{t}}, more}, tight, refs, g, o1, put_ok("<li>", O.cr(out), {==}, cr_ok(out, ho)))))
    case Con{M.Kid{+l, M.BItem{+k, +s, Con{M.Kid{+l2, M.BRule{}}, +more}}}, +rest}:
      +o1 = O.put("<li>", O.cr(out))
      +o2 = M.r.go(Con{M.Kid{l2, M.BRule{}}, more}, tight, refs, M.Opts{True{}, g}, o1)
      go_ok(rest, tight, refs, g, O.put("</li>\n", o2), put_ok("</li>\n", o2, {==}, go_ok(Con{M.Kid{l2, M.BRule{}}, more}, tight, refs, g, o1, put_ok("<li>", O.cr(out), {==}, cr_ok(out, ho)))))
    case Con{M.Kid{+l, M.BItem{+k, +s, Con{M.Kid{+l2, M.BQuote{+ks2}}, +more}}}, +rest}:
      +o1 = O.put("<li>", O.cr(out))
      +o2 = M.r.go(Con{M.Kid{l2, M.BQuote{ks2}}, more}, tight, refs, M.Opts{True{}, g}, o1)
      go_ok(rest, tight, refs, g, O.put("</li>\n", o2), put_ok("</li>\n", o2, {==}, go_ok(Con{M.Kid{l2, M.BQuote{ks2}}, more}, tight, refs, g, o1, put_ok("<li>", O.cr(out), {==}, cr_ok(out, ho)))))
    case Con{M.Kid{+l, M.BItem{+k, +s, Con{M.Kid{+l2, M.BItem{+k2, +s2, +ks2}}, +more}}}, +rest}:
      +o1 = O.put("<li>", O.cr(out))
      +o2 = M.r.go(Con{M.Kid{l2, M.BItem{k2, s2, ks2}}, more}, tight, refs, M.Opts{True{}, g}, o1)
      go_ok(rest, tight, refs, g, O.put("</li>\n", o2), put_ok("</li>\n", o2, {==}, go_ok(Con{M.Kid{l2, M.BItem{k2, s2, ks2}}, more}, tight, refs, g, o1, put_ok("<li>", O.cr(out), {==}, cr_ok(out, ho)))))
    case Con{M.Kid{+l, M.BItem{+k, +s, Con{M.Kid{+l2, M.BList{+od, +s2, +t2, +ks2}}, +more}}}, +rest}:
      +o1 = O.put("<li>", O.cr(out))
      +o2 = M.r.go(Con{M.Kid{l2, M.BList{od, s2, t2, ks2}}, more}, tight, refs, M.Opts{True{}, g}, o1)
      go_ok(rest, tight, refs, g, O.put("</li>\n", o2), put_ok("</li>\n", o2, {==}, go_ok(Con{M.Kid{l2, M.BList{od, s2, t2, ks2}}, more}, tight, refs, g, o1, put_ok("<li>", O.cr(out), {==}, cr_ok(out, ho)))))

def render_ok(+g: Bool, r: List<&2, M.Kid> & List<&2, M.Ref>) -> {Laws.html_ok(M.render(M.Opts{True{}, g}, r)) == True{} : Bool}:
  match r:
    case (ks, refs):
      %Equal.sym(Laws.Q, Laws.run(O.finish(M.r.go(ks, False{}, refs, M.Opts{True{}, g}, O.Empty{})), Laws.QText{}), Laws.QText{}, go_ok(ks, False{}, refs, g, O.Empty{}, {==})) : {Laws.is_text(_) == True{} : Bool}
      {==}

def Laws.safe_html(gfm, s):
  match gfm:
    case True{}:
      render_ok(True{}, M.blocks(s, True{}))
    case False{}:
      render_ok(False{}, M.blocks(s, False{}))
