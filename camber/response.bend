# Final application response safety; transport alone owns framing and suppression.
import Base
import bend-kit-http@0.50.4.0/pure.bend as Pure

def token.extra(c: U32) -> Bool:
  match c:
    case 33: True{}
    case 35: True{}
    case 36: True{}
    case 37: True{}
    case 38: True{}
    case 39: True{}
    case 42: True{}
    case 43: True{}
    case 45: True{}
    case 46: True{}
    case 94: True{}
    case 95: True{}
    case 96: True{}
    case 124: True{}
    case 126: True{}
    case _: False{}

def token(char: Char) -> Bool:
  Chr{+c} = char
  (U32.is_ge(c, 97) && U32.is_le(c, 122)) || (U32.is_ge(c, 48) && U32.is_le(c, 57)) || token.extra(c)

def name.tail(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{c, rest}:
      token(c) && name.tail(rest)

def name(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{c, rest}:
      token(c) && name.tail(rest)

def value(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+c}, rest}:
      (U32.is_eq(c, 9) || (U32.is_ge(c, 32) && U32.is_le(c, 255) && U32.is_ne(c, 127))) && value(rest)

def kind(key: String, value: String) -> Bool:
  match key:
    case "content-length": False{}
    case "transfer-encoding": False{}
    case "keep-alive": False{}
    case "upgrade": False{}
    case "te": False{}
    case "trailer": False{}
    case "proxy-connection": False{}
    case "connection": String.eq(value, "close")
    case _: True{}

def field(+key: String, +text: String) -> Bool:
  name(key) && kind(key, text) && value(text)

def headers(h: Pure.Headers) -> Bool:
  match h:
    case Pure.HEnd{}:
      True{}
    case Pure.HOwn{tag, key, text, t}:
      field(key, text) && headers(t)
    case Pure.HRaw{tag, +src, at, klen, val, vlen, t}:
      field(Pure.block.text(src, at, klen), Pure.block.text(src, val, vlen)) && headers(t)

def valid(+status: U32, h: Pure.Headers) -> Bool:
  U32.is_ge(status, 200) && U32.is_le(status, 599) && headers(h)
