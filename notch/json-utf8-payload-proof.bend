import Base
import ../bits/field-proof.bend as F
import ../encoding/utf8-spec.bend as S
import ../encoding/utf8-arithmetic-proof.bend as A
import ../json/json.bend as Json

def join(+c: U32) -> {U32.or(U32.shln(U32.shrn(c, 6n), 6n), U32.and(c, 63)) == c : U32}:
  %F.high_field(6, c, {==}) : {U32.or(U32.shln(U32.shrn(c, 6n), 6n), _) == c : U32}
  F.u32_recombine_right(6n, 26n, c, {==})

def payload(+c: U32, +k: Nat) -> {U32.and(S.digit(c, k), 63) == U32.and(U32.shrn(c, k), 63) : U32}:
  A.digit.payload(U32.shrn(c, k))

def payload2(+c: U32, +head: U32, e: {U32.and(head, 31) == U32.shrn(c, 6n) : U32}) ->
    {Json.utf8.c2(head, S.digit(c, 0n)) == c : U32}:
  %Equal.sym(U32, U32.and(head, 31), U32.shrn(c, 6n), e) : {U32.or(U32.shln(_, 6n), U32.and(S.digit(c, 0n), 63)) == c : U32}
  %Equal.sym(U32, U32.and(S.digit(c, 0n), 63), U32.and(c, 63), payload(c, 0n)) :
    {U32.or(U32.shln(U32.shrn(c, 6n), 6n), _) == c : U32}
  join(c)

def join.hi(+c: U32, +k: Nat) ->
    {U32.or(U32.shln(U32.shrn(c, Nat.add(k, 6n)), 6n), U32.and(U32.shrn(c, k), 63)) == U32.shrn(c, k) : U32}:
  %A.shifted(c, k, 6n) : {U32.or(U32.shln(_, 6n), U32.and(U32.shrn(c, k), 63)) == U32.shrn(c, k) : U32}
  join(U32.shrn(c, k))

def payload3.hi(+c: U32, +q: U32, e: {q == U32.shrn(c, 12n) : U32}) ->
    {U32.or(U32.shln(q, 12n), U32.shln(U32.and(S.digit(c, 6n), 63), 6n)) == U32.shln(U32.shrn(c, 6n), 6n) : U32}:
  +d = U32.and(U32.shrn(c, 6n), 63)
  %Equal.sym(U32, q, U32.shrn(c, 12n), e) : {U32.or(U32.shln(_, 12n), U32.shln(U32.and(S.digit(c, 6n), 63), 6n)) == U32.shln(U32.shrn(c, 6n), 6n) : U32}
  %Equal.sym(U32, U32.and(S.digit(c, 6n), 63), d, payload(c, 6n)) :
    {U32.or(U32.shln(U32.shrn(c, 12n), 12n), U32.shln(_, 6n)) == U32.shln(U32.shrn(c, 6n), 6n) : U32}
  +hi = U32.shln(U32.shrn(c, 12n), 6n)
  %F.shln_or(6n, hi, d) : {_ == U32.shln(U32.shrn(c, 6n), 6n) : U32}
  Equal.cong(U32, U32, x => U32.shln(x, 6n), U32.or(hi, d), U32.shrn(c, 6n), join.hi(c, 6n))

def payload3(+c: U32, +head: U32, e: {U32.and(head, 15) == U32.shrn(c, 12n) : U32}) ->
    {Json.utf8.c3(head, S.digit(c, 6n), S.digit(c, 0n)) == c : U32}:
  %Equal.sym(U32, U32.or(U32.shln(U32.and(head, 15), 12n), U32.shln(U32.and(S.digit(c, 6n), 63), 6n)), U32.shln(U32.shrn(c, 6n), 6n),
    payload3.hi(c, U32.and(head, 15), e)) : {U32.or(_, U32.and(S.digit(c, 0n), 63)) == c : U32}
  %Equal.sym(U32, U32.and(S.digit(c, 0n), 63), U32.and(c, 63), payload(c, 0n)) :
    {U32.or(U32.shln(U32.shrn(c, 6n), 6n), _) == c : U32}
  join(c)

def payload4.hi(+c: U32, +q: U32, e: {q == U32.shrn(c, 18n) : U32}) ->
    {U32.or(U32.shln(q, 18n), U32.shln(U32.and(S.digit(c, 12n), 63), 12n)) == U32.shln(U32.shrn(c, 12n), 12n) : U32}:
  +d = U32.and(U32.shrn(c, 12n), 63)
  %Equal.sym(U32, q, U32.shrn(c, 18n), e) : {U32.or(U32.shln(_, 18n), U32.shln(U32.and(S.digit(c, 12n), 63), 12n)) == U32.shln(U32.shrn(c, 12n), 12n) : U32}
  %Equal.sym(U32, U32.and(S.digit(c, 12n), 63), d, payload(c, 12n)) :
    {U32.or(U32.shln(U32.shrn(c, 18n), 18n), U32.shln(_, 12n)) == U32.shln(U32.shrn(c, 12n), 12n) : U32}
  +hi = U32.shln(U32.shrn(c, 18n), 6n)
  %F.shln_or(12n, hi, d) : {_ == U32.shln(U32.shrn(c, 12n), 12n) : U32}
  Equal.cong(U32, U32, x => U32.shln(x, 12n), U32.or(hi, d), U32.shrn(c, 12n), join.hi(c, 12n))

def payload4(+c: U32, +head: U32, e: {U32.and(head, 7) == U32.shrn(c, 18n) : U32}) ->
    {Json.utf8.c4(head, S.digit(c, 12n), S.digit(c, 6n), S.digit(c, 0n)) == c : U32}:
  +mid = U32.shln(U32.and(S.digit(c, 6n), 63), 6n)
  +lo = U32.and(S.digit(c, 0n), 63)
  +q = U32.and(head, 7)
  %Equal.sym(U32, U32.or(U32.shln(q, 18n), U32.shln(U32.and(S.digit(c, 12n), 63), 12n)), U32.shln(U32.shrn(c, 12n), 12n), payload4.hi(c, q, e)) :
    {U32.or(U32.or(_, mid), lo) == c : U32}
  %Equal.sym(U32, U32.or(U32.shln(U32.shrn(c, 12n), 12n), mid), U32.shln(U32.shrn(c, 6n), 6n), payload3.hi(c, U32.shrn(c, 12n), {==})) :
    {U32.or(_, lo) == c : U32}
  %Equal.sym(U32, lo, U32.and(c, 63), payload(c, 0n)) : {U32.or(U32.shln(U32.shrn(c, 6n), 6n), _) == c : U32}
  join(c)

def cont.low(w: Word(32n)) -> {Json.cont(U32.add(128, U32{F.low(32n, 6n, w)})) == True{} : Bool}:
  match w:
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, rest}}}}}}: {==}
    case WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, rest}}}}}}: {==}

def cont.zero(c: U32) -> {Json.cont(S.digit(c, 0n)) == True{} : Bool}:
  match c:
    case U32{+w}:
      %Equal.sym(U32, U32.and(U32{w}, 63), U32{F.low(32n, 6n, w)}, F.and_mask_word(U32{w}, 6)) :
        {Json.cont(U32.add(128, _)) == True{} : Bool}
      cont.low(w)

def continuation(+c: U32, +k: Nat) -> {Json.cont(S.digit(c, k)) == True{} : Bool}:
  cont.zero(U32.shrn(c, k))
