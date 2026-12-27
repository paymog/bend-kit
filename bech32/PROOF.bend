import Base
import ./LAWS.bend as Laws
import ./bech32.bend as B32
import ./model.bend as M
import ./model-proof.bend as MP
import ./tables-proof.bend as T
import ./state-proof.bend as S

def text_xors(+s: List<&2, Nat>, +k: List<&2, Nat>) -> {B32.text(B32.xors(s, k)) == M.text(M.xors(s, k)) : String}:
  %S.xors_same(s, k) : {B32.text(B32.xors(s, k)) == M.text(_) : String}
  T.text_same(B32.xors(s, k))

def body_cons(+x: Nat, +t: List<&2, Nat>, +v: B32.Variant, +k: U32, +r: List<&2, Nat>, ih: {B32.body(t, v, k) == M.text(List.append(&2, Nat, t, r)) : String}) ->
  {SCon{B32.letter(x), B32.body(t, v, k)} == M.text(List.append(&2, Nat, Con{x, t}, r)) : String}:
  %T.letter_same(x) : {SCon{B32.letter(x), B32.body(t, v, k)} == SCon{_, M.text(List.append(&2, Nat, t, r))} : String}
  %ih : {SCon{B32.letter(x), B32.body(t, v, k)} == SCon{B32.letter(x), _} : String}
  {==}

def body_nil(+v: B32.Variant, +k: U32, +r: List<&2, Nat>, er: {M.xors(B32.symbols(B32.polymod([0n, 0n, 0n, 0n, 0n, 0n], k)), B32.constant(v)) == r : List<&2, Nat>}) -> {B32.text(B32.checksum(v, k)) == M.text(r) : String}:
  %er : {B32.text(B32.checksum(v, k)) == M.text(_) : String}
  text_xors(B32.symbols(B32.polymod([0n, 0n, 0n, 0n, 0n, 0n], k)), B32.constant(v))

# The text of data and its checksum r, for the state c before data and k after it.
def body_same(data: List<&2, Nat>, +v: B32.Variant, +c: U32, +k: U32, +r: List<&2, Nat>, e: {B32.polymod(data, c) == k : U32}, er: {M.xors(B32.symbols(B32.polymod([0n, 0n, 0n, 0n, 0n, 0n], k)), B32.constant(v)) == r : List<&2, Nat>}) ->
  {B32.body(data, v, c) == M.text(List.append(&2, Nat, data, r)) : String}:
  match data:
    case Nil{}:
      %Equal.sym(U32, c, k, e) : {B32.text(B32.checksum(v, _)) == M.text(r) : String}
      body_nil(v, k, r, er)
    case Con{+x, +t}:
      body_cons(x, t, v, B32.step(c, x), r, body_same(t, v, B32.step(c, x), k, r, e, er))

def encode_same(+v: B32.Variant, +hrp: String, +data: List<&2, Nat>) -> {B32.encode(v, hrp, data) == M.encode(v, hrp, data) : String}:
  %Equal.sym(List<&2, Nat>, M.state(hrp, data), B32.symbols(B32.polymod([0n, 0n, 0n, 0n, 0n, 0n], B32.polymod(data, B32.prefix(hrp)))), S.state_same(hrp, data)) :
    {B32.encode(v, hrp, data) == hrp ++ SCon{'1', M.text(List.append(&2, Nat, data, M.xors(_, B32.constant(v))))} : String}
  Equal.cong(String, String, s => hrp ++ SCon{'1', s}, B32.body(data, v, B32.prefix(hrp)),
    M.text(List.append(&2, Nat, data, M.xors(B32.symbols(B32.polymod([0n, 0n, 0n, 0n, 0n, 0n], B32.polymod(data, B32.prefix(hrp)))), B32.constant(v)))),
    body_same(data, v, B32.prefix(hrp), B32.polymod(data, B32.prefix(hrp)), M.xors(B32.symbols(B32.polymod([0n, 0n, 0n, 0n, 0n, 0n], B32.polymod(data, B32.prefix(hrp)))), B32.constant(v)), {==}, {==}))

def scan_same(s: String) -> {B32.scan(s) == B32.Scan{B32.lower(s), B32.any.upper(s), B32.any.lower(s), B32.len(s)} : B32.Scan}:
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      Equal.cong(B32.Scan, B32.Scan, r => B32.scan.step(c, B32.is_upper(c), r), B32.scan(t),
        B32.Scan{B32.lower(t), B32.any.upper(t), B32.any.lower(t), B32.len(t)}, scan_same(t))

def tail(m: Maybe<&2, M.Cut>, s: String) -> B32.Tail:
  match m:
    case None{}:
      B32.Whole{s}
    case Some{M.Cut{h, r}}:
      B32.Split{h, r}

def cut.at(one: Bool, +c: Char, +t: String) -> {B32.cut.at(one, c, t) == tail(Bool.pick(Maybe<&2, M.Cut>, one, Some{M.Cut{SNil{}, t}}, None{}), SCon{c, t}) : B32.Tail}:
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

def cut.step(m: Maybe<&2, M.Cut>, +c: Char, +t: String) -> {B32.cut.step(c, tail(m, t)) == tail(M.cut.step(c, t, m), SCon{c, t}) : B32.Tail}:
  match m:
    case None{}:
      cut.at(Char.is_eq(c, '1'), c, t)
    case Some{M.Cut{+h, +r}}:
      {==}

def cut_same(s: String) -> {B32.cut(s) == tail(M.cut(s), s) : B32.Tail}:
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      %Equal.sym(B32.Tail, B32.cut(t), tail(M.cut(t), t), cut_same(t)) : {B32.cut.step(c, _) == tail(M.cut.step(c, t, M.cut(t)), SCon{c, t}) : B32.Tail}
      cut.step(M.cut(t), c, t)

def sized_same(ds: List<&2, Nat>) -> {B32.sized(ds) == (ds, List.length(&2, Nat, ds)) : List<&2, Nat> & Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, Nat> & Nat, List<&2, Nat> & Nat, r => B32.sized.cons(x, r), B32.sized(t), (t, List.length(&2, Nat, t)), sized_same(t))

def halves_same(ds: List<&2, Nat>, +n: Nat, +c: U32) ->
  {B32.halves(n, ds, c) == B32.Halves{List.take(&2, Nat, ds, n), List.drop(&2, Nat, ds, n), B32.polymod(List.take(&2, Nat, ds, n), c)} : B32.Halves}:
  match ds n:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+p:
      {==}
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+ +p:
      +k = B32.step(c, x)
      Equal.cong(B32.Halves, B32.Halves, r => B32.halves.cons(x, r), B32.halves(p, t, k),
        B32.Halves{List.take(&2, Nat, t, p), List.drop(&2, Nat, t, p), B32.polymod(List.take(&2, Nat, t, p), k)}, halves_same(t, p, k))

def verify_same(+h: String, +data: List<&2, Nat>, +chk: List<&2, Nat>) -> {B32.verify(h, data, chk, B32.polymod(data, B32.prefix(h))) == M.verify(h, data, chk) : Maybe<&2, B32.Parsed>}:
  +s = B32.symbols(B32.polymod([0n, 0n, 0n, 0n, 0n, 0n], B32.polymod(data, B32.prefix(h))))
  +a = B32.constant(B32.Bech32{})
  +b = B32.constant(B32.Bech32m{})
  %Equal.sym(List<&2, Nat>, M.state(h, data), s, S.state_same(h, data)) :
    {B32.match.variant(B32.eqs(B32.xors(chk, s), a), B32.eqs(B32.xors(chk, s), b), h, data) ==
      B32.match.variant(B32.eqs(M.xors(chk, _), a), B32.eqs(M.xors(chk, _), b), h, data) : Maybe<&2, B32.Parsed>}
  %S.xors_same(chk, s) :
    {B32.match.variant(B32.eqs(B32.xors(chk, s), a), B32.eqs(B32.xors(chk, s), b), h, data) ==
      B32.match.variant(B32.eqs(_, a), B32.eqs(_, b), h, data) : Maybe<&2, B32.Parsed>}
  {==}

def split6_same(ok: Bool, +h: String, +ds: List<&2, Nat>) -> {B32.split6(ok, h, ds, List.length(&2, Nat, ds)) == M.split6(ok, h, ds) : Maybe<&2, B32.Parsed>}:
  match ok:
    case False{}:
      {==}
    case True{}:
      +n = Nat.sub(List.length(&2, Nat, ds), 6n)
      +c = B32.prefix(h)
      %Equal.sym(B32.Halves, B32.halves(n, ds, c), B32.Halves{List.take(&2, Nat, ds, n), List.drop(&2, Nat, ds, n), B32.polymod(List.take(&2, Nat, ds, n), c)}, halves_same(ds, n, c)) :
        {B32.verify.halves(h, _) == M.verify(h, List.take(&2, Nat, ds, n), List.drop(&2, Nat, ds, n)) : Maybe<&2, B32.Parsed>}
      verify_same(h, List.take(&2, Nat, ds, n), List.drop(&2, Nat, ds, n))

def parts_same(m: Maybe<&2, List<&2, Nat>>, +h: String) -> {B32.parts(h, m) == M.parts(h, m) : Maybe<&2, B32.Parsed>}:
  match m:
    case None{}:
      {==}
    case Some{+ds}:
      %Equal.sym(List<&2, Nat> & Nat, B32.sized(ds), (ds, List.length(&2, Nat, ds)), sized_same(ds)) : {B32.parts.of(h, _) == M.parts(h, Some{ds}) : Maybe<&2, B32.Parsed>}
      split6_same(Nat.is_le(6n, List.length(&2, Nat, ds)), h, ds)

def checked_same(ok: Bool, +h: String, +r: String) -> {B32.checked(ok, h, r) == M.checked(ok, h, r) : Maybe<&2, B32.Parsed>}:
  match ok:
    case False{}:
      {==}
    case True{}:
      %T.digits_same(r) : {B32.parts(h, B32.digits(r)) == M.parts(h, _) : Maybe<&2, B32.Parsed>}
      parts_same(B32.digits(r), h)

def after_same(m: Maybe<&2, M.Cut>, +s: String) -> {B32.after.cut(tail(m, s)) == M.after.cut(m) : Maybe<&2, B32.Parsed>}:
  match m:
    case None{}:
      {==}
    case Some{M.Cut{+h, +r}}:
      checked_same(B32.valid_hrp(h), h, r)

def case_same(ok: Bool, mixed: Bool, +s: String, +e: {Bool.and(B32.any.upper(s), B32.any.lower(s)) == mixed : Bool}) ->
  {B32.after.scan(Bool.and(ok, Bool.not(mixed)), B32.lower(s)) == M.after.len(ok, s) : Maybe<&2, B32.Parsed>}:
  match ok mixed:
    case False{} _:
      {==}
    case True{} True{}:
      %Equal.sym(Bool, Bool.and(B32.any.upper(s), B32.any.lower(s)), True{}, e) : {None{} == M.after.case(_, s) : Maybe<&2, B32.Parsed>}
      {==}
    case True{} False{}:
      %Equal.sym(Bool, Bool.and(B32.any.upper(s), B32.any.lower(s)), False{}, e) : {B32.after.cut(B32.cut(B32.lower(s))) == M.after.case(_, s) : Maybe<&2, B32.Parsed>}
      +l = B32.lower(s)
      %Equal.sym(B32.Tail, B32.cut(l), tail(M.cut(l), l), cut_same(l)) : {B32.after.cut(_) == M.after.cut(M.cut(l)) : Maybe<&2, B32.Parsed>}
      after_same(M.cut(l), l)

def decode_same(+s: String) -> {B32.decode(s) == M.decode(s) : Maybe<&2, B32.Parsed>}:
  %Equal.sym(B32.Scan, B32.scan(s), B32.Scan{B32.lower(s), B32.any.upper(s), B32.any.lower(s), B32.len(s)}, scan_same(s)) : {B32.decode.scan(_) == M.decode(s) : Maybe<&2, B32.Parsed>}
  case_same(Nat.is_le(B32.len(s), 90n), Bool.and(B32.any.upper(s), B32.any.lower(s)), s, {==})

def Laws.roundtrip(v, hrp, data, valid, lower, fives, fit):
  %Equal.sym(String, B32.encode(v, hrp, data), M.encode(v, hrp, data), encode_same(v, hrp, data)) : {B32.decode(_) == Some{B32.Parsed{v, hrp, data}} : Maybe<&2, B32.Parsed>}
  +t = M.encode(v, hrp, data)
  %Equal.sym(Maybe<&2, B32.Parsed>, B32.decode(t), M.decode(t), decode_same(t)) : {_ == Some{B32.Parsed{v, hrp, data}} : Maybe<&2, B32.Parsed>}
  MP.roundtrip(v, hrp, data, valid, lower, fives, fit)

def Laws.canonical(s, v, hrp, data, h):
  %Equal.sym(String, B32.encode(v, hrp, data), M.encode(v, hrp, data), encode_same(v, hrp, data)) : {_ == B32.lower(s) : String}
  MP.canonical(s, v, hrp, data, Equal.trans(Maybe<&2, B32.Parsed>, M.decode(s), B32.decode(s), Some{B32.Parsed{v, hrp, data}}, Equal.sym(Maybe<&2, B32.Parsed>, B32.decode(s), M.decode(s), decode_same(s)), h))
