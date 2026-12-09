import Base
import ./pure.bend as Http
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def data_state(s: String, k: U32) -> Http.Dc:
  match s:
    case SNil{}:
      Http.DcDataCr{}
    case SCon{h, t}:
      Http.DcData{k}

def first_byte_rest(+rest: String, +k: U32) ->
    {Bool.pick(Http.Dc, Nat.is_le(1n+String.length(rest), 1n), Http.DcDataCr{}, Http.DcData{U32.sub(k, 1)}) ==
      data_state(rest, U32.sub(k, 1)) : Http.Dc}:
  match rest:
    case SNil{}:
      {==}
    case SCon{h, t}:
      {==}

def first_byte(+rest: String, +k: U32, len: {U32.to_nat(k) == 1n+String.length(rest) : Nat}) ->
    {Http.dc.data(k, 1) == data_state(rest, U32.sub(k, 1)) : Http.Dc}:
  %Equal.sym(Bool, U32.is_le(k, 1), Nat.is_le(U32.to_nat(k), 1n), Lemmas.u32_is_le_nat(k, 1)) :
    {Bool.pick(Http.Dc, _, Http.DcDataCr{}, Http.DcData{U32.sub(k, 1)}) == data_state(rest, U32.sub(k, 1)) : Http.Dc}
  %Equal.sym(Nat, U32.to_nat(k), 1n+String.length(rest), len) :
    {Bool.pick(Http.Dc, Nat.is_le(_, 1n), Http.DcDataCr{}, Http.DcData{U32.sub(k, 1)}) == data_state(rest, U32.sub(k, 1)) : Http.Dc}
  first_byte_rest(rest, k)

def enough(+n: Nat) -> MNat.le(1n, 1n+n):
  match n:
    case 0n:
      {==}
    case 1n+t:
      {==}

def sub_one(+n: Nat) -> {Nat.sub(1n+n, 1n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+t:
      {==}

def remaining(+k: U32, +n: Nat, +len: {U32.to_nat(k) == 1n+n : Nat}) -> {U32.to_nat(U32.sub(k, 1)) == n : Nat}:
  +have : MNat.le(1n, U32.to_nat(k)) = (
    %Equal.sym(Nat, U32.to_nat(k), 1n+n, len) : MNat.le(1n, _)
    enough(n))
  %Equal.sym(Nat, U32.to_nat(U32.sub(k, 1)), Nat.sub(U32.to_nat(k), 1n), Lemmas.u32_sub_nat(k, 1, have)) : {_ == n : Nat}
  %Equal.sym(Nat, U32.to_nat(k), 1n+n, len) : {Nat.sub(_, 1n) == n : Nat}
  sub_one(n)

def exact_data(+s: String, +suffix: String, +acc: String, +k: U32,
    +len: {U32.to_nat(k) == String.length(s) : Nat}) ->
    {Http.dc.feed(s ++ suffix, data_state(s, k), acc) ==
      Http.dc.feed(suffix, Http.DcDataCr{}, String.reverse.go(s, acc)) : Http.Dco}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      +next = U32.sub(k, 1)
      e = first_byte(t, k, len)
      %Equal.sym(Http.Dc, Http.dc.data(k, 1), data_state(t, next), e) :
        {Http.dc.feed(t ++ suffix, _, SCon{h, acc}) == Http.dc.feed(suffix, Http.DcDataCr{}, String.reverse.go(t, SCon{h, acc})) : Http.Dco}
      exact_data(t, suffix, SCon{h, acc}, next, remaining(k, String.length(t), len))

def rev_go(+s: String, +a: String, +b: String) ->
    {String.reverse.go(String.reverse.go(s, a), b) == String.reverse.go(a, s ++ b) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      rev_go(t, SCon{h, a}, b)

def append_nil(+s: String) -> {s ++ "" == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      Equal.cong(String, String, x => SCon{h, x}, t ++ "", t, append_nil(t))

def rev_rev(+s: String) -> {String.reverse(String.reverse(s)) == s : String}:
  Equal.trans(String, String.reverse(String.reverse(s)), s ++ "", s, rev_go(s, "", ""), append_nil(s))

def exact_last(+s: String, +len: U32, exact: {U32.to_nat(len) == String.length(s) : Nat}) ->
    {Http.chunk.decode.hold(Http.chunk.hold(Http.dc.feed(s ++ ("\r\n" ++ Http.chunk.end()), data_state(s, len), ""))) ==
      Some{s} : Maybe<&2, String>}:
  +processed = Http.dc.feed("\r\n" ++ Http.chunk.end(), Http.DcDataCr{}, String.reverse(s))
  Equal.trans(Maybe<&2, String>,
    Http.chunk.decode.hold(Http.chunk.hold(Http.dc.feed(s ++ ("\r\n" ++ Http.chunk.end()), data_state(s, len), ""))),
    Http.chunk.decode.hold(Http.chunk.hold(processed)), Some{s},
    Equal.cong(Http.Dco, Maybe<&2, String>, x => Http.chunk.decode.hold(Http.chunk.hold(x)),
      Http.dc.feed(s ++ ("\r\n" ++ Http.chunk.end()), data_state(s, len), ""), processed, exact_data(s, "\r\n" ++ Http.chunk.end(), "", len, exact)),
    Equal.cong(String, Maybe<&2, String>, x => Some{x}, String.reverse(String.reverse(s)), s, rev_rev(s)))

# Recognize the encoder's size line without assuming anything about its data.
def header_ok(+s: String) -> Type:
  match s:
    case SNil{}:
      Unit
    case SCon{h, t}:
      {Http.dc.feed(Http.chunk.head(Bytes.count(s, 0)), Http.dc.start(), "") ==
        Http.Dco{Http.DcData{Bytes.count(s, 0)}, "", ""} : Http.Dco}

def resume(result: Http.Dco, +tail: String) -> Http.Dco:
  Http.Dco{st, acc, rest} = result
  match st:
    case Http.DcDone{}:
      Http.Dco{Http.DcDone{}, acc, rest ++ tail}
    case Http.DcBad{}:
      Http.Dco{Http.DcBad{}, acc, ""}
    case live:
      Http.dc.feed(tail, live, acc)

def split_empty(+tail: String, +state: Http.Dc, -acc: String) ->
    {Http.dc.feed(tail, state, acc) == resume(Http.Dco{state, acc, ""}, tail) : Http.Dco}:
  match tail state:
    case SNil{} Http.DcDone{}:
      {==}
    case SNil{} Http.DcBad{}:
      {==}
    case SCon{h, t} Http.DcDone{}:
      {==}
    case SCon{h, t} Http.DcBad{}:
      {==}
    case _ Http.DcSize{n, seen}:
      {==}
    case _ Http.DcExt{n}:
      {==}
    case _ Http.DcSizeLf{n}:
      {==}
    case _ Http.DcData{k}:
      {==}
    case _ Http.DcDataCr{}:
      {==}
    case _ Http.DcDataLf{}:
      {==}
    case _ Http.DcTr{j}:
      {==}

def split_feed(+prefix: String, +tail: String, +state: Http.Dc, -acc: String) ->
    {Http.dc.feed(prefix ++ tail, state, acc) == resume(Http.dc.feed(prefix, state, acc), tail) : Http.Dco}:
  match prefix:
    case SNil{}:
      split_empty(tail, state, acc)
    case SCon{h, t}:
      match state:
        case Http.DcDone{}:
          {==}
        case Http.DcBad{}:
          {==}
        case Http.DcData{k}:
          split_feed(t, tail, Http.dc.data(k, 1), SCon{h, acc})
        case Http.DcSize{n, seen}:
          split_feed(t, tail, Http.dc.step(Http.DcSize{n, seen}, Http.dc.byte(h)), acc)
        case Http.DcExt{n}:
          split_feed(t, tail, Http.dc.step(Http.DcExt{n}, Http.dc.byte(h)), acc)
        case Http.DcSizeLf{n}:
          split_feed(t, tail, Http.dc.step(Http.DcSizeLf{n}, Http.dc.byte(h)), acc)
        case Http.DcDataCr{}:
          split_feed(t, tail, Http.dc.step(Http.DcDataCr{}, Http.dc.byte(h)), acc)
        case Http.DcDataLf{}:
          split_feed(t, tail, Http.dc.step(Http.DcDataLf{}, Http.dc.byte(h)), acc)
        case Http.DcTr{j}:
          split_feed(t, tail, Http.dc.step(Http.DcTr{j}, Http.dc.byte(h)), acc)
