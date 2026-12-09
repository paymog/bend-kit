import Base
import ./pure.bend as Http
import ./head-proof.bend as Head
import ./chunk-proof.bend as Chunk
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def Answer() -> Type:
  Maybe<&1, String & String>

def Pieces() -> Data:
  List<&2, String>

def append_octets(+s: String, +a: String, +b: String) ->
    {Http.sv.frame.octets(s, a ++ b) == Http.sv.frame.octets(s, a) ++ b : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{c}, t}:
      Equal.cong(String, String, x => SCon{Chr{Bytes.b8(c)}, x}, Http.sv.frame.octets(t, a ++ b), Http.sv.frame.octets(t, a) ++ b, append_octets(t, a, b))

def append_unread(+a: Pieces, +b: Pieces) ->
    {Http.sv.frame.unread(List.append(&2, String, a, b)) == Http.sv.frame.unread(a) ++ Http.sv.frame.unread(b) : String}:
  match a:
    case Nil{}:
      {==}
    case Con{h, t}:
      %Equal.sym(String, Http.sv.frame.unread(List.append(&2, String, t, b)), Http.sv.frame.unread(t) ++ Http.sv.frame.unread(b), append_unread(t, b)) :
        {Http.sv.frame.octets(h, _) == Http.sv.frame.octets(h, Http.sv.frame.unread(t)) ++ Http.sv.frame.unread(b) : String}
      append_octets(h, Http.sv.frame.unread(t), Http.sv.frame.unread(b))

def extend_some(+xs: Pieces, +body: String, +rest: String) ->
    {Http.sv.frame.extend(xs, Some{(body, rest)}) == Some{(body, rest ++ Http.sv.frame.unread(xs))} : Answer}:
  match xs:
    case Nil{}:
      Equal.cong(String, Answer, x => Some{(body, x)}, rest, rest ++ "", Equal.sym(String, rest ++ "", rest, Chunk.append_nil(rest)))
    case Con{h, t}:
      {==}

def extend_join(+xs: Pieces, +ys: Pieces, +body: String, +rest: String) ->
    {Http.sv.frame.extend(List.append(&2, String, xs, ys), Some{(body, rest)}) ==
      Http.sv.frame.extend(ys, Http.sv.frame.extend(xs, Some{(body, rest)})) : Answer}:
  +all = List.append(&2, String, xs, ys)
  +a = Http.sv.frame.unread(xs)
  +b = Http.sv.frame.unread(ys)
  %Equal.sym(Answer, Http.sv.frame.extend(all, Some{(body, rest)}), Some{(body, rest ++ Http.sv.frame.unread(all))}, extend_some(all, body, rest)) :
    {_ == Http.sv.frame.extend(ys, Http.sv.frame.extend(xs, Some{(body, rest)})) : Answer}
  %Equal.sym(String, Http.sv.frame.unread(all), a ++ b, append_unread(xs, ys)) :
    {Some{(body, rest ++ _)} == Http.sv.frame.extend(ys, Http.sv.frame.extend(xs, Some{(body, rest)})) : Answer}
  %Equal.sym(Answer, Http.sv.frame.extend(xs, Some{(body, rest)}), Some{(body, rest ++ a)}, extend_some(xs, body, rest)) :
    {Some{(body, rest ++ (a ++ b))} == Http.sv.frame.extend(ys, _) : Answer}
  %Equal.sym(Answer, Http.sv.frame.extend(ys, Some{(body, rest ++ a)}), Some{(body, (rest ++ a) ++ b)}, extend_some(ys, body, rest ++ a)) :
    {Some{(body, rest ++ (a ++ b))} == _ : Answer}
  Equal.cong(String, Answer, x => Some{(body, x)}, rest ++ (a ++ b), (rest ++ a) ++ b,
    Equal.sym(String, (rest ++ a) ++ b, rest ++ (a ++ b), Packed.append_assoc(rest, a, b)))

def done(+xs: Pieces, +max: Nat, +cap: U32, -req: Http.Req, -rest: Bytes.Bytes, +v11: Bool) ->
    {Http.sv.frame.go(xs, max, cap, Http.TurnReq{req, rest, v11}) == Http.sv.frame.extend(xs, Http.sv.frame.req(Http.TurnReq{req, rest, v11})) : Answer}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

def discriminate(r: Answer) -> Type:
  match r:
    case None{}:
      Unit
    case Some{p}:
      Empty

def none(+body: String, +rest: String, e: {None{} == Some{(body, rest)} : Answer}) -> Empty:
  %e : discriminate(_)
  Unit{}

def extend_none(+xs: Pieces) -> {Http.sv.frame.extend(xs, None{}) == None{} : Answer}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

def extend_join_none(+xs: Pieces, +ys: Pieces) ->
    {Http.sv.frame.extend(List.append(&2, String, xs, ys), None{}) == Http.sv.frame.extend(ys, Http.sv.frame.extend(xs, None{})) : Answer}:
  %Equal.sym(Answer, Http.sv.frame.extend(xs, None{}), None{}, extend_none(xs)) :
    {Http.sv.frame.extend(List.append(&2, String, xs, ys), None{}) == Http.sv.frame.extend(ys, _) : Answer}
  Equal.trans(Answer, Http.sv.frame.extend(List.append(&2, String, xs, ys), None{}), None{},
    Http.sv.frame.extend(ys, None{}), extend_none(List.append(&2, String, xs, ys)),
    Equal.sym(Answer, Http.sv.frame.extend(ys, None{}), None{}, extend_none(ys)))

def extend_result(+xs: Pieces, +ys: Pieces, r: Answer) ->
    {Http.sv.frame.extend(List.append(&2, String, xs, ys), r) ==
      Http.sv.frame.extend(ys, Http.sv.frame.extend(xs, r)) : Answer}:
  match r:
    case None{}:
      extend_join_none(xs, ys)
    case Some{pair}:
      (body, rest) = pair
      extend_join(xs, ys, body, rest)

def done_join(+xs: Pieces, +ys: Pieces, +max: Nat, +cap: U32, req: Http.Req, remainder: Bytes.Bytes, +v11: Bool) ->
    {Http.sv.frame.go(List.append(&2, String, xs, ys), max, cap, Http.TurnReq{req, remainder, v11}) ==
      Http.sv.frame.extend(ys, Http.sv.frame.go(xs, max, cap, Http.TurnReq{req, remainder, v11})) : Answer}:
  %Equal.sym(Answer, Http.sv.frame.go(List.append(&2, String, xs, ys), max, cap, Http.TurnReq{req, remainder, v11}),
      Http.sv.frame.extend(List.append(&2, String, xs, ys), Http.sv.frame.req(Http.TurnReq{req, remainder, v11})),
      done(List.append(&2, String, xs, ys), max, cap, req, remainder, v11)) :
    {_ == Http.sv.frame.extend(ys, Http.sv.frame.go(xs, max, cap, Http.TurnReq{req, remainder, v11})) : Answer}
  %Equal.sym(Answer, Http.sv.frame.go(xs, max, cap, Http.TurnReq{req, remainder, v11}),
      Http.sv.frame.extend(xs, Http.sv.frame.req(Http.TurnReq{req, remainder, v11})), done(xs, max, cap, req, remainder, v11)) :
    {Http.sv.frame.extend(List.append(&2, String, xs, ys), Http.sv.frame.req(Http.TurnReq{req, remainder, v11})) ==
      Http.sv.frame.extend(ys, _) : Answer}
  extend_result(xs, ys, Http.sv.frame.req(Http.TurnReq{req, remainder, v11}))

def done_stays(+xs: Pieces, +ys: Pieces, +max: Nat, +cap: U32, req: Http.Req, remainder: Bytes.Bytes, +v11: Bool, +body: String, +rest: String,
    e: {Http.sv.frame.go(xs, max, cap, Http.TurnReq{req, remainder, v11}) == Some{(body, rest)} : Answer}) ->
    {Http.sv.frame.go(List.append(&2, String, xs, ys), max, cap, Http.TurnReq{req, remainder, v11}) ==
      Http.sv.frame.extend(ys, Some{(body, rest)}) : Answer}:
  %e : {Http.sv.frame.go(List.append(&2, String, xs, ys), max, cap, Http.TurnReq{req, remainder, v11}) ==
    Http.sv.frame.extend(ys, _) : Answer}
  done_join(xs, ys, max, cap, req, remainder, v11)

def stable.empty(+ys: Pieces, +max: Nat, +cap: U32, t: Http.Turn, +body: String, +rest: String,
    e: {Http.sv.frame.req(t) == Some{(body, rest)} : Answer}) ->
    {Http.sv.frame.go(ys, max, cap, t) == Http.sv.frame.extend(ys, Some{(body, rest)}) : Answer}:
  match t:
    case Http.TurnReq{req, r, v11}:
      done_stays(Nil{}, ys, max, cap, req, r, v11, body, rest, e)
    case Http.TurnMore{sv, c}:
      Head.absurd({Http.sv.frame.go(ys, max, cap, Http.TurnMore{sv, c}) == Http.sv.frame.extend(ys, Some{(body, rest)}) : Answer}, none(body, rest, e))
    case Http.TurnFail{s}:
      Head.absurd({Http.sv.frame.go(ys, max, cap, Http.TurnFail{s}) == Http.sv.frame.extend(ys, Some{(body, rest)}) : Answer}, none(body, rest, e))
    case Http.TurnClose{}:
      Head.absurd({Http.sv.frame.go(ys, max, cap, Http.TurnClose{}) == Http.sv.frame.extend(ys, Some{(body, rest)}) : Answer}, none(body, rest, e))
    case Http.TurnInputFailed{op, c, m}:
      Head.absurd({Http.sv.frame.go(ys, max, cap, Http.TurnInputFailed{op, c, m}) == Http.sv.frame.extend(ys, Some{(body, rest)}) : Answer}, none(body, rest, e))

def stable(+xs: Pieces, +ys: Pieces, +max: Nat, +cap: U32, t: Http.Turn, +body: String, +rest: String,
    e: {Http.sv.frame.go(xs, max, cap, t) == Some{(body, rest)} : Answer}) ->
    {Http.sv.frame.go(List.append(&2, String, xs, ys), max, cap, t) == Http.sv.frame.extend(ys, Some{(body, rest)}) : Answer}:
  match xs:
    case Nil{}:
      stable.empty(ys, max, cap, t, body, rest, e)
    case Con{h, tail}:
      match t:
        case Http.TurnReq{req, r, v11}:
          done_stays(Con{h, tail}, ys, max, cap, req, r, v11, body, rest, e)
        case Http.TurnMore{sv, c}:
          stable(tail, ys, max, cap, Http.sv.step(False{}, max, cap, sv, Bytes.from_string(h)), body, rest, e)
        case Http.TurnFail{s}:
          Head.absurd({None{} == Http.sv.frame.extend(ys, Some{(body, rest)}) : Answer}, none(body, rest, e))
        case Http.TurnClose{}:
          Head.absurd({None{} == Http.sv.frame.extend(ys, Some{(body, rest)}) : Answer}, none(body, rest, e))
        case Http.TurnInputFailed{op, c, m}:
          Head.absurd({None{} == Http.sv.frame.extend(ys, Some{(body, rest)}) : Answer}, none(body, rest, e))

def tail_remainder(+xs: Pieces, +ys: Pieces, +max: Nat, +cap: U32, +body: String, +rest: String,
    e: {Http.serve.frame.with(xs, max, cap) == Some{(body, rest)} : Answer}) ->
    {Http.serve.frame.with(List.append(&2, String, xs, ys), max, cap) ==
      Some{(body, rest ++ Http.sv.frame.unread(ys))} : Answer}:
  Equal.trans(Answer, Http.serve.frame.with(List.append(&2, String, xs, ys), max, cap),
    Http.sv.frame.extend(ys, Some{(body, rest)}), Some{(body, rest ++ Http.sv.frame.unread(ys))},
    stable(xs, ys, max, cap, Http.TurnMore{Http.sv.none(), False{}}, body, rest, e), extend_some(ys, body, rest))

def ignore_continue(+xs: Pieces(), +max: Nat, +cap: U32, -sv: Http.Sv, want: Bool, had: Bool) ->
    {Http.sv.frame.go(xs, max, cap, Http.TurnMore{sv, want}) == Http.sv.frame.go(xs, max, cap, Http.TurnMore{sv, had}) : Answer()}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

def cont(+xs: Pieces(), +max: Nat, +cap: U32, want: Bool, t: Http.Turn) ->
    {Http.sv.frame.go(xs, max, cap, Http.sv.cont(want, t)) == Http.sv.frame.go(xs, max, cap, t) : Answer()}:
  match t:
    case Http.TurnMore{sv, had}:
      ignore_continue(xs, max, cap, sv, want, had)
    case Http.TurnReq{req, rest, v11}:
      {==}
    case Http.TurnClose{}:
      {==}
    case Http.TurnFail{status}:
      {==}
    case Http.TurnInputFailed{op, code, message}:
      {==}
