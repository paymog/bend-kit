import Base
import ./pure.bend as Http
import ./body-concat-proof.bend as Body
import ./chunk-body-proof.bend as PartsBody
import ./chunk-response-proof.bend as Frame
import ./chunk-cap-proof.bend as Cap
import ./chunk-parts-proof.bend as Parts
import ./chunk-size-proof.bend as Size
import ./chunk-view-proof.bend as View
import ./close-driver-proof.bend as Close
import ./packed-input-proof.bend as Input
import ./serve-proof.bend as Serve
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def oversize(+max: Nat, +cap: Nat, +out: Http.Dco) -> Bool:
  Cap.big(max, cap, Size.size(out))

def picked(reject: Bool, acc: String, rest: String) -> Serve.Answer():
  match reject:
    case True{}:
      None{}
    case False{}:
      Some{(String.reverse(acc), rest)}

def result(+max: Nat, +cap: Nat, o: Http.Dco) -> Serve.Answer():
  Http.Dco{st, +acc, rest} = o
  match st:
    case Http.DcDone{}:
      picked(Cap.big(max, cap, String.length(acc)), acc, rest)
    case live_or_bad:
      None{}

def reject(+max: Nat, +cap: Nat, +o: Http.Dco, huge: {oversize(max, cap, o) == True{} : Bool}) ->
    {result(max, cap, o) == None{} : Serve.Answer()}:
  Http.Dco{st, acc, rest} = o
  match st:
    case Http.DcDone{}:
      %Equal.sym(Bool, Cap.big(max, cap, String.length(acc)), True{}, huge) : {picked(_, acc, rest) == None{} : Serve.Answer()}
      {==}
    case Http.DcBad{}:
      {==}
    case Http.DcSize{a, b}:
      {==}
    case Http.DcExt{a}:
      {==}
    case Http.DcSizeLf{a}:
      {==}
    case Http.DcData{k}:
      {==}
    case Http.DcDataCr{}:
      {==}
    case Http.DcDataLf{}:
      {==}
    case Http.DcTr{j}:
      {==}

def octets(+s: String, +tail: String) -> {Http.sv.frame.octets(s, tail) == Packed.mask(s) ++ tail : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{c}, t}:
      Equal.cong(String, String, x => SCon{Chr{Bytes.b8(c)}, x}, Http.sv.frame.octets(t, tail), Packed.mask(t) ++ tail, octets(t, tail))

def unread(+xs: Serve.Pieces()) -> {Http.sv.frame.unread(xs) == Packed.mask(Close.flatten(xs)) : String}:
  match xs:
    case Nil{}:
      {==}
    case Con{+s, +tail}:
      %Equal.sym(String, Packed.mask(Close.flatten(xs)), Packed.mask(s) ++ Packed.mask(Close.flatten(tail)),
          Model.mask_append(s, Close.flatten(tail))) : {Http.sv.frame.octets(s, Http.sv.frame.unread(tail)) == _ : String}
      %Equal.sym(String, Http.sv.frame.unread(tail), Packed.mask(Close.flatten(tail)), unread(tail)) :
        {Http.sv.frame.octets(s, _) == Packed.mask(s) ++ Packed.mask(Close.flatten(tail)) : String}
      octets(s, Packed.mask(Close.flatten(tail)))

def fail(+xs: Serve.Pieces(), +max: Nat, +headers: U32, status: U32) ->
    {Http.sv.frame.go(xs, max, headers, Http.TurnFail{status}) == None{} : Serve.Answer()}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

def request(+xs: Serve.Pieces(), +max: Nat, +headers: U32, -req: Http.Req, -rest: Bytes.Bytes, +v11: Bool) ->
    {Http.sv.frame.go(xs, max, headers, Http.TurnReq{req, rest, v11}) ==
      Http.sv.frame.extend(xs, Http.sv.frame.req(Http.TurnReq{req, rest, v11})) : Serve.Answer()}:
  Serve.done(xs, max, headers, req, rest, v11)

def done_text(+xs: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, rest: Bytes.Bytes, +v11: Bool,
    +ps: Body.Pieces(), +body: String, eq: {Bytes.to_string(Http.rb.body(Body.buffers(ps))) == body : String}) ->
    {Http.sv.frame.go(xs, max, headers, Http.sv.body(req, v11, Body.buffers(ps), rest)) ==
      Some{(body, Bytes.to_string(rest) ++ Packed.mask(Close.flatten(xs)))} : Serve.Answer()}:
  Http.Req{method, path, fields, old} = req
  -full : Http.Req = Http.Req{method, path, fields, Http.rb.body(Body.buffers(ps))}
  +tail = Bytes.to_string(rest)
  %Equal.sym(Serve.Answer(), Http.sv.frame.go(xs, max, headers, Http.TurnReq{full, rest, v11}),
      Http.sv.frame.extend(xs, Http.sv.frame.req(Http.TurnReq{full, rest, v11})), request(xs, max, headers, full, rest, v11)) :
    {_ == Some{(body, tail ++ Packed.mask(Close.flatten(xs)))} : Serve.Answer()}
  %Equal.sym(String, Bytes.to_string(Http.rb.body(Body.buffers(ps))), body, eq) :
    {Http.sv.frame.extend(xs, Some{(_, tail)}) == Some{(body, tail ++ Packed.mask(Close.flatten(xs)))} : Serve.Answer()}
  %unread(xs) : {Http.sv.frame.extend(xs, Some{(body, tail)}) == Some{(body, tail ++ _)} : Serve.Answer()}
  Serve.extend_some(xs, body, tail)

def done(+xs: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, rest: Bytes.Bytes, +v11: Bool,
    +ps: Body.Pieces(), +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)), fs: Parts.Facts(ps),
    bound: Input.TextBound(View.body_rev(Body.buffers(ps)), limit)) ->
    {Http.sv.frame.go(xs, max, headers, Http.sv.body(req, v11, Body.buffers(ps), rest)) ==
      Some{(String.reverse(View.body_rev(Body.buffers(ps))), Bytes.to_string(rest) ++ Packed.mask(Close.flatten(xs)))} : Serve.Answer()}:
  (canon, lengths) = fs
  done_text(xs, max, headers, req, rest, v11, ps, String.reverse(View.body_rev(Body.buffers(ps))),
    Body.body_text(ps, limit, PartsBody.reverse_canonical(ps, canon), PartsBody.reverse_bound(ps, limit,
      Frame.packed_bound(ps, limit, lengths, bound)), fits))
