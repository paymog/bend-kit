import Base
import ./pure.bend as Http
import ./chunk-body-proof.bend as PartsBody
import ./chunk-parts-proof.bend as Parts
import ./chunk-view-proof.bend as View
import ./body-concat-proof.bend as Body
import ./packed-input-proof.bend as Input
import ./response-proof.bend as Response
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def pending(closed: Bool) -> Http.Frame:
  match closed:
    case True{}:
      Http.FrameBad{}
    case False{}:
      Http.FrameMore{}

def result(closed: Bool, res: Http.Res, out: Http.Dco) -> Http.Frame:
  Http.Dco{st, acc, rest} = out
  match st:
    case Http.DcDone{}:
      Http.rt.frame(Http.rv.whole(res, Bytes.from_string(String.reverse(acc)), None{}))
    case Http.DcBad{}:
      Http.FrameBad{}
    case live:
      pending(closed)

def eof(closed: Bool, +head: Bool, -res: Http.Res, -ps: List<&1, Bytes.Bytes>, +st: Http.Dc) ->
    {Http.rt.frame(Http.rv.end(closed, head, Http.RtMore{Http.RvBody{res, Http.RbChunk{st}, ps}})) == pending(closed) : Http.Frame}:
  match closed:
    case True{}:
      {==}
    case False{}:
      {==}

def packed_bound(+xs: Body.Pieces(), +limit: Nat, exact: PartsBody.Exact(xs),
    bound: Input.TextBound(View.body_rev(Body.buffers(xs)), limit)) -> PartsBody.Bounded(xs, limit):
  %exact : MNat.lt(Nat.add(_, 3n), limit)
  bound

def body(+xs: Body.Pieces(), +limit: Nat, fs: Parts.Facts(xs), bound: Input.TextBound(View.body_rev(Body.buffers(xs)), limit),
    fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Http.rb.body(Body.buffers(xs)) == Bytes.from_string(String.reverse(View.body_rev(Body.buffers(xs)))) : Bytes.Bytes}:
  (canon, lengths) = fs
  Body.body_repack(xs, limit, PartsBody.reverse_canonical(xs, canon),
    PartsBody.reverse_bound(xs, limit, packed_bound(xs, limit, lengths, bound)), fits)

def done_body(+reads: List<&2, String>, +closed: Bool, +head: Bool, res: Http.Res, -rest: Bytes.Bytes, +xs: Body.Pieces(), proof: {
    Http.rb.body(Body.buffers(xs)) == Bytes.from_string(String.reverse(View.body_rev(Body.buffers(xs)))) : Bytes.Bytes}) ->
    {Http.rt.frame(Http.rv.go(reads, closed, head, Http.rv.fed(res, Http.rb.chunk(Http.Ck{Http.DcDone{}, Body.buffers(xs), rest})))) ==
      result(closed, res, View.view(Http.Ck{Http.DcDone{}, Body.buffers(xs), rest})) : Http.Frame}:
  Http.Res{status, headers, old} = res
  -packed = Bytes.from_string(String.reverse(View.body_rev(Body.buffers(xs))))
  %Equal.sym(Bytes.Bytes, Http.rb.body(Body.buffers(xs)), packed, proof) :
    {Http.rt.frame(Http.rv.go(reads, closed, head, Http.RtDone{Http.Res{status, headers, _}, Some{rest}})) ==
      Http.FrameDone{Http.Res{status, headers, packed}} : Http.Frame}
  %Equal.sym(Http.Rt, Http.rv.go(reads, closed, head, Http.RtDone{Http.Res{status, headers, packed}, Some{rest}}),
      Http.RtDone{Http.Res{status, headers, packed}, Some{rest}}, Response.done(reads, closed, head, Http.Res{status, headers, packed}, Some{rest})) :
    {Http.rt.frame(_) == Http.FrameDone{Http.Res{status, headers, packed}} : Http.Frame}
  {==}

def Done(+reads: List<&2, String>, +closed: Bool, +head: Bool, -res: Http.Res, -rest: Bytes.Bytes,
    -ps: List<&1, Bytes.Bytes>) -> Type:
  {Http.rt.frame(Http.rv.go(reads, closed, head, Http.rv.fed(res, Http.rb.chunk(Http.Ck{Http.DcDone{}, ps, rest})))) ==
    result(closed, res, View.view(Http.Ck{Http.DcDone{}, ps, rest})) : Http.Frame}

def move_bound(-ps: List<&1, Bytes.Bytes>, -qs: List<&1, Bytes.Bytes>, +limit: Nat,
    eq: {ps == qs : List<&1, Bytes.Bytes>}, bound: Input.TextBound(View.body_rev(qs), limit)) ->
    Input.TextBound(View.body_rev(ps), limit):
  %Equal.sym(List<&1, Bytes.Bytes>, ps, qs, eq) : Input.TextBound(View.body_rev(_), limit)
  bound

def done_facts(+reads: List<&2, String>, +closed: Bool, +head: Bool, res: Http.Res, -rest: Bytes.Bytes, -ps: List<&1, Bytes.Bytes>, +xs: Body.Pieces(), +limit: Nat,
    fits: MNat.le(limit, Lemmas.pow2(32n)), facts: {Body.buffers(xs) == ps : List<&1, Bytes.Bytes>} & Parts.Facts(xs),
    bound: Input.TextBound(View.body_rev(ps), limit)) -> Done(reads, closed, head, res, rest, ps):
  (+eq, fs) = facts
  %eq : Done(reads, closed, head, res, rest, _)
  done_body(reads, closed, head, res, rest, xs, body(xs, limit, fs, move_bound(Body.buffers(xs), ps, limit, eq, bound), fits))

def done(+reads: List<&2, String>, +closed: Bool, +head: Bool, res: Http.Res, -rest: Bytes.Bytes, -ps: List<&1, Bytes.Bytes>, +limit: Nat,
    fits: MNat.le(limit, Lemmas.pow2(32n)), parts: Parts.Parts(ps), bound: Input.TextBound(View.body_rev(ps), limit)) ->
    Done(reads, closed, head, res, rest, ps):
  (+xs, facts) = parts
  done_facts(reads, closed, head, res, rest, ps, xs, limit, fits, facts, bound)
