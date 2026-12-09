import Base
import ./pure.bend as Http
import ./fixed-body-proof.bend as Fixed
import ./fixed-feed-proof.bend as Feed
import ./fixed-server-proof.bend as Server
import ./chunk-server-next-proof.bend as Wire
import ./chunk-size-proof.bend as Size
import ./chunk-view-proof.bend as View
import ./chunk-parts-proof.bend as Parts
import ./chunk-response-proof.bend as Frame
import ./packed-input-proof.bend as Input
import ./body-concat-proof.bend as Body
import ./close-driver-proof.bend as Close
import ./serve-body-driver-proof.bend as Read
import ./serve-proof.bend as Serve
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def result(+closed: Bool, res: Http.Res, o: Maybe<&2, Fixed.Fixed>) -> Http.Frame:
  match o:
    case Some{Fixed.Full{rev, rest}}:
      Http.rt.frame(Http.rv.whole(res, Bytes.from_string(String.reverse(rev)), None{}))
    case Some{Fixed.Left{n, rev}}:
      Frame.pending(closed)
    case None{}:
      Http.FrameBad{}

def Observe(+reads: Serve.Pieces(), +closed: Bool, +head: Bool, r: Http.Rt) -> Http.Frame:
  Http.rt.frame(Http.rv.go(reads, closed, head, r))

def Ready(+reads: Serve.Pieces(), +closed: Bool, +head: Bool, -res: Http.Res, -bf: Http.Bf) -> Data:
  {Observe(reads, closed, head, Http.rv.fed(res, bf)) == result(closed, res, Server.resume(Wire.wire(reads), Feed.observe(bf))) : Http.Frame}

def Claim(+reads: Serve.Pieces(), +closed: Bool, +head: Bool, -res: Http.Res, +left: U32, -ps: List<&1, Bytes.Bytes>) -> Data:
  {Observe(reads, closed, head, Http.RtMore{Http.RvBody{res, Http.RbLen{left}, ps}}) ==
    result(closed, res, Some{Fixed.feed(Wire.wire(reads), U32.to_nat(left), View.body_rev(ps))}) : Http.Frame}

def Induction(+reads: Serve.Pieces(), +closed: Bool, +head: Bool, +limit: Nat) -> Type:
  @r:Http.Res -> @left:U32 -> @ps:Body.Pieces() -> MNat.lt(0n, U32.to_nat(left)) -> Parts.Facts(ps) ->
    Size.Budget(String.length(Close.flatten(reads)), String.length(View.body_rev(Body.buffers(ps))), limit) ->
    Claim(reads, closed, head, r, left, Body.buffers(ps))

def keep(+reads: Serve.Pieces(), +closed: Bool, +head: Bool, res: Http.Res, +left: U32, -ps: List<&1, Bytes.Bytes>,
    +limit: Nat, w: Parts.Parts(ps), pos: MNat.lt(0n, U32.to_nat(left)),
    budget: Size.Budget(String.length(Close.flatten(reads)), String.length(View.body_rev(ps)), limit),
    ih: Induction(reads, closed, head, limit)) -> Claim(reads, closed, head, res, left, ps):
  (+ys, (+eq, fs)) = w
  %eq : Claim(reads, closed, head, res, left, _)
  ih(res, left, ys, pos, fs,
    (%Equal.sym(List<&1, Bytes.Bytes>, Body.buffers(ys), ps, eq) :
      Size.Budget(String.length(Close.flatten(reads)), String.length(View.body_rev(_)), limit); budget))

def LengthStep(rb: Http.Rb) -> Data:
  match rb:
    case Http.RbLen{left}:
      Unit
    case Http.RbDone{}:
      Unit
    case _:
      Empty

def LengthOutput(bf: Http.Bf) -> Data:
  Http.Bf{rb, ps, rest} = bf
  LengthStep(rb)

def cut_step(-ps: List<&1, Bytes.Bytes>, +n: U32, +left: U32, p: Bytes.Bytes & Bytes.Bytes) ->
    LengthOutput(Http.rb.len.cut(ps, n, left, p)):
  (src, taken) = p
  Unit{}

def allowed(short: Bool, +n: U32, +left: U32, -ps: List<&1, Bytes.Bytes>, p: Bytes.Bytes) ->
    LengthOutput(Http.rb.len.have(short, left, ps, n, p)):
  match short:
    case True{}:
      Unit{}
    case False{}:
      cut_step(ps, n, left, Bytes.slice(p, 0, left))


def project(rb: Http.Rb, +reads: Serve.Pieces(), +closed: Bool, +head: Bool, res: Http.Res, ps: List<&1, Bytes.Bytes>,
    rest: Bytes.Bytes, +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)),
    out: Server.Output(Http.Bf{rb, ps, rest}), budget: Size.Budget(String.length(Close.flatten(reads)), Server.used(Feed.observe(Http.Bf{rb, ps, rest})), limit),
    ok: LengthStep(rb), ih: Induction(reads, closed, head, limit)) -> Ready(reads, closed, head, res, Http.Bf{rb, ps, rest}):
  match rb:
    case Http.RbLen{left}:
      (pos, w) = out
      keep(reads, closed, head, res, left, ps, limit, w, pos, budget, ih)
    case Http.RbDone{}:
      (u, w) = out
      Frame.done(reads, closed, head, res, rest, ps, limit, fits, w,
        Size.used_bound(String.length(Close.flatten(reads)), String.length(View.body_rev(ps)), limit, budget))
    case Http.RbBad{}:
      Empty.absurd(Ready(reads, closed, head, res, Http.Bf{Http.RbBad{}, ps, rest}), ok)
    case Http.RbClose{}:
      Empty.absurd(Ready(reads, closed, head, res, Http.Bf{Http.RbClose{}, ps, rest}), ok)
    case Http.RbChunk{st}:
      Empty.absurd(Ready(reads, closed, head, res, Http.Bf{Http.RbChunk{st}, ps, rest}), ok)


def projected(+reads: Serve.Pieces(), +closed: Bool, +head: Bool, res: Http.Res, bf: Http.Bf, +limit: Nat,
    fits: MNat.le(limit, Lemmas.pow2(32n)), out: Server.Output(bf),
    budget: Size.Budget(String.length(Close.flatten(reads)), Server.used(Feed.observe(bf)), limit),
    ok: LengthOutput(bf), ih: Induction(reads, closed, head, limit)) -> Ready(reads, closed, head, res, bf):
  Http.Bf{rb, ps, rest} = bf
  project(rb, reads, closed, head, res, ps, rest, limit, fits, out, budget, ok, ih)

def combine(+s: String, +reads: Serve.Pieces(), +closed: Bool, +head: Bool, -res: Http.Res, +left: U32,
    -ps: List<&1, Bytes.Bytes>, -bf: Http.Bf,
    out: {Feed.observe(bf) == Some{Fixed.feed(Packed.mask(s), U32.to_nat(left), View.body_rev(ps))} : Maybe<&2, Fixed.Fixed>},
    step: {Http.rb.feed(Http.RbLen{left}, ps, Bytes.from_string(s)) == bf : Http.Bf},
    ready: Ready(reads, closed, head, res, bf)) -> Claim(Con{s, reads}, closed, head, res, left, ps):
  %Equal.sym(Http.Bf, Http.rb.feed(Http.RbLen{left}, ps, Bytes.from_string(s)), bf, step) :
    {Observe(reads, closed, head, Http.rv.fed(res, _)) ==
      result(closed, res, Some{Fixed.feed(Wire.wire(Con{s, reads}), U32.to_nat(left), View.body_rev(ps))}) : Http.Frame}
  %Equal.sym(Fixed.Fixed, Fixed.feed(Wire.wire(Con{s, reads}), U32.to_nat(left), View.body_rev(ps)),
      Fixed.extend(Wire.wire(reads), Fixed.feed(Packed.mask(s), U32.to_nat(left), View.body_rev(ps))), Server.split(s, reads, U32.to_nat(left), View.body_rev(ps))) :
    {Observe(reads, closed, head, Http.rv.fed(res, bf)) == result(closed, res, Some{_}) : Http.Frame}
  %out : {Observe(reads, closed, head, Http.rv.fed(res, bf)) == result(closed, res, Server.resume(Wire.wire(reads), _)) : Http.Frame}
  ready

def cons(+s: String, +reads: Serve.Pieces(), +closed: Bool, +head: Bool, res: Http.Res, +left: U32,
    +ps: Body.Pieces(), +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), fs: Parts.Facts(ps),
    +budget: Size.Budget(String.length(Close.flatten(Con{s, reads})), String.length(View.body_rev(Body.buffers(ps))), limit),
    ih: Induction(reads, closed, head, limit)) -> Claim(Con{s, reads}, closed, head, res, left, Body.buffers(ps)):
  +n = Local.count(s, 0)
  +t = Packed.from_string(s)
  -parts = Body.buffers(ps)
  +acc = View.body_rev(Body.buffers(ps))
  +w = String.length(Close.flatten(Con{s, reads}))
  +size = Input.prefix_bound(s, Close.flatten(reads), limit, Size.wire_bound(w, String.length(acc), limit, budget))
  +c = Input.from_canonical(s, limit, size, fits)
  +b = Input.from_bounded(s, limit, size, fits)
  -bf = Http.rb.feed(Http.RbLen{left}, parts, Input.pack(s))
  +e = Server.fitted(s, left, parts, limit, size, fits, c, b)
  combine(s, reads, closed, head, res, left, parts, bf, e,
    Equal.cong(Bytes.Bytes, Http.Bf, p => Http.rb.feed(Http.RbLen{left}, parts, p), Bytes.from_string(s), Input.pack(s), Input.from_pack(s)),
    projected(reads, closed, head, res, Http.rb.feed(Http.RbLen{left}, Body.buffers(ps), Input.pack(s)), limit, fits,
      Server.output_if(U32.is_lt(n, left), n, t, left, ps, limit, c, b, fits, fs, {==}),
      (%Equal.sym(Maybe<&2, Fixed.Fixed>, Feed.observe(bf), Some{Fixed.feed(Packed.mask(s), U32.to_nat(left), acc)}, e) :
        Size.Budget(String.length(Close.flatten(reads)), Server.used(_), limit); Server.budget_after(s, reads, U32.to_nat(left), acc, limit, budget)),
      allowed(U32.is_lt(n, left), n, left, parts, Input.pack(s)), ih))

def at_eof(closed: Bool, +head: Bool, -res: Http.Res, +left: U32, -ps: List<&1, Bytes.Bytes>) ->
    {Observe(Nil{}, closed, head, Http.RtMore{Http.RvBody{res, Http.RbLen{left}, ps}}) == Frame.pending(closed) : Http.Frame}:
  match closed:
    case True{}:
      {==}
    case False{}:
      {==}

def eof(n: Nat, +closed: Bool, -res: Http.Res, -rev: String, pos: MNat.lt(0n, n)) ->
    {Frame.pending(closed) == result(closed, res, Some{Fixed.feed("", n, rev)}) : Http.Frame}:
  match n:
    case 0n:
      Empty.absurd({Frame.pending(closed) == result(closed, res, Some{Fixed.feed("", 0n, rev)}) : Http.Frame}, MNat.lt_irrefl(0n)(pos))
    case 1n+k:
      {==}

def run(+reads: Serve.Pieces(), +closed: Bool, +head: Bool, +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), res: Http.Res,
    +left: U32, +ps: Body.Pieces(), pos: MNat.lt(0n, U32.to_nat(left)), fs: Parts.Facts(ps),
    budget: Size.Budget(String.length(Close.flatten(reads)), String.length(View.body_rev(Body.buffers(ps))), limit)) ->
    Claim(reads, closed, head, res, left, Body.buffers(ps)):
  match reads:
    case Nil{}:
      Equal.trans(Http.Frame, Observe(Nil{}, closed, head, Http.RtMore{Http.RvBody{res, Http.RbLen{left}, Body.buffers(ps)}}), Frame.pending(closed),
        result(closed, res, Some{Fixed.feed("", U32.to_nat(left), View.body_rev(Body.buffers(ps)))}),
        at_eof(closed, head, res, left, Body.buffers(ps)), eof(U32.to_nat(left), closed, res, View.body_rev(Body.buffers(ps)), pos))
    case Con{+s, +tail}:
      cons(s, tail, closed, head, res, left, ps, limit, fits, fs, budget,
        r => l => p => positive => facts => b => run(tail, closed, head, limit, fits, r, l, p, positive, facts, b))

def start(+s: String, +reads: Serve.Pieces(), +closed: Bool, +head: Bool, res: Http.Res, +left: U32, +limit: Nat,
    +fits: MNat.le(limit, Lemmas.pow2(32n)), bound: Input.TextBound(Read.Join(s, reads), limit)) ->
    {Observe(reads, closed, head, Http.rv.body(None{}, res, Http.RbLen{left}, Bytes.from_string(s))) ==
      result(closed, res, Some{Fixed.feed(Wire.wire(Con{s, reads}), U32.to_nat(left), "")}) : Http.Frame}:
  cons(s, reads, closed, head, res, left, Nil{}, limit, fits, (Unit{}, {==}), Read.zero_budget(Read.Join(s, reads), limit, bound),
    r => l => p => pos => fs => b => run(reads, closed, head, limit, fits, r, l, p, pos, fs, b))

def collapse(+reads: Serve.Pieces(), +s: String, +closed: Bool, +head: Bool, +status: U32, +headers: Read.Fields(),
    +left: U32, +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), +bound: Input.TextBound(Read.Join(s, reads), limit)) ->
    {Observe(reads, closed, head, Http.rv.body(None{}, Http.Res{status, headers, Bytes.new(0)}, Http.RbLen{left}, Bytes.from_string(s))) ==
      Observe(Nil{}, closed, head, Http.rv.body(None{}, Http.Res{status, headers, Bytes.new(0)}, Http.RbLen{left}, Bytes.from_string(Read.Join(s, reads)))) : Http.Frame}:
  +wire = Read.Join(s, reads)
  -res : Http.Res = Http.Res{status, headers, Bytes.new(0)}
  -a = Observe(reads, closed, head, Http.rv.body(None{}, res, Http.RbLen{left}, Bytes.from_string(s)))
  -b = Observe(Nil{}, closed, head, Http.rv.body(None{}, res, Http.RbLen{left}, Bytes.from_string(wire)))
  -c = result(closed, res, Some{Fixed.feed(Packed.mask(wire), U32.to_nat(left), "")})
  Equal.trans(Http.Frame, a, c, b,
    start(s, reads, closed, head, Http.Res{status, headers, Bytes.new(0)}, left, limit, fits, bound),
    Equal.sym(Http.Frame, b, c,
      (%Read.wire_one(wire) : {b == result(closed, res, Some{Fixed.feed(_, U32.to_nat(left), "")}) : Http.Frame}
        start(wire, Nil{}, closed, head, Http.Res{status, headers, Bytes.new(0)}, left, limit, fits, Read.one_bound(wire, limit, bound)))))
