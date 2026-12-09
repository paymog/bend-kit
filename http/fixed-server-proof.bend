import Base
import ./pure.bend as Http
import ./body-concat-proof.bend as Body
import ./chunk-server-proof.bend as Server
import ./chunk-server-next-proof.bend as Wire
import ./chunk-parts-proof.bend as Parts
import ./chunk-size-proof.bend as Size
import ./chunk-view-proof.bend as View
import ./close-driver-proof.bend as Close
import ./fixed-body-proof.bend as Fixed
import ./fixed-feed-proof.bend as Feed
import ./head-resume-proof.bend as Head
import ./packed-chunk-proof.bend as Bulk
import ./packed-input-proof.bend as Input
import ./serve-proof.bend as Serve
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/canonical-model.bend as Model
import ../bytes/hub-proof.bend as Hub
import ../bytes/slice-proof.bend as Slice
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../bytes/search-proof.bend as Search
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def result(o: Maybe<&2, Fixed.Fixed>) -> Serve.Answer():
  match o:
    case Some{Fixed.Full{rev, rest}}:
      Some{(String.reverse(rev), rest)}
    case _:
      None{}

def resume(+tail: String, o: Maybe<&2, Fixed.Fixed>) -> Maybe<&2, Fixed.Fixed>:
  match o:
    case Some{d}:
      Some{Fixed.extend(tail, d)}
    case None{}:
      None{}

def used(o: Maybe<&2, Fixed.Fixed>) -> Nat:
  match o:
    case Some{d}:
      Fixed.size(d)
    case None{}:
      0n

def Ready(+reads: Serve.Pieces(), +max: Nat, +headers: U32, -req: Http.Req, +v11: Bool, -bf: Http.Bf) -> Type:
  {Http.sv.frame.go(reads, max, headers, Feed.server(req, v11, bf)) == result(resume(Wire.wire(reads), Feed.observe(bf))) : Serve.Answer()}

def Claim(+reads: Serve.Pieces(), +max: Nat, +headers: U32, -req: Http.Req, +v11: Bool, +left: U32, -ps: List<&1, Bytes.Bytes>) -> Type:
  {Http.sv.frame.go(reads, max, headers, Http.TurnMore{Http.SvLen{req, v11, left, ps}, False{}}) ==
    result(Some{Fixed.feed(Wire.wire(reads), U32.to_nat(left), View.body_rev(ps))}) : Serve.Answer()}

def Induction(+reads: Serve.Pieces(), +max: Nat, +headers: U32, +v11: Bool, +limit: Nat) -> Type:
  @req:Http.Req -> @left:U32 -> @ps:Body.Pieces() -> MNat.lt(0n, U32.to_nat(left)) -> Parts.Facts(ps) ->
    Size.Budget(String.length(Close.flatten(reads)), String.length(View.body_rev(Body.buffers(ps))), limit) ->
    Claim(reads, max, headers, req, v11, left, Body.buffers(ps))

def Positive(rb: Http.Rb) -> Type:
  match rb:
    case Http.RbLen{left}:
      MNat.lt(0n, U32.to_nat(left))
    case _:
      Unit

def Output(bf: Http.Bf) -> Type:
  Http.Bf{rb, ps, rest} = bf
  Positive(rb) & Parts.Parts(ps)

def sub_positive(+n: Nat, +k: Nat, lt: MNat.lt(n, k)) -> MNat.lt(0n, Nat.sub(k, n)):
  match n k:
    case 0n 1n+j:
      {==}
    case 1n+i 1n+j:
      sub_positive(i, j, lt)
    case _ 0n:
      Empty.absurd(MNat.lt(0n, Nat.sub(0n, n)), MNat.lt_zero(n)(lt))

def short_positive(+n: U32, +left: U32, +lt: MNat.lt(U32.to_nat(n), U32.to_nat(left))) -> MNat.lt(0n, U32.to_nat(U32.sub(left, n))):
  +e = Lemmas.u32_sub_nat(left, n, MNat.le_of_lt(U32.to_nat(n), U32.to_nat(left), lt))
  %Equal.sym(Nat, U32.to_nat(U32.sub(left, n)), Nat.sub(U32.to_nat(left), U32.to_nat(n)), e) : MNat.lt(0n, _)
  sub_positive(U32.to_nat(n), U32.to_nat(left), lt)

def short_output(+n: U32, +t: Tree.Tree<U32>, +left: U32, +ps: Body.Pieces(), +limit: Nat, canon: Head.Canon(n, t),
    size: Head.Bounded(n, limit), fits: MNat.le(limit, Lemmas.pow2(32n)), fs: Parts.Facts(ps),
    +lt: MNat.lt(U32.to_nat(n), U32.to_nat(left))) ->
    Output(Http.rb.len.have(True{}, left, Body.buffers(ps), n, Head.Buf(n, t))):
  (short_positive(n, left, lt), Parts.add(n, t, Body.buffers(ps), limit, canon, size, fits, (ps, ({==}, fs))))

def full_output(+n: U32, +t: Tree.Tree<U32>, +left: U32, +ps: Body.Pieces(), +limit: Nat, +canon: Head.Canon(n, t),
    +size: Head.Bounded(n, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)), fs: Parts.Facts(ps)) ->
    Output(Http.rb.len.have(False{}, left, Body.buffers(ps), n, Head.Buf(n, t))):
  -p = Head.Buf(n, t)
  -taken = Bulk.slice(n, t, 0, left)
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(p, 0, left), (p, taken), Hub.slice_bridge(n, t, 0, left)) :
    Output(Http.rb.len.cut(Body.buffers(ps), n, left, _))
  (Unit{}, Parts.add(Slice.slice_count(0, left, n), Slice.slice_tree(0, left, n, t), Body.buffers(ps), limit,
    Slice.slice_canonical.tree(n, t, 0, left, canon, limit, size, fits), Parts.slice_bound(n, 0, left, limit, size), fits, (ps, ({==}, fs))))

def output_if(short: Bool, +n: U32, +t: Tree.Tree<U32>, +left: U32, +ps: Body.Pieces(), +limit: Nat, canon: Head.Canon(n, t),
    size: Head.Bounded(n, limit), fits: MNat.le(limit, Lemmas.pow2(32n)), fs: Parts.Facts(ps), bit: {U32.is_lt(n, left) == short : Bool}) ->
    Output(Http.rb.len.have(short, left, Body.buffers(ps), n, Head.Buf(n, t))):
  match short:
    case True{}:
      short_output(n, t, left, ps, limit, canon, size, fits, fs, (%Lemmas.u32_is_lt_nat(n, left) : {_ == True{} : Bool}; bit))
    case False{}:
      full_output(n, t, left, ps, limit, canon, size, fits, fs)

def keep(+reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, +left: U32, -ps: List<&1, Bytes.Bytes>,
    +limit: Nat, w: Parts.Parts(ps), pos: MNat.lt(0n, U32.to_nat(left)),
    budget: Size.Budget(String.length(Close.flatten(reads)), String.length(View.body_rev(ps)), limit),
    ih: Induction(reads, max, headers, v11, limit)) -> Claim(reads, max, headers, req, v11, left, ps):
  (+ys, (+eq, fs)) = w
  %eq : Claim(reads, max, headers, req, v11, left, _)
  ih(req, left, ys, pos, fs,
    (%Equal.sym(List<&1, Bytes.Bytes>, Body.buffers(ys), ps, eq) :
      Size.Budget(String.length(Close.flatten(reads)), String.length(View.body_rev(_)), limit); budget))

def complete_parts(+reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, +ys: Body.Pieces(), rest: Bytes.Bytes,
    +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)), fs: Parts.Facts(ys),
    bound: Input.TextBound(View.body_rev(Body.buffers(ys)), limit)) ->
    Ready(reads, max, headers, req, v11, Http.Bf{Http.RbDone{}, Body.buffers(ys), rest}):
  Server.done(reads, max, headers, req, rest, v11, ys, limit, fits, fs, bound)

def complete(+reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, -ps: List<&1, Bytes.Bytes>, rest: Bytes.Bytes,
    +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)), w: Parts.Parts(ps),
    budget: Size.Budget(String.length(Close.flatten(reads)), String.length(View.body_rev(ps)), limit)) ->
    Ready(reads, max, headers, req, v11, Http.Bf{Http.RbDone{}, ps, rest}):
  (+ys, (+eq, fs)) = w
  %eq : Ready(reads, max, headers, req, v11, Http.Bf{Http.RbDone{}, _, rest})
  +s = String.length(View.body_rev(Body.buffers(ys)))
  +w = String.length(Close.flatten(reads))
  +p : Size.Budget(w, s, limit) = (%Equal.sym(List<&1, Bytes.Bytes>, Body.buffers(ys), ps, eq) :
    Size.Budget(w, String.length(View.body_rev(_)), limit); budget)
  complete_parts(reads, max, headers, req, v11, ys, rest, limit, fits, fs, Size.used_bound(w, s, limit, p))

def project(rb: Http.Rb, +reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, -ps: List<&1, Bytes.Bytes>,
    rest: Bytes.Bytes, +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)),
    out: Output(Http.Bf{rb, ps, rest}), budget: Size.Budget(String.length(Close.flatten(reads)), used(Feed.observe(Http.Bf{rb, ps, rest})), limit),
    ih: Induction(reads, max, headers, v11, limit)) -> Ready(reads, max, headers, req, v11, Http.Bf{rb, ps, rest}):
  match rb:
    case Http.RbLen{left}:
      (pos, w) = out
      keep(reads, max, headers, req, v11, left, ps, limit, w, pos, budget, ih)
    case Http.RbDone{}:
      (u, w) = out
      complete(reads, max, headers, req, v11, ps, rest, limit, fits, w, budget)
    case Http.RbBad{}:
      Server.fail(reads, max, headers, 400)
    case Http.RbClose{}:
      Server.fail(reads, max, headers, 400)
    case Http.RbChunk{st}:
      Server.fail(reads, max, headers, 400)

def projected(+reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, bf: Http.Bf, +limit: Nat,
    fits: MNat.le(limit, Lemmas.pow2(32n)), out: Output(bf),
    budget: Size.Budget(String.length(Close.flatten(reads)), used(Feed.observe(bf)), limit),
    ih: Induction(reads, max, headers, v11, limit)) -> Ready(reads, max, headers, req, v11, bf):
  Http.Bf{rb, ps, rest} = bf
  project(rb, reads, max, headers, req, v11, ps, rest, limit, fits, out, budget, ih)

def split(+s: String, +reads: Serve.Pieces(), +n: Nat, -acc: String) ->
    {Fixed.feed(Wire.wire(Con{s, reads}), n, acc) ==
      Fixed.extend(Wire.wire(reads), Fixed.feed(Packed.mask(s), n, acc)) : Fixed.Fixed}:
  %Equal.sym(String, Wire.wire(Con{s, reads}), Packed.mask(s) ++ Wire.wire(reads), Model.mask_append(s, Close.flatten(reads))) :
    {Fixed.feed(_, n, acc) == Fixed.extend(Wire.wire(reads), Fixed.feed(Packed.mask(s), n, acc)) : Fixed.Fixed}
  Fixed.split(Packed.mask(s), Wire.wire(reads), n, acc)

def budget_after(+s: String, +reads: Serve.Pieces(), +n: Nat, +acc: String, +limit: Nat,
    b: Size.Budget(String.length(Close.flatten(Con{s, reads})), String.length(acc), limit)) ->
    Size.Budget(String.length(Close.flatten(reads)), Fixed.size(Fixed.feed(Packed.mask(s), n, acc)), limit):
  +x = String.length(s)
  +y = String.length(Close.flatten(reads))
  +u = String.length(acc)
  +f = Fixed.feed(Packed.mask(s), n, acc)
  Size.budget_le(y, Fixed.size(f), Nat.add(x, u), limit,
    (%Packed.mask_length(s) : MNat.le(Fixed.size(f), Nat.add(_, u)); Fixed.cost(Packed.mask(s), n, acc)),
    Size.budget_swing(x, y, u, limit, (%Packed.length_append(s, Close.flatten(reads)) : Size.Budget(_, u, limit); b)))

def fitted(+s: String, +left: U32, -ps: List<&1, Bytes.Bytes>, +limit: Nat, +size: Input.TextBound(s, limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)), +c: Head.Canon(Local.count(s, 0), Packed.from_string(s)), +b: Head.Bounded(Local.count(s, 0), limit)) ->
    {Feed.observe(Http.rb.feed(Http.RbLen{left}, ps, Input.pack(s))) ==
      Some{Fixed.feed(Packed.mask(s), U32.to_nat(left), View.body_rev(ps))} : Maybe<&2, Fixed.Fixed>}:
  +n = Local.count(s, 0)
  +t = Packed.from_string(s)
  %Input.from_octets(s, limit, size, fits) :
    {Feed.observe(Http.rb.feed(Http.RbLen{left}, ps, Input.pack(s))) ==
      Some{Fixed.feed(_, U32.to_nat(left), View.body_rev(ps))} : Maybe<&2, Fixed.Fixed>}
  %Equal.sym(String, Bytes.to_string(Input.pack(s)), Search.visible(n, t), View.visible_eq(n, t, c, limit, b, fits)) :
    {Feed.observe(Http.rb.feed(Http.RbLen{left}, ps, Input.pack(s))) ==
      Some{Fixed.feed(_, U32.to_nat(left), View.body_rev(ps))} : Maybe<&2, Fixed.Fixed>}
  Feed.refine(n, left, t, ps, limit, c, b, fits)

def combine(+s: String, +reads: Serve.Pieces(), +max: Nat, +headers: U32, -req: Http.Req, +v11: Bool, +left: U32,
    -ps: List<&1, Bytes.Bytes>, -bf: Http.Bf,
    out: {Feed.observe(bf) == Some{Fixed.feed(Packed.mask(s), U32.to_nat(left), View.body_rev(ps))} : Maybe<&2, Fixed.Fixed>},
    step: {Http.sv.step(False{}, max, headers, Http.SvLen{req, v11, left, ps}, Bytes.from_string(s)) == Feed.server(req, v11, bf) : Http.Turn},
    ready: Ready(reads, max, headers, req, v11, bf)) -> Claim(Con{s, reads}, max, headers, req, v11, left, ps):
  %Equal.sym(Http.Turn, Http.sv.step(False{}, max, headers, Http.SvLen{req, v11, left, ps}, Bytes.from_string(s)), Feed.server(req, v11, bf), step) :
    {Http.sv.frame.go(reads, max, headers, _) ==
      result(Some{Fixed.feed(Wire.wire(Con{s, reads}), U32.to_nat(left), View.body_rev(ps))}) : Serve.Answer()}
  %Equal.sym(Fixed.Fixed, Fixed.feed(Wire.wire(Con{s, reads}), U32.to_nat(left), View.body_rev(ps)),
      Fixed.extend(Wire.wire(reads), Fixed.feed(Packed.mask(s), U32.to_nat(left), View.body_rev(ps))), split(s, reads, U32.to_nat(left), View.body_rev(ps))) :
    {Http.sv.frame.go(reads, max, headers, Feed.server(req, v11, bf)) == result(Some{_}) : Serve.Answer()}
  %out : {Http.sv.frame.go(reads, max, headers, Feed.server(req, v11, bf)) == result(resume(Wire.wire(reads), _)) : Serve.Answer()}
  ready

def feed_step(+s: String, +max: Nat, +headers: U32, -req: Http.Req, +v11: Bool, +left: U32, -ps: List<&1, Bytes.Bytes>) ->
    {Http.sv.step(False{}, max, headers, Http.SvLen{req, v11, left, ps}, Bytes.from_string(s)) ==
      Feed.server(req, v11, Http.rb.feed(Http.RbLen{left}, ps, Input.pack(s))) : Http.Turn}:
  %Equal.sym(Bytes.Bytes, Bytes.from_string(s), Input.pack(s), Input.from_pack(s)) :
    {Http.sv.step(False{}, max, headers, Http.SvLen{req, v11, left, ps}, _) ==
      Feed.server(req, v11, Http.rb.feed(Http.RbLen{left}, ps, Input.pack(s))) : Http.Turn}
  Feed.server_step(req, v11, max, headers, left, ps, Input.pack(s))

def cons(+s: String, +reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, +left: U32,
    +ps: Body.Pieces(), +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), fs: Parts.Facts(ps),
    +budget: Size.Budget(String.length(Close.flatten(Con{s, reads})), String.length(View.body_rev(Body.buffers(ps))), limit),
    ih: Induction(reads, max, headers, v11, limit)) -> Claim(Con{s, reads}, max, headers, req, v11, left, Body.buffers(ps)):
  +n = Local.count(s, 0)
  +t = Packed.from_string(s)
  -parts = Body.buffers(ps)
  +acc = View.body_rev(Body.buffers(ps))
  +w = String.length(Close.flatten(Con{s, reads}))
  +size = Input.prefix_bound(s, Close.flatten(reads), limit, Size.wire_bound(w, String.length(acc), limit, budget))
  +c = Input.from_canonical(s, limit, size, fits)
  +b = Input.from_bounded(s, limit, size, fits)
  -bf = Http.rb.feed(Http.RbLen{left}, parts, Input.pack(s))
  +e = fitted(s, left, parts, limit, size, fits, c, b)
  combine(s, reads, max, headers, req, v11, left, parts, bf, e, feed_step(s, max, headers, req, v11, left, parts),
    projected(reads, max, headers, req, v11, Http.rb.feed(Http.RbLen{left}, Body.buffers(ps), Input.pack(s)),
      limit, fits, output_if(U32.is_lt(n, left), n, t, left, ps, limit, c, b, fits, fs, {==}),
      (%Equal.sym(Maybe<&2, Fixed.Fixed>, Feed.observe(bf), Some{Fixed.feed(Packed.mask(s), U32.to_nat(left), acc)}, e) :
        Size.Budget(String.length(Close.flatten(reads)), used(_), limit); budget_after(s, reads, U32.to_nat(left), acc, limit, budget)), ih))

def empty(+n: Nat, -rev: String, pos: MNat.lt(0n, n)) -> {None{} == result(Some{Fixed.feed("", n, rev)}) : Serve.Answer()}:
  match n:
    case 0n:
      Empty.absurd({None{} == result(Some{Fixed.feed("", 0n, rev)}) : Serve.Answer()}, MNat.lt_irrefl(0n)(pos))
    case 1n+k:
      {==}

def run(+reads: Serve.Pieces(), +max: Nat, +headers: U32, +v11: Bool, +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), req: Http.Req,
    +left: U32, +ps: Body.Pieces(), pos: MNat.lt(0n, U32.to_nat(left)), fs: Parts.Facts(ps),
    budget: Size.Budget(String.length(Close.flatten(reads)), String.length(View.body_rev(Body.buffers(ps))), limit)) ->
    Claim(reads, max, headers, req, v11, left, Body.buffers(ps)):
  match reads:
    case Nil{}:
      empty(U32.to_nat(left), View.body_rev(Body.buffers(ps)), pos)
    case Con{+s, +tail}:
      cons(s, tail, max, headers, req, v11, left, ps, limit, fits, fs, budget,
        r => l => p => positive => facts => b => run(tail, max, headers, v11, limit, fits, r, l, p, positive, facts, b))

def start(+s: String, +reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, +left: U32, +limit: Nat,
    +fits: MNat.le(limit, Lemmas.pow2(32n)), bound: Size.Budget(String.length(Close.flatten(Con{s, reads})), 0n, limit)) ->
    {Http.sv.frame.go(reads, max, headers, Http.sv.len(req, v11, left, Nil{}, Bytes.from_string(s))) ==
      result(Some{Fixed.feed(Wire.wire(Con{s, reads}), U32.to_nat(left), "")}) : Serve.Answer()}:
  cons(s, reads, max, headers, req, v11, left, Nil{}, limit, fits, (Unit{}, {==}), bound,
    r => l => p => pos => fs => b => run(reads, max, headers, v11, limit, fits, r, l, p, pos, fs, b))
