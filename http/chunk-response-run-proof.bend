import Base
import ./pure.bend as Http
import ./body-concat-proof.bend as Body
import ./chunk-proof.bend as Chunk
import ./chunk-compose-proof.bend as Compose
import ./chunk-response-proof.bend as Frame
import ./chunk-view-proof.bend as View
import ./chunk-parts-proof.bend as Parts
import ./chunk-step-proof.bend as Step
import ./chunk-size-proof.bend as Size
import ./chunk-read-proof.bend as Read
import ./close-driver-proof.bend as Close
import ./packed-input-proof.bend as Input
import ./response-proof.bend as Response
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def wire(+reads: List<&2, String>) -> String:
  Packed.mask(Close.flatten(reads))

def Claim(+reads: List<&2, String>, +closed: Bool, +head: Bool, -res: Http.Res, +st: Http.Dc,
    -ps: List<&1, Bytes.Bytes>) -> Type:
  {Http.rt.frame(Http.rv.go(reads, closed, head, Http.RtMore{Http.RvBody{res, Http.RbChunk{st}, ps}})) ==
    Frame.result(closed, res, Http.dc.feed(wire(reads), st, View.body_rev(ps))) : Http.Frame}

def Induction(+reads: List<&2, String>, +closed: Bool, +head: Bool, +limit: Nat) -> Type:
  @res:Http.Res -> @st:Http.Dc -> @xs:Body.Pieces() -> {Http.dc.live(st) == True{} : Bool} -> Step.valid(st) -> Parts.Facts(xs) ->
    Size.Budget(String.length(Close.flatten(reads)), String.length(View.body_rev(Body.buffers(xs))), limit) ->
    Claim(reads, closed, head, res, st, Body.buffers(xs))

def After(+reads: List<&2, String>, +closed: Bool, +head: Bool, -res: Http.Res, -ck: Http.Ck) -> Type:
  {Http.rt.frame(Http.rv.go(reads, closed, head, Http.rv.fed(res, Http.rb.chunk(ck)))) ==
    Frame.result(closed, res, Chunk.resume(View.view(ck), wire(reads))) : Http.Frame}

def live_facts(+reads: List<&2, String>, +closed: Bool, +head: Bool, res: Http.Res, +st: Http.Dc,
    -ps: List<&1, Bytes.Bytes>, +xs: Body.Pieces(), +limit: Nat, active: {Http.dc.live(st) == True{} : Bool}, valid: Step.valid(st),
    witness: {Body.buffers(xs) == ps : List<&1, Bytes.Bytes>} & Parts.Facts(xs),
    budget: Size.Budget(String.length(Close.flatten(reads)), String.length(View.body_rev(ps)), limit), ih: Induction(reads, closed, head, limit)) ->
    Claim(reads, closed, head, res, st, ps):
  (+eq, fs) = witness
  %eq : Claim(reads, closed, head, res, st, _)
  ih(res, st, xs, active, valid, fs,
    (%Equal.sym(List<&1, Bytes.Bytes>, Body.buffers(xs), ps, eq) : Size.Budget(String.length(Close.flatten(reads)), String.length(View.body_rev(_)), limit); budget))

def live(+reads: List<&2, String>, +closed: Bool, +head: Bool, res: Http.Res, +st: Http.Dc,
    -ps: List<&1, Bytes.Bytes>, +limit: Nat, active: {Http.dc.live(st) == True{} : Bool}, valid: Step.valid(st), witness: Parts.Parts(ps),
    budget: Size.Budget(String.length(Close.flatten(reads)), String.length(View.body_rev(ps)), limit), ih: Induction(reads, closed, head, limit)) ->
    Claim(reads, closed, head, res, st, ps):
  (+xs, facts) = witness
  live_facts(reads, closed, head, res, st, ps, xs, limit, active, valid, facts, budget, ih)

def after(+reads: List<&2, String>, +closed: Bool, +head: Bool, res: Http.Res, ck: Http.Ck, +limit: Nat,
    fits: MNat.le(limit, Lemmas.pow2(32n)), valid: Step.valid(Compose.state(View.view(ck))), witness: Parts.Out(ck),
    budget: Size.Budget(String.length(Close.flatten(reads)), Size.size(View.view(ck)), limit), ih: Induction(reads, closed, head, limit)) ->
    After(reads, closed, head, res, ck):
  Http.Ck{st, ps, rest} = ck
  match st:
    case Http.DcDone{}:
      Frame.done(reads, closed, head, res, rest, ps, limit, fits, witness,
        Size.used_bound(String.length(Close.flatten(reads)), String.length(View.body_rev(ps)), limit, budget))
    case Http.DcBad{}:
      Equal.cong(Http.Rt, Http.Frame, Http.rt.frame, Http.rv.go(reads, closed, head, Http.RtBad{}), Http.RtBad{}, Response.bad(reads, closed, head))
    case Http.DcSize{a, b}:
      live(reads, closed, head, res, Http.DcSize{a, b}, ps, limit, {==}, valid, witness, budget, ih)
    case Http.DcExt{a}:
      live(reads, closed, head, res, Http.DcExt{a}, ps, limit, {==}, valid, witness, budget, ih)
    case Http.DcSizeLf{a}:
      live(reads, closed, head, res, Http.DcSizeLf{a}, ps, limit, {==}, valid, witness, budget, ih)
    case Http.DcData{k}:
      live(reads, closed, head, res, Http.DcData{k}, ps, limit, {==}, valid, witness, budget, ih)
    case Http.DcDataCr{}:
      live(reads, closed, head, res, Http.DcDataCr{}, ps, limit, {==}, valid, witness, budget, ih)
    case Http.DcDataLf{}:
      live(reads, closed, head, res, Http.DcDataLf{}, ps, limit, {==}, valid, witness, budget, ih)
    case Http.DcTr{j}:
      live(reads, closed, head, res, Http.DcTr{j}, ps, limit, {==}, valid, witness, budget, ih)

def pending(closed: Bool, res: Http.Res, +st: Http.Dc, -acc: String, active: {Http.dc.live(st) == True{} : Bool}) ->
    {Frame.pending(closed) == Frame.result(closed, res, Http.dc.feed("", st, acc)) : Http.Frame}:
  match st:
    case Http.DcDone{}:
      Empty.absurd({Frame.pending(closed) == Frame.result(closed, res, Http.dc.feed("", st, acc)) : Http.Frame}, MBool.false_ne_true()(active))
    case Http.DcBad{}:
      Empty.absurd({Frame.pending(closed) == Frame.result(closed, res, Http.dc.feed("", st, acc)) : Http.Frame}, MBool.false_ne_true()(active))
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

def split_model(+read: String, +reads: List<&2, String>, +st: Http.Dc, -ps: List<&1, Bytes.Bytes>) ->
    {Http.dc.feed(wire(Con{read, reads}), st, View.body_rev(ps)) == Chunk.resume(Read.model(read, st, ps), wire(reads)) : Http.Dco}:
  %Equal.sym(String, wire(Con{read, reads}), Packed.mask(read) ++ wire(reads), Model.mask_append(read, Close.flatten(reads))) :
    {Http.dc.feed(_, st, View.body_rev(ps)) == Chunk.resume(Read.model(read, st, ps), wire(reads)) : Http.Dco}
  Chunk.split_feed(Packed.mask(read), wire(reads), st, View.body_rev(ps))

def cons_after(+read: String, +reads: List<&2, String>, +closed: Bool, +head: Bool, -res: Http.Res, +st: Http.Dc,
    -ps: List<&1, Bytes.Bytes>, eq: {View.view(Read.next(read, st, ps)) == Read.model(read, st, ps) : Http.Dco},
    after_read: After(reads, closed, head, res, Read.next(read, st, ps))) -> Claim(Con{read, reads}, closed, head, res, st, ps):
  %Equal.sym(Http.Dco, Http.dc.feed(wire(Con{read, reads}), st, View.body_rev(ps)),
      Chunk.resume(Read.model(read, st, ps), wire(reads)), split_model(read, reads, st, ps)) :
    {Http.rt.frame(Http.rv.go(reads, closed, head, Http.rv.fed(res, Http.rb.chunk(Read.next(read, st, ps))))) == Frame.result(closed, res, _) : Http.Frame}
  %eq :
    {Http.rt.frame(Http.rv.go(reads, closed, head, Http.rv.fed(res, Http.rb.chunk(Read.next(read, st, ps))))) ==
    Frame.result(closed, res, Chunk.resume(_, wire(reads))) : Http.Frame}
  after_read

def cons(+read: String, +reads: List<&2, String>, +closed: Bool, +head: Bool, res: Http.Res, +st: Http.Dc,
    +xs: Body.Pieces(), +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), +valid: Step.valid(st), fs: Parts.Facts(xs),
    +budget: Size.Budget(String.length(Close.flatten(Con{read, reads})), String.length(View.body_rev(Body.buffers(xs))), limit),
    ih: Induction(reads, closed, head, limit)) -> Claim(Con{read, reads}, closed, head, res, st, Body.buffers(xs)):
  +acc = View.body_rev(Body.buffers(xs))
  +wire_size = Size.wire_bound(String.length(Close.flatten(Con{read, reads})), String.length(acc), limit, budget)
  +inbound = Input.prefix_bound(read, Close.flatten(reads), limit, wire_size)
  +eq = Read.observe(read, st, Body.buffers(xs), limit, inbound, fits, valid)
  cons_after(read, reads, closed, head, res, st, Body.buffers(xs), eq,
    after(reads, closed, head, res, Read.next(read, st, Body.buffers(xs)), limit, fits,
      Read.valid(read, st, Body.buffers(xs), valid, eq), Read.parts_of(read, st, Body.buffers(xs), xs, limit, inbound, fits, ({==}, fs)),
      Read.budget(read, Close.flatten(reads), st, Body.buffers(xs), limit, budget, eq), ih))

def run(+reads: List<&2, String>, +closed: Bool, +head: Bool, +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), res: Http.Res,
    +st: Http.Dc, +xs: Body.Pieces(), active: {Http.dc.live(st) == True{} : Bool}, valid: Step.valid(st), fs: Parts.Facts(xs),
    budget: Size.Budget(String.length(Close.flatten(reads)), String.length(View.body_rev(Body.buffers(xs))), limit)) ->
    Claim(reads, closed, head, res, st, Body.buffers(xs)):
  match reads:
    case Nil{}:
      %Equal.sym(Http.Frame, Http.rt.frame(Http.rv.end(closed, head, Http.RtMore{Http.RvBody{res, Http.RbChunk{st}, Body.buffers(xs)}})), Frame.pending(closed),
          Frame.eof(closed, head, res, Body.buffers(xs), st)) :
        {_ == Frame.result(closed, res, Http.dc.feed("", st, View.body_rev(Body.buffers(xs)))) : Http.Frame}
      pending(closed, res, st, View.body_rev(Body.buffers(xs)), active)
    case Con{+read, +tail}:
      cons(read, tail, closed, head, res, st, xs, limit, fits, valid, fs, budget,
        rr => ss => pp => ll => vv => ff => bb => run(tail, closed, head, limit, fits, rr, ss, pp, ll, vv, ff, bb))

def from_head(+reads: List<&2, String>, +prefix: String, +closed: Bool, +head: Bool, res: Http.Res, +limit: Nat,
    fits: MNat.le(limit, Lemmas.pow2(32n)), bound: Input.TextBound(prefix ++ Close.flatten(reads), limit)) ->
    {Http.rt.frame(Http.rv.go(reads, closed, head, Http.rv.body(None{}, res, Http.RbChunk{Http.dc.start()}, Bytes.from_string(prefix)))) ==
      Frame.result(closed, res, Http.dc.feed(Packed.mask(prefix ++ Close.flatten(reads)), Http.dc.start(), "")) : Http.Frame}:
  run(Con{prefix, reads}, closed, head, limit, fits, res, Http.dc.start(), Nil{}, {==}, Unit{}, (Unit{}, {==}),
    (%Equal.sym(Nat, Nat.add(String.length(prefix ++ Close.flatten(reads)), 0n), String.length(prefix ++ Close.flatten(reads)),
       MNat.add_zero(String.length(prefix ++ Close.flatten(reads)))) : MNat.lt(Nat.add(_, 3n), limit); bound))

def collapse(+reads: List<&2, String>, +prefix: String, +closed: Bool, +head: Bool, +status: U32, +headers: Map<&2, List<&2, String>>,
    +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), +bound: Input.TextBound(prefix ++ Close.flatten(reads), limit)) ->
    {Http.rt.frame(Http.rv.go(reads, closed, head, Http.rv.body(None{}, Http.Res{status, headers, Bytes.new(0)}, Http.RbChunk{Http.dc.start()}, Bytes.from_string(prefix)))) ==
      Http.rt.frame(Http.rv.end(closed, head, Http.rv.body(None{}, Http.Res{status, headers, Bytes.new(0)}, Http.RbChunk{Http.dc.start()}, Bytes.from_string(prefix ++ Close.flatten(reads))))) : Http.Frame}:
  +wire = prefix ++ Close.flatten(reads)
  -res : Http.Res = Http.Res{status, headers, Bytes.new(0)}
  -left = Http.rt.frame(Http.rv.go(reads, closed, head, Http.rv.body(None{}, res, Http.RbChunk{Http.dc.start()}, Bytes.from_string(prefix))))
  -right = Http.rt.frame(Http.rv.end(closed, head, Http.rv.body(None{}, res, Http.RbChunk{Http.dc.start()}, Bytes.from_string(wire))))
  -model = Frame.result(closed, res, Http.dc.feed(Packed.mask(wire), Http.dc.start(), ""))
  Equal.trans(Http.Frame, left, model, right,
    from_head(reads, prefix, closed, head, Http.Res{status, headers, Bytes.new(0)}, limit, fits, bound),
    Equal.sym(Http.Frame, right, model,
      (%Chunk.append_nil(wire) : {right == Frame.result(closed, res, Http.dc.feed(Packed.mask(_), Http.dc.start(), "")) : Http.Frame}
       from_head(Nil{}, wire, closed, head, Http.Res{status, headers, Bytes.new(0)}, limit, fits,
         (%Equal.sym(String, wire ++ "", wire, Chunk.append_nil(wire)) : Input.TextBound(_, limit); bound)))))
