import Base
import ./pure.bend as Http
import ./body-concat-proof.bend as Body
import ./chunk-proof.bend as Chunk
import ./chunk-acc-proof.bend as Acc
import ./chunk-body-proof.bend as PartsBody
import ./chunk-compose-proof.bend as Compose
import ./chunk-parts-proof.bend as Parts
import ./chunk-read-proof.bend as Read
import ./chunk-server-proof.bend as Server
import ./chunk-server-count-proof.bend as Count
import ./chunk-server-next-proof.bend as Next
import ./chunk-size-proof.bend as Size
import ./chunk-step-proof.bend as Step
import ./chunk-view-proof.bend as View
import ./close-driver-proof.bend as Close
import ./packed-input-proof.bend as Input
import ./serve-proof.bend as Serve
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def accumulated(ck: Http.Ck, +ys: Body.Pieces()) -> Http.Dco:
  Acc.extend(View.view(ck), View.body_rev(Body.buffers(ys)))

def Later(+reads: Serve.Pieces(), +max: Nat, +headers: U32, -req: Http.Req, +v11: Bool, +n: U32, +ys: Body.Pieces(), -ck: Http.Ck) -> Type:
  {Http.sv.frame.go(reads, max, headers, Http.sv.chunk.decoded(max, req, v11, n, Body.buffers(ys), ck)) ==
    Server.result(max, Chunk.resume(accumulated(ck, ys), Next.wire(reads))) : Serve.Answer()}

def follows(+reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, +n: U32, +st: Http.Dc, +xs: Body.Pieces(), +ys: Body.Pieces(),
    rest: Bytes.Bytes, +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)), base: {U32.to_nat(n) == PartsBody.total(ys) : Nat},
    valid: Step.valid(st), canon: PartsBody.canonical(PartsBody.join(xs, ys)), +len: PartsBody.Exact(PartsBody.join(xs, ys)),
    budget: Next.Room(reads, PartsBody.join(xs, ys), limit), ih: Next.Induction(reads, max, headers, v11, limit)) ->
    Later(reads, max, headers, req, v11, n, ys, Http.Ck{st, Body.buffers(xs), rest}):
  +ps = PartsBody.join(xs, ys)
  %Equal.sym(Http.Turn, Http.sv.chunk.decoded(max, req, v11, n, Body.buffers(ys), Http.Ck{st, Body.buffers(xs), rest}),
      Http.sv.chunk.total(max, String.length(View.body_rev(Body.buffers(ps))), req, v11, st, Body.buffers(ps), rest),
      Count.ready(max, req, v11, n, st, rest, xs, ys, base, len)) :
    {Http.sv.frame.go(reads, max, headers, _) == Server.result(max, Chunk.resume(accumulated(Http.Ck{st, Body.buffers(xs), rest}, ys), Next.wire(reads))) : Serve.Answer()}
  %Acc.join_view(st, xs, ys, rest) :
    {Http.sv.frame.go(reads, max, headers, Http.sv.chunk.total(max, String.length(View.body_rev(Body.buffers(ps))), req, v11, st, Body.buffers(ps), rest)) ==
      Server.result(max, Chunk.resume(_, Next.wire(reads))) : Serve.Answer()}
  Next.project_total(reads, max, headers, req, v11, st, ps, rest, limit, fits, valid, (canon, len), budget, ih)

def facts(+reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, +n: U32, +st: Http.Dc,
    +xs: Body.Pieces(), +ys: Body.Pieces(), rest: Bytes.Bytes, +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)),
    base: {U32.to_nat(n) == PartsBody.total(ys) : Nat},
    valid: Step.valid(Compose.state(accumulated(Http.Ck{st, Body.buffers(xs), rest}, ys))), fs: Parts.Facts(PartsBody.join(xs, ys)),
    budget: Size.Budget(String.length(Close.flatten(reads)), Size.size(accumulated(Http.Ck{st, Body.buffers(xs), rest}, ys)), limit),
    ih: Next.Induction(reads, max, headers, v11, limit)) -> Later(reads, max, headers, req, v11, n, ys, Http.Ck{st, Body.buffers(xs), rest}):
  (canon, len) = fs
  +ps = PartsBody.join(xs, ys)
  +view = Equal.sym(Http.Dco, Next.val(st, ps, rest), accumulated(Http.Ck{st, Body.buffers(xs), rest}, ys), Acc.join_view(st, xs, ys, rest))
  follows(reads, max, headers, req, v11, n, st, xs, ys, rest, limit, fits, base,
    (%Compose.view_state(st, View.body_rev(Body.buffers(ps)), Bytes.to_string(rest)) : Step.valid(_)
     %view : Step.valid(Compose.state(_)); valid), canon, len,
    (%Next.sized(st, View.body_rev(Body.buffers(ps)), Bytes.to_string(rest)) : Size.Budget(String.length(Close.flatten(reads)), _, limit)
     %view : Size.Budget(String.length(Close.flatten(reads)), Size.size(_), limit); budget), ih)

def transport(+reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, +n: U32, +st: Http.Dc,
    +xs: Body.Pieces(), +ys: Body.Pieces(), -ps: List<&1, Bytes.Bytes>, rest: Bytes.Bytes, +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)),
    base: {U32.to_nat(n) == PartsBody.total(ys) : Nat},
    valid: Step.valid(Compose.state(accumulated(Http.Ck{st, ps, rest}, ys))), old: Parts.Facts(ys),
    witness: {Body.buffers(xs) == ps : List<&1, Bytes.Bytes>} & Parts.Facts(xs),
    budget: Size.Budget(String.length(Close.flatten(reads)), Size.size(accumulated(Http.Ck{st, ps, rest}, ys)), limit),
    ih: Next.Induction(reads, max, headers, v11, limit)) -> Later(reads, max, headers, req, v11, n, ys, Http.Ck{st, ps, rest}):
  (+eq, fs) = witness
  %eq : Later(reads, max, headers, req, v11, n, ys, Http.Ck{st, _, rest})
  +e = Equal.sym(List<&1, Bytes.Bytes>, Body.buffers(xs), ps, eq)
  facts(reads, max, headers, req, v11, n, st, xs, ys, rest, limit, fits, base,
    (%e : Step.valid(Compose.state(accumulated(Http.Ck{st, _, rest}, ys))); valid), Count.joined(xs, ys, fs, old),
    (%e : Size.Budget(String.length(Close.flatten(reads)), Size.size(accumulated(Http.Ck{st, _, rest}, ys)), limit); budget), ih)

def with_witness(+reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, +n: U32, +st: Http.Dc,
    -ps: List<&1, Bytes.Bytes>, +ys: Body.Pieces(), rest: Bytes.Bytes, +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)),
    base: {U32.to_nat(n) == PartsBody.total(ys) : Nat},
    valid: Step.valid(Compose.state(accumulated(Http.Ck{st, ps, rest}, ys))), old: Parts.Facts(ys), witness: Parts.Parts(ps),
    budget: Size.Budget(String.length(Close.flatten(reads)), Size.size(accumulated(Http.Ck{st, ps, rest}, ys)), limit),
    ih: Next.Induction(reads, max, headers, v11, limit)) -> Later(reads, max, headers, req, v11, n, ys, Http.Ck{st, ps, rest}):
  (+xs, fs) = witness
  transport(reads, max, headers, req, v11, n, st, xs, ys, ps, rest, limit, fits, base, valid, old, fs, budget, ih)

def after(+reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, +n: U32, +ys: Body.Pieces(), ck: Http.Ck,
    +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)), base: {U32.to_nat(n) == PartsBody.total(ys) : Nat},
    valid: Step.valid(Compose.state(accumulated(ck, ys))), old: Parts.Facts(ys), witness: Parts.Out(ck),
    budget: Size.Budget(String.length(Close.flatten(reads)), Size.size(accumulated(ck, ys)), limit),
    ih: Next.Induction(reads, max, headers, v11, limit)) -> Later(reads, max, headers, req, v11, n, ys, ck):
  Http.Ck{st, ps, rest} = ck
  with_witness(reads, max, headers, req, v11, n, st, ps, ys, rest, limit, fits, base, valid, old, witness, budget, ih)

def observe(+read: String, +st: Http.Dc, +ys: Body.Pieces(), e: {View.view(Read.next(read, st, Nil{})) == Read.model(read, st, Nil{}) : Http.Dco}) ->
    {accumulated(Read.next(read, st, Nil{}), ys) == Read.model(read, st, Body.buffers(ys)) : Http.Dco}:
  +old = View.body_rev(Body.buffers(ys))
  %Equal.sym(Http.Dco, View.view(Read.next(read, st, Nil{})), Read.model(read, st, Nil{}), e) :
    {Acc.extend(_, old) == Read.model(read, st, Body.buffers(ys)) : Http.Dco}
  Equal.sym(Http.Dco, Read.model(read, st, Body.buffers(ys)), Acc.extend(Read.model(read, st, Nil{}), old), Acc.feed(Packed.mask(read), st, "", old))

def split(+read: String, +reads: Serve.Pieces(), +st: Http.Dc, +ys: Body.Pieces()) ->
    {Http.dc.feed(Next.wire(Con{read, reads}), st, View.body_rev(Body.buffers(ys))) == Chunk.resume(Read.model(read, st, Body.buffers(ys)), Next.wire(reads)) : Http.Dco}:
  %Equal.sym(String, Next.wire(Con{read, reads}), Packed.mask(read) ++ Next.wire(reads), Model.mask_append(read, Close.flatten(reads))) :
    {Http.dc.feed(_, st, View.body_rev(Body.buffers(ys))) == Chunk.resume(Read.model(read, st, Body.buffers(ys)), Next.wire(reads)) : Http.Dco}
  Chunk.split_feed(Packed.mask(read), Next.wire(reads), st, View.body_rev(Body.buffers(ys)))

def cons_after(+read: String, +reads: Serve.Pieces(), +max: Nat, +headers: U32, -req: Http.Req, +v11: Bool, +n: U32, +st: Http.Dc,
    +ys: Body.Pieces(), e: {accumulated(Read.next(read, st, Nil{}), ys) == Read.model(read, st, Body.buffers(ys)) : Http.Dco},
    step: Later(reads, max, headers, req, v11, n, ys, Read.next(read, st, Nil{}))) -> Next.Claim(Con{read, reads}, max, headers, req, v11, n, st, Body.buffers(ys)):
  %Equal.sym(Http.Dco, Http.dc.feed(Next.wire(Con{read, reads}), st, View.body_rev(Body.buffers(ys))),
      Chunk.resume(Read.model(read, st, Body.buffers(ys)), Next.wire(reads)), split(read, reads, st, ys)) :
    {Http.sv.frame.go(reads, max, headers, Http.sv.chunk.decoded(max, req, v11, n, Body.buffers(ys), Read.next(read, st, Nil{}))) ==
      Server.result(max, _) : Serve.Answer()}
  %e :
    {Http.sv.frame.go(reads, max, headers, Http.sv.chunk.decoded(max, req, v11, n, Body.buffers(ys), Read.next(read, st, Nil{}))) ==
      Server.result(max, Chunk.resume(_, Next.wire(reads))) : Serve.Answer()}
  step

def cons(+read: String, +reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, +n: U32, +st: Http.Dc,
    +ys: Body.Pieces(), +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), +valid: Step.valid(st), old: Parts.Facts(ys),
    base: {U32.to_nat(n) == PartsBody.total(ys) : Nat}, +budget: Next.Room(Con{read, reads}, ys, limit),
    ih: Next.Induction(reads, max, headers, v11, limit)) -> Next.Claim(Con{read, reads}, max, headers, req, v11, n, st, Body.buffers(ys)):
  +acc = View.body_rev(Body.buffers(ys))
  +wire_size = Size.wire_bound(String.length(Close.flatten(Con{read, reads})), String.length(acc), limit, budget)
  +inbound = Input.prefix_bound(read, Close.flatten(reads), limit, wire_size)
  +e = observe(read, st, ys, Read.observe(read, st, Nil{}, limit, inbound, fits, valid))
  +flip = Equal.sym(Http.Dco, accumulated(Read.next(read, st, Nil{}), ys), Read.model(read, st, Body.buffers(ys)), e)
  cons_after(read, reads, max, headers, req, v11, n, st, ys, e,
    after(reads, max, headers, req, v11, n, ys, Read.next(read, st, Nil{}), limit, fits, base,
      (%flip : Step.valid(Compose.state(_)); Compose.feed_valid(Packed.mask(read), st, acc, valid)), old,
      Read.parts_of(read, st, Nil{}, Nil{}, limit, inbound, fits, ({==}, (Unit{}, {==}))),
      (%flip : Size.Budget(String.length(Close.flatten(reads)), Size.size(_), limit)
       Size.budget_next(read, Close.flatten(reads), String.length(acc), Read.model(read, st, Body.buffers(ys)), limit, budget, Size.feed(Packed.mask(read), st, acc))), ih))

def pending(+st: Http.Dc, +max: Nat, -acc: String, active: {Http.dc.live(st) == True{} : Bool}) ->
    {None{} == Server.result(max, Http.dc.feed("", st, acc)) : Serve.Answer()}:
  match st:
    case Http.DcDone{}:
      Empty.absurd({None{} == Server.result(max, Http.dc.feed("", st, acc)) : Serve.Answer()}, MBool.false_ne_true()(active))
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

def run(+reads: Serve.Pieces(), +max: Nat, +headers: U32, +v11: Bool, +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), req: Http.Req,
    +n: U32, +st: Http.Dc, +ys: Body.Pieces(), active: {Http.dc.live(st) == True{} : Bool}, valid: Step.valid(st), old: Parts.Facts(ys),
    base: {U32.to_nat(n) == PartsBody.total(ys) : Nat}, budget: Next.Room(reads, ys, limit)) -> Next.Claim(reads, max, headers, req, v11, n, st, Body.buffers(ys)):
  match reads:
    case Nil{}:
      pending(st, max, View.body_rev(Body.buffers(ys)), active)
    case Con{+read, +tail}:
      cons(read, tail, max, headers, req, v11, n, st, ys, limit, fits, valid, old, base, budget,
        rr => nn => ss => pp => ll => vv => ff => bb => hh => run(tail, max, headers, v11, limit, fits, rr, nn, ss, pp, ll, vv, ff, bb, hh))

def start(+reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, +limit: Nat,
    fits: MNat.le(limit, Lemmas.pow2(32n)), bound: Next.Room(reads, Nil{}, limit)) ->
    Next.Claim(reads, max, headers, req, v11, 0, Http.dc.start(), Nil{}):
  run(reads, max, headers, v11, limit, fits, req, 0, Http.dc.start(), Nil{}, {==}, Unit{}, (Unit{}, {==}), {==}, bound)

def first(+s: String, +reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, +limit: Nat,
    fits: MNat.le(limit, Lemmas.pow2(32n)), bound: Next.Room(Con{s, reads}, Nil{}, limit)) ->
    {Http.sv.frame.go(reads, max, headers, Http.sv.chunk(max, req, v11, 0, Http.dc.start(), Nil{}, Bytes.from_string(s))) ==
      Server.result(max, Http.dc.feed(Next.wire(Con{s, reads}), Http.dc.start(), "")) : Serve.Answer()}:
  start(Con{s, reads}, max, headers, req, v11, limit, fits, bound)
