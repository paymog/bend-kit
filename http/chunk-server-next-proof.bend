import Base
import ./pure.bend as Http
import ./body-concat-proof.bend as Body
import ./chunk-proof.bend as Chunk
import ./chunk-body-proof.bend as PartsBody
import ./chunk-parts-proof.bend as Parts
import ./chunk-server-proof.bend as Server
import ./chunk-server-count-proof.bend as Count
import ./chunk-size-proof.bend as Size
import ./chunk-step-proof.bend as Step
import ./chunk-view-proof.bend as View
import ./close-driver-proof.bend as Close
import ./serve-proof.bend as Serve
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def wire(+reads: Serve.Pieces()) -> String:
  Packed.mask(Close.flatten(reads))

def Claim(+reads: Serve.Pieces(), +max: Nat, +headers: U32, -req: Http.Req, +v11: Bool, +n: U32, +st: Http.Dc,
    -ps: List<&1, Bytes.Bytes>) -> Type:
  {Http.sv.frame.go(reads, max, headers, Http.TurnMore{Http.SvChunk{req, v11, n, st, ps}, False{}}) ==
    Server.result(max, Http.dc.feed(wire(reads), st, View.body_rev(ps))) : Serve.Answer()}

def Induction(+reads: Serve.Pieces(), +max: Nat, +headers: U32, +v11: Bool, +limit: Nat) -> Type:
  @req:Http.Req -> @n:U32 -> @st:Http.Dc -> @ps:Body.Pieces() -> {Http.dc.live(st) == True{} : Bool} -> Step.valid(st) -> Parts.Facts(ps) ->
    {U32.to_nat(n) == PartsBody.total(ps) : Nat} ->
    Size.Budget(String.length(Close.flatten(reads)), String.length(View.body_rev(Body.buffers(ps))), limit) ->
    Claim(reads, max, headers, req, v11, n, st, Body.buffers(ps))

def val(+st: Http.Dc, +ps: Body.Pieces(), rest: Bytes.Bytes) -> Http.Dco:
  View.view_of(st, View.body_rev(Body.buffers(ps)), Bytes.to_string(rest))

def amount(+ps: Body.Pieces()) -> U32:
  U32.from_nat(String.length(View.body_rev(Body.buffers(ps))))

def Room(+reads: Serve.Pieces(), +ps: Body.Pieces(), +limit: Nat) -> Data:
  Size.Budget(String.length(Close.flatten(reads)), String.length(View.body_rev(Body.buffers(ps))), limit)

def Project(+reject: Bool, +reads: Serve.Pieces(), +max: Nat, +headers: U32, -req: Http.Req, +v11: Bool, +st: Http.Dc, +ps: Body.Pieces(),
    -rest: Bytes.Bytes) -> Type:
  {Http.sv.frame.go(reads, max, headers, Http.sv.chunk.cap(reject, req, v11, amount(ps), st, Body.buffers(ps), rest)) ==
    Server.result(max, Chunk.resume(val(st, ps, rest), wire(reads))) : Serve.Answer()}

def rejected(+reads: Serve.Pieces(), +max: Nat, +o: Http.Dco,
    big: {Server.oversize(max, o) == True{} : Bool}) ->
    {Server.result(max, Chunk.resume(o, wire(reads))) == None{} : Serve.Answer()}:
  Server.reject(max, Chunk.resume(o, wire(reads)),
    MNat.lt_of_lt_of_le(max, Size.size(o), Size.size(Chunk.resume(o, wire(reads))), big, Size.resume_grows(o, wire(reads))))

def done(+reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, +ps: Body.Pieces(), rest: Bytes.Bytes,
    +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)), fs: Parts.Facts(ps), budget: Room(reads, ps, limit),
    okay: {Nat.is_lt(max, String.length(View.body_rev(Body.buffers(ps)))) == False{} : Bool}) ->
    Project(False{}, reads, max, headers, req, v11, Http.DcDone{}, ps, rest):
  +acc = View.body_rev(Body.buffers(ps))
  %Equal.sym(Bool, Nat.is_lt(max, String.length(acc)), False{}, okay) :
    {Http.sv.frame.go(reads, max, headers, Http.sv.body(req, v11, Body.buffers(ps), rest)) ==
      Server.picked(_, acc, Bytes.to_string(rest) ++ wire(reads)) : Serve.Answer()}
  Server.done(reads, max, headers, req, rest, v11, ps, limit, fits, fs,
    Size.used_bound(String.length(Close.flatten(reads)), String.length(acc), limit, budget))

def next(+reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, +st: Http.Dc, +ps: Body.Pieces(),
    +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)), valid: Step.valid(st), active: {Http.dc.live(st) == True{} : Bool},
    canon: PartsBody.canonical(ps), +eq: PartsBody.Exact(ps), +budget: Room(reads, ps, limit), ih: Induction(reads, max, headers, v11, limit)) ->
    Claim(reads, max, headers, req, v11, amount(ps), st, Body.buffers(ps)):
  ih(req, amount(ps), st, ps, active, valid, (canon, eq), Count.fits_count(ps, limit, eq,
    Size.used_bound(String.length(Close.flatten(reads)), String.length(View.body_rev(Body.buffers(ps))), limit, budget), fits), budget)

def checked(reject: Bool, +reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, +st: Http.Dc, +ps: Body.Pieces(),
    rest: Bytes.Bytes, +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)), valid: Step.valid(st), canon: PartsBody.canonical(ps),
    eq: PartsBody.Exact(ps), budget: Room(reads, ps, limit),
    bit: {Nat.is_lt(max, String.length(View.body_rev(Body.buffers(ps)))) == reject : Bool},
    sized: {Size.size(val(st, ps, rest)) == String.length(View.body_rev(Body.buffers(ps))) : Nat},
    ih: Induction(reads, max, headers, v11, limit)) -> Project(reject, reads, max, headers, req, v11, st, ps, rest):
  match reject:
    case True{}:
      +tag = View.body_rev(Body.buffers(ps))
      +out = val(st, ps, rest)
      Equal.trans(Serve.Answer(), Http.sv.frame.go(reads, max, headers, Http.TurnFail{413}), None{}, Server.result(max, Chunk.resume(out, wire(reads))),
        Server.fail(reads, max, headers, 413), Equal.sym(Serve.Answer(), Server.result(max, Chunk.resume(out, wire(reads))), None{},
          rejected(reads, max, out, (%Equal.sym(Nat, Size.size(out), String.length(tag), sized) : {Nat.is_lt(max, _) == True{} : Bool}; bit))))
    case False{}:
      match st:
        case Http.DcDone{}:
          done(reads, max, headers, req, v11, ps, rest, limit, fits, (canon, eq), budget, bit)
        case Http.DcBad{}:
          Server.fail(reads, max, headers, 400)
        case Http.DcSize{a, b}:
          next(reads, max, headers, req, v11, Http.DcSize{a, b}, ps, limit, fits, valid, {==}, canon, eq, budget, ih)
        case Http.DcExt{a}:
          next(reads, max, headers, req, v11, Http.DcExt{a}, ps, limit, fits, valid, {==}, canon, eq, budget, ih)
        case Http.DcSizeLf{a}:
          next(reads, max, headers, req, v11, Http.DcSizeLf{a}, ps, limit, fits, valid, {==}, canon, eq, budget, ih)
        case Http.DcData{k}:
          next(reads, max, headers, req, v11, Http.DcData{k}, ps, limit, fits, valid, {==}, canon, eq, budget, ih)
        case Http.DcDataCr{}:
          next(reads, max, headers, req, v11, Http.DcDataCr{}, ps, limit, fits, valid, {==}, canon, eq, budget, ih)
        case Http.DcDataLf{}:
          next(reads, max, headers, req, v11, Http.DcDataLf{}, ps, limit, fits, valid, {==}, canon, eq, budget, ih)
        case Http.DcTr{j}:
          next(reads, max, headers, req, v11, Http.DcTr{j}, ps, limit, fits, valid, {==}, canon, eq, budget, ih)

def sized(+st: Http.Dc, +s: String, -rest: String) -> {Size.size(View.view_of(st, s, rest)) == String.length(s) : Nat}:
  match st:
    case Http.DcDone{}:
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

def project(+reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, +st: Http.Dc, +ps: Body.Pieces(),
    rest: Bytes.Bytes, +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)), valid: Step.valid(st), fs: Parts.Facts(ps), budget: Room(reads, ps, limit),
    ih: Induction(reads, max, headers, v11, limit)) ->
    Project(Nat.is_lt(max, String.length(View.body_rev(Body.buffers(ps)))), reads, max, headers, req, v11, st, ps, rest):
  (canon, len) = fs
  +s = View.body_rev(Body.buffers(ps))
  checked(Nat.is_lt(max, String.length(s)), reads, max, headers, req, v11, st, ps,
    rest, limit, fits, valid, canon, len, budget, {==}, sized(st, s, Bytes.to_string(rest)), ih)

def or_false(b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cap_bit(+max: Nat, +n: Nat, roundtrip: {U32.to_nat(U32.from_nat(n)) == n : Nat}) ->
    {Bool.or(Nat.is_lt(max, n), Bool.not(Nat.is_le(n, U32.to_nat(U32.from_nat(n))))) == Nat.is_lt(max, n) : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, roundtrip) :
    {Bool.or(Nat.is_lt(max, n), Bool.not(Nat.is_le(n, _))) == Nat.is_lt(max, n) : Bool}
  %Equal.sym(Bool, Nat.is_le(n, n), True{}, MNat.le_refl(n)) :
    {Bool.or(Nat.is_lt(max, n), Bool.not(_)) == Nat.is_lt(max, n) : Bool}
  or_false(Nat.is_lt(max, n))

def project_total(+reads: Serve.Pieces(), +max: Nat, +headers: U32, req: Http.Req, +v11: Bool, +st: Http.Dc, +ps: Body.Pieces(),
    rest: Bytes.Bytes, +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), valid: Step.valid(st), fs: Parts.Facts(ps), +budget: Room(reads, ps, limit),
    ih: Induction(reads, max, headers, v11, limit)) ->
    {Http.sv.frame.go(reads, max, headers, Http.sv.chunk.total(max, String.length(View.body_rev(Body.buffers(ps))), req, v11, st, Body.buffers(ps), rest)) ==
      Server.result(max, Chunk.resume(val(st, ps, rest), wire(reads))) : Serve.Answer()}:
  +n = String.length(View.body_rev(Body.buffers(ps)))
  +small = Size.used_bound(String.length(Close.flatten(reads)), n, limit, budget)
  +roundtrip = Lemmas.u32_to_from_nat(n, MNat.lt_of_lt_of_le(n, limit, Lemmas.pow2(32n),
    MNat.lt_of_le_of_lt(n, Nat.add(n, 3n), limit, MNat.le_add_right(n, 3n), small), fits))
  %Equal.sym(Bool, Bool.or(Nat.is_lt(max, n), Bool.not(Nat.is_le(n, U32.to_nat(U32.from_nat(n))))), Nat.is_lt(max, n), cap_bit(max, n, roundtrip)) :
    Project(_, reads, max, headers, req, v11, st, ps, rest)
  project(reads, max, headers, req, v11, st, ps, rest, limit, fits, valid, fs, budget, ih)
