import Base
import ./pure.bend as Http
import ./body-concat-proof.bend as Body
import ./chunk-acc-proof.bend as Acc
import ./chunk-body-proof.bend as PartsBody
import ./chunk-cap-proof.bend as Cap
import ./chunk-parts-proof.bend as Parts
import ./chunk-size-proof.bend as Size
import ./chunk-view-proof.bend as View
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def hard() -> Nat:
  U32.to_nat(4294967295)

def joined(+xs: Body.Pieces(), +ys: Body.Pieces(), fx: Parts.Facts(xs), fy: Parts.Facts(ys)) -> Parts.Facts(PartsBody.join(xs, ys)):
  (cx, ex) = fx
  (cy, ey) = fy
  (PartsBody.join_canonical(xs, ys, cx, cy), Acc.join_exact(xs, ys, ex, ey))

def exact(+xs: Body.Pieces(), fs: Parts.Facts(xs)) -> PartsBody.Exact(xs):
  (canon, len) = fs
  len

def total(+n: U32, +xs: Body.Pieces(), +ys: Body.Pieces(), old: {U32.to_nat(n) == PartsBody.total(ys) : Nat},
    len: PartsBody.Exact(PartsBody.join(xs, ys))) ->
    {Nat.add(U32.to_nat(n), PartsBody.total(xs)) == String.length(View.body_rev(Body.buffers(PartsBody.join(xs, ys)))) : Nat}:
  +a = PartsBody.total(xs)
  +b = PartsBody.total(ys)
  %Equal.sym(Nat, U32.to_nat(n), b, old) : {Nat.add(_, a) == String.length(View.body_rev(Body.buffers(PartsBody.join(xs, ys)))) : Nat}
  %Equal.sym(Nat, String.length(View.body_rev(Body.buffers(PartsBody.join(xs, ys)))), PartsBody.total(PartsBody.join(xs, ys)), len) :
    {Nat.add(b, a) == _ : Nat}
  %Equal.sym(Nat, PartsBody.total(PartsBody.join(xs, ys)), Nat.add(a, b), PartsBody.join_total(xs, ys)) : {Nat.add(b, a) == _ : Nat}
  MNat.add_comm(b, a)

def move(-max: Nat, -cap: Nat, -req: Http.Req, -v11: Bool, -st: Http.Dc, -rest: Bytes.Bytes, -ps: List<&1, Bytes.Bytes>,
    -a: Nat, -b: Nat, eq: {a == b : Nat}) ->
    {Http.sv.chunk.total(max, cap, a, req, v11, st, ps, rest) == Http.sv.chunk.total(max, cap, b, req, v11, st, ps, rest) : Http.Turn}:
  Equal.cong(Nat, Http.Turn, k => Http.sv.chunk.total(max, cap, k, req, v11, st, ps, rest), a, b, eq)

def ready_at(+max: Nat, +cap: Nat, -req: Http.Req, +v11: Bool, +n: U32, +st: Http.Dc, -rest: Bytes.Bytes,
    +xs: Body.Pieces(), +ys: Body.Pieces(), old: {U32.to_nat(n) == PartsBody.total(ys) : Nat}, len: PartsBody.Exact(PartsBody.join(xs, ys))) ->
    {Http.sv.chunk.counted.at(max, cap, req, v11, n, st, rest, Http.sv.chunk.parts(Body.buffers(xs), Body.buffers(ys))) ==
      Http.sv.chunk.total(max, cap, String.length(View.body_rev(Body.buffers(PartsBody.join(xs, ys)))), req, v11, st, Body.buffers(PartsBody.join(xs, ys)), rest) : Http.Turn}:
  +zs = PartsBody.join(xs, ys)
  -w = String.length(View.body_rev(Body.buffers(zs)))
  %Equal.sym(List<&1, Bytes.Bytes> & Nat, Http.sv.chunk.parts(Body.buffers(xs), Body.buffers(ys)),
      (Body.buffers(zs), PartsBody.total(xs)), Parts.counted(xs, ys)) :
    {Http.sv.chunk.counted.at(max, cap, req, v11, n, st, rest, _) ==
      Http.sv.chunk.total(max, cap, w, req, v11, st, Body.buffers(zs), rest) : Http.Turn}
  move(max, cap, req, v11, st, rest, Body.buffers(zs), Nat.add(U32.to_nat(n), PartsBody.total(xs)), w, total(n, xs, ys, old, len))

def ready(+max: Nat, -req: Http.Req, +v11: Bool, +n: U32, +st: Http.Dc, -rest: Bytes.Bytes,
    +xs: Body.Pieces(), +ys: Body.Pieces(), old: {U32.to_nat(n) == PartsBody.total(ys) : Nat}, len: PartsBody.Exact(PartsBody.join(xs, ys))) ->
    {Http.sv.chunk.decoded(max, req, v11, n, Body.buffers(ys), Http.Ck{st, Body.buffers(xs), rest}) ==
      Http.sv.chunk.total(max, hard(), String.length(View.body_rev(Body.buffers(PartsBody.join(xs, ys)))), req, v11, st, Body.buffers(PartsBody.join(xs, ys)), rest) : Http.Turn}:
  ready_at(max, hard(), req, v11, n, st, rest, xs, ys, old, len)

def fits_count(+ps: Body.Pieces(), +limit: Nat, eq: PartsBody.Exact(ps),
    bound: MNat.lt(Nat.add(String.length(View.body_rev(Body.buffers(ps))), 3n), limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {U32.to_nat(U32.from_nat(String.length(View.body_rev(Body.buffers(ps))))) == PartsBody.total(ps) : Nat}:
  +len = String.length(View.body_rev(Body.buffers(ps)))
  %eq : {U32.to_nat(U32.from_nat(len)) == _ : Nat}
  Lemmas.u32_to_from_nat(len, MNat.lt_of_lt_of_le(len, limit, Lemmas.pow2(32n),
    MNat.lt_of_le_of_lt(len, Nat.add(len, 3n), limit, MNat.le_add_right(len, 3n), bound), fits))
