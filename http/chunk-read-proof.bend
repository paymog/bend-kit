import Base
import ./pure.bend as Http
import ./chunk-compose-proof.bend as Compose
import ./chunk-step-proof.bend as Step
import ./chunk-size-proof.bend as Size
import ./chunk-parts-proof.bend as Parts
import ./chunk-view-proof.bend as View
import ./body-concat-proof.bend as Body
import ./packed-input-proof.bend as Input
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def next(+read: String, st: Http.Dc, old: List<&1, Bytes.Bytes>) -> Http.Ck:
  Http.ck(Bytes.from_string(read), st, old)

def model(+read: String, st: Http.Dc, old: List<&1, Bytes.Bytes>) -> Http.Dco:
  Http.dc.feed(Packed.mask(read), st, View.body_rev(old))

def observe(+read: String, +st: Http.Dc, old: List<&1, Bytes.Bytes>, +limit: Nat, +inbound: Input.TextBound(read, limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)), valid: Step.valid(st)) ->
    {View.view(next(read, st, old)) == model(read, st, old) : Http.Dco}:
  %Equal.sym(Bytes.Bytes, Bytes.from_string(read), Input.pack(read), Input.from_pack(read)) :
    {View.view(Http.ck(_, st, old)) == model(read, st, old) : Http.Dco}
  %Input.from_octets(read, limit, inbound, fits) :
    {View.view(Http.ck(Input.pack(read), st, old)) == Http.dc.feed(_, st, View.body_rev(old)) : Http.Dco}
  Compose.refine_text(Local.count(read, 0), Packed.from_string(read), st, old,
    Input.from_canonical(read, limit, inbound, fits), limit, Input.from_bounded(read, limit, inbound, fits), fits, valid)

def parts_of(+read: String, +st: Http.Dc, -old: List<&1, Bytes.Bytes>, +xs: Body.Pieces(), +limit: Nat,
    +inbound: Input.TextBound(read, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    witness: {Body.buffers(xs) == old : List<&1, Bytes.Bytes>} & Parts.Facts(xs)) -> Parts.Out(next(read, st, old)):
  (eq, fs) = witness
  %eq : Parts.Out(next(read, st, _))
  %Equal.sym(Bytes.Bytes, Bytes.from_string(read), Input.pack(read), Input.from_pack(read)) : Parts.Out(Http.ck(_, st, Body.buffers(xs)))
  Parts.decode(Local.count(read, 0), Packed.from_string(read), st, xs, limit,
    Input.from_canonical(read, limit, inbound, fits), Input.from_bounded(read, limit, inbound, fits), fits, fs)

def parts(+read: String, +st: Http.Dc, -old: List<&1, Bytes.Bytes>, +limit: Nat, inbound: Input.TextBound(read, limit),
    fits: MNat.le(limit, Lemmas.pow2(32n)), witness: Parts.Parts(old)) -> Parts.Out(next(read, st, old)):
  (+xs, fs) = witness
  parts_of(read, st, old, xs, limit, inbound, fits, fs)

def valid(+read: String, +st: Http.Dc, -old: List<&1, Bytes.Bytes>, was: Step.valid(st),
    eq: {View.view(next(read, st, old)) == model(read, st, old) : Http.Dco}) ->
    Step.valid(Compose.state(View.view(next(read, st, old)))):
  %Equal.sym(Http.Dco, View.view(next(read, st, old)), model(read, st, old), eq) : Step.valid(Compose.state(_))
  Compose.feed_valid(Packed.mask(read), st, View.body_rev(old), was)

def budget(+read: String, +tail: String, +st: Http.Dc, old: List<&1, Bytes.Bytes>, +limit: Nat,
    was: Size.Budget(String.length(read ++ tail), String.length(View.body_rev(old)), limit),
    eq: {View.view(next(read, st, old)) == model(read, st, old) : Http.Dco}) ->
    Size.Budget(String.length(tail), Size.size(View.view(next(read, st, old))), limit):
  %Equal.sym(Http.Dco, View.view(next(read, st, old)), model(read, st, old), eq) : Size.Budget(String.length(tail), Size.size(_), limit)
  +acc = View.body_rev(old)
  Size.budget_next(read, tail, String.length(acc), Http.dc.feed(Packed.mask(read), st, acc), limit, was, Size.feed(Packed.mask(read), st, acc))
