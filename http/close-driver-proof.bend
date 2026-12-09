import Base
import ./pure.bend as Http
import ./body-concat-proof.bend as Body
import ./packed-input-proof.bend as Input
import ../bytes/bytes.bend as Local
import ../bytes/LAWS.bend as ByteLaws
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-proof.bend as Buffer
import ../bytes/canonical-model.bend as Model
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Accumulate the reads in the driver's newest-first order.
def pieces(+xs: List<&2, String>, +ps: Body.Pieces()) -> Body.Pieces():
  match xs:
    case Nil{}:
      ps
    case Con{s, rest}:
      pieces(rest, Con{(Local.count(s, 0), Packed.from_string(s)), ps})

def finish(closed: Bool, res: Http.Res, ps: List<&1, Bytes.Bytes>) -> Http.Frame:
  match closed:
    case False{}:
      Http.FrameMore{}
    case True{}:
      Http.rt.frame(Http.rv.done(res, ps, None{}))

def eof(+closed: Bool, +head: Bool, -res: Http.Res, -ps: List<&1, Bytes.Bytes>) ->
    {Http.rt.frame(Http.rv.end(closed, head, Http.RtMore{Http.RvBody{res, Http.RbClose{}, ps}})) == finish(closed, res, ps) : Http.Frame}:
  match closed:
    case False{}:
      {==}
    case True{}:
      {==}

def close_reads(+xs: List<&2, String>, +closed: Bool, +head: Bool, -res: Http.Res, +ps: Body.Pieces()) ->
    {Http.rt.frame(Http.rv.go(xs, closed, head, Http.RtMore{Http.RvBody{res, Http.RbClose{}, Body.buffers(ps)}})) ==
      finish(closed, res, Body.buffers(pieces(xs, ps))) : Http.Frame}:
  match xs:
    case Nil{}:
      eof(closed, head, res, Body.buffers(ps))
    case Con{+s, +rest}:
      %Equal.sym(Bytes.Bytes, Bytes.from_string(s), Input.pack(s), Input.from_pack(s)) :
        {Http.rt.frame(Http.rv.go(rest, closed, head, Http.RtMore{Http.RvBody{res, Http.RbClose{}, Con{_, Body.buffers(ps)}}})) ==
          finish(closed, res, Body.buffers(pieces(rest, Con{(Local.count(s, 0), Packed.from_string(s)), ps}))) : Http.Frame}
      close_reads(rest, closed, head, res, Con{(Local.count(s, 0), Packed.from_string(s)), ps})

def flatten(+xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{s, rest}:
      s ++ flatten(rest)

def ordered(+xs: List<&2, String>) -> Body.Pieces():
  match xs:
    case Nil{}:
      Nil{}
    case Con{s, rest}:
      Con{(Local.count(s, 0), Packed.from_string(s)), ordered(rest)}

def Piece() -> Data:
  +Sigma<U32, _ => Tree.Tree<U32>>

def ordered_reverse(+xs: List<&2, String>, +ps: Body.Pieces()) ->
    {Body.reversed(pieces(xs, ps)) == List.reverse.go(&2, Piece(), ps, ordered(xs)) : Body.Pieces()}:
  match xs:
    case Nil{}:
      {==}
    case Con{s, rest}:
      ordered_reverse(rest, Con{(Local.count(s, 0), Packed.from_string(s)), ps})

def ordered_text(+xs: List<&2, String>, +limit: Nat, +size: Input.TextBound(flatten(xs), limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Body.text(ordered(xs)) == Packed.mask(flatten(xs)) : String}:
  match xs:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      +tail = flatten(rest)
      %Equal.sym(String, Packed.mask(s ++ tail), Packed.mask(s) ++ Packed.mask(tail), Model.mask_append(s, tail)) :
        {Bytes.to_string(Input.pack(s)) ++ Body.text(ordered(rest)) == _ : String}
      %Equal.sym(String, Bytes.to_string(Input.pack(s)), Packed.mask(s), Input.from_octets(s, limit, Input.prefix_bound(s, tail, limit, size), fits)) :
        {_ ++ Body.text(ordered(rest)) == Packed.mask(s) ++ Packed.mask(tail) : String}
      Equal.cong(String, String, x => Packed.mask(s) ++ x, Body.text(ordered(rest)), Packed.mask(tail),
        ordered_text(rest, limit, Input.suffix_bound(s, tail, limit, size), fits))

def ordered_valid(+xs: List<&2, String>, +limit: Nat, +size: Input.TextBound(flatten(xs), limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    ByteLaws.all_canonical(Buffer.rl(ordered(xs))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+s, +rest}:
      +tail = flatten(rest)
      (Input.from_canonical(s, limit, Input.prefix_bound(s, tail, limit, size), fits),
        ordered_valid(rest, limit, Input.suffix_bound(s, tail, limit, size), fits))

def ordered_size(+xs: List<&2, String>, +limit: Nat, +size: Input.TextBound(flatten(xs), limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {ByteLaws.total(Buffer.rl(ordered(xs))) == String.length(flatten(xs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      +tail = flatten(rest)
      %Equal.sym(Nat, String.length(s ++ tail), Nat.add(String.length(s), String.length(tail)), Packed.length_append(s, tail)) :
        {Nat.add(U32.to_nat(Local.count(s, 0)), ByteLaws.total(Buffer.rl(ordered(rest)))) == _ : Nat}
      %Equal.sym(Nat, U32.to_nat(Local.count(s, 0)), String.length(s), Input.length_word(s, limit, Input.prefix_bound(s, tail, limit, size), fits)) :
        {Nat.add(_, ByteLaws.total(Buffer.rl(ordered(rest)))) == Nat.add(String.length(s), String.length(tail)) : Nat}
      Equal.cong(Nat, Nat, x => Nat.add(String.length(s), x), ByteLaws.total(Buffer.rl(ordered(rest))), String.length(tail),
        ordered_size(rest, limit, Input.suffix_bound(s, tail, limit, size), fits))

def assembly(+xs: List<&2, String>, +limit: Nat, +size: Input.TextBound(flatten(xs), limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Http.rb.body(Body.buffers(pieces(xs, Nil{}))) == Bytes.from_string(flatten(xs)) : Bytes.Bytes}:
  +ys = Body.reversed(pieces(xs, Nil{}))
  %Equal.sym(List<&1, Bytes.Bytes>, List.reverse(&1, Bytes.Bytes, Body.buffers(pieces(xs, Nil{}))), Body.buffers(ys),
      Body.reverse_buffers(pieces(xs, Nil{}), Nil{})) :
    {Bytes.concat(_) == Bytes.from_string(flatten(xs)) : Bytes.Bytes}
  %Equal.sym(Body.Pieces(), ys, ordered(xs), ordered_reverse(xs, Nil{})) :
    {Bytes.concat(Body.buffers(_)) == Bytes.from_string(flatten(xs)) : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, Bytes.concat(Body.buffers(ordered(xs))), Bytes.from_string(Body.text(ordered(xs))),
      Body.concat_repack(ordered(xs), limit, ordered_valid(xs, limit, size, fits),
        (%Equal.sym(Nat, ByteLaws.total(Buffer.rl(ordered(xs))), String.length(flatten(xs)), ordered_size(xs, limit, size, fits)) :
          MNat.lt(Nat.add(_, 3n), limit); size), fits)) :
    {_ == Bytes.from_string(flatten(xs)) : Bytes.Bytes}
  %Equal.sym(String, Body.text(ordered(xs)), Packed.mask(flatten(xs)), ordered_text(xs, limit, size, fits)) :
    {Bytes.from_string(_) == Bytes.from_string(flatten(xs)) : Bytes.Bytes}
  Input.mask_pack(flatten(xs), limit, size, fits)

def assembled(-res: Http.Res, -old: Bytes.Bytes, -combined: Bytes.Bytes, eq: {old == combined : Bytes.Bytes}) ->
    {Http.rt.frame(Http.rv.whole(res, old, None{})) == Http.rt.frame(Http.rv.whole(res, combined, None{})) : Http.Frame}:
  Equal.cong(Bytes.Bytes, Http.Frame, b => Http.rt.frame(Http.rv.whole(res, b, None{})), old, combined, eq)

def closed_reads(+xs: List<&2, String>, +head: Bool, -res: Http.Res, +limit: Nat, +size: Input.TextBound(flatten(xs), limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Http.rt.frame(Http.rv.go(xs, True{}, head, Http.RtMore{Http.RvBody{res, Http.RbClose{}, Nil{}}})) ==
      Http.rt.frame(Http.rv.whole(res, Bytes.from_string(flatten(xs)), None{})) : Http.Frame}:
  -ps = Body.buffers(pieces(xs, Nil{}))
  -b = Bytes.from_string(flatten(xs))
  Equal.trans(Http.Frame,
    Http.rt.frame(Http.rv.go(xs, True{}, head, Http.RtMore{Http.RvBody{res, Http.RbClose{}, Nil{}}})),
    finish(True{}, res, ps), Http.rt.frame(Http.rv.whole(res, b, None{})),
    close_reads(xs, True{}, head, res, Nil{}), assembled(res, Http.rb.body(ps), b, assembly(xs, limit, size, fits)))
