import Base
import ./pure.bend as Http
import ./chunk-view-proof.bend as View
import ./chunk-body-proof.bend as PartsBody
import ./body-concat-proof.bend as Body
import ./head-resume-proof.bend as Head
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def extend(o: Http.Dco, tail: String) -> Http.Dco:
  Http.Dco{st, acc, rest} = o
  Http.Dco{st, acc ++ tail, rest}

def feed(+wire: String, +st: Http.Dc, +acc: String, +tail: String) ->
    {Http.dc.feed(wire, st, acc ++ tail) == extend(Http.dc.feed(wire, st, acc), tail) : Http.Dco}:
  match wire:
    case SNil{}:
      {==}
    case SCon{h, t}:
      match st:
        case Http.DcDone{}:
          {==}
        case Http.DcBad{}:
          {==}
        case Http.DcData{k}:
          feed(t, Http.dc.data(k, 1), SCon{h, acc}, tail)
        case Http.DcSize{a, b}:
          feed(t, Http.dc.step(Http.DcSize{a, b}, Http.dc.byte(h)), acc, tail)
        case Http.DcExt{a}:
          feed(t, Http.dc.step(Http.DcExt{a}, Http.dc.byte(h)), acc, tail)
        case Http.DcSizeLf{a}:
          feed(t, Http.dc.step(Http.DcSizeLf{a}, Http.dc.byte(h)), acc, tail)
        case Http.DcDataCr{}:
          feed(t, Http.dc.step(Http.DcDataCr{}, Http.dc.byte(h)), acc, tail)
        case Http.DcDataLf{}:
          feed(t, Http.dc.step(Http.DcDataLf{}, Http.dc.byte(h)), acc, tail)
        case Http.DcTr{j}:
          feed(t, Http.dc.step(Http.DcTr{j}, Http.dc.byte(h)), acc, tail)

def reverse_go_tail(+s: String, +a: String, +b: String) ->
    {String.reverse.go(s, a ++ b) == String.reverse.go(s, a) ++ b : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      reverse_go_tail(t, SCon{h, a}, b)

def joined(+xs: Body.Pieces(), +ys: Body.Pieces()) ->
    {View.body_rev(Body.buffers(PartsBody.join(xs, ys))) == View.body_rev(Body.buffers(xs)) ++ View.body_rev(Body.buffers(ys)) : String}:
  match xs:
    case Nil{}:
      {==}
    case Con{Tuple{+n, +t}, +rest}:
      +s = Bytes.to_string(Head.Buf(n, t))
      +a = View.body_rev(Body.buffers(rest))
      +b = View.body_rev(Body.buffers(ys))
      %Equal.sym(String, View.body_rev(Body.buffers(PartsBody.join(rest, ys))), a ++ b, joined(rest, ys)) :
        {String.reverse.go(s, _) == String.reverse.go(s, a) ++ b : String}
      reverse_go_tail(s, a, b)

def go_view(+st: Http.Dc, +a: String, +b: String, -rest: String) ->
    {View.view_of(st, a ++ b, rest) == extend(View.view_of(st, a, rest), b) : Http.Dco}:
  match st:
    case Http.DcBad{}:
      {==}
    case Http.DcDone{}:
      {==}
    case Http.DcSize{a0, flag}:
      {==}
    case Http.DcExt{a0}:
      {==}
    case Http.DcSizeLf{a0}:
      {==}
    case Http.DcData{k}:
      {==}
    case Http.DcDataCr{}:
      {==}
    case Http.DcDataLf{}:
      {==}
    case Http.DcTr{j}:
      {==}

def join_view(+st: Http.Dc, +xs: Body.Pieces(), +ys: Body.Pieces(), -rest: Bytes.Bytes) ->
    {View.view(Http.Ck{st, Body.buffers(PartsBody.join(xs, ys)), rest}) ==
      extend(View.view(Http.Ck{st, Body.buffers(xs), rest}), View.body_rev(Body.buffers(ys))) : Http.Dco}:
  %Equal.sym(String, View.body_rev(Body.buffers(PartsBody.join(xs, ys))), View.body_rev(Body.buffers(xs)) ++ View.body_rev(Body.buffers(ys)), joined(xs, ys)) :
    {View.view_of(st, _, Bytes.to_string(rest)) == extend(View.view(Http.Ck{st, Body.buffers(xs), rest}), View.body_rev(Body.buffers(ys))) : Http.Dco}
  go_view(st, View.body_rev(Body.buffers(xs)), View.body_rev(Body.buffers(ys)), Bytes.to_string(rest))

def join_exact(+xs: Body.Pieces(), +ys: Body.Pieces(), ex: PartsBody.Exact(xs), ey: PartsBody.Exact(ys)) ->
    PartsBody.Exact(PartsBody.join(xs, ys)):
  +a = View.body_rev(Body.buffers(xs))
  +b = View.body_rev(Body.buffers(ys))
  %Equal.sym(String, View.body_rev(Body.buffers(PartsBody.join(xs, ys))), a ++ b, joined(xs, ys)) :
    {String.length(_) == PartsBody.total(PartsBody.join(xs, ys)) : Nat}
  %Equal.sym(Nat, String.length(a ++ b), Nat.add(String.length(a), String.length(b)), Packed.length_append(a, b)) :
    {_ == PartsBody.total(PartsBody.join(xs, ys)) : Nat}
  %Equal.sym(Nat, String.length(a), PartsBody.total(xs), ex) : {Nat.add(_, String.length(b)) == PartsBody.total(PartsBody.join(xs, ys)) : Nat}
  %Equal.sym(Nat, String.length(b), PartsBody.total(ys), ey) : {Nat.add(PartsBody.total(xs), _) == PartsBody.total(PartsBody.join(xs, ys)) : Nat}
  Equal.sym(Nat, PartsBody.total(PartsBody.join(xs, ys)), Nat.add(PartsBody.total(xs), PartsBody.total(ys)), PartsBody.join_total(xs, ys))
