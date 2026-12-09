import Base
import ./pure.bend as Http
import ./head-proof.bend as Head
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def done(+xs: List<&2, String>, closed: Bool, +head: Bool, -res: Http.Res, -rest: Maybe<&1, Bytes.Bytes>) ->
    {Http.rv.go(xs, closed, head, Http.RtDone{res, rest}) == Http.RtDone{res, rest} : Http.Rt}:
  match xs closed:
    case Nil{} False{}:
      {==}
    case Nil{} True{}:
      {==}
    case Con{h, t} _:
      {==}

def bad(+xs: List<&2, String>, closed: Bool, +head: Bool) ->
    {Http.rv.go(xs, closed, head, Http.RtBad{}) == Http.RtBad{} : Http.Rt}:
  match xs closed:
    case Nil{} False{}:
      {==}
    case Nil{} True{}:
      {==}
    case Con{h, t} _:
      {==}

# Feed a list of reads at once or in two batches; only the last batch applies EOF.
def batches(+xs: List<&2, String>, +ys: List<&2, String>, +closed: Bool, +head: Bool, t: Http.Rt) ->
    {Http.rv.go(List.append(&2, String, xs, ys), closed, head, t) ==
      Http.rv.go(ys, closed, head, Http.rv.go(xs, False{}, head, t)) : Http.Rt}:
  match xs:
    case Nil{}:
      {==}
    case Con{piece, tail}:
      match t:
        case Http.RtMore{rv}:
          batches(tail, ys, closed, head, Http.rv.step(False{}, head, rv, Bytes.from_string(piece)))
        case Http.RtBad{}:
          Equal.sym(Http.Rt, Http.rv.go(ys, closed, head, Http.RtBad{}), Http.RtBad{}, bad(ys, closed, head))
        case Http.RtDone{res, rest}:
          Equal.sym(Http.Rt, Http.rv.go(ys, closed, head, Http.RtDone{res, rest}), Http.RtDone{res, rest},
            done(ys, closed, head, res, rest))

def no_done(f: Http.Frame) -> Type:
  match f:
    case Http.FrameDone{r}:
      Empty
    case Http.FrameMore{}:
      Unit
    case Http.FrameBad{}:
      Unit

def after_done(+ys: List<&2, String>, +closed: Bool, +head: Bool, t: Http.Rt, -res: Http.Res,
    eq: {Http.rt.frame(t) == Http.FrameDone{res} : Http.Frame}) ->
    {Http.rt.frame(Http.rv.go(ys, closed, head, t)) == Http.FrameDone{res} : Http.Frame}:
  match t:
    case Http.RtDone{r, tail}:
      %Equal.sym(Http.Rt, Http.rv.go(ys, closed, head, Http.RtDone{r, tail}), Http.RtDone{r, tail},
          done(ys, closed, head, r, tail)) :
        {Http.rt.frame(_) == Http.FrameDone{res} : Http.Frame}
      eq
    case Http.RtBad{}:
      contradiction : Empty = (
        %eq : no_done(_)
        Unit{})
      Head.absurd({Http.rt.frame(Http.rv.go(ys, closed, head, Http.RtBad{})) == Http.FrameDone{res} : Http.Frame}, contradiction)
    case Http.RtMore{rv}:
      contradiction : Empty = (
        %eq : no_done(_)
        Unit{})
      Head.absurd({Http.rt.frame(Http.rv.go(ys, closed, head, Http.RtMore{rv})) == Http.FrameDone{res} : Http.Frame}, contradiction)

def stable(+xs: List<&2, String>, +ys: List<&2, String>, +closed: Bool, +head: Bool, -res: Http.Res,
    eq: {Http.res.frame(xs, False{}, head) == Http.FrameDone{res} : Http.Frame}) ->
    {Http.res.frame(List.append(&2, String, xs, ys), closed, head) == Http.FrameDone{res} : Http.Frame}:
  %Equal.sym(Http.Rt, Http.rv.go(List.append(&2, String, xs, ys), closed, head, Http.RtMore{Http.rv.start()}),
    Http.rv.go(ys, closed, head, Http.rv.go(xs, False{}, head, Http.RtMore{Http.rv.start()})),
    batches(xs, ys, closed, head, Http.RtMore{Http.rv.start()})) :
    {Http.rt.frame(_) == Http.FrameDone{res} : Http.Frame}
  after_done(ys, closed, head, Http.rv.go(xs, False{}, head, Http.RtMore{Http.rv.start()}), res, eq)
