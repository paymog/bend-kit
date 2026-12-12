import Base
import ./roundtrip-model.bend as M
import ./split-pieces-proof.bend as P
import ./field-window-proof.bend as W
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def Layout(+txt: String, +m: U32, +last: U32, cuts: List<&2, U32>, reversed: List<&2, String>) -> Data:
  match cuts reversed:
    case Nil{} Con{+h, Nil{}}:
      {P.Raw(txt, 0, last) == h : String}
    case Con{+j, t} Con{+h, hs}:
      +Sigma<{P.Raw(txt, U32.add(j, m), U32.sub(U32.sub(last, j), m)) == h : String}, _ => Layout(txt, m, j, t, hs)>
    case _ _: Empty

def Finish(+txt: String, +m: U32, +last: U32, +cuts: List<&2, U32>, +reversed: List<&2, String>, +prior: String, +acc: List<&2, String>) -> Data:
  {P.inner(txt, cuts, last, m, Bytes.from_string(prior), M.bytes.row(acc)) ==
    M.bytes.row(List.reverse.go(&2, String, reversed, prior <> acc)) : List<&1, Bytes.Bytes>}

def finish.step(+txt: String, +m: U32, +last: U32, +j: U32, +cuts: List<&2, U32>, +h: String, +hs: List<&2, String>, +prior: String, +acc: List<&2, String>,
  e: {P.Raw(txt, U32.add(j, m), U32.sub(U32.sub(last, j), m)) == h : String}, done: Finish(txt, m, j, cuts, hs, h, prior <> acc)) ->
  Finish(txt, m, last, j <> cuts, h <> hs, prior, acc):
  %Equal.sym(String, P.Raw(txt, U32.add(j, m), U32.sub(U32.sub(last, j), m)), h, e) :
    {P.inner(txt, cuts, j, m, Bytes.from_string(_), M.bytes.row(prior <> acc)) == M.bytes.row(List.reverse.go(&2, String, hs, h <> prior <> acc)) : List<&1, Bytes.Bytes>}
  done

def finish(+cuts: List<&2, U32>, +reversed: List<&2, String>, +txt: String, +m: U32, +last: U32, +prior: String, +acc: List<&2, String>, h: Layout(txt, m, last, cuts, reversed)) ->
  Finish(txt, m, last, cuts, reversed, prior, acc):
  match cuts reversed:
    case Nil{} Con{+x, Nil{}}:
      %Equal.sym(String, P.Raw(txt, 0, last), x, h) :
        {Bytes.from_string(_) <> M.bytes.row(prior <> acc) == M.bytes.row(x <> prior <> acc) : List<&1, Bytes.Bytes>}
      {==}
    case Con{+j, +rest} Con{+x, +xs}:
      (one, tail) = h
      finish.step(txt, m, last, j, rest, x, xs, prior, acc, one, finish(rest, xs, txt, m, j, x, prior <> acc, tail))
    case Nil{} Nil{}:
      Empty.absurd(Finish(txt, m, last, Nil{}, Nil{}, prior, acc), h)
    case Nil{} Con{+x, Con{+y, +ys}}:
      Empty.absurd(Finish(txt, m, last, Nil{}, x <> y <> ys, prior, acc), h)
    case Con{+j, +t} Nil{}:
      Empty.absurd(Finish(txt, m, last, j <> t, Nil{}, prior, acc), h)

def nonempty(+txt: String, +m: U32, +len: U32, +j: U32, +cuts: List<&2, U32>, +last: String, +earlier: List<&2, String>, h: Layout(txt, m, len, j <> cuts, last <> earlier)) ->
  {P.pieces(txt, j <> cuts, len, m) == M.bytes.row(List.reverse(&2, String, last <> earlier)) : List<&1, Bytes.Bytes>}:
  (one, tail) = h
  %Equal.sym(String, P.Raw(txt, U32.add(j, m), U32.sub(U32.sub(len, j), m)), last, one) :
    {P.inner(txt, cuts, j, m, Bytes.from_string(_), Nil{}) == M.bytes.row(List.reverse.go(&2, String, earlier, [last])) : List<&1, Bytes.Bytes>}
  finish(cuts, earlier, txt, m, j, last, Nil{}, tail)

def whole(+txt: String, +len: U32, h: {U32.to_nat(len) == String.length(txt) : Nat}) -> {P.Raw(txt, 0, len) == txt : String}:
  %Equal.sym(Nat, U32.to_nat(len), String.length(txt), h) : {String.take(String.drop(txt, 0n), _) == txt : String}
  %Packed.append_nil(txt) : {String.take(String.drop(_, 0n), String.length(txt)) == txt : String}
  W.text(SNil{}, txt, SNil{})

def complete(+txt: String, +m: U32, +len: U32, +cuts: List<&2, U32>, +rev: List<&2, String>,
  n: {U32.to_nat(len) == String.length(txt) : Nat}, h: Layout(txt, m, len, cuts, rev)) ->
  {P.pieces(txt, cuts, len, m) == M.bytes.row(List.reverse(&2, String, rev)) : List<&1, Bytes.Bytes>}:
  match cuts rev:
    case Nil{} Con{+x, Nil{}}:
      %Equal.trans(String, txt, P.Raw(txt, 0, len), x, Equal.sym(String, P.Raw(txt, 0, len), txt, whole(txt, len, n)), h) : {[Bytes.from_string(txt)] == [Bytes.from_string(_)] : List<&1, Bytes.Bytes>}
      {==}
    case Con{+j, +rest} Con{+x, +xs}: nonempty(txt, m, len, j, rest, x, xs, h)
    case Nil{} Nil{}:
      Empty.absurd({P.pieces(txt, Nil{}, len, m) == Nil{} : List<&1, Bytes.Bytes>}, h)
    case Nil{} Con{+x, Con{+y, +ys}}:
      Empty.absurd({P.pieces(txt, Nil{}, len, m) == M.bytes.row(List.reverse(&2, String, x <> y <> ys)) : List<&1, Bytes.Bytes>}, h)
    case Con{+j, +rest} Nil{}:
      Empty.absurd({P.pieces(txt, j <> rest, len, m) == Nil{} : List<&1, Bytes.Bytes>}, h)
