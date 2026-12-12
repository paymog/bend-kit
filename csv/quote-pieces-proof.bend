import Base
import ./csv.bend as C
import ./roundtrip-model.bend as M
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def forward(xs: List<&2, String>, +tail: String) -> String:
  match xs:
    case Nil{}: tail
    case Con{h, t}: h ++ forward(t, tail)

def render(xs: List<&2, String>, +tail: String) -> String:
  match xs:
    case Nil{}: tail
    case Con{h, t}: render(t, h ++ tail)

def rendering(+xs: List<&2, String>, +acc: List<&2, String>, +tail: String) ->
  {forward(List.reverse.go(&2, String, xs, acc), tail) == render(xs, forward(acc, tail)) : String}:
  match xs:
    case Nil{}: {==}
    case Con{h, +t}: rendering(t, h <> acc, tail)

def mapping(+xs: List<&2, String>, +ys: List<&2, String>) ->
  {List.reverse.go(&1, Bytes.Bytes, M.bytes.row(xs), M.bytes.row(ys)) == M.bytes.row(List.reverse.go(&2, String, xs, ys)) : List<&1, Bytes.Bytes>}:
  match xs:
    case Nil{}: {==}
    case Con{h, +t}: mapping(t, h <> ys)

def put.rest(xs: List<&2, String>, +acc: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}: acc
    case Con{h, t}: put.rest(t, h <> "\"\"" <> acc)

def put(xs: List<&2, String>, +acc: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}: acc
    case Con{h, t}: "\"" <> put.rest(t, h <> "\"" <> acc)

def put.rest.bridge(+xs: List<&2, String>, +acc: List<&2, String>) ->
  {C.enc.rest(M.bytes.row(xs), M.bytes.row(acc)) == M.bytes.row(put.rest(xs, acc)) : List<&1, Bytes.Bytes>}:
  match xs:
    case Nil{}: {==}
    case Con{h, +t}: put.rest.bridge(t, h <> "\"\"" <> acc)

def put.bridge(+xs: List<&2, String>, +acc: List<&2, String>) ->
  {C.enc.parts(M.bytes.row(xs), M.bytes.row(acc)) == M.bytes.row(put(xs, acc)) : List<&1, Bytes.Bytes>}:
  match xs:
    case Nil{}: {==}
    case Con{+h, +t}:
      Equal.cong(List<&1, Bytes.Bytes>, List<&1, Bytes.Bytes>, r => C.q() <> r,
        C.enc.rest(M.bytes.row(t), M.bytes.row(h <> "\"" <> acc)), M.bytes.row(put.rest(t, h <> "\"" <> acc)), put.rest.bridge(t, h <> "\"" <> acc))

def put.rest.text(+xs: List<&2, String>, +acc: List<&2, String>, +tail: String) ->
  {render(put.rest(xs, acc), tail) == render(acc, M.join.rest("\"\"", xs, tail)) : String}:
  match xs:
    case Nil{}: {==}
    case Con{h, +t}: put.rest.text(t, h <> "\"\"" <> acc, tail)

def put.text(+h: String, +t: List<&2, String>, +acc: List<&2, String>, +tail: String) ->
  {render(put(h <> t, acc), tail) == render(acc, SCon{Chr{34}, M.join("\"\"", h <> t, SCon{Chr{34}, tail})}) : String}:
  put.rest.text(t, h <> "\"" <> acc, SCon{Chr{34}, tail})

def get.rest(xs: List<&2, String>, +acc: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}: acc
    case Con{h, t}: get.rest(t, h <> "\"" <> acc)

def get.rest.bridge(+xs: List<&2, String>, +acc: List<&2, String>) ->
  {C.unq.go(M.bytes.row(xs), M.bytes.row(acc)) == M.bytes.row(get.rest(xs, acc)) : List<&1, Bytes.Bytes>}:
  match xs:
    case Nil{}: {==}
    case Con{h, +t}: get.rest.bridge(t, h <> "\"" <> acc)

def get.rest.text(+xs: List<&2, String>, +acc: List<&2, String>, +tail: String) ->
  {render(get.rest(xs, acc), tail) == render(acc, M.join.rest("\"", xs, tail)) : String}:
  match xs:
    case Nil{}: {==}
    case Con{h, +t}: get.rest.text(t, h <> "\"" <> acc, tail)
