import Base
import ./needs-proof.bend as Needs
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def push(+c: U32, chunks: List<&2, String>) -> List<&2, String>:
  match chunks:
    case Nil{}: [SCon{Chr{c}, SNil{}}]
    case Con{h, t}: SCon{Chr{c}, h} <> t

def cut(quote: Bool, +c: U32, chunks: List<&2, String>) -> List<&2, String>:
  match quote:
    case True{}: SNil{} <> chunks
    case False{}: push(c, chunks)

def chunks(s: String) -> List<&2, String>:
  match s:
    case SNil{}: [SNil{}]
    case SCon{Chr{+c}, t}: cut(U32.is_eq(c, 34), c, chunks(t))

def join.rest(+sep: String, xs: List<&2, String>, +tail: String) -> String:
  match xs:
    case Nil{}: tail
    case Con{h, t}: sep ++ (h ++ join.rest(sep, t, tail))

def join(+sep: String, xs: List<&2, String>, +tail: String) -> String:
  match xs:
    case Nil{}: tail
    case Con{h, t}: h ++ join.rest(sep, t, tail)

def field.pick(quote: Bool, +s: String, +tail: String) -> String:
  match quote:
    case False{}: s ++ tail
    case True{}: SCon{Chr{34}, join("\"\"", chunks(s), SCon{Chr{34}, tail})}

def field(+s: String, +tail: String) -> String:
  field.pick(Needs.needs(s), s, tail)

def fields.more(fs: List<&2, String>, +tail: String) -> String:
  match fs:
    case Nil{}: tail
    case Con{h, t}: SCon{Chr{44}, field(h, fields.more(t, tail))}

def fields(fs: List<&2, String>, +tail: String) -> String:
  match fs:
    case Nil{}: tail
    case Con{SNil{}, Nil{}}: SCon{Chr{34}, SCon{Chr{34}, tail}}
    case Con{SCon{c, s}, Nil{}}: field(SCon{c, s}, tail)
    case Con{h, Con{x, t}}: field(h, fields.more(Con{x, t}, tail))

def document(rs: List<&2, List<&2, String>>) -> String:
  match rs:
    case Nil{}: SNil{}
    case Con{r, t}: fields(r, SCon{Chr{13}, SCon{Chr{10}, document(t)}})

def bytes.row(fs: List<&2, String>) -> List<&1, Bytes.Bytes>:
  match fs:
    case Nil{}: Nil{}
    case Con{h, t}: Bytes.from_string(h) <> bytes.row(t)

def bytes(rs: List<&2, List<&2, String>>) -> List<&1, List<&1, Bytes.Bytes>>:
  match rs:
    case Nil{}: Nil{}
    case Con{h, t}: bytes.row(h) <> bytes(t)

def fields.many(x: String, +y: String, +rest: List<&2, String>, +tail: String) ->
  {fields(x <> y <> rest, tail) == field(x, fields.more(y <> rest, tail)) : String}:
  match x:
    case SNil{}: {==}
    case SCon{_, _}: {==}
