import Base
import ./pure.bend as D
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def fields(xs: List<&2, String>, last: String) -> String:
  match xs:
    case Nil{}: last
    case Con{+label, tail}: SCon{Chr{U32.from_nat(String.length(label))}, label ++ fields(tail, last)}

def header(+id: U32, fixed: String) -> String:
  SCon{Chr{U32.shrn(id, 8n)}, SCon{Chr{id}, fixed}}

def wire(+id: U32, xs: List<&2, String>, fixed: String, last: String) -> String:
  header(id, fixed) ++ fields(xs, last)

def finish.chars(+s: String, +t: String, -p: D.Pack) ->
  {D.pack.finish(t, D.pack.chars(s, p)) == D.pack.finish(s ++ t, p) : Array<U32>}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +rest}: finish.chars(rest, t, D.pack.byte(p, c))

def labels(+xs: List<&2, String>, -p: D.Pack, +last: String) -> {D.labels.pack(xs, p, last) == D.pack.finish(fields(xs, last), p) : Array<U32>}:
  match xs:
    case Nil{}: {==}
    case Con{+l, +tail}:
      +c = U32.from_nat(String.length(l))
      -next = D.pack.byte(p, c)
      +out = fields(tail, last)
      Equal.trans(Array<U32>, D.labels.pack(tail, D.pack.chars(l, next), last), D.pack.finish(out, D.pack.chars(l, next)), D.pack.finish(l ++ out, next),
        labels(tail, D.pack.chars(l, next), last), finish.chars(l, out, next))

def finish.run(+s: String, -a: Array<U32>, +i: U32, +word: U32) ->
  {D.pack.finish(s, D.Pack{a,i,word}) == Bytes.from.go(s,a,i,word) : Array<U32>}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c},+t}:
      +next = ((word >> 8n) .|. (Bytes.b8(c) << 24n) : U32)
      +full = U32.is_eq((i .&. 3 : U32), 3)
      finish.run(t, Bytes.flush(full,a,(i >> 2n : U32),next), (i + 1 : U32), Bool.pick(U32,full,0,next))

def buffer(+id: U32, +xs: List<&2, String>, +n: U32, +fixed: String, +last: String) ->
  {D.packet.buffer(id, xs, n, fixed, last) == Bytes.Bytes{n, Bytes.from.go(wire(id, xs, fixed, last), Bytes.alloc(n), 0, 0)} : Bytes.Bytes}:
  -p : D.Pack = D.Pack{Bytes.alloc(n), 0, 0}
  -h = D.pack.chars(header(id, fixed), p)
  +out = fields(xs, last)
  +s = wire(id,xs,fixed,last)
  -to = Bytes.from.go(s,Bytes.alloc(n),0,0)
  Equal.cong(Array<U32>, Bytes.Bytes, a => Bytes.Bytes{n, a}, D.labels.pack(xs, h, last), to,
    Equal.trans(Array<U32>, D.labels.pack(xs, h, last), D.pack.finish(out, h), to, labels(xs, h, last),
      Equal.trans(Array<U32>, D.pack.finish(out, h), D.pack.finish(s, p), to, finish.chars(header(id, fixed), out, p), finish.run(s, Bytes.alloc(n), 0, 0))))
