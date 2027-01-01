import Base
import ../encoding/encoding.bend as E
import ../encoding/utf8-roundtrip-proof.bend as Round
import ../encoding/utf8-encode-proof.bend as Encode
import ../encoding/utf8-spec.bend as Spec
import bend-kit-encoding@0.6.5.0/encoding.bend as H
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# The encoding laws use the checkout module, but runner pins the hub module.
def out(o: E.Out) -> H.Out:
  E.Out{a, n, w} = o
  H.Out{a, n, w}

def size.same(+s: String, +n: U32) -> {E.utf8.size(s, n) == H.utf8.size(s, n) : U32}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{c}, t}:
      size.same(t, U32.add(n, E.utf8.width(c)))

def push3.same(b: Bool, +c: U32, -a: Array<U32>, +n: U32, +w: U32) ->
    {out(E.utf8.push3(c, E.Out{a, n, w}, b)) == H.utf8.push3(c, H.Out{a, n, w}, b) : H.Out}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def push2.same(b: Bool, +c: U32, -a: Array<U32>, +n: U32, +w: U32) ->
    {out(E.utf8.push2(c, E.Out{a, n, w}, b)) == H.utf8.push2(c, H.Out{a, n, w}, b) : H.Out}:
  match b:
    case True{}:
      {==}
    case False{}:
      push3.same(U32.is_lt(c, 65536), c, a, n, w)

def push.same(b: Bool, +c: U32, -a: Array<U32>, +n: U32, +w: U32) ->
    {out(E.utf8.push(c, E.Out{a, n, w}, b)) == H.utf8.push(c, H.Out{a, n, w}, b) : H.Out}:
  match b:
    case True{}:
      {==}
    case False{}:
      push2.same(U32.is_lt(c, 2048), c, a, n, w)

def encode.go(+s: String, o: E.Out) -> {out(E.utf8.encode.go(s, o)) == H.utf8.encode.go(s, out(o)) : H.Out}:
  match s o:
    case SNil{} E.Out{a, n, w}:
      {==}
    case SCon{Chr{+c}, +t} E.Out{a, +n, +w}:
      x : E.Out = E.utf8.push(c, E.Out{a, n, w}, U32.is_lt(c, 128))
      %push.same(U32.is_lt(c, 128), c, a, n, w) : {out(E.utf8.encode.go(t, x)) == H.utf8.encode.go(t, _) : H.Out}
      encode.go(t, x)

def done.same(o: E.Out) -> {E.done(o) == H.done(out(o)) : Bytes.Bytes}:
  match o:
    case E.Out{a, n, w}:
      {==}

def encode.same(+s: String) -> {E.utf8.encode(s) == H.utf8.encode(s) : Bytes.Bytes}:
  %size.same(s, 0) : {E.utf8.encode(s) == H.done(H.utf8.encode.go(s, H.Out{Bytes.alloc(_), 0, 0})) : Bytes.Bytes}
  %encode.go(s, E.Out{Bytes.alloc(E.utf8.size(s, 0)), 0, 0}) :
    {E.utf8.encode(s) == H.done(_) : Bytes.Bytes}
  done.same(E.utf8.encode.go(s, E.Out{Bytes.alloc(E.utf8.size(s, 0)), 0, 0}))

def points(p: E.Points) -> H.Points:
  E.Points{a, n, chunks} = p
  H.Points{a, n, chunks}

def add.if(full: Bool, -a: Array<U32>, +n: Nat, -chunks: List<&1, Array<U32>>, +c: U32) ->
    {points(E.add.if(full, a, n, chunks, c)) == H.add.if(full, a, n, chunks, c) : H.Points}:
  match full:
    case True{}:
      {==}
    case False{}:
      {==}

def last.same(n: Nat) -> {E.last_index(n) == H.last_index(n) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def gather.same(n: Nat, r: Array<U32> & U32, -acc: String) -> {E.gather(n, r, acc) == H.gather(n, r, acc) : String}:
  match n r:
    case 0n Tuple{a, c}:
      {==}
    case 1n+ +p Tuple{a, c}:
      %last.same(p) : {E.gather(1n+p, (a, c), acc) == H.gather(p, Array.get(U32, a, _), SCon{Chr{c}, acc}) : String}
      gather.same(p, Array.get(U32, a, E.last_index(p)), SCon{Chr{c}, acc})

def drain.same(chunks: List<&1, Array<U32>>, -acc: String) -> {E.finish.go(chunks, acc) == H.finish.go(chunks, acc) : String}:
  match chunks:
    case Nil{}:
      {==}
    case Con{a, rest}:
      %gather.same(256n, Array.get(U32, a, 255), acc) : {E.finish.go(Con{a, rest}, acc) == H.finish.go(rest, _) : String}
      drain.same(rest, E.gather(256n, Array.get(U32, a, 255), acc))

def text.same(p: E.Points) -> {E.finish(p) == H.finish(points(p)) : String}:
  match p:
    case E.Points{a, +n, chunks}:
      %last.same(n) : {E.finish(E.Points{a, n, chunks}) == H.finish.go(chunks, H.gather(n, Array.get(U32, a, _), SNil{})) : String}
      %gather.same(n, Array.get(U32, a, E.last_index(n)), SNil{}) : {E.finish(E.Points{a, n, chunks}) == H.finish.go(chunks, _) : String}
      drain.same(chunks, E.gather(n, Array.get(U32, a, E.last_index(n)), SNil{}))

def state(s: E.Utf8) -> H.Utf8:
  E.Utf8{n, lo, hi, cp, p} = s
  H.Utf8{n, lo, hi, cp, points(p)}

def lead.high(bad: Bool, +b: U32, -a: Array<U32>, +m: Nat, -ks: List<&1, Array<U32>>) ->
    {state(E.utf8.lead.high(b, E.Points{a, m, ks}, bad)) == H.utf8.lead.high(b, H.Points{a, m, ks}, bad) : H.Utf8}:
  match bad:
    case True{}:
      %add.if(Nat.is_eq(m, 256n), a, m, ks, 65533) : {state(E.utf8.lead.high(b, E.Points{a, m, ks}, True{})) == H.Utf8{0, 128, 191, 0, _} : H.Utf8}
      {==}
    case False{}:
      {==}

def lead(ascii: Bool, +b: U32, -a: Array<U32>, +m: Nat, -ks: List<&1, Array<U32>>) ->
    {state(E.utf8.lead(b, E.Points{a, m, ks}, ascii)) == H.utf8.lead(b, H.Points{a, m, ks}, ascii) : H.Utf8}:
  match ascii:
    case True{}:
      %add.if(Nat.is_eq(m, 256n), a, m, ks, b) : {state(E.utf8.lead(b, E.Points{a, m, ks}, True{})) == H.Utf8{0, 128, 191, 0, _} : H.Utf8}
      {==}
    case False{}:
      lead.high(Bool.or(U32.is_lt(b, 194), U32.is_lt(244, b)), b, a, m, ks)

def more(last: Bool, +n: U32, +cp: U32, -a: Array<U32>, +m: Nat, -ks: List<&1, Array<U32>>) ->
    {state(E.utf8.more(n, cp, E.Points{a, m, ks}, last)) == H.utf8.more(n, cp, H.Points{a, m, ks}, last) : H.Utf8}:
  match last:
    case True{}:
      %add.if(Nat.is_eq(m, 256n), a, m, ks, cp) : {state(E.utf8.more(n, cp, E.Points{a, m, ks}, True{})) == H.Utf8{0, 128, 191, 0, _} : H.Utf8}
      {==}
    case False{}:
      {==}

def relead(full: Bool, +b: U32, -a: Array<U32>, +m: Nat, -ks: List<&1, Array<U32>>) ->
    {state(E.utf8.lead(b, E.add.if(full, a, m, ks, 65533), U32.is_lt(b, 128))) == H.utf8.lead(b, H.add.if(full, a, m, ks, 65533), U32.is_lt(b, 128)) : H.Utf8}:
  match full:
    case True{}:
      lead(U32.is_lt(b, 128), b, Array.set(U32, Array.new(U32, 8n, 0), 0, 65533), 1n, Con{a, ks})
    case False{}:
      lead(U32.is_lt(b, 128), b, Array.set(U32, a, U32.from_nat(m), 65533), 1n+m, ks)

def cont(ok: Bool, +n: U32, +cp: U32, +b: U32, -a: Array<U32>, +m: Nat, -ks: List<&1, Array<U32>>) ->
    {state(E.utf8.cont.in(n, cp, b, E.Points{a, m, ks}, ok)) == H.utf8.cont.in(n, cp, b, H.Points{a, m, ks}, ok) : H.Utf8}:
  match ok:
    case True{}:
      more(U32.is_eq(n, 1), U32.sub(n, 1), (cp * 64 + U32.and(b, 63) : U32), a, m, ks)
    case False{}:
      relead(Nat.is_eq(m, 256n), b, a, m, ks)

def step(idle: Bool, +n: U32, +lo: U32, +hi: U32, +cp: U32, +b: U32, -a: Array<U32>, +m: Nat, -ks: List<&1, Array<U32>>) ->
    {state(E.utf8.step.if(n, lo, hi, cp, b, E.Points{a, m, ks}, idle)) == H.utf8.step.if(n, lo, hi, cp, b, H.Points{a, m, ks}, idle) : H.Utf8}:
  match idle:
    case True{}:
      lead(U32.is_lt(b, 128), b, a, m, ks)
    case False{}:
      cont(Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)), n, cp, b, a, m, ks)

def finish.if(idle: Bool, p: E.Points) ->
    {E.utf8.finish.if(idle, p) == H.utf8.finish.if(idle, points(p)) : String}:
  match idle p:
    case True{} E.Points{a, m, ks}:
      text.same(E.Points{a, m, ks})
    case False{} E.Points{a, +m, ks}:
      %add.if(Nat.is_eq(m, 256n), a, m, ks, 65533) : {E.utf8.finish.if(False{}, E.Points{a, m, ks}) == H.finish(_) : String}
      text.same(E.utf8.bad(E.Points{a, m, ks}))

def finish.same(s: E.Utf8) -> {E.utf8.finish(s) == H.utf8.finish(state(s)) : String}:
  match s:
    case E.Utf8{+n, lo, hi, cp, p}:
      finish.if(U32.is_eq(n, 0), p)

def decode.go(k: Nat, r: Array<U32> & U32, +i: U32, s: E.Utf8) ->
    {E.utf8.decode.go(k, r, i, s) == H.utf8.decode.go(k, r, i, state(s)) : String}:
  match k r s:
    case 0n Tuple{a, b} E.Utf8{n, lo, hi, cp, p}:
      finish.same(E.Utf8{n, lo, hi, cp, p})
    case 1n+t Tuple{buf, +b} E.Utf8{+n, +lo, +hi, +cp, E.Points{a, +m, ks}}:
      +j = U32.add(i, 1)
      %step(U32.is_eq(n, 0), n, lo, hi, cp, b, a, m, ks) : {E.utf8.decode.go(1n+t, (buf, b), i, E.Utf8{n, lo, hi, cp, E.Points{a, m, ks}}) == H.utf8.decode.go(t, Bytes.peek(buf, j), j, _) : String}
      decode.go(t, Bytes.peek(buf, j), j, E.utf8.step.st(E.Utf8{n, lo, hi, cp, E.Points{a, m, ks}}, b))

def decode.same(b: Bytes.Bytes) -> {E.utf8.decode(b) == H.utf8.decode(b) : String}:
  match b:
    case Bytes.Bytes{+n, a}:
      decode.go(U32.to_nat(n), Bytes.peek(a, 0), 0, E.Utf8{0, 128, 191, 0, E.Points{Array.new(U32, 8n, 0), 0n, Nil{}}})

def round(+s: String, +limit: Nat, fit: N.le(limit, L.pow2(32n)),
    bound: N.lt(Nat.add(String.length(Spec.encode(s)), 3n), limit), valid: Spec.scalars(s)) ->
    {H.utf8.decode(H.utf8.encode(s)) == s : String}:
  %encode.same(s) : {H.utf8.decode(_) == s : String}
  %decode.same(E.utf8.encode(s)) : {_ == s : String}
  Round.roundtrip(s, limit, fit, bound, valid)

def packed(+s: String, +limit: Nat, fit: N.le(limit, L.pow2(32n)),
    bound: N.lt(Nat.add(String.length(Spec.encode(s)), 0n), limit)) ->
    {H.utf8.encode(s) == Bytes.from_string(Spec.encode(s)) : Bytes.Bytes}:
  %encode.same(s) : {_ == Bytes.from_string(Spec.encode(s)) : Bytes.Bytes}
  Encode.agrees(s, limit, fit, bound)
