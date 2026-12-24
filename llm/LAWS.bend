import Base
import ./sse.bend as Sse
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
import ../bytes/append-proof.bend as PackedModel
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ../bits/array-proof.bend as Bound
import ./sse-feed-proof.bend as Feed
import ../bytes/bytes.bend as LocalBytes
import ./sse-reader-proof.bend as Reader
import ./sse-boundary-proof.bend as Boundary

def b(+s: String) -> Bytes.Bytes:
  Bytes.from_string(s)

# ---- SSE

# Pauses keep the pending event, so a zero budget cannot discard it.
def drain_step(r: (Sse.Reader & Sse.Next) & List<&1, Sse.Message>) ->
  (Sse.Reader & Sse.Next) & List<&1, Sse.Message>:
  ((rd, n), acc) = r
  match n:
    case Sse.Got{e}:
      (Sse.next(rd), Con{e, acc})
    case Sse.Want{}:
      ((rd, Sse.Want{}), acc)

def drain_resume(f: Nat, r: (Sse.Reader & Sse.Next) & List<&1, Sse.Message>) ->
  (Sse.Reader & Sse.Next) & List<&1, Sse.Message>:
  match f:
    case 0n:
      r
    case 1n+g:
      drain_resume(g, drain_step(r))

def drain_pause(f: Nat, r: Sse.Reader & Sse.Next, acc: List<&1, Sse.Message>) ->
  (Sse.Reader & Sse.Next) & List<&1, Sse.Message>:
  drain_resume(f, (r, acc))

def drain_finish(r: (Sse.Reader & Sse.Next) & List<&1, Sse.Message>) ->
  Sse.Reader & List<&1, Sse.Message>:
  ((rd, n), acc) = r
  (rd, acc)

def drain(f: Nat, r: Sse.Reader & Sse.Next, acc: List<&1, Sse.Message>) -> Sse.Reader & List<&1, Sse.Message>:
  match f:
    case 0n:
      (rd, n) = r
      (rd, acc)
    case 1n+g:
      (rd, n) = r
      match n:
        case Sse.Got{e}:
          drain(g, Sse.next(rd), Con{e, acc})
        case Sse.Want{}:
          (rd, acc)

def feed_drain(r: Sse.Reader, acc: List<&1, Sse.Message>) -> Sse.Reader & List<&1, Sse.Message>:
  Sse.Reader{Bytes.Bytes{+n, a}, pos, seen, cr, st} = r
  drain(Nat.add(U32.to_nat(n), 1n), Sse.next(Sse.Reader{Bytes.Bytes{n, a}, pos, seen, cr, st}), acc)

def feed(pieces: List<&2, String>, r: Sse.Reader & List<&1, Sse.Message>) -> Sse.Reader & List<&1, Sse.Message>:
  match pieces:
    case Nil{}:
      r
    case Con{h, t}:
      (rd, acc) = r
      feed(t, feed_drain(Sse.feed(rd, b(h)), acc))

def got(r: Sse.Reader & List<&1, Sse.Message>) -> List<&1, Sse.Message>:
  (rd, acc) = r
  List.reverse(&1, Sse.Message, acc)

# The events the pieces give, fed one at a time.
def events(pieces: List<&2, String>) -> List<&1, Sse.Message>:
  got(feed(pieces, (Sse.reader(), Nil{})))

def show(xs: List<&1, Sse.Message>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Sse.Message{name, data, id}, t}:
      Con{name ++ "|" ++ Bytes.to_string(data) ++ "|" ++ id, show(t)}

def sse(pieces: List<&2, String>) -> List<&2, String>:
  show(events(pieces))

def joined(pieces: List<&2, String>) -> String:
  match pieces:
    case Nil{}: ""
    case Con{h, Nil{}}: h
    case Con{h, Con{u, v}}: h ++ joined(Con{u, v})

def drain_budget(fs: List<&2, Nat>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{f, rest}:
      Nat.add(f, drain_budget(rest))

def drain_schedule(fs: List<&2, Nat>, r: (Sse.Reader & Sse.Next) & List<&1, Sse.Message>) ->
  (Sse.Reader & Sse.Next) & List<&1, Sse.Message>:
  match fs:
    case Nil{}:
      r
    case Con{f, rest}:
      drain_schedule(rest, drain_resume(f, r))

def feed_pending(chunk: String, r: Sse.Reader & List<&1, Sse.Message>) ->
  (Sse.Reader & Sse.Next) & List<&1, Sse.Message>:
  (rd, acc) = r
  (Sse.next(Sse.feed(rd, b(chunk))), acc)

def feed_scheduled(pieces: List<&2, +Sigma<String, _ => List<&2, Nat>>>,
  r: Sse.Reader & List<&1, Sse.Message>) -> Sse.Reader & List<&1, Sse.Message>:
  match pieces:
    case Nil{}:
      r
    case Con{(chunk, budgets), rest}:
      feed_scheduled(rest, drain_finish(drain_schedule(budgets, feed_pending(chunk, r))))

def feed_uninterrupted(pieces: List<&2, +Sigma<String, _ => List<&2, Nat>>>,
  r: Sse.Reader & List<&1, Sse.Message>) -> Sse.Reader & List<&1, Sse.Message>:
  match pieces:
    case Nil{}:
      r
    case Con{(chunk, +budgets), rest}:
      feed_uninterrupted(rest, drain_finish(drain_resume(drain_budget(budgets), feed_pending(chunk, r))))

# Keep line progress separate from conversion to Reader so fuel can be split.
def line_advance(f: Nat, l: Sse.Line, +len: U32) -> Sse.Line:
  match f:
    case 0n:
      l
    case 1n+p:
      match l:
        case Sse.LMore{a, +pos, cr, st}:
          line_advance(p, Sse.line(a, len, pos, pos, cr, st), len)
        case Sse.LWant{a, pos, cr, st}:
          Sse.LWant{a, pos, cr, st}
        case Sse.LGot{a, pos, cr, st, e}:
          Sse.LGot{a, pos, cr, st, e}

law sse_loop_compose:
  for f: Nat
  for g: Nat
  for l: Sse.Line
  for +len: U32
  {Sse.loop(Nat.add(f, g), l, len) == Sse.loop(g, line_advance(f, l, len), len) : Sse.Reader & Sse.Next}

law sse_crlf_skip:
  for +len: U32
  for +pos: U32
  for a: Array<U32>
  for b: Array<U32>
  for more: {U32.is_lt(pos, len) == True{} : Bool}
  for first: {Bytes.peek(a, pos) == (b, 10) : Array<U32> & U32}
  {Sse.skip(True{}, a, len, pos) == (b, (pos + 1 : U32), False{}) : Array<U32> & U32 & Bool}

# Adjacent runtime feeds compose without intervening next calls; backing storage may differ.
law sse_runtime_feed_composition:
  for +prefix: String
  for +tail: String
  for +a: String
  for +b: String
  for +len: U32
  for +src: Tree.Tree<U32>
  for +pos: U32
  for +seen: U32
  for +cr: Bool
  for -st: Sse.St
  for +la: U32
  for +left: Tree.Tree<U32>
  for +lb: U32
  for +right: Tree.Tree<U32>
  for +limit: Nat
  for +hu: MNat.le(limit, Lemmas.pow2(32n))
  for +ea: {U32.to_nat(la) == String.length(a) : Nat}
  for +eb: {U32.to_nat(lb) == String.length(b) : Nat}
  for ha: MNat.lt(Nat.add(Nat.add(U32.to_nat(Feed.input_length(U32.is_zero(pos), len, pos)), U32.to_nat(la)), 3n), limit)
  for hb: MNat.lt(Nat.add(Nat.add(U32.to_nat((Feed.input_length(U32.is_zero(pos), len, pos) + la : U32)), U32.to_nat(lb)), 3n), limit)
  for hab: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit)
  for hc: MNat.lt(Nat.add(Nat.add(U32.to_nat(Feed.input_length(U32.is_zero(pos), len, pos)), U32.to_nat((la + lb : U32))), 3n), limit)
  for shape: Bound.shape(LocalBytes.depth(LocalBytes.words(la)), PackedModel.as_bits(left))
  for ra: PackedModel.Reads(a, left, 0)
  for rb: PackedModel.Reads(b, right, 0)
  for valid: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit)
  {Boundary.view(Sse.feed(Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}, Bytes.Bytes{la, Tree.reify(U32, left)}), Bytes.Bytes{lb, Tree.reify(U32, right)})) ==
    Boundary.view(Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}, Bytes.append(Bytes.Bytes{la, Tree.reify(U32, left)}, Bytes.Bytes{lb, Tree.reify(U32, right)}))) : Nat & String & U32 & U32 & Bool & Sse.St}
