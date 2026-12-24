import Base
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ./pure.bend as WS
import ./parse-view-proof.bend as View
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas

def cursor_domain(c: Bytes.Cursor, +limit: Nat) -> Type:
  Bytes.Cursor{Bytes.Bytes{+n, a}, pos, start, end} = c
  {View.canonical(Bytes.Bytes{n, a}) == True{} : Bool} &
    (View.Bounded(n, limit) & (MNat.le(U32.to_nat(pos), U32.to_nat(end)) & MNat.le(U32.to_nat(end), U32.to_nat(n))))

def Seen() -> Type:
  WS.Decode<List<&2, U32>, List<&2, U32>>

def parse.octets(d: WS.Decode<Bytes.Bytes, Bytes.Cursor>) -> Seen():
  match d:
    case WS.Need{r}:
      WS.Need{View.cursor_view(r)}
    case WS.Got{WS.Frame{fin, op, payload}, rest}:
      WS.Got{WS.Frame{fin, op, View.byte_view(payload)}, View.cursor_view(rest)}
    case WS.Bad{code, why}:
      WS.Bad{code, why}

# The packed parser and the list decoder see the same frame, remainder, or fault,
# including masked payloads and partially consumed cursor windows.
law parse_model:
  for +masked: Bool
  for +max: U32
  for c: Bytes.Cursor
  for +limit: Nat
  for domain: cursor_domain(c, limit)
  for wide: MNat.le(limit, Lemmas.pow2(32n))
  {parse.octets(WS.parse(masked, max, c)) == WS.list.next(masked, max, View.cursor_view(c)) : Seen()}

# Incremental decoding. parse_model links the list decoder to the packed parser.

def cat(xs: List<&2, U32>, ys: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, xs, ys)

# What the decoder emits from its input in at most n frames, and where it stops: it needs
# more input (with the frames it may still emit), its frame budget ran out with a frame
# ready, or the input is malformed.
type Run is Type:
  RFrame{frame: WS.Frame<List<&2, U32>>, more: Run}
  RNeed{fuel: Nat, rest: List<&2, U32>}
  RFull{frame: WS.Frame<List<&2, U32>>, rest: List<&2, U32>}
  RBad{code: U32, why: String}

# d is WS.list.next of xs.
def drain(n: Nat, +masked: Bool, +max: U32, +xs: List<&2, U32>, d: WS.Decode<List<&2, U32>, List<&2, U32>>) -> Run:
  match n:
    case 0n:
      match d:
        case WS.Need{b}:
          RNeed{0n, xs}
        case WS.Got{f, r}:
          RFull{f, r}
        case WS.Bad{code, why}:
          RBad{code, why}
    case 1n+p:
      match d:
        case WS.Need{b}:
          RNeed{1n+p, xs}
        case WS.Got{f, +r}:
          RFrame{f, drain(p, masked, max, r, WS.list.next(masked, max, r))}
        case WS.Bad{code, why}:
          RBad{code, why}

# The observation of feeding xs to a decoder with an empty buffer.
def frames(n: Nat, +masked: Bool, +max: U32, +xs: List<&2, U32>) -> Run:
  drain(n, masked, max, xs, WS.list.next(masked, max, xs))

# Feeds ys where the run stopped: a stopped decoder keeps its rest and its fault.
def resume(run: Run, +masked: Bool, +max: U32, +ys: List<&2, U32>) -> Run:
  match run:
    case RFrame{f, more}:
      RFrame{f, resume(more, masked, max, ys)}
    case RNeed{k, r}:
      frames(k, masked, max, cat(r, ys))
    case RFull{f, r}:
      RFull{f, cat(r, ys)}
    case RBad{code, why}:
      RBad{code, why}

def emitted(run: Run) -> Nat:
  match run:
    case RFrame{f, more}:
      1n+emitted(more)
    case _:
      0n

# Read boundaries do not change what is decoded: feeding xs then ys is feeding xs ++ ys,
# frame for frame, with the same rest and the same fault.
law feed_split:
  for n: Nat
  for +masked: Bool
  for +max: U32
  for +xs: List<&2, U32>
  for +ys: List<&2, U32>
  {resume(frames(n, masked, max, xs), masked, max, ys) == frames(n, masked, max, cat(xs, ys)) : Run}

# Each frame consumes input, so feeding nothing new cannot emit frames without end.
law frames_bound:
  for n: Nat
  for +masked: Bool
  for +max: U32
  for +xs: List<&2, U32>
  MNat.le(emitted(frames(n, masked, max, xs)), List.length(&2, U32, xs))

# A frame stays decoded when more octets arrive; they join its rest.
law got_more:
  for +masked: Bool
  for +max: U32
  for +xs: List<&2, U32>
  for +ys: List<&2, U32>
  for -f: WS.Frame<List<&2, U32>>
  for +r: List<&2, U32>
  for e: {WS.list.next(masked, max, xs) == WS.Got{f, r} : WS.Decode<List<&2, U32>, List<&2, U32>>}
  {WS.list.next(masked, max, cat(xs, ys)) == WS.Got{f, cat(r, ys)} : WS.Decode<List<&2, U32>, List<&2, U32>>}

# Malformed input stays malformed whatever comes next; only Need can change.
law bad_more:
  for +masked: Bool
  for +max: U32
  for +xs: List<&2, U32>
  for +ys: List<&2, U32>
  for +code: U32
  for +why: String
  for e: {WS.list.next(masked, max, xs) == WS.Bad{code, why} : WS.Decode<List<&2, U32>, List<&2, U32>>}
  {WS.list.next(masked, max, cat(xs, ys)) == WS.Bad{code, why} : WS.Decode<List<&2, U32>, List<&2, U32>>}

# A frame consumes a prefix of its input, and the rest is the input after it.
law got_suffix:
  for +masked: Bool
  for +max: U32
  for +xs: List<&2, U32>
  for -f: WS.Frame<List<&2, U32>>
  for +r: List<&2, U32>
  for e: {WS.list.next(masked, max, xs) == WS.Got{f, r} : WS.Decode<List<&2, U32>, List<&2, U32>>}
  exs k: Nat
  {cat(List.take(&2, U32, xs, k), r) == xs : List<&2, U32>}

law got_progress:
  for +masked: Bool
  for +max: U32
  for +xs: List<&2, U32>
  for -f: WS.Frame<List<&2, U32>>
  for +r: List<&2, U32>
  for e: {WS.list.next(masked, max, xs) == WS.Got{f, r} : WS.Decode<List<&2, U32>, List<&2, U32>>}
  MNat.lt(List.length(&2, U32, r), List.length(&2, U32, xs))

# A payload is never longer than max.
law got_limit:
  for +masked: Bool
  for +max: U32
  for +xs: List<&2, U32>
  for +fin: Bool
  for +op: U32
  for +p: List<&2, U32>
  for +r: List<&2, U32>
  for e: {WS.list.next(masked, max, xs) == WS.Got{WS.Frame{fin, op, p}, r} : WS.Decode<List<&2, U32>, List<&2, U32>>}
  MNat.le(List.length(&2, U32, p), U32.to_nat(max))

# Input that needs more octets is shorter than a 14-octet header plus max, so the buffer is bounded.
law need_bound:
  for +masked: Bool
  for +max: U32
  for +xs: List<&2, U32>
  for +b: List<&2, U32>
  for e: {WS.list.next(masked, max, xs) == WS.Need{b} : WS.Decode<List<&2, U32>, List<&2, U32>>}
  MNat.lt(List.length(&2, U32, xs), Nat.add(14n, U32.to_nat(max)))

# The opcodes of §5.2.
type Op is Data:
  OCont{}
  OText{}
  OBin{}
  OClose{}
  OPing{}
  OPong{}

def op.code(o: Op) -> U32:
  match o:
    case OCont{}:
      0
    case OText{}:
      1
    case OBin{}:
      2
    case OClose{}:
      8
    case OPing{}:
      9
    case OPong{}:
      10

# Control frames must not be fragmented, and carry at most 125 octets (§5.5).
def op.ok(o: Op, fin: Bool, +n: Nat) -> Bool:
  match o:
    case OClose{}:
      Bool.and(fin, Nat.is_le(n, 125n))
    case OPing{}:
      Bool.and(fin, Nat.is_le(n, 125n))
    case OPong{}:
      Bool.and(fin, Nat.is_le(n, 125n))
    case _:
      True{}

# x as k + 1 octets, most significant first. The first octet is x / 256^k, so x must be below 256^(k+1).
def big(k: Nat, +x: U32) -> List<&2, U32>:
  match k:
    case 0n:
      [x]
    case 1n+j:
      cat(big(j, (x / 256 : U32)), [(x % 256 : U32)])

# x as k + 1 octets, least significant first, as big puts them.
def little(k: Nat, +x: U32) -> List<&2, U32>:
  match k:
    case 0n:
      [x]
    case 1n+j:
      Con{(x % 256 : U32), little(j, (x / 256 : U32))}

# The second octet: the mask bit, then a 7-bit length.
def wire.b1(m: Bool, +l7: U32) -> U32:
  match m:
    case True{}:
      (128 + l7 : U32)
    case False{}:
      l7

# The length l in its shortest form (§5.2): 7 bits, else 16, else 64, big-endian.
def wire.len.form(short: Bool, mid: Bool, +m: Bool, +l: U32) -> List<&2, U32>:
  match short:
    case True{}:
      [wire.b1(m, l)]
    case False{}:
      match mid:
        case True{}:
          Con{wire.b1(m, 126), big(1n, l)}
        case False{}:
          Con{wire.b1(m, 127), cat([0, 0, 0, 0], big(3n, l))}

def wire.len(+m: Bool, +l: U32) -> List<&2, U32>:
  wire.len.form(U32.is_le(l, 125), U32.is_le(l, 65535), m, l)

def wire.masked(key: Maybe<&2, U32>) -> Bool:
  match key:
    case None{}:
      False{}
    case Some{k}:
      True{}

# The octets after the length: the payload, or the mask key and the payload masked with it.
def wire.body(key: Maybe<&2, U32>, +p: List<&2, U32>) -> List<&2, U32>:
  match key:
    case None{}:
      p
    case Some{+k}:
      cat(little(3n, k), WS.list.unmask(k, p))

# A frame as a peer sends it: a client masks with Some{key}, a server sends None.
def wire(fin: Bool, o: Op, +key: Maybe<&2, U32>, +p: List<&2, U32>) -> List<&2, U32>:
  Con{(Bool.pick(U32, fin, 128, 0) .|. op.code(o) : U32), cat(wire.len(wire.masked(key), U32.from_nat(List.length(&2, U32, p))), wire.body(key, p))}

# The peer decodes such a frame, in any length form, and leaves what follows it.
law roundtrip:
  for +fin: Bool
  for +o: Op
  for +key: Maybe<&2, U32>
  for +max: U32
  for +p: List<&2, U32>
  for +ys: List<&2, U32>
  for ok: {op.ok(o, fin, List.length(&2, U32, p)) == True{} : Bool}
  for +fit: MNat.le(List.length(&2, U32, p), U32.to_nat(max))
  {WS.list.next(wire.masked(key), max, cat(wire(fin, o, key, p), ys)) == WS.Got{WS.Frame{fin, op.code(o), p}, ys} : WS.Decode<List<&2, U32>, List<&2, U32>>}

# Every strict prefix of such a frame is incomplete, not malformed.
law prefix_need:
  for +fin: Bool
  for +o: Op
  for +key: Maybe<&2, U32>
  for +max: U32
  for +p: List<&2, U32>
  for +k: Nat
  for ok: {op.ok(o, fin, List.length(&2, U32, p)) == True{} : Bool}
  for +fit: MNat.le(List.length(&2, U32, p), U32.to_nat(max))
  for +less: MNat.lt(k, List.length(&2, U32, wire(fin, o, key, p)))
  {WS.list.next(wire.masked(key), max, List.take(&2, U32, wire(fin, o, key, p), k)) == WS.Need{List.take(&2, U32, wire(fin, o, key, p), k)} : WS.Decode<List<&2, U32>, List<&2, U32>>}

# Octet j of ks, 0 past its end.
def key.at(ks: List<&2, U32>, j: Nat) -> U32:
  match ks:
    case Nil{}:
      0
    case Con{+k, t}:
      match j:
        case 0n:
          k
        case 1n+i:
          key.at(t, i)

# RFC 6455 §5.3: octet i of p goes XOR octet i mod 4 of the key ks.
def xmask(p: List<&2, U32>, +i: Nat, +ks: List<&2, U32>) -> List<&2, U32>:
  match p:
    case Nil{}:
      Nil{}
    case Con{+x, t}:
      Con{(x .^. key.at(ks, Nat.mod(i, 4n)) : U32), xmask(t, 1n+i, ks)}

# The model masks as §5.3 says, with the key octets in the order wire.body sends them.
law unmask_rfc:
  for +k: U32
  for +p: List<&2, U32>
  {WS.list.unmask(k, p) == xmask(p, 0n, little(3n, k)) : List<&2, U32>}

# WS.bytes.cut ends at pos + hs + len, within end, once Bytes.fits holds for the end - pos octets left: nothing wraps.
law cut_exact:
  for +pos: U32
  for +end: U32
  for +hs: U32
  for +len: U32
  for +le: MNat.le(U32.to_nat(pos), U32.to_nat(end))
  for +h: {Bytes.fits((end - pos : U32), hs, len) == True{} : Bool}
  {U32.to_nat(((pos + hs : U32) + len : U32)) == Nat.add(U32.to_nat(pos), Nat.add(U32.to_nat(hs), U32.to_nat(len))) : Nat}

law cut_within:
  for +pos: U32
  for +end: U32
  for +hs: U32
  for +len: U32
  for +le: MNat.le(U32.to_nat(pos), U32.to_nat(end))
  for +h: {Bytes.fits((end - pos : U32), hs, len) == True{} : Bool}
  MNat.le(U32.to_nat(((pos + hs : U32) + len : U32)), U32.to_nat(end))
