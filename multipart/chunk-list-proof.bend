import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-concat-proof.bend as Cat
import ./packed-wire-proof.bend as Packet
import ./chunk-concat-proof.bend as Chunk
import ./collect-empty-proof.bend as Empty
import ./collect-frame-proof.bend as Zero
import ./wire-frame-proof.bend as Wire

def State() -> Type:
  Result<&1, &1, String, Mp.Dec & List<&1, Mp.Part>>

def Output() -> Type:
  Result<&1, &1, String, List<&1, Mp.Part>>

def start(+b: String) -> State():
  Done{(Mp.decoder(b), Nil{})}

def first(+b: String, a: B.Bytes) -> State():
  Mp.chunks.step(start(b), a)

def Fit(+n: Nat, +bound: Nat) -> Data:
  N.lt(Nat.add(n, 10n), bound)

def room(+n: Nat, +bound: Nat, fit: Fit(n, bound)) -> Bytes.room(n, bound):
  N.lt_of_le_of_lt(Nat.add(n, 3n), Nat.add(n, 10n), bound, N.add_le_add_left(3n, 10n, n, {==}), fit)

def smaller(+n: Nat, +m: Nat, +bound: Nat, le: N.le(n, m), fit: Fit(m, bound)) -> Fit(n, bound):
  N.lt_of_le_of_lt(Nat.add(n, 10n), Nat.add(m, 10n), bound, N.add_le_add_right(n, m, 10n, le), fit)

def Merge(+b: String, +bound: Nat) -> Type:
  N.le(bound, L.pow2(32n)) -> N.lt(String.length(Wire.delimiter(b)), bound) ->
  @+a:Bytes.View -> @+x:Bytes.View -> Bytes.Canonical(a) -> Bytes.Canonical(x) -> Fit(Nat.add(Bytes.count(a), Bytes.count(x)), bound) ->
    {Mp.chunks.step(first(b, Bytes.wire(a)), Bytes.wire(x)) == first(b, Bytes.wire(Bytes.append(a, x))) : State()}

def concat_nil() -> {B.concat(Nil{}) == B.new(0) : B.Bytes}:
  Equal.trans(B.Bytes, B.concat(Nil{}), Bytes.wire(Cat.concat(Nil{})), B.new(0), Cat.bridge(Nil{}),
    Equal.sym(B.Bytes, B.new(0), Bytes.wire(Cat.concat(Nil{})), Zero.empty_bytes()))

def base(+a: Bytes.View, +b: String, +bound: Nat, ca: Bytes.Canonical(a), fit: Fit(Nat.add(Bytes.count(a), 0n), bound), wide: N.le(bound, L.pow2(32n))) ->
    {Mp.chunks.end(first(b, Bytes.wire(a))) == Mp.chunks.end(first(b, B.append(Bytes.wire(a), B.concat(Nil{})))) : Output()}:
  +n = Bytes.count(a)
  %Equal.sym(B.Bytes, B.concat(Nil{}), B.new(0), concat_nil()) :
    {Mp.chunks.end(first(b, Bytes.wire(a))) == Mp.chunks.end(first(b, B.append(Bytes.wire(a), _))) : Output()}
  %Equal.sym(B.Bytes, B.append(Bytes.wire(a), B.new(0)), Bytes.wire(a), Empty.right_unit(a, bound, ca,
    (%N.add_zero(n) : Bytes.room(_, bound); room(Nat.add(n, 0n), bound, fit)), wide)) :
    {Mp.chunks.end(first(b, Bytes.wire(a))) == Mp.chunks.end(first(b, _)) : Output()}
  {==}

def Next(+xs: List<&2, Bytes.View>, +b: String, +bound: Nat) -> Type:
  @+a:Bytes.View -> Bytes.Canonical(a) -> Fit(Nat.add(Bytes.count(a), Packet.total(xs)), bound) -> Chunk.Safe(xs) ->
    {Mp.chunks.go(Cat.wires(xs), first(b, Bytes.wire(a))) == Mp.chunks.end(first(b, B.append(Bytes.wire(a), B.concat(Cat.wires(xs))))) : Output()}

def ConsResult(+a: Bytes.View, +x: Bytes.View, +xs: List<&2, Bytes.View>, +b: String) -> Type:
  {Mp.chunks.go(Cat.wires(xs), first(b, Bytes.wire(Bytes.append(a, x)))) ==
    Mp.chunks.end(first(b, B.append(Bytes.wire(a), B.concat(Con{Bytes.wire(x), Cat.wires(xs)})))) : Output()}

def step(+a: Bytes.View, +x: Bytes.View, +xs: List<&2, Bytes.View>, +b: String, +bound: Nat, +wide: N.le(bound, L.pow2(32n)),
    +ca: Bytes.Canonical(a), +cx: Bytes.Canonical(x), +fit: Fit(Nat.add(Bytes.count(a), Nat.add(Bytes.count(x), Packet.total(xs))), bound),
    safe: Chunk.Safe(xs), linked: {B.concat(Con{Bytes.wire(x), Cat.wires(xs)}) == B.append(Bytes.wire(x), B.concat(Cat.wires(xs))) : B.Bytes},
    facts: Chunk.Facts(xs), head: Bytes.Facts(a, x), rec: Next(xs, b, bound)) -> ConsResult(a, x, xs, b):
  (len, (text, clean)) = facts
  (size, (seen, both)) = head
  +p = Bytes.append(a, x)
  +r = Cat.concat(xs)
  +s = Packet.total(xs)
  +n = Bytes.count(a)
  +m = Bytes.count(x)
  +f : Fit(Nat.add(Bytes.count(p), s), bound) = (
    %Equal.sym(Nat, Bytes.count(p), Nat.add(n, m), size) : Fit(Nat.add(_, s), bound)
    %Equal.sym(Nat, Nat.add(Nat.add(n, m), s), Nat.add(n, Nat.add(m, s)), N.add_assoc(n, m, s)) : Fit(_, bound)
    fit)
  +sum : Bytes.room(Nat.add(n, Nat.add(m, Bytes.count(r))), bound) = (
    %Equal.sym(Nat, Bytes.count(r), s, len) : Bytes.room(Nat.add(n, Nat.add(m, _)), bound)
    room(Nat.add(n, Nat.add(m, s)), bound, fit))
  %Equal.sym(B.Bytes, B.concat(Con{Bytes.wire(x), Cat.wires(xs)}), B.append(Bytes.wire(x), B.concat(Cat.wires(xs))), linked) :
    {Mp.chunks.go(Cat.wires(xs), first(b, Bytes.wire(p))) == Mp.chunks.end(first(b, B.append(Bytes.wire(a), _))) : Output()}
  %Equal.sym(B.Bytes, B.concat(Cat.wires(xs)), Bytes.wire(r), Cat.bridge(xs)) :
    {Mp.chunks.go(Cat.wires(xs), first(b, Bytes.wire(p))) == Mp.chunks.end(first(b, B.append(Bytes.wire(a), B.append(Bytes.wire(x), _)))) : Output()}
  %Bytes.assoc(a, x, r, bound, wide, ca, cx, clean, sum) :
    {Mp.chunks.go(Cat.wires(xs), first(b, Bytes.wire(p))) == Mp.chunks.end(first(b, _)) : Output()}
  %Equal.sym(B.Bytes, B.append(Bytes.wire(a), Bytes.wire(x)), Bytes.wire(p), Bytes.bridge(a, x)) :
    {Mp.chunks.go(Cat.wires(xs), first(b, Bytes.wire(p))) == Mp.chunks.end(first(b, B.append(_, Bytes.wire(r)))) : Output()}
  %Cat.bridge(xs) :
    {Mp.chunks.go(Cat.wires(xs), first(b, Bytes.wire(p))) == Mp.chunks.end(first(b, B.append(Bytes.wire(p), _))) : Output()}
  rec(p, both, f, safe)

def safe_triple(+xs: List<&2, Bytes.View>, both: Chunk.Safe(xs) & Chunk.Safe(xs)) -> Chunk.Safe(xs) & (Chunk.Safe(xs) & Chunk.Safe(xs)):
  (one, two) = both
  (one, Chunk.safe_pair(xs, two))

def prefix_fit(+n: Nat, +m: Nat, +p: Nat, +bound: Nat, fit: Fit(Nat.add(n, Nat.add(m, p)), bound)) -> Fit(Nat.add(n, m), bound):
  smaller(Nat.add(n, m), Nat.add(n, Nat.add(m, p)), bound, N.add_le_add_left(m, Nat.add(m, p), n, N.le_add_right(m, p)), fit)

def cons(+b: String, +bound: Nat, +a: Bytes.View, +x: Bytes.View, +xs: List<&2, Bytes.View>,
    +wide: N.le(bound, L.pow2(32n)), +ca: Bytes.Canonical(a), +cx: Bytes.Canonical(x),
    +fit: Fit(Nat.add(Bytes.count(a), Nat.add(Bytes.count(x), Packet.total(xs))), bound),
    safe: Chunk.Safe(xs) & (Chunk.Safe(xs) & Chunk.Safe(xs)), rec: Next(xs, b, bound),
    merge: {Mp.chunks.step(first(b, Bytes.wire(a)), Bytes.wire(x)) == first(b, Bytes.wire(Bytes.append(a, x))) : State()}) ->
    {Mp.chunks.go(Con{Bytes.wire(x), Cat.wires(xs)}, first(b, Bytes.wire(a))) ==
      Mp.chunks.end(first(b, B.append(Bytes.wire(a), B.concat(Con{Bytes.wire(x), Cat.wires(xs)})))) : Output()}:
  Bytes.View{+nx, +tx} = x
  (one, (left, right)) = safe
  +n = Bytes.count(a)
  +p0 : Bytes.View = Bytes.View{nx, tx}
  +m = U32.to_nat(nx)
  +p = Packet.total(xs)
  +total = Nat.add(n, Nat.add(m, p))
  +prefix = prefix_fit(n, m, p, bound, fit)
  +rest = smaller(Nat.add(m, p), total, bound, N.le_add_left(Nat.add(m, p), n), fit)
  +tail = smaller(p, Nat.add(m, p), bound, N.le_add_left(p, m), rest)
  -old = Mp.chunks.step(first(b, Bytes.wire(a)), Bytes.wire(p0))
  -next = first(b, Bytes.wire(Bytes.append(a, p0)))
  Equal.trans(Output(), Mp.chunks.go(Cat.wires(xs), old), Mp.chunks.go(Cat.wires(xs), next),
    Mp.chunks.end(first(b, B.append(Bytes.wire(a), B.concat(Con{Bytes.wire(p0), Cat.wires(xs)})))),
    Equal.cong(State(), Output(), s => Mp.chunks.go(Cat.wires(xs), s), old, next, merge),
    step(a, p0, xs, b, bound, wide, ca, cx, fit, one, Chunk.linked(p0, xs, bound, wide, room(Nat.add(m, p), bound, rest), cx, left),
      Chunk.facts(xs, bound, wide, room(p, bound, tail), right), Bytes.facts(a, p0, bound, ca, cx, room(Nat.add(n, m), bound, prefix), wide), rec))

def fold(~merge: @+b:String -> @+bound:Nat -> Merge(b, bound), +b: String, +bound: Nat, +xs: List<&2, Bytes.View>, +a: Bytes.View,
    +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(Wire.delimiter(b)), bound),
    +ca: Bytes.Canonical(a), +fit: Fit(Nat.add(Bytes.count(a), Packet.total(xs)), bound), safe: Chunk.Safe(xs)) ->
    {Mp.chunks.go(Cat.wires(xs), first(b, Bytes.wire(a))) == Mp.chunks.end(first(b, B.append(Bytes.wire(a), B.concat(Cat.wires(xs))))) : Output()}:
  match xs safe:
    case Nil{} Unit{}: base(a, b, bound, ca, fit, wide)
    case Con{Bytes.View{+n, +t}, +tail} Tuple{+cx, rest}:
      +x : Bytes.View = Bytes.View{n, t}
      cons(b, bound, a, x, tail, wide, ca, cx, fit, safe_triple(tail, Chunk.safe_pair(tail, rest)),
        p => clean => lim => others => fold(~merge, b, bound, tail, p, wide, nf, clean, lim, others),
        merge(b, bound, wide, nf, a, x, ca, cx, prefix_fit(Bytes.count(a), Bytes.count(x), Packet.total(tail), bound, fit)))
