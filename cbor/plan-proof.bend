import Base
import ./cbor.bend as Cbor
import ./model.bend as Model
import ./head-model.bend as H
import ./value-model.bend as V
import ./writer-proof.bend as Writer
import ./utf8-proof.bend as U8
import ../bytes/bytes.bend as LocalBytes
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Heads write their raw octets
# ---------------------------

def sixteen.feed(fits: Bool, +major: U32, +v: U32, -o: Cbor.W) -> {Cbor.head.u32.sixteen(fits, major, v, o) == Writer.feed(H.hraw.sixteen(fits, major, v), o) : Cbor.W}:
  match fits:
    case True{}:
      {==}
    case False{}:
      {==}

def eight.feed(fits: Bool, +major: U32, +v: U32, -o: Cbor.W) -> {Cbor.head.u32.eight(fits, major, v, o) == Writer.feed(H.hraw.eight(fits, major, v), o) : Cbor.W}:
  match fits:
    case True{}:
      {==}
    case False{}:
      sixteen.feed(U32.is_eq(U32.shrn(v, 16n), 0), major, v, o)

def small.feed(small: Bool, +major: U32, +v: U32, -o: Cbor.W) -> {Cbor.head.u32.small(small, major, v, o) == Writer.feed(H.hraw.small(small, major, v), o) : Cbor.W}:
  match small:
    case True{}:
      {==}
    case False{}:
      eight.feed(U32.is_le(v, 255), major, v, o)

def head.feed(+major: U32, +v: U32, -o: Cbor.W) -> {Cbor.head.u32(major, v, o) == Writer.feed(H.hraw(major, v), o) : Cbor.W}:
  small.feed(U32.is_lt(v, 24), major, v, o)

def uint.small.feed(small: Bool, +major: U32, +hi: U32, +lo: U32, -o: Cbor.W) -> {Cbor.uint.bytes.small(small, major, hi, lo, o) == Writer.feed(H.uraw.small(small, major, hi, lo), o) : Cbor.W}:
  match small:
    case True{}:
      head.feed(major, lo, o)
    case False{}:
      {==}

def uint.feed(+major: U32, +v: Cbor.W64, -o: Cbor.W) -> {Cbor.uint.bytes(major, v, o) == Writer.feed(H.uraw(major, v), o) : Cbor.W}:
  match v:
    case Cbor.W64{+hi, +lo}:
      uint.small.feed(U32.is_eq(hi, 0), major, hi, lo, o)

def simple.feed(+s: Cbor.Simple, -o: Cbor.W) -> {Cbor.write.simple(s, o) == Writer.feed(H.sraw(s), o) : Cbor.W}:
  match s:
    case Cbor.SFalse{}:
      {==}
    case Cbor.STrue{}:
      {==}
    case Cbor.SNull{}:
      {==}
    case Cbor.SUndefined{}:
      {==}
    case Cbor.Other{+v}:
      head.feed(7, v, o)

def float.feed(+f: Cbor.Float, -o: Cbor.W) -> {Cbor.write.float(f, o) == Writer.feed(H.fraw(f), o) : Cbor.W}:
  match f:
    case Cbor.Half{+b}:
      {==}
    case Cbor.Single{+b}:
      {==}
    case Cbor.Double{Cbor.W64{+hi, +lo}}:
      {==}

def blen(xs: List<&2, U32>) -> U32:
  Bytes.count(Model.byte.text(xs), 0)

# pow2(32n) stays out of Fits: unfolding a predicate that holds it overflows the checker (bendlang/bend#1071).
def Fits(+xs: List<&2, U32>, +limit: Nat) -> Data:
  MNat.lt(Nat.add(String.length(Model.byte.text(xs)), 3n), limit)

# A string writes its head, then its octets.
def str.feed(+major: U32, +xs: List<&2, U32>, -o: Cbor.W, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), fit: Fits(xs, limit), octs: Model.octets(xs)) -> {Cbor.write.str(major, Model.pack(xs), o) == Writer.feed(List.append(&2, U32, H.hraw(major, blen(xs)), xs), o) : Cbor.W}:
  +hd = H.hraw(major, blen(xs))
  %Equal.sym(Cbor.W, Writer.feed(List.append(&2, U32, hd, xs), o), Writer.feed(xs, Writer.feed(hd, o)), Writer.feed.cat(hd, xs, o)) : {Cbor.write.str(major, Model.pack(xs), o) == _ : Cbor.W}
  %head.feed(major, blen(xs), o) : {Cbor.write.str(major, Model.pack(xs), o) == Writer.feed(xs, _) : Cbor.W}
  Writer.raw.bridge(xs, Cbor.head.u32(major, blen(xs), o), limit, fit, hu, octs)

# Plans and what they write
# -------------------------

def Writes(-p: Cbor.Plan, +xs: List<&2, U32>) -> Type:
  @-o: Cbor.W -> {Cbor.write.plan(p, o) == Writer.feed(xs, o) : Cbor.W}

# r is (n, Some{p}) for a plan p that writes xs.
def PW(-r: Nat & Maybe<&1, Cbor.Plan>, +n: Nat, +xs: List<&2, U32>) -> Type:
  &p: Cbor.Plan -> Sigma<&1, &1, {(n, Some{p}) == r : Nat & Maybe<&1, Cbor.Plan>}, e => Writes(p, xs)>

def seq.writes(-a: Cbor.Plan, -b: Cbor.Plan, +xa: List<&2, U32>, +xb: List<&2, U32>, wa: Writes(a, xa), wb: Writes(b, xb)) -> Writes(Cbor.PSeq{a, b}, List.append(&2, U32, xa, xb)):
  o =>
    %Equal.sym(Cbor.W, Writer.feed(List.append(&2, U32, xa, xb), o), Writer.feed(xb, Writer.feed(xa, o)), Writer.feed.cat(xa, xb, o)) : {Cbor.write.plan(b, Cbor.write.plan(a, o)) == _ : Cbor.W}
    %Equal.sym(Cbor.W, Cbor.write.plan(a, o), Writer.feed(xa, o), wa(o)) : {Cbor.write.plan(b, _) == Writer.feed(xb, Writer.feed(xa, o)) : Cbor.W}
    wb(Writer.feed(xa, o))

def leaf(-r: Nat & Maybe<&1, Cbor.Plan>, p: Cbor.Plan, +xs: List<&2, U32>, e: {(0n, Some{p}) == r : Nat & Maybe<&1, Cbor.Plan>}, w: Writes(p, xs)) -> PW(r, 0n, xs):
  (p, (e, w))

def head.writes(+major: U32, +v: Cbor.W64) -> Writes(Cbor.PHead{major, v}, H.uraw(major, v)):
  o => uint.feed(major, v, o)

def cnt(hd: Bool, +n: Nat) -> Nat:
  match hd:
    case True{}:
      0n
    case False{}:
      n

def mhead(hd: Bool, +major: U32, +n: Nat, +body: List<&2, U32>) -> List<&2, U32>:
  match hd:
    case True{}:
      List.append(&2, U32, H.hraw(major, U32.from_nat(n)), body)
    case False{}:
      body

def count.pw(+major: U32, hd: Bool, +n: Nat, p: Cbor.Plan, +xs: List<&2, U32>, w: Writes(p, xs)) -> PW(Cbor.plan.count(major, hd, n, Some{p}), cnt(hd, n), mhead(hd, major, n, xs)):
  match hd:
    case True{}:
      (Cbor.PSeq{Cbor.PHead{major, Cbor.W64{0, U32.from_nat(n)}}, p}, ({==}, seq.writes(Cbor.PHead{major, Cbor.W64{0, U32.from_nat(n)}}, p, H.hraw(major, U32.from_nat(n)), xs, head.writes(major, Cbor.W64{0, U32.from_nat(n)}), w)))
    case False{}:
      (p, ({==}, w))

def cons.pw(+major: U32, hd: Bool, -r1: Nat & Maybe<&1, Cbor.Plan>, -r2: Nat & Maybe<&1, Cbor.Plan>, +n1: Nat, +n2: Nat, +x1: List<&2, U32>, +x2: List<&2, U32>, a: PW(r1, n1, x1), b: PW(r2, n2, x2)) ->
  PW(Cbor.plan.cons(major, hd, r1, r2), cnt(hd, 1n+n2), mhead(hd, major, 1n+n2, List.append(&2, U32, x1, x2))):
  match a b:
    case Tuple{pa, Tuple{ea, wa}} Tuple{pb, Tuple{eb, wb}}:
      %ea : PW(Cbor.plan.cons(major, hd, _, r2), cnt(hd, 1n+n2), mhead(hd, major, 1n+n2, List.append(&2, U32, x1, x2)))
      %eb : PW(Cbor.plan.cons(major, hd, (n1, Some{pa}), _), cnt(hd, 1n+n2), mhead(hd, major, 1n+n2, List.append(&2, U32, x1, x2)))
      count.pw(major, hd, 1n+n2, Cbor.PSeq{pa, pb}, List.append(&2, U32, x1, x2), seq.writes(pa, pb, x1, x2, wa, wb))

def entry.pw(-r1: Nat & Maybe<&1, Cbor.Plan>, -r2: Nat & Maybe<&1, Cbor.Plan>, +n1: Nat, +n2: Nat, +x1: List<&2, U32>, +x2: List<&2, U32>, a: PW(r1, n1, x1), b: PW(r2, n2, x2)) ->
  PW(Cbor.plan.entry(r1, r2), 0n, List.append(&2, U32, x1, x2)):
  match a b:
    case Tuple{pa, Tuple{ea, wa}} Tuple{pb, Tuple{eb, wb}}:
      %ea : PW(Cbor.plan.entry(_, r2), 0n, List.append(&2, U32, x1, x2))
      %eb : PW(Cbor.plan.entry((n1, Some{pa}), _), 0n, List.append(&2, U32, x1, x2))
      (Cbor.PSeq{pa, pb}, ({==}, seq.writes(pa, pb, x1, x2, wa, wb)))

def tag.pw(+number: Cbor.W64, -r: Nat & Maybe<&1, Cbor.Plan>, +n: Nat, +x: List<&2, U32>, a: PW(r, n, x)) ->
  PW(Cbor.plan.tag(number, r), 0n, List.append(&2, U32, H.uraw(6, number), x)):
  match a:
    case Tuple{p, Tuple{e, w}}:
      %e : PW(Cbor.plan.tag(number, _), 0n, List.append(&2, U32, H.uraw(6, number), x))
      (Cbor.PSeq{Cbor.PHead{6, number}, p}, ({==}, seq.writes(Cbor.PHead{6, number}, p, H.uraw(6, number), x, head.writes(6, number), w)))
