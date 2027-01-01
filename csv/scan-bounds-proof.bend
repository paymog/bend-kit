import Base
import ./csv.bend as Csv
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def scan.offset(sc: Csv.Scan) -> U32:
  match sc:
    case Csv.SBad{at}:
      at
    case Csv.SRow{sp, at}:
      at

def offset(r: Array<U32> & Csv.Scan) -> U32:
  (a, sc) = r
  scan.offset(sc)

def InBounds(+low: Nat, +limit: Nat, +i: U32) -> Data:
  +Sigma<N.le(low, U32.to_nat(i)), _ => N.le(U32.to_nat(i), limit)>

def ScanBounds(+low: Nat, +limit: Nat, out: Array<U32> & Csv.Scan) -> Data:
  InBounds(low, limit, offset(out))

def Advance(+fuel: Nat, +low: Nat, +len: U32, +i: U32) -> Type:
  @st:Csv.St -> @buf:Array<U32> -> @+start:U32 -> @esc:Bool -> @sp:List<&2, Csv.Span> ->
  ScanBounds(low, U32.to_nat(len), Csv.rec.go(fuel, st, Csv.pk(buf, len, i), len, i, start, esc, sp))

def live.start(+p: Nat, r: Array<U32> & Csv.ByteKind, +len: U32, +i: U32, +s: U32, esc: Bool, +sp: List<&2, Csv.Span>, +low: Nat,
  at: InBounds(low, U32.to_nat(len), i), step: InBounds(low, U32.to_nat(len), U32.add(i, 1)), go: Advance(p, low, len, U32.add(i, 1))) ->
  ScanBounds(low, U32.to_nat(len), Csv.rec.go(1n+p, Csv.SStart{}, r, len, i, s, esc, sp)):
  (a, +c) = r
  match c:
    case Csv.Quote{}:
      go(Csv.SQ{}, a, U32.add(i, 1), False{}, sp)
    case Csv.Comma{}:
      go(Csv.SStart{}, a, U32.add(i, 1), False{}, Csv.Span{i, i, False{}} <> sp)
    case Csv.LF{}:
      step
    case Csv.CR{}:
      go(Csv.SCR{}, a, U32.add(i, 1), False{}, Csv.start.sp(sp, i))
    case Csv.Eof{}:
      at
    case Csv.Ordinary{}:
      go(Csv.SUnq{}, a, i, False{}, sp)

def live.unq(+p: Nat, r: Array<U32> & Csv.ByteKind, +len: U32, +i: U32, +s: U32, esc: Bool, +sp: List<&2, Csv.Span>, +low: Nat,
  at: InBounds(low, U32.to_nat(len), i), step: InBounds(low, U32.to_nat(len), U32.add(i, 1)), go: Advance(p, low, len, U32.add(i, 1))) ->
  ScanBounds(low, U32.to_nat(len), Csv.rec.go(1n+p, Csv.SUnq{}, r, len, i, s, esc, sp)):
  (a, +c) = r
  match c:
    case Csv.Comma{}:
      go(Csv.SStart{}, a, U32.add(i, 1), False{}, Csv.Span{s, i, False{}} <> sp)
    case Csv.LF{}:
      step
    case Csv.CR{}:
      go(Csv.SCR{}, a, U32.add(i, 1), False{}, Csv.Span{s, i, False{}} <> sp)
    case Csv.Eof{}:
      at
    case Csv.Quote{}:
      at
    case Csv.Ordinary{}:
      go(Csv.SUnq{}, a, s, False{}, sp)

def live.q(+p: Nat, r: Array<U32> & Csv.ByteKind, +len: U32, +i: U32, +s: U32, +esc: Bool, +sp: List<&2, Csv.Span>, +low: Nat,
  at: InBounds(low, U32.to_nat(len), i), go: Advance(p, low, len, U32.add(i, 1))) ->
  ScanBounds(low, U32.to_nat(len), Csv.rec.go(1n+p, Csv.SQ{}, r, len, i, s, esc, sp)):
  (a, +c) = r
  match c:
    case Csv.Quote{}:
      go(Csv.SQQ{}, a, s, esc, sp)
    case Csv.Eof{}:
      at
    case Csv.Comma{}:
      go(Csv.SQ{}, a, s, esc, sp)
    case Csv.LF{}:
      go(Csv.SQ{}, a, s, esc, sp)
    case Csv.CR{}:
      go(Csv.SQ{}, a, s, esc, sp)
    case Csv.Ordinary{}:
      go(Csv.SQ{}, a, s, esc, sp)

def live.qq(+p: Nat, r: Array<U32> & Csv.ByteKind, +len: U32, +i: U32, +s: U32, +esc: Bool, +sp: List<&2, Csv.Span>, +low: Nat,
  at: InBounds(low, U32.to_nat(len), i), step: InBounds(low, U32.to_nat(len), U32.add(i, 1)), go: Advance(p, low, len, U32.add(i, 1))) ->
  ScanBounds(low, U32.to_nat(len), Csv.rec.go(1n+p, Csv.SQQ{}, r, len, i, s, esc, sp)):
  (a, +c) = r
  match c:
    case Csv.Quote{}:
      go(Csv.SQ{}, a, s, True{}, sp)
    case Csv.Comma{}:
      go(Csv.SStart{}, a, U32.add(i, 1), False{}, Csv.Span{s, U32.sub(i, 1), esc} <> sp)
    case Csv.LF{}:
      step
    case Csv.CR{}:
      go(Csv.SCR{}, a, U32.add(i, 1), False{}, Csv.Span{s, U32.sub(i, 1), esc} <> sp)
    case Csv.Eof{}:
      at
    case Csv.Ordinary{}:
      at

def live.cr(+p: Nat, r: Array<U32> & Csv.ByteKind, +len: U32, +i: U32, +s: U32, esc: Bool, +sp: List<&2, Csv.Span>, +low: Nat,
  at: InBounds(low, U32.to_nat(len), i), step: InBounds(low, U32.to_nat(len), U32.add(i, 1))) ->
  ScanBounds(low, U32.to_nat(len), Csv.rec.go(1n+p, Csv.SCR{}, r, len, i, s, esc, sp)):
  (a, +c) = r
  match c:
    case Csv.LF{}:
      step
    case Csv.Quote{}:
      at
    case Csv.Comma{}:
      at
    case Csv.CR{}:
      at
    case Csv.Eof{}:
      at
    case Csv.Ordinary{}:
      at

def live(+p: Nat, st: Csv.St, r: Array<U32> & Csv.ByteKind, +len: U32, +i: U32, +s: U32, esc: Bool, +sp: List<&2, Csv.Span>, +low: Nat,
  at: InBounds(low, U32.to_nat(len), i), step: InBounds(low, U32.to_nat(len), U32.add(i, 1)), go: Advance(p, low, len, U32.add(i, 1))) ->
  ScanBounds(low, U32.to_nat(len), Csv.rec.go(1n+p, st, r, len, i, s, esc, sp)):
  match st:
    case Csv.SStart{}:
      live.start(p, r, len, i, s, esc, sp, low, at, step, go)
    case Csv.SUnq{}:
      live.unq(p, r, len, i, s, esc, sp, low, at, step, go)
    case Csv.SQ{}:
      live.q(p, r, len, i, s, esc, sp, low, at, go)
    case Csv.SQQ{}:
      live.qq(p, r, len, i, s, esc, sp, low, at, step, go)
    case Csv.SCR{}:
      live.cr(p, r, len, i, s, esc, sp, low, at, step)

def end(+p: Nat, st: Csv.St, -a: Array<U32>, +len: U32, +i: U32, +s: U32, esc: Bool, +sp: List<&2, Csv.Span>, +low: Nat,
  at: InBounds(low, U32.to_nat(len), i)) -> ScanBounds(low, U32.to_nat(len), Csv.rec.go(1n+p, st, (a, Csv.Eof{}), len, i, s, esc, sp)):
  match st:
    case Csv.SStart{}:
      at
    case Csv.SUnq{}:
      at
    case Csv.SQ{}:
      at
    case Csv.SQQ{}:
      at
    case Csv.SCR{}:
      at

def next.word(+i: U32, +len: U32, h: N.le(1n+U32.to_nat(i), U32.to_nat(len))) -> {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}:
  %Equal.sym(U32, U32.add(i, 1), U32.inc(i), L.u32_add_one(i)) : {U32.to_nat(_) == 1n+U32.to_nat(i) : Nat}
  L.u32_inc_nat(i, N.lt_of_le_of_lt(1n+U32.to_nat(i), U32.to_nat(len), L.pow2(32n), h, L.u32_to_nat_lt(len)))

def next.fits(+i: U32, +len: U32, +low: Nat, lo: N.le(low, U32.to_nat(i)), ew: {U32.is_lt(i, len) == True{} : Bool}) -> InBounds(low, U32.to_nat(len), U32.add(i, 1)):
  +n = U32.to_nat(i)
  +m = U32.to_nat(len)
  +inside : N.lt(n, m) = (%L.u32_is_lt_nat(i, len) : {_ == True{} : Bool}; ew)
  +fit = N.succ_le_of_lt(n, m, inside)
  %Equal.sym(Nat, U32.to_nat(U32.add(i, 1)), 1n+n, next.word(i, len, fit)) :
    +Sigma<N.le(low, _), _ => N.le(_, m)>
  (N.le_trans(low, n, 1n+n, lo, N.le_succ(n)), fit)

def live.checked(+p: Nat, st: Csv.St, a: Array<U32>, +len: U32, +i: U32, +s: U32, esc: Bool, +sp: List<&2, Csv.Span>, +low: Nat,
  +at: InBounds(low, U32.to_nat(len), i), eq: {U32.is_lt(i, len) == True{} : Bool}, go: Advance(p, low, len, U32.add(i, 1))) ->
  ScanBounds(low, U32.to_nat(len), Csv.rec.go(1n+p, st, Csv.pk.if(True{}, a, i), len, i, s, esc, sp)):
  (lo, hi) = at
  live(p, st, Csv.pk.if(True{}, a, i), len, i, s, esc, sp, low, at, next.fits(i, len, low, lo, eq), go)

def bounds.case(+p: Nat, st: Csv.St, a: Array<U32>, +len: U32, +i: U32, +s: U32, esc: Bool, +sp: List<&2, Csv.Span>, +low: Nat, inside: Bool,
  +eq: {U32.is_lt(i, len) == inside : Bool}, at: InBounds(low, U32.to_nat(len), i),
  go: @ok:{U32.is_lt(i, len) == True{} : Bool} -> Advance(p, low, len, U32.add(i, 1))) ->
  ScanBounds(low, U32.to_nat(len), Csv.rec.go(1n+p, st, Csv.pk.if(inside, a, i), len, i, s, esc, sp)):
  match inside:
    case False{}:
      end(p, st, a, len, i, s, esc, sp, low, at)
    case True{}:
      live.checked(p, st, a, len, i, s, esc, sp, low, at, eq, go(eq))

def next.from(+len: U32, +i: U32, +low: Nat, at: InBounds(low, U32.to_nat(len), i), eq: {U32.is_lt(i, len) == True{} : Bool}) -> InBounds(low, U32.to_nat(len), U32.add(i, 1)):
  (lo, hi) = at
  next.fits(i, len, low, lo, eq)

def zero(st: Csv.St, r: Array<U32> & Csv.ByteKind, +len: U32, +i: U32, +s: U32, esc: Bool, +sp: List<&2, Csv.Span>, +low: Nat,
  at: InBounds(low, U32.to_nat(len), i)) -> ScanBounds(low, U32.to_nat(len), Csv.rec.go(0n, st, r, len, i, s, esc, sp)):
  (a, c) = r
  at

def scan(+f: Nat, st: Csv.St, a: Array<U32>, +len: U32, +i: U32, +s: U32, esc: Bool, +sp: List<&2, Csv.Span>, +low: Nat,
  +at: InBounds(low, U32.to_nat(len), i)) -> ScanBounds(low, U32.to_nat(len), Csv.rec.go(f, st, Csv.pk(a, len, i), len, i, s, esc, sp)):
  match f:
    case 0n:
      zero(st, Csv.pk(a, len, i), len, i, s, esc, sp, low, at)
    case 1n+ +p:
      bounds.case(p, st, a, len, i, s, esc, sp, low, U32.is_lt(i, len), {==}, at,
        +eq => t => buf => +start => escaped => spans => scan(p, t, buf, len, U32.add(i, 1), start, escaped, spans, low, next.from(len, i, low, at, eq)))
