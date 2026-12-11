import Base
import ./csv.bend as Csv
import ./scan-bounds-proof.bend as S
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Active(k: Csv.ByteKind) -> Data:
  match k:
    case Csv.Eof{}: Empty
    case _: Unit

def active.group(q: Bool, c: Bool, l: Bool, r: Bool) -> Active(Csv.byte.group(q, c, l, r)):
  match q:
    case True{}: Unit{}
    case False{}:
      match c:
        case True{}: Unit{}
        case False{}:
          match l:
            case True{}: Unit{}
            case False{}:
              match r:
                case True{}: Unit{}
                case False{}: Unit{}

def ActiveRead(r: Array<U32> & Csv.ByteKind) -> Data:
  (a, k) = r
  Active(k)

def active.read(r: Array<U32> & U32) -> ActiveRead(Csv.pk.kind(r)):
  (a, +c) = r
  active.group(U32.is_eq(c, 34), U32.is_eq(c, 44), U32.is_eq(c, 10), U32.is_eq(c, 13))

def ScanProgress(+i: U32, r: Array<U32> & Csv.Scan) -> Data:
  (a, sc) = r
  match sc:
    case Csv.SBad{at}: Unit
    case Csv.SRow{sp, at}: N.lt(U32.to_nat(i), U32.to_nat(at))

def strict(+i: U32, +at: U32, +limit: Nat, h: S.InBounds(1n+U32.to_nat(i), limit, at)) -> N.lt(U32.to_nat(i), U32.to_nat(at)):
  (lo, hi) = h
  N.lt_of_succ_le(U32.to_nat(i), U32.to_nat(at), lo)

def after(+i: U32, +limit: Nat, r: Array<U32> & Csv.Scan, h: S.ScanBounds(1n+U32.to_nat(i), limit, r)) -> ScanProgress(i, r):
  (a, sc) = r
  match sc:
    case Csv.SBad{at}: Unit{}
    case Csv.SRow{sp, +at}: strict(i, at, limit, h)

def Step(+p: Nat, +len: U32, +i: U32) -> Type:
  @+st:Csv.St -> @a:Array<U32> -> @+start:U32 -> @+sp:List<&2,Csv.Span> ->
    ScanProgress(i, Csv.rec.go(p, st, Csv.pk(a, len, U32.add(i, 1)), len, U32.add(i, 1), start, False{}, sp))

def kind(+p: Nat, +len: U32, +i: U32, r: Array<U32> & Csv.ByteKind, h: ActiveRead(r),
  step: N.lt(U32.to_nat(i), U32.to_nat(U32.add(i, 1))), go: Step(p, len, i)) ->
  ScanProgress(i, Csv.rec.go(1n+p, Csv.SStart{}, r, len, i, i, False{}, Nil{})):
  (a, +k) = r
  match k:
    case Csv.Eof{}:
      Empty.absurd(N.lt(U32.to_nat(i), U32.to_nat(i)), h)
    case Csv.LF{}:
      step
    case Csv.CR{}:
      go(Csv.SCR{}, a, U32.add(i, 1), Nil{})
    case Csv.Comma{}:
      go(Csv.SStart{}, a, U32.add(i, 1), [Csv.Span{i, i, False{}}])
    case Csv.Quote{}:
      go(Csv.SQ{}, a, U32.add(i, 1), Nil{})
    case Csv.Ordinary{}:
      go(Csv.SUnq{}, a, i, Nil{})

def scan.from.snapshot(+p: Nat, +len: U32, +i: U32, +st: Csv.St, -a: Array<U32>, snap: Tree.Snapshot(U32, a), +start: U32, +sp: List<&2,Csv.Span>,
  h: S.InBounds(1n+U32.to_nat(i), U32.to_nat(len), U32.add(i, 1))) ->
  ScanProgress(i, Csv.rec.go(p, st, Csv.pk(a, len, U32.add(i, 1)), len, U32.add(i, 1), start, False{}, sp)):
  match snap:
    case Tuple{+t, Tuple{e, u}}:
      +j = U32.add(i, 1)
      %e : ScanProgress(i, Csv.rec.go(p, st, Csv.pk(_, len, j), len, j, start, False{}, sp))
      after(i, U32.to_nat(len), Csv.rec.go(p, st, Csv.pk(Tree.reify(U32, t), len, j), len, j, start, False{}, sp),
        S.scan(p, st, Tree.reify(U32, t), len, j, start, False{}, sp, 1n+U32.to_nat(i), h))

def scan.from(+p: Nat, +len: U32, +i: U32, +st: Csv.St, a: Array<U32>, +start: U32, +sp: List<&2,Csv.Span>,
  h: S.InBounds(1n+U32.to_nat(i), U32.to_nat(len), U32.add(i, 1))) ->
  ScanProgress(i, Csv.rec.go(p, st, Csv.pk(a, len, U32.add(i, 1)), len, U32.add(i, 1), start, False{}, sp)):
  scan.from.snapshot(p, len, i, st, a, Tree.snapshot(U32, a), start, sp, h)

def peek(+p: Nat, +len: U32, +i: U32, r: Array<U32> & U32, +ok: {U32.is_lt(i, len) == True{} : Bool}) ->
  ScanProgress(i, Csv.rec.go(1n+p, Csv.SStart{}, Csv.pk.kind(r), len, i, i, False{}, Nil{})):
  (a, +c) = r
  +n = U32.to_nat(i)
  +live : N.lt(n, U32.to_nat(len)) = (%L.u32_is_lt_nat(i, len) : {_ == True{} : Bool}; ok)
  +h : S.InBounds(1n+n, U32.to_nat(len), U32.add(i, 1)) =
    (%Equal.sym(Nat, U32.to_nat(U32.add(i, 1)), 1n+n, S.next.word(i, len, N.succ_le_of_lt(n, U32.to_nat(len), live))) :
      +Sigma<N.le(1n+n, _), _ => N.le(_, U32.to_nat(len))>;
      (N.le_refl(1n+n), N.succ_le_of_lt(n, U32.to_nat(len), live)))
  kind(p, len, i, (a, Csv.byte.kind(c)), active.group(U32.is_eq(c, 34), U32.is_eq(c, 44), U32.is_eq(c, 10), U32.is_eq(c, 13)),
    strict(i, U32.add(i, 1), U32.to_nat(len), h), +st => buf => +start => +sp => scan.from(p, len, i, st, buf, start, sp, h))

def scan(+p: Nat, +len: U32, +i: U32, a: Array<U32>, +h: {U32.is_lt(i, len) == True{} : Bool}) ->
  ScanProgress(i, Csv.rec.go(1n+p, Csv.SStart{}, Csv.pk(a, len, i), len, i, i, False{}, Nil{})):
  %Equal.sym(Bool, U32.is_lt(i, len), True{}, h) :
    ScanProgress(i, Csv.rec.go(1n+p, Csv.SStart{}, Csv.pk.if(_, a, i), len, i, i, False{}, Nil{}))
  peek(p, len, i, Bytes.peek(a, i), h)
