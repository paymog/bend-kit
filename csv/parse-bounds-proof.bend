import Base
import ./csv.bend as Csv
import ./scan-bounds-proof.bend as S
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Records() -> Type:
  List<&1, List<&1, Bytes.Bytes>>

def ResultBounds(+len: U32, r: Result<&1, &1, U32, Records()>) -> Data:
  match r:
    case Fail{at}:
      N.le(U32.to_nat(at), U32.to_nat(len))
    case Done{rs}:
      Unit

def NextBounds(+start: U32, +len: U32, r: Csv.Next) -> Data:
  match r:
    case Csv.Bad{at}:
      S.InBounds(U32.to_nat(start), U32.to_nat(len), at)
    case Csv.End{}:
      Unit
    case Csv.Row{rs, Csv.Cur{Bytes.Bytes{l, buf}, at}}:
      +Sigma<{l == len : U32}, _ => S.InBounds(U32.to_nat(start), U32.to_nat(len), at)>

def row.fin(+start: U32, +len: U32, +at: U32, r: Array<U32> & List<&1, Bytes.Bytes>, h: S.InBounds(U32.to_nat(start), U32.to_nat(len), at)) ->
  NextBounds(start, len, Csv.next.fin(len, at, r)):
  (buf, fs) = r
  ({==}, h)

def row(+start: U32, +len: U32, r: Array<U32> & Csv.Scan, h: S.ScanBounds(U32.to_nat(start), U32.to_nat(len), r)) ->
  NextBounds(start, len, Csv.next.row(len, r)):
  (a, sc) = r
  match sc:
    case Csv.SRow{sp, +at}:
      row.fin(start, len, at, Csv.cut.go(sp, (a, Nil{})), h)
    case Csv.SBad{at}:
      h

def next.case(+start: U32, +len: U32, +t: Tree.Tree<U32>, more: Bool, e: {U32.is_lt(start, len) == more : Bool}) ->
  NextBounds(start, len, Csv.next.if(more, len, Tree.reify(U32, t), start)):
  match more:
    case False{}:
      Unit{}
    case True{}:
      buf = Tree.reify(U32, t)
      +n = U32.to_nat(start)
      +m = U32.to_nat(len)
      +live : N.lt(n, m) = (%L.u32_is_lt_nat(start, len) : {_ == True{} : Bool}; e)
      +fuel : Nat = 1n+U32.to_nat(U32.sub(len, start))
      row(start, len, Csv.rec.go(fuel, Csv.SStart{}, Csv.pk(buf, len, start), len, start, start, False{}, Nil{}),
        S.scan(fuel, Csv.SStart{}, Tree.reify(U32, t), len, start, start, False{}, Nil{}, n, (N.le_refl(n), N.le_of_lt(n, m, live))))

def next.tree(+start: U32, +len: U32, +t: Tree.Tree<U32>) -> NextBounds(start, len, Csv.next(Csv.Cur{Bytes.Bytes{len, Tree.reify(U32, t)}, start})):
  next.case(start, len, t, U32.is_lt(start, len), {==})

def next.snap(+start: U32, +len: U32, -buf: Array<U32>, h: Tree.Snapshot(U32, buf)) -> NextBounds(start, len, Csv.next(Csv.Cur{Bytes.Bytes{len, buf}, start})):
  match h:
    case Tuple{+t, Tuple{e, u}}:
      %e : NextBounds(start, len, Csv.next(Csv.Cur{Bytes.Bytes{len, _}, start}))
      next.tree(start, len, t)

def next(+start: U32, +len: U32, buf: Array<U32>) -> NextBounds(start, len, Csv.next(Csv.Cur{Bytes.Bytes{len, buf}, start})):
  next.snap(start, len, buf, Tree.snapshot(U32, buf))

def upper(+start: U32, +len: U32, +at: U32, h: S.InBounds(U32.to_nat(start), U32.to_nat(len), at)) -> N.le(U32.to_nat(at), U32.to_nat(len)):
  (low, high) = h
  high

def parse.advance(+p: Nat, +len: U32, +at: U32, -buf: Array<U32>, h: Tree.Snapshot(U32, buf), acc: Records(),
  go: @+t:Tree.Tree<U32> -> @rs:Records() -> ResultBounds(len, Csv.parse.go(p, Csv.next(Csv.Cur{Bytes.Bytes{len, Tree.reify(U32, t)}, at}), rs))) ->
  ResultBounds(len, Csv.parse.go(p, Csv.next(Csv.Cur{Bytes.Bytes{len, buf}, at}), acc)):
  match h:
    case Tuple{+t, Tuple{e, u}}:
      %e : ResultBounds(len, Csv.parse.go(p, Csv.next(Csv.Cur{Bytes.Bytes{len, _}, at}), acc))
      go(t, acc)

def parse.go(+fuel: Nat, +start: U32, +len: U32, nx: Csv.Next, acc: Records(), h: NextBounds(start, len, nx)) -> ResultBounds(len, Csv.parse.go(fuel, nx, acc)):
  match fuel:
    case 0n:
      N.zero_le(U32.to_nat(len))
    case 1n+ +p:
      match nx:
        case Csv.End{}:
          Unit{}
        case Csv.Bad{+at}:
          upper(start, len, at, h)
        case Csv.Row{fs, Csv.Cur{Bytes.Bytes{+m, buf}, +at}}:
          (same, span) = h
          %same : ResultBounds(_, Csv.parse.go(p, Csv.next(Csv.Cur{Bytes.Bytes{m, buf}, at}), fs <> acc))
          parse.advance(p, m, at, buf, Tree.snapshot(U32, buf), fs <> acc,
            +t => rs => parse.go(p, at, m, Csv.next(Csv.Cur{Bytes.Bytes{m, Tree.reify(U32, t)}, at}), rs, next.tree(at, m, t)))

def size(b: Bytes.Bytes) -> U32:
  Bytes.Bytes{len, buf} = b
  len

def parse(b: Bytes.Bytes) -> ResultBounds(size(b), Csv.parse(b)):
  Bytes.Bytes{+len, buf} = b
  +p : Nat = 1n+U32.to_nat(len)
  parse.advance(p, len, 0, buf, Tree.snapshot(U32, buf), Nil{},
    +t => rs => parse.go(p, 0, len, Csv.next(Csv.Cur{Bytes.Bytes{len, Tree.reify(U32, t)}, 0}), rs, next.tree(0, len, t)))

def source.len(c: Csv.Cur) -> U32:
  Csv.Cur{b, at} = c
  size(b)

def source.at(c: Csv.Cur) -> U32:
  Csv.Cur{b, at} = c
  at

def cursor(c: Csv.Cur) -> NextBounds(source.at(c), source.len(c), Csv.next(c)):
  Csv.Cur{Bytes.Bytes{+len, buf}, +at} = c
  next(at, len, buf)
