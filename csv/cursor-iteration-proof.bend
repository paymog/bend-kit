import Base
import ./csv.bend as C
import ./parse-bounds-proof.bend as B
import ./scan-bounds-proof.bend as S
import ./scan-progress-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as BoolP

def Output() -> Type:
  Result<&1, &1, U32, B.Records()>

def IterStep(+start: U32, nx: C.Next) -> Data:
  match nx:
    case C.Row{fs, C.Cur{b, at}}: N.lt(U32.to_nat(start), U32.to_nat(at))
    case _: Unit

def progress.fin(+start: U32, +len: U32, +at: U32, r: Array<U32> & List<&1, Bytes.Bytes>, h: N.lt(U32.to_nat(start), U32.to_nat(at))) ->
  IterStep(start, C.next.fin(len, at, r)):
  (a, fs) = r
  h

def progress.row(+start: U32, +len: U32, r: Array<U32> & C.Scan, h: P.ScanProgress(start, r)) -> IterStep(start, C.next.row(len, r)):
  (a, sc) = r
  match sc:
    case C.SBad{at}: Unit{}
    case C.SRow{sp, +at}:
      progress.fin(start, len, at, C.cut.go(sp, (a, Nil{})), h)

def progress.case(+start: U32, +len: U32, +t: T.Tree<U32>, more: Bool, e: {U32.is_lt(start, len) == more : Bool}) ->
  IterStep(start, C.next.if(more, len, T.reify(U32, t), start)):
  match more:
    case False{}: Unit{}
    case True{}:
      +p = U32.to_nat(U32.sub(len, start))
      progress.row(start, len, C.rec.go(1n+p, C.SStart{}, C.pk(T.reify(U32, t), len, start), len, start, start, False{}, Nil{}),
        P.scan(p, len, start, T.reify(U32, t), e))

def progress(+start: U32, +len: U32, +t: T.Tree<U32>) -> IterStep(start, C.next(C.Cur{Bytes.Bytes{len, T.reify(U32, t)}, start})):
  progress.case(start, len, t, U32.is_lt(start, len), {==})

def terminal(nx: C.Next, acc: B.Records()) -> Output():
  match nx:
    case C.End{}: Done{List.reverse(&1, List<&1, Bytes.Bytes>, acc)}
    case C.Bad{at}: Fail{at}
    case C.Row{fs, cur}: Fail{0}

# The budget counts rows, not the terminal call that observes End or Bad.
def walk(f: Nat, nx: C.Next, acc: B.Records()) -> Output():
  match f:
    case 0n:
      terminal(nx, acc)
    case 1n+p:
      match nx:
        case C.End{}: Done{List.reverse(&1, List<&1, Bytes.Bytes>, acc)}
        case C.Bad{at}: Fail{at}
        case C.Row{fs, cur}: walk(p, C.next(cur), fs <> acc)

def collect(b: Bytes.Bytes) -> Output():
  Bytes.Bytes{+len, buf} = b
  walk(U32.to_nat(len), C.next(C.cursor(Bytes.Bytes{len, buf})), Nil{})

def Enough(+f: Nat, +start: U32, +len: U32) -> Data:
  N.le(U32.to_nat(len), Nat.add(U32.to_nat(start), f))

def already(+start: U32, +len: U32, q: Enough(0n, start, len)) -> N.le(U32.to_nat(len), U32.to_nat(start)):
  %N.add_zero(U32.to_nat(start)) : N.le(U32.to_nat(len), _)
  q

def no.row(+start: U32, +len: U32, +at: U32, room: Enough(0n, start, len), h: S.InBounds(U32.to_nat(start), U32.to_nat(len), at), step: N.lt(U32.to_nat(start), U32.to_nat(at))) -> Empty:
  (lo, hi) = h
  BoolP.true_ne_false(Equal.trans(Bool, True{}, Nat.is_lt(U32.to_nat(start), U32.to_nat(at)), False{},
    Equal.sym(Bool, Nat.is_lt(U32.to_nat(start), U32.to_nat(at)), True{}, step),
    N.not_lt_of_le(U32.to_nat(at), U32.to_nat(start), N.le_trans(U32.to_nat(at), U32.to_nat(len), U32.to_nat(start), hi, already(start, len, room)))))

def next.room(+p: Nat, +start: U32, +len: U32, +at: U32, room: Enough(1n+p, start, len), step: N.lt(U32.to_nat(start), U32.to_nat(at))) -> Enough(p, at, len):
  +n = U32.to_nat(start)
  +j = U32.to_nat(at)
  +m = U32.to_nat(len)
  N.le_trans(m, Nat.add(1n+n, p), Nat.add(j, p),
    (%N.add_succ(n, p) : N.le(m, _); room),
    N.add_le_add_right(1n+n, j, p, N.succ_le_of_lt(n, j, step)))

def Agrees(+f: Nat, -nx: C.Next, -acc: B.Records()) -> Data:
  {C.parse.go(1n+f, nx, acc) == walk(f, nx, acc) : Output()}

def agree.zero(+start: U32, +len: U32, nx: C.Next, acc: B.Records(), h: B.NextBounds(start, len, nx), step: IterStep(start, nx), room: Enough(0n, start, len)) -> Agrees(0n, nx, acc):
  match nx:
    case C.End{}: {==}
    case C.Bad{at}: {==}
    case C.Row{fs, C.Cur{Bytes.Bytes{m, buf}, +at}}:
      (same, span) = h
      Empty.absurd(Agrees(0n, C.Row{fs, C.Cur{Bytes.Bytes{m, buf}, at}}, acc), no.row(start, len, at, room, span, step))

def agree.snapshot(+p: Nat, +len: U32, +at: U32, -buf: Array<U32>, h: T.Snapshot(U32, buf), acc: B.Records(),
  go: @+t:T.Tree<U32> -> @rs:B.Records() -> Agrees(p, C.next(C.Cur{Bytes.Bytes{len, T.reify(U32, t)}, at}), rs)) ->
  Agrees(p, C.next(C.Cur{Bytes.Bytes{len, buf}, at}), acc):
  match h:
    case Tuple{+t, Tuple{e, u}}:
      %e : Agrees(p, C.next(C.Cur{Bytes.Bytes{len, _}, at}), acc)
      go(t, acc)

def next.agree(+p: Nat, +start: U32, +len: U32, +m: U32, +at: U32, buf: Array<U32>, acc: B.Records(), same: {m == len : U32}, room: Enough(1n+p, start, len), step: N.lt(U32.to_nat(start), U32.to_nat(at)),
  go: @+t:T.Tree<U32> -> @rs:B.Records() -> @w:Enough(p, at, m) -> Agrees(p, C.next(C.Cur{Bytes.Bytes{m, T.reify(U32, t)}, at}), rs)) ->
  Agrees(p, C.next(C.Cur{Bytes.Bytes{m, buf}, at}), acc):
  w : Enough(p, at, m) = (%Equal.sym(U32, m, len, same) : Enough(p, at, _); next.room(p, start, len, at, room, step))
  agree.snapshot(p, m, at, buf, T.snapshot(U32, buf), acc, +t => rs => go(t, rs, w))

def agree.go(+f: Nat, +start: U32, +len: U32, nx: C.Next, acc: B.Records(), h: B.NextBounds(start, len, nx), step: IterStep(start, nx), room: Enough(f, start, len)) -> Agrees(f, nx, acc):
  match f:
    case 0n:
      agree.zero(start, len, nx, acc, h, step, room)
    case 1n+ +p:
      match nx:
        case C.End{}: {==}
        case C.Bad{at}: {==}
        case C.Row{fs, C.Cur{Bytes.Bytes{+m, buf}, +at}}:
          (same, span) = h
          next.agree(p, start, len, m, at, buf, fs <> acc, same, room, step,
            +t => rs => w => agree.go(p, at, m, C.next(C.Cur{Bytes.Bytes{m, T.reify(U32, t)}, at}), rs, B.next.tree(at, m, t), progress(at, m, t), w))

def agreement(b: Bytes.Bytes) -> {C.parse(b) == collect(b) : Output()}:
  Bytes.Bytes{+len, buf} = b
  +f = U32.to_nat(len)
  agree.snapshot(f, len, 0, buf, T.snapshot(U32, buf), Nil{},
    +t => rs => agree.go(f, 0, len, C.next(C.Cur{Bytes.Bytes{len, T.reify(U32, t)}, 0}), rs, B.next.tree(0, len, t), progress(0, len, t), N.le_refl(f)))
