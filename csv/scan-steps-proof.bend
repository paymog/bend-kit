import Base
import ./csv.bend as C
import ./scan-reads-proof.bend as R
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T

type Context is Data:
  At{st: C.St, start: U32, esc: Bool, spans: List<&2, C.Span>}

def run(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, ctx: Context) -> Array<U32> & C.Scan:
  At{st, start, esc, spans} = ctx
  R.Run(f, t, len, i, st, start, esc, spans)

def classified(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, ctx: Context, k: C.ByteKind) -> Array<U32> & C.Scan:
  At{st, start, esc, spans} = ctx
  C.rec.go(f, st, (T.reify(U32, t), k), len, i, start, esc, spans)

def ReadStep(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +ctx: Context, +c: U32, +rest: String, -out: Array<U32> & C.Scan) -> Type:
  &tape: R.Tape(t, len, U32.add(i, 1), rest) -> {run(1n+f, t, len, i, ctx) == out : Array<U32> & C.Scan} & Unit

def step(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +ctx: Context, +c: U32, +rest: String, -out: Array<U32> & C.Scan,
  h: {classified(1n+f, t, len, i, ctx, C.byte.kind(c)) == out : Array<U32> & C.Scan}, tape: R.Tape(t, len, i, SCon{Chr{c}, rest})) ->
  ReadStep(f, t, len, i, ctx, c, rest, out):
  match ctx:
    case At{+st, +start, +esc, +spans}:
      (live, here, tail) = tape
      (tail, Equal.trans(Array<U32> & C.Scan, run(1n+f, t, len, i, ctx), classified(1n+f, t, len, i, ctx, C.byte.kind(c)), out,
        R.at.kind(1n+f, t, len, i, st, start, esc, spans, c, C.byte.kind(c), {==}, live, here), h), Unit{})

def open.quote(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +sp: List<&2, C.Span>, +rest: String, tape: R.Tape(t, len, i, SCon{Chr{34}, rest})) ->
  ReadStep(f, t, len, i, At{C.SStart{}, i, False{}, sp}, 34, rest, run(f, t, len, U32.add(i, 1), At{C.SQ{}, U32.add(i, 1), False{}, sp})):
  step(f, t, len, i, At{C.SStart{}, i, False{}, sp}, 34, rest, run(f, t, len, U32.add(i, 1), At{C.SQ{}, U32.add(i, 1), False{}, sp}), {==}, tape)

def quote(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +start: U32, +esc: Bool, +sp: List<&2, C.Span>, +rest: String, tape: R.Tape(t, len, i, SCon{Chr{34}, rest})) ->
  ReadStep(f, t, len, i, At{C.SQ{}, start, esc, sp}, 34, rest, run(f, t, len, U32.add(i, 1), At{C.SQQ{}, start, esc, sp})):
  step(f, t, len, i, At{C.SQ{}, start, esc, sp}, 34, rest, run(f, t, len, U32.add(i, 1), At{C.SQQ{}, start, esc, sp}), {==}, tape)

def doubled(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +start: U32, +esc: Bool, +sp: List<&2, C.Span>, +rest: String, tape: R.Tape(t, len, i, SCon{Chr{34}, rest})) ->
  ReadStep(f, t, len, i, At{C.SQQ{}, start, esc, sp}, 34, rest, run(f, t, len, U32.add(i, 1), At{C.SQ{}, start, True{}, sp})):
  step(f, t, len, i, At{C.SQQ{}, start, esc, sp}, 34, rest, run(f, t, len, U32.add(i, 1), At{C.SQ{}, start, True{}, sp}), {==}, tape)

def quoted.comma(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +start: U32, +esc: Bool, +sp: List<&2, C.Span>, +rest: String, tape: R.Tape(t, len, i, SCon{Chr{44}, rest})) ->
  ReadStep(f, t, len, i, At{C.SQQ{}, start, esc, sp}, 44, rest,
    run(f, t, len, U32.add(i, 1), At{C.SStart{}, U32.add(i, 1), False{}, C.Span{start, U32.sub(i, 1), esc} <> sp})):
  step(f, t, len, i, At{C.SQQ{}, start, esc, sp}, 44, rest,
    run(f, t, len, U32.add(i, 1), At{C.SStart{}, U32.add(i, 1), False{}, C.Span{start, U32.sub(i, 1), esc} <> sp}), {==}, tape)

def quoted.cr(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +start: U32, +esc: Bool, +sp: List<&2, C.Span>, +rest: String, tape: R.Tape(t, len, i, SCon{Chr{13}, rest})) ->
  ReadStep(f, t, len, i, At{C.SQQ{}, start, esc, sp}, 13, rest,
    run(f, t, len, U32.add(i, 1), At{C.SCR{}, U32.add(i, 1), False{}, C.Span{start, U32.sub(i, 1), esc} <> sp})):
  step(f, t, len, i, At{C.SQQ{}, start, esc, sp}, 13, rest,
    run(f, t, len, U32.add(i, 1), At{C.SCR{}, U32.add(i, 1), False{}, C.Span{start, U32.sub(i, 1), esc} <> sp}), {==}, tape)

def end.lf(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +start: U32, +sp: List<&2, C.Span>, +rest: String, tape: R.Tape(t, len, i, SCon{Chr{10}, rest})) ->
  ReadStep(f, t, len, i, At{C.SCR{}, start, False{}, sp}, 10, rest, (T.reify(U32, t), C.SRow{sp, U32.add(i, 1)})):
  step(f, t, len, i, At{C.SCR{}, start, False{}, sp}, 10, rest, (T.reify(U32, t), C.SRow{sp, U32.add(i, 1)}), {==}, tape)

def start.plain(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +sp: List<&2, C.Span>, +c: U32, +rest: String,
  ordinary: {C.byte.kind(c) == C.Ordinary{} : C.ByteKind}, tape: R.Tape(t, len, i, SCon{Chr{c}, rest})) ->
  ReadStep(f, t, len, i, At{C.SStart{}, i, False{}, sp}, c, rest, run(f, t, len, U32.add(i, 1), At{C.SUnq{}, i, False{}, sp})):
  step(f, t, len, i, At{C.SStart{}, i, False{}, sp}, c, rest, run(f, t, len, U32.add(i, 1), At{C.SUnq{}, i, False{}, sp}),
    (%Equal.sym(C.ByteKind, C.byte.kind(c), C.Ordinary{}, ordinary) :
      {classified(1n+f, t, len, i, At{C.SStart{}, i, False{}, sp}, _) == run(f, t, len, U32.add(i, 1), At{C.SUnq{}, i, False{}, sp}) : Array<U32> & C.Scan}; {==}), tape)

def plain.comma(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +start: U32, +sp: List<&2, C.Span>, +rest: String, tape: R.Tape(t, len, i, SCon{Chr{44}, rest})) ->
  ReadStep(f, t, len, i, At{C.SUnq{}, start, False{}, sp}, 44, rest,
    run(f, t, len, U32.add(i, 1), At{C.SStart{}, U32.add(i, 1), False{}, C.Span{start, i, False{}} <> sp})):
  step(f, t, len, i, At{C.SUnq{}, start, False{}, sp}, 44, rest,
    run(f, t, len, U32.add(i, 1), At{C.SStart{}, U32.add(i, 1), False{}, C.Span{start, i, False{}} <> sp}), {==}, tape)

def plain.cr(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +start: U32, +sp: List<&2, C.Span>, +rest: String, tape: R.Tape(t, len, i, SCon{Chr{13}, rest})) ->
  ReadStep(f, t, len, i, At{C.SUnq{}, start, False{}, sp}, 13, rest,
    run(f, t, len, U32.add(i, 1), At{C.SCR{}, U32.add(i, 1), False{}, C.Span{start, i, False{}} <> sp})):
  step(f, t, len, i, At{C.SUnq{}, start, False{}, sp}, 13, rest,
    run(f, t, len, U32.add(i, 1), At{C.SCR{}, U32.add(i, 1), False{}, C.Span{start, i, False{}} <> sp}), {==}, tape)

def empty.comma(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +sp: List<&2, C.Span>, +rest: String, tape: R.Tape(t, len, i, SCon{Chr{44}, rest})) ->
  ReadStep(f, t, len, i, At{C.SStart{}, i, False{}, sp}, 44, rest,
    run(f, t, len, U32.add(i, 1), At{C.SStart{}, U32.add(i, 1), False{}, C.Span{i, i, False{}} <> sp})):
  step(f, t, len, i, At{C.SStart{}, i, False{}, sp}, 44, rest,
    run(f, t, len, U32.add(i, 1), At{C.SStart{}, U32.add(i, 1), False{}, C.Span{i, i, False{}} <> sp}), {==}, tape)

def empty.cr(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +sp: List<&2, C.Span>, +rest: String, tape: R.Tape(t, len, i, SCon{Chr{13}, rest})) ->
  ReadStep(f, t, len, i, At{C.SStart{}, i, False{}, sp}, 13, rest,
    run(f, t, len, U32.add(i, 1), At{C.SCR{}, U32.add(i, 1), False{}, C.start.sp(sp, i)})):
  step(f, t, len, i, At{C.SStart{}, i, False{}, sp}, 13, rest,
    run(f, t, len, U32.add(i, 1), At{C.SCR{}, U32.add(i, 1), False{}, C.start.sp(sp, i)}), {==}, tape)
