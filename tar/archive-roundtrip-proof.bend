import Base
import ./archive-entry-canonical-proof.bend as Canon
import ./archive-entries-proof.bend as E
import ./archive-replay-proof.bend as Replay
import ./archive-run-replay-proof.bend as Run
import ./archive-terminal-proof.bend as End
import ./archive-writer-proof.bend as W
import ./tar.bend as Tar
import ../bits/field-proof.bend as Field
import ../bytes/append-proof.bend as Packed
import ../bytes/decimal-proof.bend as D
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def fuel(+n: U32, +count: Nat, +lim: Nat, +bound: N.le(count, U32.to_nat(U32.shrn(n, 9n))),
    +below: N.lt(Nat.add(U32.to_nat(n), 3n), lim), +hu: N.le(lim, L.pow2(32n))) ->
    &excess: Nat -> {U32.to_nat(U32.add(U32.shrn(n, 9n), 2)) == Nat.add(count, 2n+excess) : Nat}:
  +blocks = U32.shrn(n, 9n)
  +q = U32.to_nat(blocks)
  +nn = U32.to_nat(n)
  +extra = Nat.sub(q, count)
  +shift : N.le(q, nn) =
    (%Equal.sym(Nat, q, Nat.div(nn, L.pow2(9n)), Field.shrn_nat(n, 9n)) : N.le(_, nn);
     N.div_le_self(nn, L.pow2(9n)))
  +small = N.lt_of_le_of_lt(Nat.add(q, 2n), Nat.add(nn, 3n), lim,
    N.add_le_add(q, 2n, nn, 3n, shift, {==}), below)
  +fit : N.lt(Nat.add(q, U32.to_nat(2)), L.pow2(32n)) =
    (%Equal.sym(Nat, U32.to_nat(2), 2n, {==}) : N.lt(Nat.add(q, _), L.pow2(32n));
     N.lt_of_lt_of_le(Nat.add(q, 2n), lim, L.pow2(32n), small, hu))
  +exact = L.u32_add_nat(blocks, 2, fit)
  (extra,
    (%Equal.sym(Nat, U32.to_nat(U32.add(blocks, 2)), Nat.add(q, 2n), exact) : {_ == Nat.add(count, 2n+extra) : Nat};
     %N.add_sub_of_le(count, q, bound) : {Nat.add(_, 2n) == Nat.add(count, 2n+extra) : Nat};
     Equal.trans(Nat, Nat.add(Nat.add(count, extra), 2n), Nat.add(count, Nat.add(extra, 2n)), Nat.add(count, 2n+extra),
       N.add_assoc(count, extra, 2n), Equal.cong(Nat, Nat, x => Nat.add(count, x), Nat.add(extra, 2n), 2n+extra, N.add_comm(extra, 2n)))))

def decode_trace(+fin: W.Buffer, +f: Nat, +xs: List<&2, E.Entry>, facts: &excess: Nat ->
      {U32.to_nat(U32.add(U32.shrn(Run.len(fin), 9n), 2)) == Nat.add(f, 2n+excess) : Nat},
    trace: Replay.Replay(f, Run.len(fin), Run.tree(fin), 0, Tar.Pax{None{}, None{}}, Nil{}, E.entries(xs))) ->
    {Tar.decode(W.bytes(fin)) == Some{E.entries(xs)} : Maybe<&1, List<&1, Tar.Entry>>}:
  match fin facts:
    case W.Buf{+n, +t} Tuple{+excess, fits}:
      Replay.decode(n, t, excess, f, E.entries(xs), fits, trace)

def finish(+xs: List<&2, E.Entry>, +fin: W.Buffer, +lim: Nat, +full: {lim == L.pow2(32n) : Nat},
    view: Run.View(xs, Nil{}, W.Buf{0, Packed.alloc(0)}, fin)) ->
    {Tar.decode(W.bytes(fin)) == Some{E.entries(xs)} : Maybe<&1, List<&1, Tar.Entry>>}:
  (_, room, _, replay) = view
  (+f, bound, trace) = replay
  decode_trace(fin, f, xs,
    fuel(Run.len(fin), f, lim, bound, (%Equal.sym(Nat, lim, L.pow2(32n), full) : Run.Room(fin, _); room),
      (%full : N.le(lim, _); N.le_refl(lim))), trace)

def initial(+cap: U32, room: {U32.is_le(1024, cap) == True{} : Bool}) -> Run.Good(W.Buf{0, Packed.alloc(0)}, cap):
  ({==}, (0n, {==}, (%Equal.sym(Nat, U32.to_nat(1024), 1024n, {==}) : N.le(_, U32.to_nat(cap));
    %L.u32_is_le_nat(1024, cap) : {_ == True{} : Bool}; room)))

def terminal(+fin: W.Buffer, +b: W.Buffer, +acc: List<&2, E.Entry>, good: Run.Good(b, 4294967295),
    eq: {W.end(Run.len(b), Run.tree(b)) == fin : W.Buffer}) -> Run.View(Nil{}, acc, b, fin):
  +lim = L.pow2(32n)
  +group = L.pow2(23n)
  +block : {L.pow2(9n) == 512n : Nat} = {==}
  +bits : {Nat.add(23n, 9n) == 32n : Nat} = {==}
  +multiple : {lim == Nat.mul(group, 512n) : Nat} =
    (%block : {lim == Nat.mul(group, _) : Nat};
     %bits : {L.pow2(_) == Nat.mul(group, L.pow2(9n)) : Nat}; Field.pow2_add(23n, 9n))
  End.done(b, fin, acc, lim, group, 4294967295, {==}, multiple, good, eq)

def model(~hop: Run.Hop(), +xs: List<&2, E.Entry>, +fin: W.Buffer, cs: Canon.snapshot(xs),
    eq: {W.archive(xs) == Some{fin} : Maybe<&2, W.Buffer>}) ->
    {Tar.decode(W.bytes(fin)) == Some{E.entries(xs)} : Maybe<&1, List<&1, Tar.Entry>>}:
  finish(xs, fin, L.pow2(32n), {==},
    Run.go(~(done_fin => b => acc => good => end => terminal(done_fin, b, acc, good, end)), ~hop,
      xs, Nil{}, W.Buf{0, Packed.alloc(0)}, fin, cs, initial(4294967295, {==}), eq))

def payload(m: Maybe<&1, Bytes.Bytes>) -> Bytes.Bytes:
  match m:
    case None{}: W.bytes(W.Buf{0, Packed.alloc(0)})
    case Some{b}: b

def emitted(~hop: Run.Hop(), +xs: List<&2, E.Entry>, m: Maybe<&2, W.Buffer>, -output: Bytes.Bytes, cs: Canon.snapshot(xs),
    run: {W.archive(xs) == m : Maybe<&2, W.Buffer>}, eq: {W.optional(m) == Some{output} : Maybe<&1, Bytes.Bytes>}) ->
    {Tar.decode(output) == Some{E.entries(xs)} : Maybe<&1, List<&1, Tar.Entry>>}:
  match m:
    case None{}:
      Empty.absurd({Tar.decode(output) == Some{E.entries(xs)} : Maybe<&1, List<&1, Tar.Entry>>},
        D.false_true(Equal.cong(Maybe<&1, Bytes.Bytes>, Bool, x => Bool.not(Maybe.is_none(&1, Bytes.Bytes, x)), None{}, Some{output}, eq)))
    case Some{+fin}:
      %Equal.cong(Maybe<&1, Bytes.Bytes>, Bytes.Bytes, payload, Some{W.bytes(fin)}, Some{output}, eq) :
        {Tar.decode(_) == Some{E.entries(xs)} : Maybe<&1, List<&1, Tar.Entry>>}
      model(~hop, xs, fin, cs, run)

def native(~hop: Run.Hop(), -es: List<&1, Tar.Entry>, -output: Bytes.Bytes, snap: E.Snapshot(es), cs: Canon.list(es),
    eq: {Tar.encode(es) == Some{output} : Maybe<&1, Bytes.Bytes>}) ->
    {Tar.decode(output) == Some{es} : Maybe<&1, List<&1, Tar.Entry>>}:
  (+xs, +reflect, _) = snap
  %reflect : {Tar.decode(output) == Some{_} : Maybe<&1, List<&1, Tar.Entry>>}
  +m = W.archive(xs)
  emitted(~hop, xs, m, output, Canon.reflect(xs, (%Equal.sym(List<&1, Tar.Entry>, E.entries(xs), es, reflect) : Canon.list(_); cs)), {==},
    (%W.encode_bridge(xs) : {_ == Some{output} : Maybe<&1, Bytes.Bytes>};
     %Equal.sym(List<&1, Tar.Entry>, E.entries(xs), es, reflect) : {Tar.encode(_) == Some{output} : Maybe<&1, Bytes.Bytes>}; eq))
