import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool
import bend-kit-collections@0.4.0.0/hmap.bend as M
import bend-kit-scheduler@0.8.0.0/queue.bend as Q
import bend-kit-scheduler@0.8.0.0/queue_laws.bend as QL
import bend-kit-scheduler@0.8.0.0/queue_proof.bend as QP
import bend-kit-scheduler@0.8.0.0/queue-inventory-proof.bend as QueueInventory
import bend-kit-collections@0.4.0.0/heap.bend as H
import bend-kit-collections@0.4.0.0/LAWS.bend as CL
import bend-kit-collections@0.4.0.0/PROOF.bend as CP
import bend-kit-resources@0.1.0.1/resources.bend as Res
import bend-kit-retry@0.3.0.0/retry.bend as Retry
import ./model.bend as R
import ./LAWS.bend as Laws
import ./codec-proof.bend as Codec
import ./payload-proof.bend as Payload
import bend-kit-collections@0.4.0.0/order.bend as Order
import bend-kit-collections@0.4.0.0/omap.bend as O
import bend-kit-bytes@0.4.2.0/bytes.bend as Bytes
import ./enqueue-proof.bend as Enqueue
import ./break-round-proof.bend as Break
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./replay-op-proof.bend as ReplayOp
import ./replay-byte-proof.bend as ReplayByte
import ../journal/pure.bend as J
import ../journal/LAWS.bend as JL
import ../journal/PROOF.bend as JP
import ../journal/hub-proof.bend as JHub
import bend-kit-journal@0.5.2.0/pure.bend as Journal
import ../journal/wire-prefix-model.bend as Prefix
import ../journal/wire-prefix-replay-proof.bend as PrefixReplay
import ../journal/wire-replay-proof.bend as Obs
import ../bytes/bytes.bend as LocalBytes
import ../journal/wire-packed-proof.bend as PackedWire
import ../journal/wire-proof.bend as Wire
import ../journal/wire-model.bend as WireModel
import ../lemmas/array.bend as Tree

def codec.transport(~A: Data, ~penc: A -> Bytes.Bytes, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +op: R.Op<A>, +out: R.Op<A>,
    e: {op == out : R.Op<A>}, round: {R.decode(~A, ~pdec, R.encode(~A, ~penc, out)) == Some{out} : Maybe<&2, R.Op<A>>}) ->
    {R.decode(~A, ~pdec, R.encode(~A, ~penc, op)) == Some{op} : Maybe<&2, R.Op<A>>}:
  %Equal.sym(R.Op<A>, op, out, e) :
    {R.decode(~A, ~pdec, R.encode(~A, ~penc, _)) == Some{_} : Maybe<&2, R.Op<A>>}
  round

def codec.enqueued(~A: Data, ~penc: A -> Bytes.Bytes, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +limit: Nat,
    fit: MNat.le(limit, L.pow2(32n)), +op: R.Op<A>, +d: Nat, +x: A, e: {op == R.Enqueue{d, x} : R.Op<A>},
    range: Enqueue.Rep<d, penc(x), limit>, payload: @v: A -> {pdec(penc(v)) == Some{v} : Maybe<&2, A>}) ->
    {R.decode(~A, ~pdec, R.encode(~A, ~penc, op)) == Some{op} : Maybe<&2, R.Op<A>>}:
  codec.transport(~A, ~penc, ~pdec, op, R.Enqueue{d, x}, e, Enqueue.round.rep(~A, ~penc, ~pdec, d, x, limit, fit, range, payload(x)))

def codec.round(~A: Data, ~penc: A -> Bytes.Bytes, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +limit: Nat,
    fit: MNat.le(limit, L.pow2(32n)), +op: R.Op<A>, rep: Laws.Rep<A, penc, limit, op>,
    payload: @x: A -> {pdec(penc(x)) == Some{x} : Maybe<&2, A>}) ->
    {R.decode(~A, ~pdec, R.encode(~A, ~penc, op)) == Some{op} : Maybe<&2, R.Op<A>>}:
  match rep:
    case Laws.Fixed{range}:
      Codec.fixed.round(~A, ~penc, ~pdec, op, range)
    case Laws.Enqueued{+d, +x, e, range}:
      codec.enqueued(~A, ~penc, ~pdec, limit, fit, op, d, x, e, range, payload)
    case Laws.Breaking{+k, +state, e, range}:
      codec.transport(~A, ~penc, ~pdec, op, R.Break{k, state}, e, Break.round(~A, ~penc, ~pdec, k, state, limit, fit, range))

def Laws.codec_round(A, penc, pdec, limit, fit, op, rep, payload):
  codec.round(~A, ~penc, ~pdec, limit, fit, op, rep, payload)

def ReplayState(-A: Data) -> Data:
  Maybe<&2, R.State<A>>

def journal.octet.step(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>) -> ReplayState(A) -> Prefix.Octets() -> ReplayState(A):
  ReplayByte.octet_step(~ReplayState(A), ~Laws.journal.step(~A, ~pdec))

def journal.round.step(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, -b: Bytes.Bytes, +op: R.Op<A>, +s: R.State<A>,
    round: {R.decode.rec(~A, ~pdec, b) == Some{R.Do{op}} : Maybe<&2, R.Rec<A>>}) ->
    {Laws.journal.step(~A, ~pdec, Some{s}, b) == Some{R.step(~A, s, op)} : ReplayState(A)}:
  %Equal.sym(Maybe<&2, R.Rec<A>>, R.decode.rec(~A, ~pdec, b), Some{R.Do{op}}, round) :
    {R.load.rec(~A, _, s) == Some{R.step(~A, s, op)} : ReplayState(A)}
  {==}

def journal.round.octets(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, -b: Bytes.Bytes, +op: R.Op<A>, +s: R.State<A>,
    e: {Bytes.from_string(ReplayByte.text(Wire.codes(Bytes.to_string(b)))) == b : Bytes.Bytes},
    round: {R.decode.rec(~A, ~pdec, b) == Some{R.Do{op}} : Maybe<&2, R.Rec<A>>}) ->
    {journal.octet.step(~A, ~pdec, Some{s}, Wire.codes(Bytes.to_string(b))) == Some{R.step(~A, s, op)} : ReplayState(A)}:
  %Equal.sym(Bytes.Bytes, Bytes.from_string(ReplayByte.text(Wire.codes(Bytes.to_string(b)))), b, e) :
    {Laws.journal.step(~A, ~pdec, Some{s}, _) == Some{R.step(~A, s, op)} : ReplayState(A)}
  journal.round.step(~A, ~pdec, b, op, s, round)

def journal.offset(~A: Data, r: Obs.Observation<ReplayState(A)>, off: Nat) -> Obs.Observation<ReplayState(A)>:
  Obs.At{acc, t, _} = r
  Obs.At{acc, t, off}

def journal.add(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +p: Prefix.Octets(), r: Prefix.Prefix, +op: R.Op<A>,
    +rest: List<&2, R.Op<A>>, +s: R.State<A>,
    head: {journal.octet.step(~A, ~pdec, Some{s}, p) == Some{R.step(~A, s, op)} : ReplayState(A)},
    ih: {PrefixReplay.observed(~ReplayState(A), ~journal.octet.step(~A, ~pdec), 0n, r, Some{R.step(~A, s, op)}) ==
         Laws.journal.expected(~A, r, rest, R.step(~A, s, op)) : Obs.Observation<ReplayState(A)>}) ->
    {PrefixReplay.observed(~ReplayState(A), ~journal.octet.step(~A, ~pdec), 0n, Prefix.add_record(p, r), Some{s}) ==
     Laws.journal.expected(~A, Prefix.add_record(p, r), Con{op, rest}, s) : Obs.Observation<ReplayState(A)>}:
  match r:
    case Prefix.Prefix{+rs, +tail, +offset}:
      +n = List.length(&2, Prefix.Octets(), rs)
      +off = Nat.add(0n, Nat.add(Prefix.width(p), offset))
      -v = List.foldl(~&2, ~Prefix.Octets(), ~ReplayState(A), ~journal.octet.step(~A, ~pdec), rs, Some{R.step(~A, s, op)})
      -want : ReplayState(A) = Some{Laws.live(~A, List.take(&2, R.Op<A>, rest, n), R.step(~A, s, op))}
      %Equal.sym(ReplayState(A), journal.octet.step(~A, ~pdec, Some{s}, p), Some{R.step(~A, s, op)}, head) :
        {Obs.At{List.foldl(~&2, ~Prefix.Octets(), ~ReplayState(A), ~journal.octet.step(~A, ~pdec), rs, _), tail, off} ==
         Obs.At{want, tail, off} : Obs.Observation<ReplayState(A)>}
      Equal.cong(Obs.Observation<ReplayState(A)>, Obs.Observation<ReplayState(A)>,
        o => journal.offset(~A, o, off), Obs.At{v, tail, offset}, Obs.At{want, tail, offset}, ih)

def journal.choose(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, whole: Bool, +p: Prefix.Octets(),
    next: Unit -> Prefix.Prefix, +op: R.Op<A>, +rest: List<&2, R.Op<A>>, +s: R.State<A>,
    proof: Unit -> {PrefixReplay.observed(~ReplayState(A), ~journal.octet.step(~A, ~pdec), 0n, Prefix.add_record(p, next(Unit{})), Some{s}) ==
      Laws.journal.expected(~A, Prefix.add_record(p, next(Unit{})), Con{op, rest}, s) : Obs.Observation<ReplayState(A)>}) ->
    {PrefixReplay.observed(~ReplayState(A), ~journal.octet.step(~A, ~pdec), 0n, Prefix.choose(whole, p, next), Some{s}) ==
     Laws.journal.expected(~A, Prefix.choose(whole, p, next), Con{op, rest}, s) : Obs.Observation<ReplayState(A)>}:
  match whole:
    case False{}:
      {==}
    case True{}:
      proof(Unit{})

def journal.fold.goal(~A: Data, ~penc: A -> Bytes.Bytes, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    +ops: List<&2, R.Op<A>>, +cut: Nat, +s: R.State<A>) -> Type:
  +p = Prefix.expected(Prefix.payloads(Laws.journal.records(~A, ~penc, ops)), cut)
  {PrefixReplay.observed(~ReplayState(A), ~journal.octet.step(~A, ~pdec), 0n, p, Some{s}) ==
   Laws.journal.expected(~A, p, ops, s) : Obs.Observation<ReplayState(A)>}

def journal.fold.cons(~A: Data, ~penc: A -> Bytes.Bytes, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    ~payload: @x: A -> {pdec(penc(x)) == Some{x} : Maybe<&2, A>},
    +op: R.Op<A>, +rest: List<&2, R.Op<A>>, cut: Nat, +s: R.State<A>, +limit: Nat, +fit: MNat.le(limit, L.pow2(32n)),
    rep: Laws.Rep<A, penc, limit, op>, valid: Prefix.valid(Laws.journal.records(~A, ~penc, Con{op, rest}), limit),
    ih: @+j: Nat -> @+t: R.State<A> -> Prefix.valid(Laws.journal.records(~A, ~penc, rest), limit) ->
      journal.fold.goal(~A, ~penc, ~pdec, rest, j, t)) ->
    journal.fold.goal(~A, ~penc, ~pdec, Con{op, rest}, cut, s):
  match cut:
    case 0n:
      {==}
    case 1n+ +k:
      -b = R.encode(~A, ~penc, op)
      +p = Wire.codes(Bytes.to_string(R.encode(~A, ~penc, op)))
      +j = Nat.sub(1n+k, Prefix.width(p))
      +next = Prefix.expected(Prefix.payloads(Laws.journal.records(~A, ~penc, rest)), j)
      journal.choose(~A, ~pdec, Nat.is_le(Prefix.width(p), 1n+k), p, _ => next, op, rest, s,
        _ => ReplayByte.valid.use(R.encode(~A, ~penc, op), Laws.journal.records(~A, ~penc, rest), limit, valid,
          {PrefixReplay.observed(~ReplayState(A), ~journal.octet.step(~A, ~pdec), 0n, Prefix.add_record(p, next), Some{s}) ==
           Laws.journal.expected(~A, Prefix.add_record(p, next), Con{op, rest}, s) : Obs.Observation<ReplayState(A)>},
          h => tail => journal.add(~A, ~pdec, p, next, op, rest, s,
            journal.round.octets(~A, ~pdec, b, op, s,
              ReplayByte.rebuild.valid(R.encode(~A, ~penc, op), limit, fit, h),
              ReplayOp.rec.round(~A, ~pdec, R.encode(~A, ~penc, op), op,
                codec.round(~A, ~penc, ~pdec, limit, fit, op, rep, payload))),
            ih(j)(R.step(~A, s, op))(tail))))

def journal.fold(~A: Data, ~penc: A -> Bytes.Bytes, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    ~payload: @x: A -> {pdec(penc(x)) == Some{x} : Maybe<&2, A>},
    ops: List<&2, R.Op<A>>, +cut: Nat, +s: R.State<A>, +limit: Nat, +fit: MNat.le(limit, L.pow2(32n)),
    reps: Laws.rep.all(~A, ~penc, limit, ops), valid: Prefix.valid(Laws.journal.records(~A, ~penc, ops), limit)) ->
    journal.fold.goal(~A, ~penc, ~pdec, ops, cut, s):
  match ops:
    case Nil{}:
      {==}
    case Con{+op, +rest}:
      (rep, more) = reps
      journal.fold.cons(~A, ~penc, ~pdec, ~payload, op, rest, cut, s, limit, fit, rep, valid,
        +j => +t => tail => journal.fold(~A, ~penc, ~pdec, ~payload, rest, j, t, limit, fit, more, tail))

def journal.goal(~A: Data, ~penc: A -> Bytes.Bytes, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    +max: U32, +len: U32, -buf: Array<U32>, +ops: List<&2, R.Op<A>>, +s: R.State<A>) -> Type:
  {JHub.observation(ReplayState(A), Journal.replay.bytes(~ReplayState(A), ~Laws.journal.step(~A, ~pdec), max, Bytes.Bytes{len, buf}, Some{s})) ==
   Laws.journal.expected(~A, Prefix.expected(Prefix.payloads(Laws.journal.records(~A, ~penc, ops)), U32.to_nat(len)), ops, s) : Obs.Observation<ReplayState(A)>}

def journal.bytes(~S: Type, ~step: S -> Bytes.Bytes -> S, +max: U32, +len: U32, +t: Tree.Tree<U32>,
    -rs: List<&1, Bytes.Bytes>, +limit: Nat, acc: S, +fit: MNat.le(limit, L.pow2(32n)),
    +canon: PackedWire.Canon(len, t), +room: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit),
    replayed: {Obs.bytes_observation(S,
      J.replay.bytes(~S, ~Obs.byte_step(~S, ~ReplayByte.octet_step(~S, ~step)), max, Bytes.Bytes{len, Tree.reify(U32, t)}, acc)) ==
      PrefixReplay.observed(~S, ~ReplayByte.octet_step(~S, ~step), 0n, Prefix.expected(Prefix.payloads(rs), U32.to_nat(len)), acc) : Obs.Observation<S>}) ->
    {JHub.observation(S, Journal.replay.bytes(~S, ~step, max, Bytes.Bytes{len, Tree.reify(U32, t)}, acc)) ==
     PrefixReplay.observed(~S, ~ReplayByte.octet_step(~S, ~step), 0n, Prefix.expected(Prefix.payloads(rs), U32.to_nat(len)), acc) : Obs.Observation<S>}:
  -b : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, t)}
  -local : J.Replay<S, J.Cur> = J.replay.bytes(~S, ~step, max, b, acc)
  -adapted : J.Replay<S, J.Cur> = J.replay.bytes(~S, ~Obs.byte_step(~S, ~ReplayByte.octet_step(~S, ~step)), max, b, acc)
  -expected = PrefixReplay.observed(~S, ~ReplayByte.octet_step(~S, ~step), 0n, Prefix.expected(Prefix.payloads(rs), U32.to_nat(len)), acc)
  %Equal.sym(Obs.Observation<S>, JHub.observation(S, Journal.replay.bytes(~S, ~step, max, b, acc)), Obs.bytes_observation(S, local),
    JHub.replay(~S, ~step, max, Bytes.Bytes{len, Tree.reify(U32, t)}, acc)) :
    {_ == expected : Obs.Observation<S>}
  %Equal.sym(J.Replay<S, J.Cur>, local, adapted, ReplayByte.replay.tree(~S, ~step, max, len, t, acc, limit, canon, room, fit)) :
    {Obs.bytes_observation(S, _) == expected : Obs.Observation<S>}
  replayed

def journal.torn(~S: Type, ~step: S -> Bytes.Bytes -> S, +max: U32, +len: U32, +t: Tree.Tree<U32>,
    rs: List<&1, Bytes.Bytes>, +limit: Nat, -acc: S, fit: MNat.le(limit, L.pow2(32n)),
    canon: PackedWire.Canon(len, t), room: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit),
    valid: Prefix.valid(rs, limit), sizes: PrefixReplay.Fits(max, Prefix.payloads(rs)),
    cut: MNat.le(U32.to_nat(len), WireModel.len(JHub.written(rs))),
    bytes: {WireModel.take(JHub.written(rs), U32.to_nat(len)) ==
      Wire.codes(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)})) : Prefix.Octets()},
    +same: {JHub.written(rs) == Prefix.written(rs) : Prefix.Octets()}) ->
    {Obs.bytes_observation(S,
      J.replay.bytes(~S, ~Obs.byte_step(~S, ~ReplayByte.octet_step(~S, ~step)), max, Bytes.Bytes{len, Tree.reify(U32, t)}, acc)) ==
     PrefixReplay.observed(~S, ~ReplayByte.octet_step(~S, ~step), 0n, Prefix.expected(Prefix.payloads(rs), U32.to_nat(len)), acc) : Obs.Observation<S>}:
  -b : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, t)}
  +k = U32.to_nat(len)
  JL.torn(~S, ~ReplayByte.octet_step(~S, ~step), max, len, Tree.reify(U32, t), rs, limit, canon, room, fit, valid, sizes,
    (%same : MNat.le(k, WireModel.len(_)); cut),
    (%same : {WireModel.take(_, k) == Wire.codes(Bytes.to_string(b)) : Prefix.Octets()}; bytes), acc)

def journal.prefix.tree(~A: Data, ~penc: A -> Bytes.Bytes, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    ~payload: @x: A -> {pdec(penc(x)) == Some{x} : Maybe<&2, A>},
    +max: U32, +len: U32, +t: Tree.Tree<U32>, +ops: List<&2, R.Op<A>>, +s: R.State<A>, +limit: Nat,
    +fit: MNat.le(limit, L.pow2(32n)), reps: Laws.rep.all(~A, ~penc, limit, ops),
    +canon: PackedWire.Canon(len, t), +room: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit),
    sizes: PrefixReplay.Fits(max, Prefix.payloads(Laws.journal.records(~A, ~penc, ops))),
    cut: MNat.le(U32.to_nat(len), WireModel.len(JHub.written(Laws.journal.records(~A, ~penc, ops)))),
    bytes: {WireModel.take(JHub.written(Laws.journal.records(~A, ~penc, ops)), U32.to_nat(len)) ==
      Wire.codes(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)})) : Prefix.Octets()},
    all: Prefix.valid(Laws.journal.records(~A, ~penc, ops), limit) & Prefix.valid(Laws.journal.records(~A, ~penc, ops), limit)) ->
    journal.goal(~A, ~penc, ~pdec, max, len, Tree.reify(U32, t), ops, s):
  (valid, valid_fold) = all
  -b : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, t)}
  -rs = Laws.journal.records(~A, ~penc, ops)
  +initial : ReplayState(A) = Some{s}
  -pre = Prefix.expected(Prefix.payloads(rs), U32.to_nat(len))
  Equal.trans(Obs.Observation<ReplayState(A)>,
    JHub.observation(ReplayState(A), Journal.replay.bytes(~ReplayState(A), ~Laws.journal.step(~A, ~pdec), max, b, initial)),
    PrefixReplay.observed(~ReplayState(A), ~journal.octet.step(~A, ~pdec), 0n, pre, initial),
    Laws.journal.expected(~A, pre, ops, s),
    journal.bytes(~ReplayState(A), ~Laws.journal.step(~A, ~pdec), max, len, t, rs, limit, initial, fit, canon, room,
      journal.torn(~ReplayState(A), ~Laws.journal.step(~A, ~pdec), max, len, t, Laws.journal.records(~A, ~penc, ops), limit,
        initial, fit, canon, room, valid, sizes, cut, bytes, JHub.written.same(Laws.journal.records(~A, ~penc, ops)))),
    journal.fold(~A, ~penc, ~pdec, ~payload, ops, U32.to_nat(len), s, limit, fit, reps, valid_fold))

def journal.prefix.snapshot(~A: Data, ~penc: A -> Bytes.Bytes, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    ~payload: @x: A -> {pdec(penc(x)) == Some{x} : Maybe<&2, A>},
    +max: U32, +len: U32, -buf: Array<U32>, +ops: List<&2, R.Op<A>>, +s: R.State<A>, +limit: Nat,
    fit: MNat.le(limit, L.pow2(32n)), reps: Laws.rep.all(~A, ~penc, limit, ops),
    canon: {LocalBytes.canonical(LocalBytes.Bytes{len, buf}) == True{} : Bool}, room: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit),
    valid: Prefix.valid(Laws.journal.records(~A, ~penc, ops), limit),
    sizes: PrefixReplay.Fits(max, Prefix.payloads(Laws.journal.records(~A, ~penc, ops))),
    cut: MNat.le(U32.to_nat(len), WireModel.len(JHub.written(Laws.journal.records(~A, ~penc, ops)))),
    bytes: {WireModel.take(JHub.written(Laws.journal.records(~A, ~penc, ops)), U32.to_nat(len)) ==
      Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf})) : Prefix.Octets()},
    snap: Tree.Snapshot(U32, buf)) ->
    journal.goal(~A, ~penc, ~pdec, max, len, buf, ops, s):
  match snap:
    case Tuple{+t, Tuple{+eq, _}}:
      -rs = Laws.journal.records(~A, ~penc, ops)
      +back = Equal.sym(Array<U32>, Tree.reify(U32, t), buf, eq)
      %eq : journal.goal(~A, ~penc, ~pdec, max, len, _, ops, s)
      journal.prefix.tree(~A, ~penc, ~pdec, ~payload, max, len, t, ops, s, limit, fit, reps,
        (%back : {LocalBytes.canonical(LocalBytes.Bytes{len, _}) == True{} : Bool}; canon),
        room, sizes, cut,
        (%back : {WireModel.take(JHub.written(rs), U32.to_nat(len)) ==
          Wire.codes(Bytes.to_string(Bytes.Bytes{len, _})) : Prefix.Octets()}; bytes),
        ReplayByte.valid.dup(Laws.journal.records(~A, ~penc, ops), limit, valid))

def Laws.replay_bytes_prefix(A, penc, pdec, payload, max, len, buf, ops, s, limit, fits, reps, canonical, bound, valid, sizes, cut, bytes):
  journal.prefix.snapshot(~A, ~penc, ~pdec, ~payload, max, len, buf, ops, s, limit, fits, reps, canonical, bound, valid, sizes, cut, bytes, Tree.snapshot(U32, buf))

def Laws.counter_enqueue(A, s, d, x, limit, allowed):
  match s:
    case R.State{Q.State{n, h, run}, ts, ds, bs}:
      Equal.trans(Bool, Nat.is_le(1n+n, limit), Nat.is_lt(n, limit), True{},
        Equal.sym(Bool, Nat.is_lt(n, limit), Nat.is_le(1n+n, limit), MNat.is_lt_eq_succ_le(n, limit)), allowed)

def split(-P: Bool -> Type, b: Bool, yes: {b == True{} : Bool} -> P(True{}), no: {b == False{} : Bool} -> P(False{})) -> P(b):
  match b:
    case True{}:
      yes({==})
    case False{}:
      no({==})

# ---- replay

def replay.go(~A: Data, ~X: Type, ~enc: R.Op<A> -> X, ~dec: X -> Maybe<&2, R.Op<A>>, ~round: @op: R.Op<A> -> {dec(enc(op)) == Some{op} : Maybe<&2, R.Op<A>>},
    ops: List<&2, R.Op<A>>, s: R.State<A>) -> {Laws.replayed(~A, ~X, ~enc, ~dec, ops, s) == Some{Laws.live(~A, ops, s)} : Maybe<&2, R.State<A>>}:
  match ops:
    case Nil{}:
      {==}
    case Con{+op, rest}:
      %Equal.sym(Maybe<&2, R.Op<A>>, dec(enc(op)), Some{op}, round(op)) : {Laws.replay.from(~A, ~X, ~dec, Laws.encode.all(~A, ~X, ~enc, rest), R.apply.op(~A, _, s)) == Some{Laws.live(~A, rest, R.step(~A, s, op))} : Maybe<&2, R.State<A>>}
      replay.go(~A, ~X, ~enc, ~dec, ~round, rest, R.step(~A, s, op))

def Laws.replay_live(A, X, enc, dec, round, ops, s):
  replay.go(~A, ~X, ~enc, ~dec, ~round, ops, s)

def Laws.replay_prefix(A, X, enc, dec, round, ops, k, s):
  replay.go(~A, ~X, ~enc, ~dec, ~round, List.take(&2, R.Op<A>, ops, k), s)

def breaker.refl(k: String) -> {R.brk.eq(k, k) == True{} : Bool}:
  +k = k
  Equal.cong(Cmp, Bool, Cmp.is_eq, Order.string(k, k), EQ{}, CL.order_string_refl(k))

def breaker.cmp.eq(+c: Cmp, e: {Cmp.is_eq(c) == True{} : Bool}) -> {c == EQ{} : Cmp}:
  match c:
    case LT{}:
      Empty.absurd({LT{} == EQ{} : Cmp}, MBool.false_ne_true()(e))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({GT{} == EQ{} : Cmp}, MBool.false_ne_true()(e))

def breaker.sound(a: String, b: String, e: {R.brk.eq(a, b) == True{} : Bool}) -> {a == b : String}:
  +a = a
  +b = b
  CL.order_string_eq(a, b, breaker.cmp.eq(Order.string(a, b), e))

def breaker.next(-A: Data, bs: R.Breakers(), op: R.Op<A>) -> R.Breakers():
  match op:
    case R.Break{k, b}:
      R.step.broke(bs, k, b)
    case op:
      bs

def breaker.enqueued(-A: Data, r: Q.State<A> & Nat, ts: R.Tries(), ds: R.Graves(A), +bs: R.Breakers(), d: Nat) ->
    {R.breakers(A, R.step.enqueued(A, r, ts, ds, bs, d)) == bs : R.Breakers()}:
  match r:
    case (q, i):
      {==}

def breaker.selected(-A: Data, r: Q.State<A> & Maybe<&2, Q.Ticket<A>>, ts: R.Tries(), ds: R.Graves(A), +bs: R.Breakers()) ->
    {R.breakers(A, R.step.selected(A, r, ts, ds, bs)) == bs : R.Breakers()}:
  match r:
    case (q, t):
      {==}

def breaker.completed(-A: Data, r: Q.State<A> & Maybe<&2, Q.Ticket<A>>, ts: R.Tries(), ds: R.Graves(A), +bs: R.Breakers()) ->
    {R.breakers(A, R.step.completed(A, r, ts, ds, bs)) == bs : R.Breakers()}:
  match r:
    case (q, t):
      {==}

def breaker.requeued(-A: Data, r: Q.State<A> & Bool, ts: R.Tries(), ds: R.Graves(A), +bs: R.Breakers()) ->
    {R.breakers(A, R.step.requeued(A, r, ts, ds, bs)) == bs : R.Breakers()}:
  match r:
    case (q, t):
      {==}

def breaker.abandoned(~A: Data, r: Q.State<A> & Maybe<&2, Q.Ticket<A>>, ts: R.Tries(), ds: R.Graves(A), +bs: R.Breakers(), w: R.Why, at: Nat) ->
    {R.breakers(A, R.step.abandoned(~A, r, ts, ds, bs, w, at)) == bs : R.Breakers()}:
  match r:
    case (q, t):
      {==}

def breaker.revived(~A: Data, m: Maybe<&2, R.Dead<A>>, i: Nat, n: Nat, h: H.Heap<Q.Ticket<A>>, r: List<&2, Q.Ticket<A>>, ts: R.Tries(), ds: R.Graves(A), +bs: R.Breakers(), d: Nat) ->
    {R.breakers(A, R.step.revived(~A, m, i, n, h, r, ts, ds, bs, d)) == bs : R.Breakers()}:
  match m:
    case None{}:
      {==}
    case Some{R.Dead{Q.Ticket{k, old, x}, w, at}}:
      {==}

def breaker.step(~A: Data, +s: R.State<A>, +op: R.Op<A>) ->
    {R.breakers(A, R.step(~A, s, op)) == breaker.next(A, R.breakers(A, s), op) : R.Breakers()}:
  match s op:
    case R.State{q, ts, ds, bs} R.Enqueue{d, x}:
      breaker.enqueued(A, Q.enqueue(~A, d, x, q), ts, ds, bs, d)
    case R.State{q, ts, ds, bs} R.Select{now}:
      breaker.selected(A, Q.select(~A, now, q), ts, ds, bs)
    case R.State{q, ts, ds, bs} R.Complete{i}:
      breaker.completed(A, Q.complete(A, i, q), R.tries.drop(ts, i), ds, bs)
    case R.State{q, ts, ds, bs} R.Cancel{i}:
      {==}
    case R.State{q, ts, ds, bs} R.Requeue{i, d}:
      breaker.requeued(A, Q.requeue(~A, i, d, q), R.tries.bump(ts, i), ds, bs)
    case R.State{q, ts, ds, bs} R.Defer{i, d}:
      breaker.requeued(A, Q.requeue(~A, i, d, q), ts, ds, bs)
    case R.State{q, ts, ds, bs} R.Abandon{i, w, at}:
      breaker.abandoned(~A, Q.complete(A, i, q), R.tries.drop(ts, i), ds, bs, w, at)
    case R.State{Q.State{n, h, r}, ts, ds, bs} R.Revive{i, d}:
      breaker.revived(~A, R.dead.get(~A, ds, i), i, n, h, r, ts, ds, bs, d)
    case R.State{q, ts, ds, bs} R.Purge{t}:
      {==}
    case R.State{q, ts, ds, bs} R.PurgeAll{}:
      {==}
    case R.State{q, ts, ds, bs} R.Break{k, b}:
      {==}

def breaker.broke.wf(+bs: R.Breakers(), +k: String, b: Retry.State,
    wf: {Laws.breaker.wf(bs) == True{} : Bool}) -> {Laws.breaker.wf(R.step.broke(bs, k, b)) == True{} : Bool}:
  match b:
    case Retry.CircuitClosed{Nil{}}:
      CL.hmap_del_wf(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, bs, wf, k)
    case Retry.CircuitClosed{Con{f, fs}}:
      CL.hmap_put_wf(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, ~breaker.refl, ~breaker.sound, bs, wf, k, Retry.CircuitClosed{Con{f, fs}})
    case Retry.CircuitOpen{u}:
      CL.hmap_put_wf(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, ~breaker.refl, ~breaker.sound, bs, wf, k, Retry.CircuitOpen{u})
    case Retry.CircuitHalf{p}:
      CL.hmap_put_wf(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, ~breaker.refl, ~breaker.sound, bs, wf, k, Retry.CircuitHalf{p})

def breaker.next.wf(~A: Data, +bs: R.Breakers(), op: R.Op<A>,
    wf: {Laws.breaker.wf(bs) == True{} : Bool}) -> {Laws.breaker.wf(breaker.next(A, bs, op)) == True{} : Bool}:
  match op:
    case R.Break{k, b}:
      breaker.broke.wf(bs, k, b, wf)
    case R.Enqueue{d, x}:
      wf
    case R.Select{now}:
      wf
    case R.Complete{i}:
      wf
    case R.Cancel{i}:
      wf
    case R.Requeue{i, d}:
      wf
    case R.Defer{i, d}:
      wf
    case R.Abandon{i, w, at}:
      wf
    case R.Revive{i, d}:
      wf
    case R.Purge{t}:
      wf
    case R.PurgeAll{}:
      wf

def breaker.step.wf(~A: Data, +s: R.State<A>, +op: R.Op<A>,
    wf: {Laws.breaker.wf(R.breakers(A, s)) == True{} : Bool}) -> {Laws.breaker.wf(R.breakers(A, R.step(~A, s, op))) == True{} : Bool}:
  %Equal.sym(R.Breakers(), R.breakers(A, R.step(~A, s, op)), breaker.next(A, R.breakers(A, s), op), breaker.step(~A, s, op)) : {Laws.breaker.wf(_) == True{} : Bool}
  breaker.next.wf(~A, R.breakers(A, s), op, wf)

def breaker.put.same(+bs: R.Breakers(), +k: String, +b: Retry.State, wf: {Laws.breaker.wf(bs) == True{} : Bool}) ->
    {R.brk.got(M.HMap.get(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, M.HMap.put(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, bs, k, b), k)) == b : Retry.State}:
  Equal.cong(Maybe<&2, Retry.State>, Retry.State, R.brk.got,
    M.HMap.get(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, M.HMap.put(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, bs, k, b), k), Some{b},
    CL.hmap_get_put_same(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, ~breaker.refl, bs, wf, k, b))

def breaker.put.other(+bs: R.Breakers(), +j: String, +b: Retry.State, +k: String, ne: {j != k : String}, wf: {Laws.breaker.wf(bs) == True{} : Bool}) ->
    {R.brk.got(M.HMap.get(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, M.HMap.put(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, bs, j, b), k)) ==
     R.brk.got(M.HMap.get(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, bs, k)) : Retry.State}:
  Equal.cong(Maybe<&2, Retry.State>, Retry.State, R.brk.got,
    M.HMap.get(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, M.HMap.put(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, bs, j, b), k),
    M.HMap.get(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, bs, k),
    CL.hmap_get_put_other_key(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, ~breaker.sound, bs, wf, j, k, ne, b))

def breaker.broke.same(+bs: R.Breakers(), +k: String, +b: Retry.State,
    wf: {Laws.breaker.wf(bs) == True{} : Bool}) ->
    {R.brk.got(M.HMap.get(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, R.step.broke(bs, k, b), k)) == b : Retry.State}:
  match b:
    case Retry.CircuitClosed{Nil{}}:
      %CL.hmap_get_del_same(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, ~breaker.sound, bs, wf, k) : {R.brk.got(M.HMap.get(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, R.step.broke(bs, k, Retry.CircuitClosed{Nil{}}), k)) == R.brk.got(_) : Retry.State}
      {==}
    case Retry.CircuitClosed{Con{f, fs}}:
      breaker.put.same(bs, k, Retry.CircuitClosed{Con{f, fs}}, wf)
    case Retry.CircuitOpen{u}:
      breaker.put.same(bs, k, Retry.CircuitOpen{u}, wf)
    case Retry.CircuitHalf{p}:
      breaker.put.same(bs, k, Retry.CircuitHalf{p}, wf)

def breaker.broke.other(+bs: R.Breakers(), +j: String, b: Retry.State, +k: String, ne: {j != k : String},
    wf: {Laws.breaker.wf(bs) == True{} : Bool}) ->
    {R.brk.got(M.HMap.get(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, R.step.broke(bs, j, b), k)) ==
     R.brk.got(M.HMap.get(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, bs, k)) : Retry.State}:
  match b:
    case Retry.CircuitClosed{Nil{}}:
      %CL.hmap_get_del_other_key(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, ~breaker.sound, bs, j, k, ne) :
        {R.brk.got(M.HMap.get(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, R.step.broke(bs, j, Retry.CircuitClosed{Nil{}}), k)) == R.brk.got(_) : Retry.State}
      {==}
    case Retry.CircuitClosed{Con{f, fs}}:
      breaker.put.other(bs, j, Retry.CircuitClosed{Con{f, fs}}, k, ne, wf)
    case Retry.CircuitOpen{u}:
      breaker.put.other(bs, j, Retry.CircuitOpen{u}, k, ne, wf)
    case Retry.CircuitHalf{p}:
      breaker.put.other(bs, j, Retry.CircuitHalf{p}, k, ne, wf)

def breaker.next.other(~A: Data, +bs: R.Breakers(), +op: R.Op<A>, +k: String, untouched: Laws.breaker.untouched(A, op, k),
    wf: {Laws.breaker.wf(bs) == True{} : Bool}) ->
    {R.brk.got(M.HMap.get(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, breaker.next(A, bs, op), k)) ==
     R.brk.got(M.HMap.get(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, bs, k)) : Retry.State}:
  match op:
    case R.Break{j, b}:
      breaker.broke.other(bs, j, b, k, untouched, wf)
    case R.Enqueue{d, x}:
      {==}
    case R.Select{now}:
      {==}
    case R.Complete{i}:
      {==}
    case R.Cancel{i}:
      {==}
    case R.Requeue{i, d}:
      {==}
    case R.Defer{i, d}:
      {==}
    case R.Abandon{i, w, at}:
      {==}
    case R.Revive{i, d}:
      {==}
    case R.Purge{t}:
      {==}
    case R.PurgeAll{}:
      {==}

def breaker.live(~A: Data, ops: List<&2, R.Op<A>>, +s: R.State<A>, +k: String, untouched: Laws.breaker.untouched.all(A, ops, k),
    +wf: {Laws.breaker.wf(R.breakers(A, s)) == True{} : Bool}) ->
    {R.brk.get(A, Laws.live(~A, ops, s), k) == R.brk.get(A, s, k) : Retry.State}:
  match ops:
    case Nil{}:
      {==}
    case Con{+op, +rest}:
      (one, more) = untouched
      %Equal.sym(Retry.State, R.brk.get(A, Laws.live(~A, rest, R.step(~A, s, op)), k), R.brk.get(A, R.step(~A, s, op), k), breaker.live(~A, rest, R.step(~A, s, op), k, more, breaker.step.wf(~A, s, op, wf))) :
        {_ == R.brk.get(A, s, k) : Retry.State}
      %Equal.sym(R.Breakers(), R.breakers(A, R.step(~A, s, op)), breaker.next(A, R.breakers(A, s), op), breaker.step(~A, s, op)) :
        {R.brk.got(M.HMap.get(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, _, k)) == R.brk.get(A, s, k) : Retry.State}
      breaker.next.other(~A, R.breakers(A, s), op, k, one, wf)

def breaker.reachable.wf(~A: Data, ops: List<&2, R.Op<A>>, +s: R.State<A>,
    wf: {Laws.breaker.wf(R.breakers(A, s)) == True{} : Bool}) ->
    {Laws.breaker.wf(R.breakers(A, Laws.live(~A, ops, s))) == True{} : Bool}:
  match ops:
    case Nil{}:
      wf
    case Con{+op, rest}:
      breaker.reachable.wf(~A, rest, R.step(~A, s, op), breaker.step.wf(~A, s, op, wf))

def breaker.new.wf(~A: Data, ops: List<&2, R.Op<A>>) ->
    {Laws.breaker.wf(R.breakers(A, Laws.live(~A, ops, R.new(A)))) == True{} : Bool}:
  breaker.reachable.wf(~A, ops, R.new(A), {==})

def Laws.replay_breaker(A, X, enc, dec, round, s, wf, k, b, ops, untouched):
  +wf = wf
  %Equal.sym(Maybe<&2, R.State<A>>, Laws.replayed(~A, ~X, ~enc, ~dec, R.Break{k, b} <> ops, s), Some{Laws.live(~A, R.Break{k, b} <> ops, s)}, replay.go(~A, ~X, ~enc, ~dec, ~round, R.Break{k, b} <> ops, s)) :
    {Laws.breaker.recovered(A, _, k) == Some{b} : Maybe<&2, Retry.State>}
  %Equal.sym(Retry.State, R.brk.get(A, Laws.live(~A, ops, R.step(~A, s, R.Break{k, b})), k), R.brk.get(A, R.step(~A, s, R.Break{k, b}), k), breaker.live(~A, ops, R.step(~A, s, R.Break{k, b}), k, untouched, breaker.step.wf(~A, s, R.Break{k, b}, wf))) :
    {Some{_} == Some{b} : Maybe<&2, Retry.State>}
  %Equal.sym(R.Breakers(), R.breakers(A, R.step(~A, s, R.Break{k, b})), R.step.broke(R.breakers(A, s), k, b), breaker.step(~A, s, R.Break{k, b})) :
    {Some{R.brk.got(M.HMap.get(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, _, k))} == Some{b} : Maybe<&2, Retry.State>}
  %breaker.broke.same(R.breakers(A, s), k, b, wf) : {Some{R.brk.got(M.HMap.get(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, R.step.broke(R.breakers(A, s), k, b), k))} == Some{_} : Maybe<&2, Retry.State>}
  {==}

# ---- compaction

def restore.go(~A: Data, ~X: Type, ~enc: R.Rec<A> -> X, ~dec: X -> Maybe<&2, R.Rec<A>>, ~round: @r: R.Rec<A> -> {dec(enc(r)) == Some{r} : Maybe<&2, R.Rec<A>>},
    more: List<&2, R.Op<A>>, s: R.State<A>) -> {Laws.restore.from(~A, ~X, ~dec, Laws.encode.ops(~A, ~X, ~enc, more), Some{s}) == Some{Laws.live(~A, more, s)} : Maybe<&2, R.State<A>>}:
  match more:
    case Nil{}:
      {==}
    case Con{+op, rest}:
      %Equal.sym(Maybe<&2, R.Rec<A>>, dec(enc(R.Do{op})), Some{R.Do{op}}, round(R.Do{op})) : {Laws.restore.from(~A, ~X, ~dec, Laws.encode.ops(~A, ~X, ~enc, rest), R.load.rec(~A, _, s)) == Some{Laws.live(~A, rest, R.step(~A, s, op))} : Maybe<&2, R.State<A>>}
      restore.go(~A, ~X, ~enc, ~dec, ~round, rest, R.step(~A, s, op))

def Laws.replay_snapshot(A, X, enc, dec, round, ops, s, more, t):
  %Equal.sym(Maybe<&2, R.Rec<A>>, dec(enc(R.Snap{Laws.live(~A, ops, s)})), Some{R.Snap{Laws.live(~A, ops, s)}}, round(R.Snap{Laws.live(~A, ops, s)})) : {Laws.restore.from(~A, ~X, ~dec, Laws.encode.ops(~A, ~X, ~enc, more), R.load.rec(~A, _, t)) == Some{Laws.live(~A, more, Laws.live(~A, ops, s))} : Maybe<&2, R.State<A>>}
  restore.go(~A, ~X, ~enc, ~dec, ~round, more, Laws.live(~A, ops, s))

# ---- retry

def Laws.requeue_wait(A, o, p, b, id, n, now, r, w, e):
  %Equal.sym(Retry.Plan, Retry.plan(o, p, b, n, now, r), Retry.PlanWait{w}, e) : {R.after.plan(A, _, o, b, id, now) == R.Requeue{id, Nat.add(now, w)} : R.Op<A>}
  {==}

def Laws.transient_abandon(A, a, p, b, id, n, now, r, e):
  %Equal.sym(Retry.Plan, Retry.plan(Retry.Transient{a}, p, b, n, now, r), Retry.PlanStop{}, e) : {R.after.plan(A, _, Retry.Transient{a}, b, id, now) == R.Abandon{id, R.gave(b), now} : R.Op<A>}
  {==}

# ---- pool

# Every pick is Idle with the pool unchanged, or the reserve of one unit for a selected ticket.
def pick_cases(~A: Data, -P: R.Pick<A> -> Type, +p: Res.Pool, s: R.State<A>, +now: Nat, idle: P(R.Idle{p}),
    took: @t: Q.Ticket<A> -> P(R.pick.took(A, Res.reserve(p, 1n), t))) -> P(R.pick(~A, p, s, now)):
  match s:
    case R.State{Q.State{i, H.HLeaf{}, r}, ts, ds, bs}:
      idle
    case R.State{Q.State{i, H.HNode{n, +t, l, q}, r}, ts, ds, bs}:
      split(b => P(R.pick.sel(A, Q.select.due(~A, b, i, H.HNode{n, t, l, q}, r, t, l, q), p)), Nat.is_le(Q.deadline(A, t), now),
        e => took(t),
        e => idle)

def took.holds(-A: Data, +o: Nat, +c: Nat, +h: Nat, +t: Q.Ticket<A>) ->
    {Res.reserved(Laws.pick.pool(A, R.pick.took(A, Res.reserve(Res.Pool{o, c, h}, 1n), t))) == Laws.pick.held(A, R.pick.took(A, Res.reserve(Res.Pool{o, c, h}, 1n), t), h) : Nat}:
  split(b => {Res.reserved(Laws.pick.pool(A, R.pick.took(A, Res.reserve.go(b, o, c, h, 1n), t))) == Laws.pick.held(A, R.pick.took(A, Res.reserve.go(b, o, c, h, 1n), t), h) : Nat},
    Nat.is_le(Nat.add(h, 1n), c),
    e => {==},
    e => {==})

def Laws.pick_holds_one(A, o, c, h, s, now):
  +o = o
  +c = c
  pick_cases(~A, k => {Res.reserved(Laws.pick.pool(A, k)) == Laws.pick.held(A, k, h) : Nat}, Res.Pool{o, c, h}, s, now, {==}, t => took.holds(A, o, c, h, t))

def took.bounded(-A: Data, +o: Nat, +c: Nat, +h: Nat, e: MNat.le(h, c), +t: Q.Ticket<A>) ->
    MNat.le(Res.reserved(Laws.pick.pool(A, R.pick.took(A, Res.reserve(Res.Pool{o, c, h}, 1n), t))), c):
  split(b => MNat.le(Res.reserved(Laws.pick.pool(A, R.pick.took(A, Res.reserve.go(b, o, c, h, 1n), t))), c),
    Nat.is_le(Nat.add(h, 1n), c),
    f => f,
    f => e)

def Laws.pick_bounded(A, o, c, h, e, s, now):
  +o = o
  +c = c
  +h = h
  +now = now
  +e = e
  pick_cases(~A, k => MNat.le(Res.reserved(Laws.pick.pool(A, k)), c), Res.Pool{o, c, h}, s, now, e, t => took.bounded(A, o, c, h, e, t))

def zero_le(h: Nat) -> {Nat.is_le(0n, h) == True{} : Bool}:
  match h:
    case 0n:
      {==}
    case 1n+p:
      {==}

def took.release.go(+o: Nat, +c: Nat, +h: Nat) -> {Laws.release.pool(Res.release(Res.Pool{o, c, Nat.add(h, 1n)}, Res.Grant{o, 1n})) == Res.Pool{o, c, h} : Res.Pool}:
  %MNat.add_comm(1n, h) : {Laws.release.pool(Res.release(Res.Pool{o, c, _}, Res.Grant{o, 1n})) == Res.Pool{o, c, h} : Res.Pool}
  %Equal.sym(Bool, Nat.is_eq(o, o), True{}, MNat.is_eq_refl(o)) : {Laws.release.pool(Res.release.go(Bool.and(_, Nat.is_le(1n, 1n+h)), o, c, 1n+h, o, 1n)) == Res.Pool{o, c, h} : Res.Pool}
  %Equal.sym(Bool, Nat.is_le(0n, h), True{}, zero_le(h)) : {Laws.release.pool(Res.release.go(_, o, c, 1n+h, o, 1n)) == Res.Pool{o, c, h} : Res.Pool}
  %Equal.sym(Nat, Nat.sub(h, 0n), h, MNat.sub_zero(h)) : {Res.Pool{o, c, _} == Res.Pool{o, c, h} : Res.Pool}
  {==}

def took.release(-A: Data, +o: Nat, +c: Nat, +h: Nat, +t: Q.Ticket<A>) ->
    {Laws.pick.round(A, R.pick.took(A, Res.reserve(Res.Pool{o, c, h}, 1n), t)) == Res.Pool{o, c, h} : Res.Pool}:
  split(b => {Laws.pick.round(A, R.pick.took(A, Res.reserve.go(b, o, c, h, 1n), t)) == Res.Pool{o, c, h} : Res.Pool},
    Nat.is_le(Nat.add(h, 1n), c),
    f => took.release.go(o, c, h),
    f => {==})

def Laws.pick_release(A, o, c, h, s, now):
  +o = o
  +c = c
  +h = h
  +now = now
  pick_cases(~A, k => {Laws.pick.round(A, k) == Res.Pool{o, c, h} : Res.Pool}, Res.Pool{o, c, h}, s, now, {==}, t => took.release(A, o, c, h, t))

# ---- a finished ticket is never selected again

# Ticket i is not dead in ds, and ds is a well-formed trie.
def absent.dead(~A: Data, +i: Nat, ds: R.Graves(A)) -> Data:
  QL.Both<{R.dead.get(~A, ds, i) == None{} : Maybe<&2, R.Dead<A>>}, {Laws.dead.wf(~A, ds) == True{} : Bool}>

def anything(-A: Data, ds: R.Graves(A)) -> Data:
  Unit

# s will issue no id i again, ticket i is neither pending nor running, and P holds of the dead tickets.
def inv(-A: Data, +i: Nat, -P: R.Graves(A) -> Data, s: R.State<A>) -> Data:
  match s:
    case R.State{Q.State{n, h, r}, ts, ds, bs}:
      QL.Both<MNat.lt(i, n), QL.Both<QL.absent.heap(A, h, i), QL.Both<QL.absent.list(A, r, i), P(ds)>>>

# Ticket i is in no registry of s, and s will issue no id i again.
def gone(~A: Data, +i: Nat, s: R.State<A>) -> Data:
  inv(A, i, ds => absent.dead(~A, i, ds), s)

def lt_ne(i: Nat, n: Nat, e: MNat.lt(i, n)) -> {Nat.is_eq(n, i) == False{} : Bool}:
  match i n:
    case 0n 0n:
      Empty.absurd({Nat.is_eq(0n, 0n) == False{} : Bool}, MNat.lt_irrefl(0n, e))
    case 0n 1n+m:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+m:
      lt_ne(p, m, e)

# Removing ticket j keeps ticket i absent.
def remove_keeps.list(-A: Data, +xs: List<&2, Q.Ticket<A>>, +j: Nat, +i: Nat, +e: QL.absent.list(A, xs, i)) -> QL.absent.list(A, Q.remove.list(A, xs, j), i):
  match xs:
    case Nil{}:
      Unit{}
    case Con{t, rest}:
      QL.Both{et, er} = e
      +r2 = Q.remove.list(A, rest, j)
      +er2 = remove_keeps.list(A, rest, j, i, er)
      split(c => QL.absent.list(A, Q.remove.list.keep(A, c, t, r2), i), Nat.is_eq(Q.id(A, t), j),
        f => er2,
        f => QL.Both{et, er2})

def found.absent(-A: Data, m: Maybe<&2, Q.Ticket<A>>, +i: Nat) -> Data:
  match m:
    case None{}:
      Unit
    case Some{t}:
      QL.absent.ticket(A, i, t)

def taken.ok(-A: Data, tk: Q.Taken<A>, +i: Nat) -> Data:
  match tk:
    case Q.Taken{rest, found}:
      QL.Both<QL.absent.list(A, rest, i), found.absent(A, found, i)>

def keep_ok(-A: Data, b: Bool, t: Q.Ticket<A>, tk: Q.Taken<A>, +i: Nat, +et: QL.absent.ticket(A, i, t), etk: taken.ok(A, tk, i)) -> taken.ok(A, Q.take.keep(A, b, t, tk), i):
  match b tk:
    case True{} Q.Taken{rest, found}:
      QL.Both{erest, ef} = etk
      QL.Both{erest, et}
    case False{} Q.Taken{rest, found}:
      QL.Both{erest, ef} = etk
      QL.Both{QL.Both{et, erest}, ef}

# Taking ticket j from a list without ticket i leaves no i, and takes no i.
def take_ok(-A: Data, +xs: List<&2, Q.Ticket<A>>, +j: Nat, +i: Nat, e: QL.absent.list(A, xs, i)) -> taken.ok(A, Q.take.list(A, xs, j), i):
  match xs:
    case Nil{}:
      QL.Both{Unit{}, Unit{}}
    case Con{t, rest}:
      QL.Both{et, er} = e
      keep_ok(A, Nat.is_eq(Q.id(A, t), j), t, Q.take.list(A, rest, j), i, et, take_ok(A, rest, j, i, er))

def taken.rem_ok(-A: Data, tk: Q.Taken<A>, +i: Nat) -> Data:
  match tk:
    case Q.Taken{rest, found}:
      QL.absent.list(A, rest, i)

def ok_rem(-A: Data, tk: Q.Taken<A>, +i: Nat, etk: taken.ok(A, tk, i)) -> taken.rem_ok(A, tk, i):
  match tk:
    case Q.Taken{rest, found}:
      QL.Both{erest, ef} = etk
      erest

def keep_absent(-A: Data, b: Bool, t: Q.Ticket<A>, tk: Q.Taken<A>, +i: Nat, et: {b == False{} : Bool} -> QL.absent.ticket(A, i, t), erest: taken.rem_ok(A, tk, i)) ->
    taken.rem_ok(A, Q.take.keep(A, b, t, tk), i):
  match b tk:
    case True{} Q.Taken{rest, found}:
      erest
    case False{} Q.Taken{rest, found}:
      QL.Both{et({==}), erest}

# Taking ticket i leaves no i in the list.
def take_absent(-A: Data, +xs: List<&2, Q.Ticket<A>>, +i: Nat) -> taken.rem_ok(A, Q.take.list(A, xs, i), i):
  match xs:
    case Nil{}:
      Unit{}
    case Con{t, rest}:
      keep_absent(A, Nat.is_eq(Q.id(A, t), i), t, Q.take.list(A, rest, i), i, f => f, take_absent(A, rest, i))

def complete_inv(~A: Data, +i: Nat, -P: R.Graves(A) -> Data, tk: Q.Taken<A>, +n: Nat, +h: H.Heap<Q.Ticket<A>>, ts: R.Tries(), ds: R.Graves(A), bs: R.Breakers(),
    lt: MNat.lt(i, n), eh: QL.absent.heap(A, h, i), erem: taken.rem_ok(A, tk, i), ed: P(ds)) ->
    inv(A, i, P, R.step.completed(A, Q.complete.taken(A, tk, n, h), ts, ds, bs)):
  match tk:
    case Q.Taken{rest, found}:
      QL.Both{lt, QL.Both{eh, QL.Both{erem, ed}}}

def found.of(-A: Data, tk: Q.Taken<A>) -> Maybe<&2, Q.Ticket<A>>:
  match tk:
    case Q.Taken{rest, found}:
      found

def abandon_inv(~A: Data, +i: Nat, -P: R.Graves(A) -> Data, tk: Q.Taken<A>, +n: Nat, +h: H.Heap<Q.Ticket<A>>, ts: R.Tries(), ds: R.Graves(A), bs: R.Breakers(), w: R.Why, +at: Nat,
    lt: MNat.lt(i, n), eh: QL.absent.heap(A, h, i), erem: taken.rem_ok(A, tk, i), ed: P(R.dead.bury(~A, found.of(A, tk), ds, w, at))) ->
    inv(A, i, P, R.step.abandoned(~A, Q.complete.taken(A, tk, n, h), ts, ds, bs, w, at)):
  match tk:
    case Q.Taken{rest, found}:
      QL.Both{lt, QL.Both{eh, QL.Both{erem, ed}}}

def heap.push.all(~A: Data, -P: Q.Ticket<A> -> Data, +t: Q.Ticket<A>, +h: H.Heap<Q.Ticket<A>>,
    +et: P(t), +eh: QL.all.heap(A, P, h)) -> QL.all.heap(A, P, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), t, h)):
  match h:
    case H.HLeaf{}:
      QL.Both{et, QL.Both{Unit{}, Unit{}}}
    case H.HNode{+n, +y, +l, +r}:
      QL.Both{+ey, QL.Both{+el, +er}} = eh
      split(c => QL.all.heap(A, P, H.Heap.push.node(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), n,
        Bool.pick(Q.Ticket<A>, c, t, y), Bool.pick(Q.Ticket<A>, c, y, t), l, r)), Q.le(A, t, y),
        e => QL.Both{et, QL.Both{QP.merge_all(~A, P, n, r, H.HNode{1n, y, H.HLeaf{}, H.HLeaf{}}, er,
          QL.Both{ey, QL.Both{Unit{}, Unit{}}}), el}},
        e => QL.Both{ey, QL.Both{QP.merge_all(~A, P, n, r, H.HNode{1n, t, H.HLeaf{}, H.HLeaf{}}, er,
          QL.Both{et, QL.Both{Unit{}, Unit{}}}), el}})

def requeue_inv(~A: Data, +i: Nat, -P: R.Graves(A) -> Data, tk: Q.Taken<A>, +n: Nat, +h: H.Heap<Q.Ticket<A>>, +d: Nat, ts: R.Tries(), ds: R.Graves(A), bs: R.Breakers(),
    lt: MNat.lt(i, n), eh: QL.absent.heap(A, h, i), etk: taken.ok(A, tk, i), ed: P(ds)) ->
    inv(A, i, P, R.step.requeued(A, Q.requeue.completed(~A, Q.complete.taken(A, tk, n, h), d), ts, ds, bs)):
  match tk:
    case Q.Taken{rest, None{}}:
      QL.Both{erest, ef} = etk
      QL.Both{lt, QL.Both{eh, QL.Both{erest, ed}}}
    case Q.Taken{rest, Some{Q.Ticket{j, old, x}}}:
      QL.Both{erest, ej} = etk
      QL.Both{lt, QL.Both{heap.push.all(~A, QL.absent.ticket(A, i), Q.Ticket{j, d, x}, h, ej, eh), QL.Both{erest, ed}}}

def select_inv(~A: Data, +i: Nat, -P: R.Graves(A) -> Data, +now: Nat, +n: Nat, h: H.Heap<Q.Ticket<A>>, r: List<&2, Q.Ticket<A>>, ts: R.Tries(), ds: R.Graves(A), bs: R.Breakers(),
    +lt: MNat.lt(i, n), +eh: QL.absent.heap(A, h, i), +er: QL.absent.list(A, r, i), +ed: P(ds)) ->
    inv(A, i, P, R.step.selected(A, Q.select(~A, now, Q.State{n, h, r}), ts, ds, bs)):
  match h:
    case H.HLeaf{}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}}
    case H.HNode{size, +t, +l, +q}:
      QL.Both{+et, QL.Both{+el, +eq}} = eh
      split(c => inv(A, i, P, R.step.selected(A, Q.select.due(~A, c, n, H.HNode{size, t, l, q}, r, t, l, q), ts, ds, bs)), Nat.is_le(Q.deadline(A, t), now),
        e => QL.Both{lt, QL.Both{QP.merge_all.full(~A, QL.absent.ticket(A, i), l, q, el, eq), QL.Both{QL.Both{et, er}, ed}}},
        e => QL.Both{lt, QL.Both{QL.Both{et, QL.Both{el, eq}}, QL.Both{er, ed}}})

# A Revive of j that finds a dead ticket pushes ticket j; it must not be i.
def revive.ok(-A: Data, m: Maybe<&2, R.Dead<A>>, +j: Nat, +i: Nat) -> Data:
  match m:
    case None{}:
      Unit
    case Some{x}:
      {Nat.is_eq(j, i) == False{} : Bool}

def revive_inv(~A: Data, +i: Nat, -P: R.Graves(A) -> Data, m: Maybe<&2, R.Dead<A>>, +j: Nat, +n: Nat, +h: H.Heap<Q.Ticket<A>>, r: List<&2, Q.Ticket<A>>, ts: R.Tries(),
    +rest: R.Graves(A), bs: R.Breakers(), +d: Nat, lt: MNat.lt(i, n), eh: QL.absent.heap(A, h, i), er: QL.absent.list(A, r, i), em: revive.ok(A, m, j, i), ed: P(rest), dropped: P(R.dead.drop(~A, rest, j))) ->
    inv(A, i, P, R.step.revived(~A, m, j, n, h, r, ts, rest, bs, d)):
  match m:
    case None{}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}}
    case Some{R.Dead{Q.Ticket{k, old, x}, w, at}}:
      QL.Both{lt, QL.Both{heap.push.all(~A, QL.absent.ticket(A, i), Q.Ticket{j, d, x}, h, em, eh), QL.Both{er, dropped}}}

# ---- dead tickets

def P.gone(~A: Data, +i: Nat) -> (R.Graves(A) -> Data):
  ds => absent.dead(~A, i, ds)

def is_eq_of(+a: Nat, -b: Nat, e: {a == b : Nat}) -> {Nat.is_eq(a, b) == True{} : Bool}:
  %e : {Nat.is_eq(a, _) == True{} : Bool}
  MNat.is_eq_refl(a)

def ne_of(+a: Nat, +b: Nat, f: {Nat.is_eq(a, b) == False{} : Bool}) -> {a != b : Nat}:
  e => MBool.false_ne_true(Equal.trans(Bool, False{}, Nat.is_eq(a, b), True{}, Equal.sym(Bool, Nat.is_eq(a, b), False{}, f), is_eq_of(a, b, e)))

def get_drop_same(~A: Data, +ds: R.Graves(A), +j: Nat, +i: Nat, e: {Nat.is_eq(j, i) == True{} : Bool}, wf: {Laws.dead.wf(~A, ds) == True{} : Bool}) ->
    {R.dead.get(~A, R.dead.drop(~A, ds, j), i) == None{} : Maybe<&2, R.Dead<A>>}:
  %Equal.sym(Nat, j, i, MNat.eq_of_is_eq(j, i, e)) : {R.dead.get(~A, R.dead.drop(~A, ds, _), i) == None{} : Maybe<&2, R.Dead<A>>}
  CL.hmap_get_del_same(~Nat, ~R.Dead<A>, ~R.dead.hash, ~Nat.is_eq, ~MNat.eq_of_is_eq, ds, wf, i)

def get_drop_other(~A: Data, +ds: R.Graves(A), +j: Nat, +i: Nat, f: {Nat.is_eq(j, i) == False{} : Bool}, eg: {R.dead.get(~A, ds, i) == None{} : Maybe<&2, R.Dead<A>>}) ->
    {R.dead.get(~A, R.dead.drop(~A, ds, j), i) == None{} : Maybe<&2, R.Dead<A>>}:
  Equal.trans(Maybe<&2, R.Dead<A>>, R.dead.get(~A, R.dead.drop(~A, ds, j), i), R.dead.get(~A, ds, i), None{},
    CL.hmap_get_del_other_key(~Nat, ~R.Dead<A>, ~R.dead.hash, ~Nat.is_eq, ~MNat.eq_of_is_eq, ds, j, i, ne_of(j, i, f)), eg)

# Dropping any ticket keeps ticket i not dead and the trie well formed.
def drop_keeps(~A: Data, +ds: R.Graves(A), +j: Nat, +i: Nat, g: absent.dead(~A, i, ds)) -> absent.dead(~A, i, R.dead.drop(~A, ds, j)):
  QL.Both{+eg, +wf} = g
  QL.Both{split(b => {R.dead.get(~A, R.dead.drop(~A, ds, j), i) == None{} : Maybe<&2, R.Dead<A>>}, Nat.is_eq(j, i),
      e => get_drop_same(~A, ds, j, i, e, wf),
      f => get_drop_other(~A, ds, j, i, f, eg)),
    CL.hmap_del_wf(~Nat, ~R.Dead<A>, ~R.dead.hash, ~Nat.is_eq, ds, wf, j)}

# Dropping ticket i leaves it not dead.
def drop_self(~A: Data, +ds: R.Graves(A), +i: Nat, +wf: {Laws.dead.wf(~A, ds) == True{} : Bool}) -> absent.dead(~A, i, R.dead.drop(~A, ds, i)):
  QL.Both{CL.hmap_get_del_same(~Nat, ~R.Dead<A>, ~R.dead.hash, ~Nat.is_eq, ~MNat.eq_of_is_eq, ds, wf, i),
    CL.hmap_del_wf(~Nat, ~R.Dead<A>, ~R.dead.hash, ~Nat.is_eq, ds, wf, i)}

def drops_keeps(~A: Data, ks: List<&2, Nat>, +ds: R.Graves(A), +i: Nat, g: absent.dead(~A, i, ds)) -> absent.dead(~A, i, R.dead.drops(~A, ks, ds)):
  match ks:
    case Nil{}:
      g
    case Con{+k, rest}:
      drops_keeps(~A, rest, R.dead.drop(~A, ds, k), i, drop_keeps(~A, ds, k, i, g))

def purge_keeps(~A: Data, +ds: R.Graves(A), +t: Nat, +i: Nat, g: absent.dead(~A, i, ds)) -> absent.dead(~A, i, R.dead.purge(~A, ds, t)):
  drops_keeps(~A, R.dead.old(A, R.dead.list(A, ds), t), ds, i, g)

# Burying a ticket other than i keeps ticket i not dead.
def bury_keeps(~A: Data, m: Maybe<&2, Q.Ticket<A>>, +ds: R.Graves(A), +w: R.Why, +at: Nat, +i: Nat, ef: found.absent(A, m, i), g: absent.dead(~A, i, ds)) ->
    absent.dead(~A, i, R.dead.bury(~A, m, ds, w, at)):
  match m:
    case None{}:
      g
    case Some{Q.Ticket{+k, +d, +x}}:
      QL.Both{+eg, +wf} = g
      QL.Both{Equal.trans(Maybe<&2, R.Dead<A>>, R.dead.get(~A, R.dead.bury(~A, Some{Q.Ticket{k, d, x}}, ds, w, at), i), R.dead.get(~A, ds, i), None{},
          CL.hmap_get_put_other_key(~Nat, ~R.Dead<A>, ~R.dead.hash, ~Nat.is_eq, ~MNat.eq_of_is_eq, ds, wf, k, i, ne_of(k, i, ef), R.Dead{Q.Ticket{k, d, x}, w, at}), eg),
        CL.hmap_put_wf(~Nat, ~R.Dead<A>, ~R.dead.hash, ~Nat.is_eq, ~MNat.is_eq_refl, ~MNat.eq_of_is_eq, ds, wf, k, R.Dead{Q.Ticket{k, d, x}, w, at})}

def bury_absent(~A: Data, tk: Q.Taken<A>, +ds: R.Graves(A), +w: R.Why, +at: Nat, +i: Nat, etk: taken.ok(A, tk, i), g: absent.dead(~A, i, ds)) ->
    absent.dead(~A, i, R.dead.bury(~A, found.of(A, tk), ds, w, at)):
  match tk:
    case Q.Taken{rest, found}:
      QL.Both{erest, ef} = etk
      bury_keeps(~A, found, ds, w, at, i, ef, g)

def any_ok(-A: Data, m: Maybe<&2, R.Dead<A>>, +j: Nat, +i: Nat, f: {Nat.is_eq(j, i) == False{} : Bool}) -> revive.ok(A, m, j, i):
  match m:
    case None{}:
      Unit{}
    case Some{x}:
      f

def same_ok(~A: Data, +ds: R.Graves(A), +j: Nat, +i: Nat, e: {Nat.is_eq(j, i) == True{} : Bool}, eg: {R.dead.get(~A, ds, i) == None{} : Maybe<&2, R.Dead<A>>}) ->
    revive.ok(A, R.dead.get(~A, ds, j), j, i):
  %Equal.sym(Nat, j, i, MNat.eq_of_is_eq(j, i, e)) : revive.ok(A, R.dead.get(~A, ds, _), j, i)
  %Equal.sym(Maybe<&2, R.Dead<A>>, R.dead.get(~A, ds, i), None{}, eg) : revive.ok(A, _, j, i)
  Unit{}

# A Revive of j, when ticket i is not dead, pushes no ticket i.
def revive_ok(~A: Data, +ds: R.Graves(A), +j: Nat, +i: Nat, +eg: {R.dead.get(~A, ds, i) == None{} : Maybe<&2, R.Dead<A>>}) -> revive.ok(A, R.dead.get(~A, ds, j), j, i):
  split(b => revive.ok(A, R.dead.get(~A, ds, j), j, i), Nat.is_eq(j, i),
    e => same_ok(~A, ds, j, i, e, eg),
    f => any_ok(A, R.dead.get(~A, ds, j), j, i, f))

# ---- every op keeps a gone ticket gone

def step_gone(~A: Data, +i: Nat, s: R.State<A>, op: R.Op<A>, g: gone(~A, i, s)) -> gone(~A, i, R.step(~A, s, op)):
  match s op:
    case R.State{Q.State{+n, h, r}, ts, ds, bs} R.Enqueue{d, x}:
      QL.Both{+lt, QL.Both{eh, QL.Both{er, ed}}} = g
      QL.Both{MNat.lt_trans(i, n, 1n+n, lt, MNat.lt_succ_self(n)), QL.Both{heap.push.all(~A, QL.absent.ticket(A, i), Q.Ticket{n, d, x}, h, lt_ne(i, n, lt), eh), QL.Both{er, ed}}}
    case R.State{Q.State{n, h, r}, ts, ds, bs} R.Select{now}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}} = g
      select_inv(~A, i, P.gone(~A, i), now, n, h, r, ts, ds, bs, lt, eh, er, ed)
    case R.State{Q.State{n, h, +r}, ts, ds, bs} R.Complete{+j}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}} = g
      complete_inv(~A, i, P.gone(~A, i), Q.take.list(A, r, j), n, h, R.tries.drop(ts, j), ds, bs, lt, eh, ok_rem(A, Q.take.list(A, r, j), i, take_ok(A, r, j, i, er)), ed)
    case R.State{Q.State{n, h, +r}, ts, ds, bs} R.Cancel{+j}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}} = g
      QL.Both{lt, QL.Both{QP.remove_all(~A, QL.absent.ticket(A, i), h, j, eh), QL.Both{remove_keeps.list(A, r, j, i, er), drop_keeps(~A, ds, j, i, ed)}}}
    case R.State{Q.State{n, h, +r}, ts, ds, bs} R.Requeue{+j, d}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}} = g
      requeue_inv(~A, i, P.gone(~A, i), Q.take.list(A, r, j), n, h, d, R.tries.bump(ts, j), ds, bs, lt, eh, take_ok(A, r, j, i, er), ed)
    case R.State{Q.State{n, h, +r}, ts, ds, bs} R.Defer{+j, d}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}} = g
      requeue_inv(~A, i, P.gone(~A, i), Q.take.list(A, r, j), n, h, d, ts, ds, bs, lt, eh, take_ok(A, r, j, i, er), ed)
    case R.State{Q.State{n, h, +r}, ts, +ds, bs} R.Abandon{+j, +w, +at}:
      QL.Both{lt, QL.Both{eh, QL.Both{+er, ed}}} = g
      abandon_inv(~A, i, P.gone(~A, i), Q.take.list(A, r, j), n, h, R.tries.drop(ts, j), ds, bs, w, at, lt, eh, ok_rem(A, Q.take.list(A, r, j), i, take_ok(A, r, j, i, er)),
        bury_absent(~A, Q.take.list(A, r, j), ds, w, at, i, take_ok(A, r, j, i, er), ed))
    case R.State{Q.State{n, h, r}, ts, +ds, bs} R.Revive{+j, d}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}} = g
      QL.Both{+eg, +wf} = ed
      revive_inv(~A, i, P.gone(~A, i), R.dead.get(~A, ds, j), j, n, h, r, ts, ds, bs, d, lt, eh, er, revive_ok(~A, ds, j, i, eg), QL.Both{eg, wf}, drop_keeps(~A, ds, j, i, QL.Both{eg, wf}))
    case R.State{Q.State{n, h, r}, ts, +ds, bs} R.Purge{+t}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}} = g
      QL.Both{lt, QL.Both{eh, QL.Both{er, purge_keeps(~A, ds, t, i, ed)}}}
    case R.State{Q.State{n, h, r}, ts, ds, bs} R.PurgeAll{}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}} = g
      QL.Both{lt, QL.Both{eh, QL.Both{er, QL.Both{{==}, {==}}}}}
    case R.State{Q.State{n, h, r}, ts, ds, bs} R.Break{k, b}:
      g

def live_gone(~A: Data, +i: Nat, ops: List<&2, R.Op<A>>, +s: R.State<A>, g: gone(~A, i, s)) -> gone(~A, i, Laws.live(~A, ops, s)):
  match ops:
    case Nil{}:
      g
    case Con{op, rest}:
      +op = op
      live_gone(~A, i, rest, R.step(~A, s, op), step_gone(~A, i, s, op, g))

# Every op but a Revive of i keeps ticket i out of the queue, whether or not it is dead.
def step_buried(~A: Data, +i: Nat, s: R.State<A>, op: R.Op<A>, g: inv(A, i, anything(A), s), no: {Laws.revived(A, op, i) == False{} : Bool}) ->
    inv(A, i, anything(A), R.step(~A, s, op)):
  match s op:
    case R.State{Q.State{+n, h, r}, ts, ds, bs} R.Enqueue{d, x}:
      QL.Both{+lt, QL.Both{eh, QL.Both{er, ed}}} = g
      QL.Both{MNat.lt_trans(i, n, 1n+n, lt, MNat.lt_succ_self(n)), QL.Both{heap.push.all(~A, QL.absent.ticket(A, i), Q.Ticket{n, d, x}, h, lt_ne(i, n, lt), eh), QL.Both{er, Unit{}}}}
    case R.State{Q.State{n, h, r}, ts, ds, bs} R.Select{now}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}} = g
      select_inv(~A, i, anything(A), now, n, h, r, ts, ds, bs, lt, eh, er, Unit{})
    case R.State{Q.State{n, h, +r}, ts, ds, bs} R.Complete{+j}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}} = g
      complete_inv(~A, i, anything(A), Q.take.list(A, r, j), n, h, R.tries.drop(ts, j), ds, bs, lt, eh, ok_rem(A, Q.take.list(A, r, j), i, take_ok(A, r, j, i, er)), Unit{})
    case R.State{Q.State{n, h, +r}, ts, ds, bs} R.Cancel{+j}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}} = g
      QL.Both{lt, QL.Both{QP.remove_all(~A, QL.absent.ticket(A, i), h, j, eh), QL.Both{remove_keeps.list(A, r, j, i, er), Unit{}}}}
    case R.State{Q.State{n, h, +r}, ts, ds, bs} R.Requeue{+j, d}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}} = g
      requeue_inv(~A, i, anything(A), Q.take.list(A, r, j), n, h, d, R.tries.bump(ts, j), ds, bs, lt, eh, take_ok(A, r, j, i, er), Unit{})
    case R.State{Q.State{n, h, +r}, ts, ds, bs} R.Defer{+j, d}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}} = g
      requeue_inv(~A, i, anything(A), Q.take.list(A, r, j), n, h, d, ts, ds, bs, lt, eh, take_ok(A, r, j, i, er), Unit{})
    case R.State{Q.State{n, h, +r}, ts, ds, bs} R.Abandon{+j, w, at}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}} = g
      abandon_inv(~A, i, anything(A), Q.take.list(A, r, j), n, h, R.tries.drop(ts, j), ds, bs, w, at, lt, eh, ok_rem(A, Q.take.list(A, r, j), i, take_ok(A, r, j, i, er)), Unit{})
    case R.State{Q.State{n, h, r}, ts, +ds, bs} R.Revive{+j, d}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}} = g
      revive_inv(~A, i, anything(A), R.dead.get(~A, ds, j), j, n, h, r, ts, ds, bs, d, lt, eh, er, any_ok(A, R.dead.get(~A, ds, j), j, i, no), Unit{}, Unit{})
    case R.State{Q.State{n, h, r}, ts, ds, bs} R.Purge{t}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}} = g
      QL.Both{lt, QL.Both{eh, QL.Both{er, Unit{}}}}
    case R.State{Q.State{n, h, r}, ts, ds, bs} R.PurgeAll{}:
      QL.Both{lt, QL.Both{eh, QL.Both{er, ed}}} = g
      QL.Both{lt, QL.Both{eh, QL.Both{er, Unit{}}}}
    case R.State{Q.State{n, h, r}, ts, ds, bs} R.Break{k, b}:
      g

def or_false_left(a: Bool, b: Bool, e: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MBool.false_ne_true(Equal.sym(Bool, True{}, False{}, e)))
    case False{}:
      {==}

def or_false_right(a: Bool, b: Bool, e: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({b == False{} : Bool}, MBool.false_ne_true(Equal.sym(Bool, True{}, False{}, e)))
    case False{}:
      e

def live_buried(~A: Data, +i: Nat, ops: List<&2, R.Op<A>>, +s: R.State<A>, g: inv(A, i, anything(A), s), +kept: {Laws.revives(A, ops, i) == False{} : Bool}) ->
    inv(A, i, anything(A), Laws.live(~A, ops, s)):
  match ops:
    case Nil{}:
      g
    case Con{op, +rest}:
      +op = op
      live_buried(~A, i, rest, R.step(~A, s, op), step_buried(~A, i, s, op, g, or_false_left(Laws.revived(A, op, i), Laws.revives(A, rest, i), kept)),
        or_false_right(Laws.revived(A, op, i), Laws.revives(A, rest, i), kept))

def absent_of_has(-A: Data, h: H.Heap<Q.Ticket<A>>, +i: Nat, +e: {Laws.has(A, h, i) == False{} : Bool}) -> QL.absent.heap(A, h, i):
  match h:
    case H.HLeaf{}:
      Unit{}
    case H.HNode{n, +t, +l, +r}:
      +rest = or_false_right(Nat.is_eq(Q.id(A, t), i), Bool.or(Laws.has(A, l, i), Laws.has(A, r, i)), e)
      QL.Both{or_false_left(Nat.is_eq(Q.id(A, t), i), Bool.or(Laws.has(A, l, i), Laws.has(A, r, i)), e),
        QL.Both{absent_of_has(A, l, i, or_false_left(Laws.has(A, l, i), Laws.has(A, r, i), rest)), absent_of_has(A, r, i, or_false_right(Laws.has(A, l, i), Laws.has(A, r, i), rest))}}

def finish_gone(~A: Data, +i: Nat, s: R.State<A>, fresh: MNat.lt(i, Q.next_id(A, R.queue(A, s))), idle: {Laws.has(A, Q.pending(A, R.queue(A, s)), i) == False{} : Bool},
    alive: {R.dead.get(~A, R.dead(A, s), i) == None{} : Maybe<&2, R.Dead<A>>}, wf: {Laws.dead.wf(~A, R.dead(A, s)) == True{} : Bool}) -> gone(~A, i, R.step(~A, s, R.Complete{i})):
  match s:
    case R.State{Q.State{n, +h, +r}, ts, ds, bs}:
      complete_inv(~A, i, P.gone(~A, i), Q.take.list(A, r, i), n, h, R.tries.drop(ts, i), ds, bs, fresh, absent_of_has(A, h, i, idle), take_absent(A, r, i), QL.Both{alive, wf})

def cancel_gone(~A: Data, +i: Nat, s: R.State<A>, fresh: MNat.lt(i, Q.next_id(A, R.queue(A, s))), wf: {Laws.dead.wf(~A, R.dead(A, s)) == True{} : Bool}) ->
    gone(~A, i, R.step(~A, s, R.Cancel{i})):
  match s:
    case R.State{Q.State{n, +h, +r}, ts, +ds, bs}:
      QL.Both{fresh, QL.Both{QP.remove_absent.heap(~A, h, i), QL.Both{QP.remove_absent.list(A, r, i), drop_self(~A, ds, i, wf)}}}

def abandon_buried(~A: Data, +i: Nat, s: R.State<A>, w: R.Why, +at: Nat, fresh: MNat.lt(i, Q.next_id(A, R.queue(A, s))), idle: {Laws.has(A, Q.pending(A, R.queue(A, s)), i) == False{} : Bool}) ->
    inv(A, i, anything(A), R.step(~A, s, R.Abandon{i, w, at})):
  match s:
    case R.State{Q.State{n, +h, +r}, ts, ds, bs}:
      abandon_inv(~A, i, anything(A), Q.take.list(A, r, i), n, h, R.tries.drop(ts, i), ds, bs, w, at, fresh, absent_of_has(A, h, i, idle), take_absent(A, r, i), Unit{})

def selected_same(-A: Data, r: Q.State<A> & Maybe<&2, Q.Ticket<A>>) -> {QL.selected(A, r) == Laws.selected(A, r) : Maybe<&2, Q.Ticket<A>>}:
  match r:
    case (q, t):
      {==}

# A Select from a state where i is neither pending nor running never takes i.
def never(~A: Data, +now: Nat, +i: Nat, -P: R.Graves(A) -> Data, s: R.State<A>, g: inv(A, i, P, s), t: Q.Ticket<A>, e: {Laws.next(~A, now, s) == Some{t} : Maybe<&2, Q.Ticket<A>>}) ->
    {Nat.is_eq(Q.id(A, t), i) == False{} : Bool}:
  match s:
    case R.State{Q.State{+n, +h, +r}, ts, ds, bs}:
      QL.Both{lt, QL.Both{eh, rest}} = g
      %e : QP.selected_absent(A, i, _)
      %selected_same(A, Q.select(~A, now, Q.State{n, h, r})) : QP.selected_absent(A, i, _)
      QP.select_selected_absent(~A, now, i, Q.State{n, h, r}, eh)

def Laws.complete_never_selected(A, i, s, fresh, idle, alive, wf, ops, now, t, e):
  +s = s
  +ops = ops
  never(~A, now, i, P.gone(~A, i), Laws.live(~A, ops, R.step(~A, s, R.Complete{i})), live_gone(~A, i, ops, R.step(~A, s, R.Complete{i}), finish_gone(~A, i, s, fresh, idle, alive, wf)), t, e)

def Laws.cancel_never_selected(A, i, s, fresh, wf, ops, now, t, e):
  +s = s
  +ops = ops
  never(~A, now, i, P.gone(~A, i), Laws.live(~A, ops, R.step(~A, s, R.Cancel{i})), live_gone(~A, i, ops, R.step(~A, s, R.Cancel{i}), cancel_gone(~A, i, s, fresh, wf)), t, e)

def Laws.dead_never_selected(A, i, s, fresh, idle, w, at, ops, kept, now, t, e):
  +s = s
  +w = w
  +at = at
  +ops = ops
  never(~A, now, i, anything(A), Laws.live(~A, ops, R.step(~A, s, R.Abandon{i, w, at})), live_buried(~A, i, ops, R.step(~A, s, R.Abandon{i, w, at}), abandon_buried(~A, i, s, w, at, fresh, idle), kept), t, e)

def unsome(-T: Data, d: T, m: Maybe<&2, T>) -> T:
  match m:
    case None{}:
      d
    case Some{x}:
      x

def some_inj(-T: Data, +a: T, b: T, e: {Some{a} == Some{b} : Maybe<&2, T>}) -> {a == b : T}:
  %e : {a == unsome(T, a, _) : T}
  {==}

def moved(~A: Data, +i: Nat, x: R.State<A>, y: R.State<A>, q: {x == y : R.State<A>}, g: gone(~A, i, x)) -> gone(~A, i, y):
  %q : gone(~A, i, _)
  g

def Laws.recovered_never_selected(A, X, enc, dec, round, i, s, fresh, idle, alive, wf, ops, r, back, now, t, e):
  +r = r
  +s1 = R.step(~A, s, R.Complete{i})
  +q = some_inj(R.State<A>, Laws.live(~A, ops, s1), r,
    Equal.trans(Maybe<&2, R.State<A>>, Some{Laws.live(~A, ops, s1)}, Laws.replayed(~A, ~X, ~enc, ~dec, ops, s1), Some{r},
      Equal.sym(Maybe<&2, R.State<A>>, Laws.replayed(~A, ~X, ~enc, ~dec, ops, s1), Some{Laws.live(~A, ops, s1)}, replay.go(~A, ~X, ~enc, ~dec, ~round, ops, s1)), back))
  never(~A, now, i, P.gone(~A, i), r, moved(~A, i, Laws.live(~A, ops, s1), r, q, live_gone(~A, i, ops, s1, finish_gone(~A, i, s, fresh, idle, alive, wf))), t, e)

# ---- every op keeps the dead-ticket trie well formed

def WF(~A: Data, ds: R.Graves(A)) -> Data:
  {Laws.dead.wf(~A, ds) == True{} : Bool}

def wf.enqueued(~A: Data, r: Q.State<A> & Nat, ts: R.Tries(), ds: R.Graves(A), bs: R.Breakers(), d: Nat, wf: WF(~A, ds)) -> WF(~A, R.dead(A, R.step.enqueued(A, r, ts, ds, bs, d))):
  match r:
    case (q, i):
      wf

def wf.selected(~A: Data, r: Q.State<A> & Maybe<&2, Q.Ticket<A>>, ts: R.Tries(), ds: R.Graves(A), bs: R.Breakers(), wf: WF(~A, ds)) -> WF(~A, R.dead(A, R.step.selected(A, r, ts, ds, bs))):
  match r:
    case (q, t):
      wf

def wf.requeued(~A: Data, r: Q.State<A> & Bool, ts: R.Tries(), ds: R.Graves(A), bs: R.Breakers(), wf: WF(~A, ds)) -> WF(~A, R.dead(A, R.step.requeued(A, r, ts, ds, bs))):
  match r:
    case (q, b):
      wf

def wf.completed(~A: Data, r: Q.State<A> & Maybe<&2, Q.Ticket<A>>, ts: R.Tries(), ds: R.Graves(A), bs: R.Breakers(), wf: WF(~A, ds)) -> WF(~A, R.dead(A, R.step.completed(A, r, ts, ds, bs))):
  match r:
    case (q, t):
      wf

def bury_wf(~A: Data, m: Maybe<&2, Q.Ticket<A>>, +ds: R.Graves(A), +w: R.Why, +at: Nat, +wf: WF(~A, ds)) -> WF(~A, R.dead.bury(~A, m, ds, w, at)):
  match m:
    case None{}:
      wf
    case Some{Q.Ticket{+k, +d, +x}}:
      CL.hmap_put_wf(~Nat, ~R.Dead<A>, ~R.dead.hash, ~Nat.is_eq, ~MNat.is_eq_refl, ~MNat.eq_of_is_eq, ds, wf, k, R.Dead{Q.Ticket{k, d, x}, w, at})

def wf.abandoned(~A: Data, r: Q.State<A> & Maybe<&2, Q.Ticket<A>>, ts: R.Tries(), +ds: R.Graves(A), bs: R.Breakers(), +w: R.Why, +at: Nat, +wf: WF(~A, ds)) ->
    WF(~A, R.dead(A, R.step.abandoned(~A, r, ts, ds, bs, w, at))):
  match r:
    case (q, t):
      bury_wf(~A, t, ds, w, at, wf)

def wf.revived(~A: Data, m: Maybe<&2, R.Dead<A>>, +j: Nat, n: Nat, h: H.Heap<Q.Ticket<A>>, r: List<&2, Q.Ticket<A>>, ts: R.Tries(), +rest: R.Graves(A), bs: R.Breakers(), +d: Nat,
    wf: WF(~A, rest)) -> WF(~A, R.dead(A, R.step.revived(~A, m, j, n, h, r, ts, rest, bs, d))):
  match m:
    case None{}:
      wf
    case Some{R.Dead{Q.Ticket{k, old, x}, w, at}}:
      CL.hmap_del_wf(~Nat, ~R.Dead<A>, ~R.dead.hash, ~Nat.is_eq, rest, wf, j)

def drops_wf(~A: Data, ks: List<&2, Nat>, +ds: R.Graves(A), +wf: WF(~A, ds)) -> WF(~A, R.dead.drops(~A, ks, ds)):
  match ks:
    case Nil{}:
      wf
    case Con{+k, rest}:
      drops_wf(~A, rest, R.dead.drop(~A, ds, k), CL.hmap_del_wf(~Nat, ~R.Dead<A>, ~R.dead.hash, ~Nat.is_eq, ds, wf, k))

def step_wf(~A: Data, s: R.State<A>, op: R.Op<A>, wf: WF(~A, R.dead(A, s))) -> WF(~A, R.dead(A, R.step(~A, s, op))):
  match s op:
    case R.State{q, ts, ds, bs} R.Enqueue{+d, x}:
      wf.enqueued(~A, Q.enqueue(~A, d, x, q), ts, ds, bs, d, wf)
    case R.State{q, ts, ds, bs} R.Select{now}:
      wf.selected(~A, Q.select(~A, now, q), ts, ds, bs, wf)
    case R.State{q, ts, ds, bs} R.Complete{+i}:
      wf.completed(~A, Q.complete(A, i, q), R.tries.drop(ts, i), ds, bs, wf)
    case R.State{q, ts, ds, bs} R.Cancel{+i}:
      CL.hmap_del_wf(~Nat, ~R.Dead<A>, ~R.dead.hash, ~Nat.is_eq, ds, wf, i)
    case R.State{q, ts, ds, bs} R.Requeue{+i, d}:
      wf.requeued(~A, Q.requeue(~A, i, d, q), R.tries.bump(ts, i), ds, bs, wf)
    case R.State{q, ts, ds, bs} R.Defer{i, d}:
      wf.requeued(~A, Q.requeue(~A, i, d, q), ts, ds, bs, wf)
    case R.State{q, ts, ds, bs} R.Abandon{+i, w, at}:
      wf.abandoned(~A, Q.complete(A, i, q), R.tries.drop(ts, i), ds, bs, w, at, wf)
    case R.State{Q.State{n, h, r}, ts, +ds, bs} R.Revive{+i, d}:
      wf.revived(~A, R.dead.get(~A, ds, i), i, n, h, r, ts, ds, bs, d, wf)
    case R.State{q, ts, +ds, bs} R.Purge{t}:
      drops_wf(~A, R.dead.old(A, R.dead.list(A, ds), t), ds, wf)
    case R.State{q, ts, ds, bs} R.PurgeAll{}:
      {==}
    case R.State{q, ts, ds, bs} R.Break{k, b}:
      wf

def Laws.revive_pending(A, s, i, old, x, running, wf, w, at, d):
  match s:
    case R.State{Q.State{n, +h, +r}, +ts, +ds, +bs}:
      %Equal.sym(Q.Taken<A>, Q.take.list(A, r, i), Q.Taken{Q.remove.list(A, r, i), Q.find.list(A, r, i)}, QL.take_equivalent(A, r, i)) :
        Laws.revive.post(~A, R.step(~A, R.step.abandoned(~A, Q.complete.taken(A, _, n, h), R.tries.drop(ts, i), ds, bs, w, at), R.Revive{i, d}), h, i, d, x)
      %Equal.sym(Maybe<&2, Q.Ticket<A>>, Q.find.list(A, r, i), Some{Q.Ticket{i, old, x}}, running) :
        Laws.revive.post(~A, R.step(~A, R.step.abandoned(~A, (Q.State{n, h, Q.remove.list(A, r, i)}, _), R.tries.drop(ts, i), ds, bs, w, at), R.Revive{i, d}), h, i, d, x)
      +buried = R.dead.bury(~A, Some{Q.Ticket{i, old, x}}, ds, w, at)
      %Equal.sym(Maybe<&2, R.Dead<A>>, R.dead.get(~A, buried, i), Some{R.Dead{Q.Ticket{i, old, x}, w, at}},
        CL.hmap_get_put_same(~Nat, ~R.Dead<A>, ~R.dead.hash, ~Nat.is_eq, ~MNat.is_eq_refl, ds, wf, i, R.Dead{Q.Ticket{i, old, x}, w, at})) :
        Laws.revive.post(~A, R.step.revived(~A, _, i, n, h, Q.remove.list(A, r, i), R.tries.drop(ts, i), buried, bs, d), h, i, d, x)
      QL.Both{{==}, CL.hmap_get_del_same(~Nat, ~R.Dead<A>, ~R.dead.hash, ~Nat.is_eq, ~MNat.eq_of_is_eq, buried,
        bury_wf(~A, Some{Q.Ticket{i, old, x}}, ds, w, at, wf), i)}

def Laws.revive_budget(A, s, i, d, dead, found):
  match s dead:
    case R.State{Q.State{n, h, r}, ts, +ds, bs} R.Dead{Q.Ticket{k, old, x}, w, at}:
      %Equal.sym(Maybe<&2, R.Dead<A>>, R.dead.get(~A, ds, i), Some{R.Dead{Q.Ticket{k, old, x}, w, at}}, found) :
        {R.tries(A, R.step.revived(~A, _, i, n, h, r, ts, ds, bs, d)) == O.OMap.put(~Nat, ~R.Try, ~Nat.cmp, ts, i, R.Try{0n, d}) : R.Tries()}
      {==}

def Laws.replay_revive_budget(A, X, enc, dec, round, s, i, d, dead, found):
  %Equal.sym(Maybe<&2, R.State<A>>,
    Laws.replayed(~A, ~X, ~enc, ~dec, [R.Revive{i, d}], s),
    Some{R.step(~A, s, R.Revive{i, d})},
    replay.go(~A, ~X, ~enc, ~dec, ~round, [R.Revive{i, d}], s)) :
    {Laws.budget.recovered(A, _) == Some{O.OMap.put(~Nat, ~R.Try, ~Nat.cmp, R.tries(A, s), i, R.Try{0n, d})} : Maybe<&2, R.Tries()>}
  Equal.cong(R.Tries(), Maybe<&2, R.Tries()>, ts => Some{ts},
    R.tries(A, R.step(~A, s, R.Revive{i, d})),
    O.OMap.put(~Nat, ~R.Try, ~Nat.cmp, R.tries(A, s), i, R.Try{0n, d}),
    Laws.revive_budget(~A, s, i, d, dead, found))

def Laws.dead_wf(A, s, wf, op):
  step_wf(~A, s, op, wf)

# The decoder's adjacent comparisons imply the existing dead-ticket invariant.
def ascending.clash(+a: Nat, +b: Nat, e: {a == b : Nat}) -> MNat.lt(a, b) -> Empty:
  %Equal.sym(Nat, a, b, e) : MNat.lt(_, b) -> Empty
  h => MNat.lt_irrefl(b)(h)

def ascending.ne(+a: Nat, +b: Nat, h: MNat.lt(a, b)) -> {Bool.not(Nat.is_eq(a, b)) == True{} : Bool}:
  split(c => {Bool.not(c) == True{} : Bool}, Nat.is_eq(a, b),
    e => Empty.absurd({Bool.not(True{}) == True{} : Bool}, ascending.clash(a, b, MNat.eq_of_is_eq(a, b, e))(h)),
    e => {==})

def ascending.absent(~A: Data, xs: List<&2, M.Entry<Nat, R.Dead<A>>>, +previous: Nat, +key: Nat,
    +bound: {Nat.is_le(key, previous) == True{} : Bool},
    +ordered: {R.rd.ascending(~A, xs, previous) == True{} : Bool}) ->
    {CL.hmap_absent(~Nat, ~R.Dead<A>, ~Nat.is_eq, xs, key) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{M.Entry{+j, v}, +rest}:
      +step = MBool.eq_true_of_and_left(Nat.is_lt(previous, j), R.rd.ascending(~A, rest, j), ordered)
      +tail = MBool.eq_true_of_and_right(Nat.is_lt(previous, j), R.rd.ascending(~A, rest, j), ordered)
      +kj = MNat.lt_of_le_of_lt(key, previous, j, bound, step)
      MBool.and_eq_true(Bool.not(Nat.is_eq(key, j)), CL.hmap_absent(~Nat, ~R.Dead<A>, ~Nat.is_eq, rest, key),
        ascending.ne(key, j, kj),
        ascending.absent(~A, rest, j, key, MNat.le_of_lt(key, j, kj), tail))

def ascending.distinct(~A: Data, xs: List<&2, M.Entry<Nat, R.Dead<A>>>, +previous: Nat,
    ordered: {R.rd.ascending(~A, xs, previous) == True{} : Bool}) ->
    {CL.hmap_distinct(~Nat, ~R.Dead<A>, ~Nat.is_eq, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{M.Entry{+j, v}, +rest}:
      +tail = MBool.eq_true_of_and_right(Nat.is_lt(previous, j), R.rd.ascending(~A, rest, j), ordered)
      MBool.and_eq_true(CL.hmap_absent(~Nat, ~R.Dead<A>, ~Nat.is_eq, rest, j), CL.hmap_distinct(~Nat, ~R.Dead<A>, ~Nat.is_eq, rest),
        ascending.absent(~A, rest, j, j, MNat.le_refl(j), tail),
        ascending.distinct(~A, rest, j, tail))

def distinct.wf(~A: Data, xs: List<&2, M.Entry<Nat, R.Dead<A>>>,
    ordered: {R.rd.distinct(~A, xs) == True{} : Bool}) ->
    {CL.hmap_distinct(~Nat, ~R.Dead<A>, ~Nat.is_eq, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{M.Entry{+j, v}, +rest}:
      +ordered = ordered
      MBool.and_eq_true(CL.hmap_absent(~Nat, ~R.Dead<A>, ~Nat.is_eq, rest, j), CL.hmap_distinct(~Nat, ~R.Dead<A>, ~Nat.is_eq, rest),
        ascending.absent(~A, rest, j, j, MNat.le_refl(j), ordered),
        ascending.distinct(~A, rest, j, ordered))

def valid.wf.go(~A: Data, +n: Nat, ds: R.Graves(A), +valid: {R.rd.valid.go(~A, n, ds) == True{} : Bool}) ->
    {CL.hmap_wf.go(~Nat, ~R.Dead<A>, ~R.dead.hash, ~Nat.is_eq, n, ds) == True{} : Bool}:
  match n:
    case 0n:
      match ds:
        case M.HNil{}:
          {==}
        case M.HLeaf{h, es}:
          distinct.wf(~A, es, valid)
        case M.HBranch{lo, hi}:
          valid
    case 1n+p:
      match ds:
        case M.HNil{}:
          {==}
        case M.HLeaf{+h, +es}:
          MBool.and_eq_true(CL.hmap_hashed(~Nat, ~R.Dead<A>, ~R.dead.hash, es, h), CL.hmap_distinct(~Nat, ~R.Dead<A>, ~Nat.is_eq, es),
            MBool.eq_true_of_and_left(CL.hmap_hashed(~Nat, ~R.Dead<A>, ~R.dead.hash, es, h), R.rd.distinct(~A, es), valid),
            distinct.wf(~A, es, MBool.eq_true_of_and_right(CL.hmap_hashed(~Nat, ~R.Dead<A>, ~R.dead.hash, es, h), R.rd.distinct(~A, es), valid)))
        case M.HBranch{+lo, +hi}:
          MBool.and_eq_true(CL.hmap_wf.go(~Nat, ~R.Dead<A>, ~R.dead.hash, ~Nat.is_eq, p, lo), CL.hmap_wf.go(~Nat, ~R.Dead<A>, ~R.dead.hash, ~Nat.is_eq, p, hi),
            valid.wf.go(~A, p, lo, MBool.eq_true_of_and_left(R.rd.valid.go(~A, p, lo), R.rd.valid.go(~A, p, hi), valid)),
            valid.wf.go(~A, p, hi, MBool.eq_true_of_and_right(R.rd.valid.go(~A, p, lo), R.rd.valid.go(~A, p, hi), valid)))

def decoded.wf(~A: Data, ds: R.Graves(A), valid: {R.rd.valid(~A, ds) == True{} : Bool}) ->
    {Laws.dead.wf(~A, ds) == True{} : Bool}:
  valid.wf.go(~A, 32n, ds, valid)

# ---- settle loop

def loop.bound(-A: Data, +s: R.Loop<A>) -> Data:
  MNat.le(Res.reserved(R.loop.pool(A, s)), Res.capacity(R.loop.pool(A, s)))

def loop.claim.bound(~A: Data, +o: Nat, +c: Nat, +h: Nat, +s: R.State<A>, +fs: List<&2, Q.Ticket<A>>, +now: Nat, +e: MNat.le(h, c)) ->
    loop.bound(A, R.loop.claim(~A, R.pick(~A, Res.Pool{o, c, h}, s, now), s, fs, now)):
  pick_cases(~A, k => loop.bound(A, R.loop.claim(~A, k, s, fs, now)), Res.Pool{o, c, h}, s, now, e,
    t => split(b => loop.bound(A, R.loop.claim(~A, R.pick.took(A, Res.reserve.go(b, o, c, h, 1n), t), s, fs, now)),
      Nat.is_le(Nat.add(h, 1n), c), f => f, f => e))

def loop.finish.bound(~A: Data, tk: Q.Taken<A>, +o: Nat, +c: Nat, +h: Nat, s: R.State<A>, i: Nat, +e: MNat.le(h, c)) ->
    loop.bound(A, R.loop.finished(~A, tk, Res.Pool{o, c, h}, s, i)):
  match tk:
    case Q.Taken{fs, None{}}:
      e
    case Q.Taken{fs, Some{t}}:
      split(b => MNat.le(Res.reserved(R.loop.release(Res.release.go(b, o, c, h, o, 1n))), Res.capacity(R.loop.release(Res.release.go(b, o, c, h, o, 1n)))),
        Bool.and(Nat.is_eq(o, o), Nat.is_le(1n, h)),
        f => MNat.le_trans(Nat.sub(h, 1n), h, c, MNat.sub_le(h, 1n), e),
        f => e)

def loop.retry.pool(~A: Data, tk: Q.Taken<A>, +p: Res.Pool, +s: R.State<A>, +i: Nat, d: Nat) ->
    {R.loop.pool(A, R.loop.retried(~A, tk, p, s, i, d)) == R.loop.pool(A, R.loop.finished(~A, tk, p, s, i)) : Res.Pool}:
  match tk p:
    case Q.Taken{fs, None{}} Res.Pool{o, c, h}:
      {==}
    case Q.Taken{fs, Some{t}} Res.Pool{o, c, h}:
      {==}

def loop.step.bound(~A: Data, e: R.LoopEvent, s: R.Loop<A>, bound: loop.bound(A, s)) -> loop.bound(A, R.loop.step(~A, e, s)):
  match e s:
    case R.Claim{+now} R.Loop{Res.Pool{+o, +c, +h}, +s, +fs}:
      loop.claim.bound(~A, o, c, h, s, fs, now, bound)
    case R.Finish{+i} R.Loop{Res.Pool{+o, +c, +h}, s, fs}:
      loop.finish.bound(~A, Q.take.list(A, fs, i), o, c, h, s, i, bound)
    case R.CancelFlight{i} R.Loop{p, s, fs}:
      bound
    case R.RetrySettle{+i, +d} R.Loop{Res.Pool{+o, +c, +h}, +s, +fs}:
      %Equal.sym(Res.Pool, R.loop.pool(A, R.loop.retried(~A, Q.take.list(A, fs, i), Res.Pool{o, c, h}, s, i, d)),
        R.loop.pool(A, R.loop.finished(~A, Q.take.list(A, fs, i), Res.Pool{o, c, h}, s, i)),
        loop.retry.pool(~A, Q.take.list(A, fs, i), Res.Pool{o, c, h}, s, i, d)) : MNat.le(Res.reserved(_), Res.capacity(_))
      loop.finish.bound(~A, Q.take.list(A, fs, i), o, c, h, s, i, bound)

def Laws.loop_capacity(A, es, s, bound):
  match es:
    case Nil{}:
      bound
    case Con{+e, rest}:
      +s = s
      Laws.loop_capacity(~A, rest, R.loop.step(~A, e, s), loop.step.bound(~A, e, s, bound))

def loop.claim.cap(~A: Data, +o: Nat, +c: Nat, +h: Nat, +s: R.State<A>, +fs: List<&2, Q.Ticket<A>>, +now: Nat) ->
    {Res.capacity(R.loop.pool(A, R.loop.claim(~A, R.pick(~A, Res.Pool{o, c, h}, s, now), s, fs, now))) == c : Nat}:
  pick_cases(~A, k => {Res.capacity(R.loop.pool(A, R.loop.claim(~A, k, s, fs, now))) == c : Nat}, Res.Pool{o, c, h}, s, now, {==},
    t => split(b => {Res.capacity(R.loop.pool(A, R.loop.claim(~A, R.pick.took(A, Res.reserve.go(b, o, c, h, 1n), t), s, fs, now))) == c : Nat},
      Nat.is_le(Nat.add(h, 1n), c), f => {==}, f => {==}))

def loop.finish.cap(~A: Data, tk: Q.Taken<A>, +o: Nat, +c: Nat, +h: Nat, s: R.State<A>, i: Nat) ->
    {Res.capacity(R.loop.pool(A, R.loop.finished(~A, tk, Res.Pool{o, c, h}, s, i))) == c : Nat}:
  match tk:
    case Q.Taken{fs, None{}}:
      {==}
    case Q.Taken{fs, Some{t}}:
      split(b => {Res.capacity(R.loop.release(Res.release.go(b, o, c, h, o, 1n))) == c : Nat},
        Bool.and(Nat.is_eq(o, o), Nat.is_le(1n, h)), f => {==}, f => {==})

def loop.step.cap(~A: Data, e: R.LoopEvent, s: R.Loop<A>) ->
    {Res.capacity(R.loop.pool(A, R.loop.step(~A, e, s))) == Res.capacity(R.loop.pool(A, s)) : Nat}:
  match e s:
    case R.Claim{+now} R.Loop{Res.Pool{+o, +c, +h}, +s, +fs}:
      loop.claim.cap(~A, o, c, h, s, fs, now)
    case R.Finish{+i} R.Loop{Res.Pool{+o, +c, +h}, s, fs}:
      loop.finish.cap(~A, Q.take.list(A, fs, i), o, c, h, s, i)
    case R.CancelFlight{i} R.Loop{p, s, fs}:
      {==}
    case R.RetrySettle{+i, +d} R.Loop{Res.Pool{+o, +c, +h}, +s, +fs}:
      %Equal.sym(Res.Pool, R.loop.pool(A, R.loop.retried(~A, Q.take.list(A, fs, i), Res.Pool{o, c, h}, s, i, d)),
        R.loop.pool(A, R.loop.finished(~A, Q.take.list(A, fs, i), Res.Pool{o, c, h}, s, i)),
        loop.retry.pool(~A, Q.take.list(A, fs, i), Res.Pool{o, c, h}, s, i, d)) : {Res.capacity(_) == c : Nat}
      loop.finish.cap(~A, Q.take.list(A, fs, i), o, c, h, s, i)

def Laws.loop_capacity_stable(A, es, s):
  match es:
    case Nil{}:
      {==}
    case Con{+e, rest}:
      +s = s
      Equal.trans(Nat, Res.capacity(R.loop.pool(A, R.loop.fold(~A, rest, R.loop.step(~A, e, s)))), Res.capacity(R.loop.pool(A, R.loop.step(~A, e, s))), Res.capacity(R.loop.pool(A, s)),
        Laws.loop_capacity_stable(~A, rest, R.loop.step(~A, e, s)), loop.step.cap(~A, e, s))

def Laws.loop_finish_releases(A, i, o, c, h, s, fs, t, found):
  +o = o
  +c = c
  +h = h
  +s = s
  +fs = fs
  %Equal.sym(Q.Taken<A>, Q.take.list(A, fs, i), Q.Taken{Q.remove.list(A, fs, i), Q.find.list(A, fs, i)}, QL.take_equivalent(A, fs, i)) : {R.loop.pool(A, R.loop.finished(~A, _, Res.Pool{o, c, 1n+h}, s, i)) == Res.Pool{o, c, h} : Res.Pool}
  %Equal.sym(Maybe<&2, Q.Ticket<A>>, Q.find.list(A, fs, i), Some{t}, found) : {R.loop.pool(A, R.loop.finished(~A, Q.Taken{Q.remove.list(A, fs, i), _}, Res.Pool{o, c, 1n+h}, s, i)) == Res.Pool{o, c, h} : Res.Pool}
  %MNat.add_comm(h, 1n) : {R.loop.release(Res.release(Res.Pool{o, c, _}, Res.Grant{o, 1n})) == Res.Pool{o, c, h} : Res.Pool}
  took.release.go(o, c, h)

def loop.take.idle(-A: Data, +fs: List<&2, Q.Ticket<A>>, +i: Nat, er: QL.absent.list(A, fs, i)) ->
    {Q.take.list(A, fs, i) == Q.Taken{fs, None{}} : Q.Taken<A>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      QL.Both{et, erest} = er
      %Equal.sym(Q.Taken<A>, Q.take.list(A, rest, i), Q.Taken{rest, None{}}, loop.take.idle(A, rest, i, erest)) : {Q.take.keep(A, Nat.is_eq(Q.id(A, t), i), t, _) == Q.Taken{Con{t, rest}, None{}} : Q.Taken<A>}
      %Equal.sym(Bool, Nat.is_eq(Q.id(A, t), i), False{}, et) : {Q.take.keep(A, _, t, Q.Taken{rest, None{}}) == Q.Taken{Con{t, rest}, None{}} : Q.Taken<A>}
      {==}

def loop.finish.idle(~A: Data, +i: Nat, +s: R.Loop<A>, er: QL.absent.list(A, R.loop.flights(A, s), i)) ->
    {R.loop.step(~A, R.Finish{i}, s) == s : R.Loop<A>}:
  match s:
    case R.Loop{Res.Pool{o, c, h}, s, fs}:
      %Equal.sym(Q.Taken<A>, Q.take.list(A, fs, i), Q.Taken{fs, None{}}, loop.take.idle(A, fs, i, er)) : {R.loop.finished(~A, _, Res.Pool{o, c, h}, s, i) == R.Loop{Res.Pool{o, c, h}, s, fs} : R.Loop<A>}
      {==}

def loop.finished.absent(~A: Data, tk: Q.Taken<A>, o: Nat, c: Nat, h: Nat, s: R.State<A>, +i: Nat, er: taken.rem_ok(A, tk, i)) ->
    QL.absent.list(A, R.loop.flights(A, R.loop.finished(~A, tk, Res.Pool{o, c, h}, s, i)), i):
  match tk:
    case Q.Taken{fs, None{}}:
      er
    case Q.Taken{fs, Some{t}}:
      er

def Laws.loop_finish_once(A, i, s):
  match s:
    case R.Loop{Res.Pool{+o, +c, +h}, +s, +fs}:
      loop.finish.idle(~A, i, R.loop.finished(~A, Q.take.list(A, fs, i), Res.Pool{o, c, h}, s, i),
        loop.finished.absent(~A, Q.take.list(A, fs, i), o, c, h, s, i, take_absent(A, fs, i)))

def loop.sync(-A: Data, +s: R.Loop<A>) -> Data:
  Laws.flights.cover(A, R.loop.flights(A, s), Q.running(A, R.queue(A, R.loop.state(A, s))))

def loop.claim.sync.pick(~A: Data, k: R.Pick<A>, s: R.State<A>, fs: List<&2, Q.Ticket<A>>, now: Nat) -> Data:
  match k:
    case R.Idle{p}:
      Laws.flights.cover(A, fs, Q.running(A, R.queue(A, s)))
    case R.Picked{p, t, g}:
      Laws.flights.cover(A, Con{t, fs}, Q.running(A, R.queue(A, R.step(~A, s, R.Select{now}))))

def loop.claim.sync.took(~A: Data, r: Res.Reserve, +t: Q.Ticket<A>, +s: R.State<A>, +fs: List<&2, Q.Ticket<A>>, +now: Nat,
    same: Laws.flights.cover(A, fs, Q.running(A, R.queue(A, s))),
    selected: Laws.flights.cover(A, Con{t, fs}, Q.running(A, R.queue(A, R.step(~A, s, R.Select{now}))))) ->
    loop.claim.sync.pick(~A, R.pick.took(A, r, t), s, fs, now):
  match r:
    case Res.Took{p, g}:
      selected
    case Res.Refused{p}:
      same

def loop.selected.sync(~A: Data, +n: Nat, +size: Nat, +t: Q.Ticket<A>, +l: H.Heap<Q.Ticket<A>>, +r: H.Heap<Q.Ticket<A>>, +old: List<&2, Q.Ticket<A>>,
    +ts: R.Tries(), +ds: R.Graves(A), +bs: R.Breakers(), +fs: List<&2, Q.Ticket<A>>, +now: Nat,
    same: Laws.flights.cover(A, fs, old), due: {Nat.is_le(Q.deadline(A, t), now) == True{} : Bool}) ->
    Laws.flights.cover(A, Con{t, fs}, Q.running(A, R.queue(A, R.step(~A, R.State{Q.State{n, H.HNode{size, t, l, r}, old}, ts, ds, bs}, R.Select{now})))):
  %Equal.sym(Bool, Nat.is_le(Q.deadline(A, t), now), True{}, due) :
    Laws.flights.cover(A, Con{t, fs}, Q.running(A, R.queue(A, R.step.selected(A, Q.select.due(~A, _, n, H.HNode{size, t, l, r}, old, t, l, r), ts, ds, bs))))
  Laws.Keep{QL.Both{{==}, same}}

def loop.claim.sync.evidence(~A: Data, +p: Res.Pool, s: R.State<A>, +fs: List<&2, Q.Ticket<A>>, +now: Nat,
    +same: Laws.flights.cover(A, fs, Q.running(A, R.queue(A, s)))) ->
    loop.claim.sync.pick(~A, R.pick(~A, p, s, now), s, fs, now):
  match s:
    case R.State{Q.State{n, H.HLeaf{}, old}, ts, ds, bs}:
      same
    case R.State{Q.State{+n, H.HNode{+size, +t, +l, +r}, +old}, +ts, +ds, +bs}:
      split(b => loop.claim.sync.pick(~A, R.pick.sel(A, Q.select.due(~A, b, n, H.HNode{size, t, l, r}, old, t, l, r), p),
        R.State{Q.State{n, H.HNode{size, t, l, r}, old}, ts, ds, bs}, fs, now), Nat.is_le(Q.deadline(A, t), now),
        due => loop.claim.sync.took(~A, Res.reserve(p, 1n), t, R.State{Q.State{n, H.HNode{size, t, l, r}, old}, ts, ds, bs}, fs, now, same,
          loop.selected.sync(~A, n, size, t, l, r, old, ts, ds, bs, fs, now, same, due)),
        due => same)

def loop.claim.synced(~A: Data, k: R.Pick<A>, s: R.State<A>, fs: List<&2, Q.Ticket<A>>, now: Nat,
    same: loop.claim.sync.pick(~A, k, s, fs, now)) -> loop.sync(A, R.loop.claim(~A, k, s, fs, now)):
  match k:
    case R.Idle{p}:
      same
    case R.Picked{p, t, g}:
      same


def cover.nil(-A: Data, fs: List<&2, Q.Ticket<A>>) -> Laws.flights.cover(A, fs, Nil{}):
  match fs:
    case Nil{}:
      Unit{}
    case Con{t, rest}:
      Unit{}

def cover.skip(-A: Data, t: Q.Ticket<A>, fs: List<&2, Q.Ticket<A>>, rs: List<&2, Q.Ticket<A>>, e: Laws.flights.cover(A, fs, rs)) ->
    Laws.flights.cover(A, Con{t, fs}, rs):
  match rs:
    case Nil{}:
      Unit{}
    case Con{r, rest}:
      Laws.Skip{e}

def cover.right.keep(-A: Data, b: Bool, +t: Q.Ticket<A>, +fs: List<&2, Q.Ticket<A>>, +rs: List<&2, Q.Ticket<A>>, e: Laws.flights.cover(A, fs, rs)) ->
    Laws.flights.cover(A, Con{t, fs}, Q.remove.list.keep(A, b, t, rs)):
  match b:
    case True{}:
      cover.skip(A, t, fs, rs, e)
    case False{}:
      Laws.Keep{QL.Both{{==}, e}}

def cover.right(-A: Data, +fs: List<&2, Q.Ticket<A>>, +rs: List<&2, Q.Ticket<A>>, +i: Nat, e: Laws.flights.cover(A, fs, rs)) ->
    Laws.flights.cover(A, fs, Q.remove.list(A, rs, i)):
  match fs rs:
    case Nil{} Nil{}:
      Unit{}
    case Nil{} Con{r, rest}:
      match e:
    case Con{t, rest} Nil{}:
      Unit{}
    case Con{+t, +fs} Con{+r, +rs}:
      match e:
        case Laws.Skip{tail}:
          cover.skip(A, t, fs, Q.remove.list(A, Con{r, rs}, i), cover.right(A, fs, Con{r, rs}, i, tail))
        case Laws.Keep{QL.Both{eq, tail}}:
          %Equal.sym(Q.Ticket<A>, t, r, eq) : Laws.flights.cover(A, Con{_, fs}, Q.remove.list(A, Con{r, rs}, i))
          cover.right.keep(A, Nat.is_eq(Q.id(A, r), i), r, fs, Q.remove.list(A, rs, i), cover.right(A, fs, rs, i, tail))

def cover.both.skip(-A: Data, b: Bool, t: Q.Ticket<A>, +fs: List<&2, Q.Ticket<A>>, +rs: List<&2, Q.Ticket<A>>, e: Laws.flights.cover(A, fs, rs)) ->
    Laws.flights.cover(A, Q.remove.list.keep(A, b, t, fs), rs):
  match b:
    case True{}:
      e
    case False{}:
      cover.skip(A, t, fs, rs, e)

def cover.both.keep(-A: Data, b: Bool, +t: Q.Ticket<A>, +fs: List<&2, Q.Ticket<A>>, +rs: List<&2, Q.Ticket<A>>, e: Laws.flights.cover(A, fs, rs)) ->
    Laws.flights.cover(A, Q.remove.list.keep(A, b, t, fs), Q.remove.list.keep(A, b, t, rs)):
  match b:
    case True{}:
      e
    case False{}:
      Laws.Keep{QL.Both{{==}, e}}

def cover.both(-A: Data, +fs: List<&2, Q.Ticket<A>>, +rs: List<&2, Q.Ticket<A>>, +i: Nat, e: Laws.flights.cover(A, fs, rs)) ->
    Laws.flights.cover(A, Q.remove.list(A, fs, i), Q.remove.list(A, rs, i)):
  match fs rs:
    case Nil{} Nil{}:
      Unit{}
    case Nil{} Con{r, rest}:
      match e:
    case Con{t, rest} Nil{}:
      cover.nil(A, Q.remove.list(A, Con{t, rest}, i))
    case Con{+t, +fs} Con{+r, +rs}:
      match e:
        case Laws.Skip{tail}:
          cover.both.skip(A, Nat.is_eq(Q.id(A, t), i), t, Q.remove.list(A, fs, i), Q.remove.list(A, Con{r, rs}, i),
            cover.both(A, fs, Con{r, rs}, i, tail))
        case Laws.Keep{QL.Both{eq, tail}}:
          %Equal.sym(Q.Ticket<A>, t, r, eq) : Laws.flights.cover(A, Q.remove.list(A, Con{_, fs}, i), Q.remove.list(A, Con{r, rs}, i))
          cover.both.keep(A, Nat.is_eq(Q.id(A, r), i), r, Q.remove.list(A, fs, i), Q.remove.list(A, rs, i), cover.both(A, fs, rs, i, tail))

def loop.take.unchanged(-A: Data, tk: Q.Taken<A>, old: List<&2, Q.Ticket<A>>) -> Data:
  match tk:
    case Q.Taken{fs, None{}}:
      {fs == old : List<&2, Q.Ticket<A>>}
    case Q.Taken{fs, Some{t}}:
      Unit

def loop.take.keep.unchanged(-A: Data, b: Bool, +t: Q.Ticket<A>, +old: List<&2, Q.Ticket<A>>, tk: Q.Taken<A>,
    er: loop.take.unchanged(A, tk, old)) -> loop.take.unchanged(A, Q.take.keep(A, b, t, tk), Con{t, old}):
  match b tk:
    case True{} Q.Taken{fs, m}:
      Unit{}
    case False{} Q.Taken{fs, None{}}:
      %Equal.sym(List<&2, Q.Ticket<A>>, fs, old, er) : {Con{t, _} == Con{t, old} : List<&2, Q.Ticket<A>>}
      {==}
    case False{} Q.Taken{fs, Some{f}}:
      Unit{}

def loop.take.original(-A: Data, +xs: List<&2, Q.Ticket<A>>, +i: Nat) -> loop.take.unchanged(A, Q.take.list(A, xs, i), xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      loop.take.keep.unchanged(A, Nat.is_eq(Q.id(A, t), i), t, rest, Q.take.list(A, rest, i), loop.take.original(A, rest, i))

def taken.rest(-A: Data, tk: Q.Taken<A>) -> List<&2, Q.Ticket<A>>:
  Q.Taken{fs, m} = tk
  fs

def loop.take.none(-A: Data, +fs: List<&2, Q.Ticket<A>>, +original: List<&2, Q.Ticket<A>>, +i: Nat,
    eq: {Q.Taken{fs, None{}} == Q.take.list(A, original, i) : Q.Taken<A>}) ->
    {fs == original : List<&2, Q.Ticket<A>>}:
  %Equal.sym(Q.Taken<A>, Q.Taken{fs, None{}}, Q.take.list(A, original, i), eq) : loop.take.unchanged(A, _, original)
  loop.take.original(A, original, i)

def loop.finish.synced(~A: Data, tk: Q.Taken<A>, p: Res.Pool, +n: Nat, +heap: H.Heap<Q.Ticket<A>>, +old: List<&2, Q.Ticket<A>>,
    +ts: R.Tries(), +ds: R.Graves(A), +bs: R.Breakers(), +i: Nat, +original: List<&2, Q.Ticket<A>>,
    same: Laws.flights.cover(A, original, old), +eq: {tk == Q.take.list(A, original, i) : Q.Taken<A>}) ->
    loop.sync(A, R.loop.finished(~A, tk, p, R.State{Q.State{n, heap, old}, ts, ds, bs}, i)):
  match tk p:
    case Q.Taken{+fs, None{}} Res.Pool{o, c, h}:
      %Equal.sym(List<&2, Q.Ticket<A>>, fs, original, loop.take.none(A, fs, original, i, eq)) : Laws.flights.cover(A, _, old)
      same
    case Q.Taken{+fs, Some{+t}} Res.Pool{o, c, h}:
      %Equal.sym(Q.Taken<A>, Q.take.list(A, old, i), Q.Taken{Q.remove.list(A, old, i), Q.find.list(A, old, i)}, QL.take_equivalent(A, old, i)) :
        Laws.flights.cover(A, fs, Q.running(A, R.queue(A, R.step.completed(A, Q.complete.taken(A, _, n, heap), R.tries.drop(ts, i), ds, bs))))
      %Equal.sym(Q.Taken<A>, Q.Taken{fs, Some{t}}, Q.take.list(A, original, i), eq) : Laws.flights.cover(A, taken.rest(A, _), Q.remove.list(A, old, i))
      %Equal.sym(Q.Taken<A>, Q.take.list(A, original, i), Q.Taken{Q.remove.list(A, original, i), Q.find.list(A, original, i)}, QL.take_equivalent(A, original, i)) :
        Laws.flights.cover(A, taken.rest(A, _), Q.remove.list(A, old, i))
      cover.both(A, original, old, i, same)

def loop.retry.running(~A: Data, r: Q.State<A> & Maybe<&2, Q.Ticket<A>>, d: Nat) ->
    {Q.running(A, QL.requeue.state(A, Q.requeue.completed(~A, r, d))) == Q.running(A, QL.state(A, r)) : List<&2, Q.Ticket<A>>}:
  match r:
    case (Q.State{n, h, rs}, None{}):
      {==}
    case (Q.State{n, h, rs}, Some{Q.Ticket{i, old, x}}):
      {==}

def loop.requeued.running(-A: Data, r: Q.State<A> & Bool, +ts: R.Tries(), +ds: R.Graves(A), +bs: R.Breakers()) ->
    {Q.running(A, R.queue(A, R.step.requeued(A, r, ts, ds, bs))) == Q.running(A, QL.requeue.state(A, r)) : List<&2, Q.Ticket<A>>}:
  match r:
    case (q, b):
      {==}

def loop.completed.running(-A: Data, r: Q.State<A> & Maybe<&2, Q.Ticket<A>>, +ts: R.Tries(), +ds: R.Graves(A), +bs: R.Breakers()) ->
    {Q.running(A, R.queue(A, R.step.completed(A, r, ts, ds, bs))) == Q.running(A, QL.state(A, r)) : List<&2, Q.Ticket<A>>}:
  match r:
    case (q, t):
      {==}

def loop.retry.sync(~A: Data, tk: Q.Taken<A>, +p: Res.Pool, +s: R.State<A>, +i: Nat, +d: Nat,
    same: loop.sync(A, R.loop.finished(~A, tk, p, s, i))) ->
    loop.sync(A, R.loop.retried(~A, tk, p, s, i, d)):
  match tk p s:
    case Q.Taken{fs, None{}} Res.Pool{o, c, h} R.State{q, ts, ds, bs}:
      same
    case Q.Taken{+fs, Some{t}} Res.Pool{o, c, h} R.State{Q.State{+n, +heap, +rs}, +ts, +ds, +bs}:
      +q = {Q.State{n, heap, rs} : Q.State<A>}
      %Equal.sym(List<&2, Q.Ticket<A>>,
        Q.running(A, R.queue(A, R.step(~A, R.State{q, ts, ds, bs}, R.Requeue{i, d}))),
        Q.running(A, QL.requeue.state(A, Q.requeue(~A, i, d, q))),
        loop.requeued.running(A, Q.requeue(~A, i, d, q), R.tries.bump(ts, i), ds, bs)) : Laws.flights.cover(A, fs, _)
      %Equal.sym(List<&2, Q.Ticket<A>>,
        Q.running(A, QL.requeue.state(A, Q.requeue(~A, i, d, q))),
        Q.running(A, QL.state(A, Q.complete(A, i, q))),
        loop.retry.running(~A, Q.complete(A, i, q), d)) : Laws.flights.cover(A, fs, _)
      %loop.completed.running(A, Q.complete(A, i, q), R.tries.drop(ts, i), ds, bs) : Laws.flights.cover(A, fs, _)
      same

def loop.step.sync(~A: Data, +e: R.LoopEvent, s: R.Loop<A>, same: loop.sync(A, s)) -> loop.sync(A, R.loop.step(~A, e, s)):
  match e s:
    case R.Claim{+now} R.Loop{+p, R.State{Q.State{+n, +heap, +old}, +ts, +ds, +bs}, +fs}:
      loop.claim.synced(~A, R.pick(~A, p, R.State{Q.State{n, heap, old}, ts, ds, bs}, now), R.State{Q.State{n, heap, old}, ts, ds, bs}, fs, now,
        loop.claim.sync.evidence(~A, p, R.State{Q.State{n, heap, old}, ts, ds, bs}, fs, now, same))
    case R.Finish{+i} R.Loop{+p, R.State{Q.State{+n, +heap, +old}, +ts, +ds, +bs}, +fs}:
      loop.finish.synced(~A, Q.take.list(A, fs, i), p, n, heap, old, ts, ds, bs, i, fs, same, {==})
    case R.CancelFlight{+i} R.Loop{p, R.State{Q.State{n, heap, +old}, ts, ds, bs}, +fs}:
      cover.right(A, fs, old, i, same)
    case R.RetrySettle{+i, +d} R.Loop{+p, R.State{Q.State{+n, +heap, +old}, +ts, +ds, +bs}, +fs}:
      loop.retry.sync(~A, Q.take.list(A, fs, i), p, R.State{Q.State{n, heap, old}, ts, ds, bs}, i, d,
        loop.finish.synced(~A, Q.take.list(A, fs, i), p, n, heap, old, ts, ds, bs, i, fs, same, {==}))

def Laws.loop_flights(A, es, s, same):
  match es:
    case Nil{}:
      same
    case Con{+e, rest}:
      +s = s
      Laws.loop_flights(~A, rest, R.loop.step(~A, e, s), loop.step.sync(~A, e, s, same))

def Laws.loop_cancel_finish_releases(A, i, o, c, h, s, fs, t, found):
  Laws.loop_finish_releases(~A, i, o, c, h, R.step(~A, s, R.Cancel{i}), fs, t, found)


def Laws.loop_retry_settles(A, i, d, o, c, h, s, fs, t, found):
  +d = d
  +c = c
  +h = h
  +s = s
  %Equal.sym(Q.Taken<A>, Q.take.list(A, fs, i), Q.Taken{Q.remove.list(A, fs, i), Q.find.list(A, fs, i)}, QL.take_equivalent(A, fs, i)) :
    {R.loop.retried(~A, _, Res.Pool{o, c, h}, s, i, d) == R.Loop{R.loop.release(Res.release(Res.Pool{o, c, h}, Res.Grant{o, 1n})), R.step(~A, s, R.Requeue{i, d}), Q.remove.list(A, fs, i)} : R.Loop<A>}
  %Equal.sym(Maybe<&2, Q.Ticket<A>>, Q.find.list(A, fs, i), Some{t}, found) :
    {R.loop.retried(~A, Q.Taken{Q.remove.list(A, fs, i), _}, Res.Pool{o, c, h}, s, i, d) == R.Loop{R.loop.release(Res.release(Res.Pool{o, c, h}, Res.Grant{o, 1n})), R.step(~A, s, R.Requeue{i, d}), Q.remove.list(A, fs, i)} : R.Loop<A>}
  {==}

def Laws.loop_retry_pending(A, i, d, old, x, n, heap, rs, ts, ds, bs, o, c, h, fs, t, found):
  +old = old
  +ts = ts
  +ds = ds
  +bs = bs
  +o = o
  +c = c
  +h = h
  +fs = fs
  %Equal.sym(R.Loop<A>,
    R.loop.step(~A, R.RetrySettle{i, d}, R.Loop{Res.Pool{o, c, h}, R.State{Q.State{n, heap, Q.Ticket{i, old, x} <> rs}, ts, ds, bs}, fs}),
    R.Loop{R.loop.release(Res.release(Res.Pool{o, c, h}, Res.Grant{o, 1n})),
      R.step(~A, R.State{Q.State{n, heap, Q.Ticket{i, old, x} <> rs}, ts, ds, bs}, R.Requeue{i, d}), Q.remove.list(A, fs, i)},
    Laws.loop_retry_settles(~A, i, d, o, c, h, R.State{Q.State{n, heap, Q.Ticket{i, old, x} <> rs}, ts, ds, bs}, fs, t, found)) :
    {R.queue(A, R.loop.state(A, _)) == Q.State{n, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), Q.Ticket{i, d, x}, heap), Q.remove.list(A, Q.Ticket{i, old, x} <> rs, i)} : Q.State<A>}
  %Equal.sym(Q.State<A> & Bool, Q.requeue(~A, i, d, Q.State{n, heap, Q.Ticket{i, old, x} <> rs}),
    (Q.State{n, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), Q.Ticket{i, d, x}, heap), Q.remove.list(A, Q.Ticket{i, old, x} <> rs, i)}, True{}),
    QL.requeue_token(~A, i, d, old, x, n, heap, rs)) :
    {R.queue(A, R.step.requeued(A, _, R.tries.bump(ts, i), ds, bs)) == Q.State{n, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), Q.Ticket{i, d, x}, heap), Q.remove.list(A, Q.Ticket{i, old, x} <> rs, i)} : Q.State<A>}
  {==}

def Laws.loop_retry_releases(A, i, d, o, c, h, s, fs, t, found):
  +o = o
  +c = c
  +h = h
  +s = s
  +fs = fs
  %Equal.sym(Res.Pool,
    R.loop.pool(A, R.loop.step(~A, R.RetrySettle{i, d}, R.Loop{Res.Pool{o, c, 1n+h}, s, fs})),
    R.loop.pool(A, R.loop.step(~A, R.Finish{i}, R.Loop{Res.Pool{o, c, 1n+h}, s, fs})),
    loop.retry.pool(~A, Q.take.list(A, fs, i), Res.Pool{o, c, 1n+h}, s, i, d)) : {_ == Res.Pool{o, c, h} : Res.Pool}
  Laws.loop_finish_releases(~A, i, o, c, h, s, fs, t, found)

def loop.retried.absent(~A: Data, tk: Q.Taken<A>, o: Nat, c: Nat, h: Nat, s: R.State<A>, +i: Nat, d: Nat, er: taken.rem_ok(A, tk, i)) ->
    QL.absent.list(A, R.loop.flights(A, R.loop.retried(~A, tk, Res.Pool{o, c, h}, s, i, d)), i):
  match tk:
    case Q.Taken{fs, None{}}:
      er
    case Q.Taken{fs, Some{t}}:
      er

def Laws.loop_retry_absent(A, i, d, s):
  match s:
    case R.Loop{Res.Pool{+o, +c, +h}, +s, +fs}:
      loop.retried.absent(~A, Q.take.list(A, fs, i), o, c, h, s, i, d, take_absent(A, fs, i))

def loop.retry.idle(~A: Data, +i: Nat, d: Nat, +s: R.Loop<A>, er: QL.absent.list(A, R.loop.flights(A, s), i)) ->
    {R.loop.step(~A, R.RetrySettle{i, d}, s) == s : R.Loop<A>}:
  match s:
    case R.Loop{Res.Pool{o, c, h}, s, fs}:
      %Equal.sym(Q.Taken<A>, Q.take.list(A, fs, i), Q.Taken{fs, None{}}, loop.take.idle(A, fs, i, er)) :
        {R.loop.retried(~A, _, Res.Pool{o, c, h}, s, i, d) == R.Loop{Res.Pool{o, c, h}, s, fs} : R.Loop<A>}
      {==}

def Laws.loop_retry_once(A, i, d, next, s):
  +d = d
  loop.retry.idle(~A, i, next, R.loop.step(~A, R.RetrySettle{i, d}, s), Laws.loop_retry_absent(~A, i, d, s))

def Laws.loop_retry_finish_once(A, i, d, s):
  +d = d
  loop.finish.idle(~A, i, R.loop.step(~A, R.RetrySettle{i, d}, s), Laws.loop_retry_absent(~A, i, d, s))

def Laws.loop_finish_retry_once(A, i, d, s):
  match s:
    case R.Loop{Res.Pool{+o, +c, +h}, +s, +fs}:
      loop.retry.idle(~A, i, d, R.loop.finished(~A, Q.take.list(A, fs, i), Res.Pool{o, c, h}, s, i),
        loop.finished.absent(~A, Q.take.list(A, fs, i), o, c, h, s, i, take_absent(A, fs, i)))

def loop.requeue.absent(~A: Data, +q: Q.State<A>, +i: Nat, +d: Nat, er: QL.absent.list(A, Q.running(A, q), i)) ->
    {Q.requeue(~A, i, d, q) == (q, False{}) : Q.State<A> & Bool}:
  match q:
    case Q.State{+n, +h, +rs}:
      %Equal.sym(Q.Taken<A>, Q.take.list(A, rs, i), Q.Taken{rs, None{}}, loop.take.idle(A, rs, i, er)) :
        {Q.requeue.completed(~A, Q.complete.taken(A, _, n, h), d) == (Q.State{n, h, rs}, False{}) : Q.State<A> & Bool}
      {==}

def loop.retry.cancelled(~A: Data, tk: Q.Taken<A>, p: Res.Pool, +s: R.State<A>, +i: Nat, +d: Nat) ->
    {R.queue(A, R.loop.state(A, R.loop.retried(~A, tk, p, R.step(~A, s, R.Cancel{i}), i, d))) ==
     R.queue(A, R.step(~A, s, R.Cancel{i})) : Q.State<A>}:
  match tk p s:
    case Q.Taken{fs, None{}} Res.Pool{o, c, h} R.State{Q.State{n, heap, rs}, ts, ds, bs}:
      {==}
    case Q.Taken{fs, Some{t}} Res.Pool{o, c, h} R.State{Q.State{+n, +heap, +rs}, +ts, +ds, +bs}:
      +q = {Q.State{n, heap, rs} : Q.State<A>}
      %Equal.sym(Q.State<A> & Bool, Q.requeue(~A, i, d, Q.cancel(~A, i, q)), (Q.cancel(~A, i, q), False{}),
        loop.requeue.absent(~A, Q.cancel(~A, i, q), i, d, QL.cancel_running_absent(~A, i, q))) :
        {R.queue(A, R.step.requeued(A, _, R.tries.bump(R.tries.drop(ts, i), i), R.dead.drop(~A, ds, i), bs)) == Q.cancel(~A, i, q) : Q.State<A>}
      {==}

def Laws.loop_cancel_retry_queue(A, i, d, s):
  match s:
    case R.Loop{p, +s, fs}:
      loop.retry.cancelled(~A, Q.take.list(A, fs, i), p, s, i, d)

# ---- decoded breaker tries


def read.next(-T: Data, -U: Data, -P: Maybe<&1, R.Rd & U> -> Data, none: P(None{}),
    m: Maybe<&1, R.Rd & T>, -f: T -> R.Dec(U), good: @x: T -> @r: R.Rd -> P(f(x)(r))) ->
    P(R.Dec.next(T, U, m, f)):
  match m:
    case None{}:
      none
    case Some{(r, x)}:
      good(x)(r)

def decoded.breakers(bs: R.Breakers()) -> Data:
  {Laws.breaker.wf(bs) == True{} : Bool}

def decoded.state(-A: Data, s: R.State<A>) -> Data:
  +Sigma<decoded.breakers(R.breakers(A, s)), _ => {Laws.dead.wf(~A, R.dead(A, s)) == True{} : Bool}>

def decoded.rec(-A: Data, r: R.Rec<A>) -> Data:
  match r:
    case R.Snap{s}:
      decoded.state(A, s)
    case R.Do{op}:
      Unit


def read.compose(-T: Data, -U: Data, -V: Data, -P: Maybe<&1, R.Rd & V> -> Data, none: P(None{}),
    m: Maybe<&1, R.Rd & T>, -f: T -> R.Dec(U), -g: U -> R.Dec(V),
    good: @x: T -> @r: R.Rd -> P(R.Dec.next(U, V, f(x)(r), g))) ->
    P(R.Dec.next(U, V, R.Dec.next(T, U, m, f), g)):
  match m:
    case None{}:
      none
    case Some{(r, x)}:
      good(x)(r)

def read.brks(-T: Data, -P: Maybe<&1, R.Rd & T> -> Data, +none: P(None{}),
    +fuel: Nat, more: Bool, +acc: R.Breakers(), wf: decoded.breakers(acc), -end: R.Breakers() -> R.Dec(T),
    good: @bs: R.Breakers() -> decoded.breakers(bs) -> @r: R.Rd -> P(end(bs)(r)), r: R.Rd) ->
    P(R.Dec.next(R.Breakers(), T, R.rd.brks(fuel, more, acc)(r), end)):
  match fuel more:
    case 0n b:
      none
    case 1n+f False{}:
      good(acc)(wf)(r)
    case 1n+f True{}:
      read.compose(String, R.Breakers(), T, P, none, R.rd.key()(r),
        k => R.Dec.bind(Retry.State, R.Breakers(), R.rd.brk(f), b =>
          R.Dec.bind(Bool, R.Breakers(), R.rd.flag(), m =>
            R.rd.brks(f, m, M.HMap.put(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, acc, k, b)))), end,
        +k => r => read.compose(Retry.State, R.Breakers(), T, P, none, R.rd.brk(f)(r),
          b => R.Dec.bind(Bool, R.Breakers(), R.rd.flag(), m =>
            R.rd.brks(f, m, M.HMap.put(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, acc, k, b))), end,
          +b => r => read.compose(Bool, R.Breakers(), T, P, none, R.rd.flag()(r),
            m => R.rd.brks(f, m, M.HMap.put(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, acc, k, b)), end,
            m => r => read.brks(T, P, none, f, m, M.HMap.put(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, acc, k, b),
              CL.hmap_put_wf(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, ~breaker.refl, ~breaker.sound, acc, wf, k, b), end, good, r))))


def read.wf.if(~A: Data, ok: Bool, +ds: R.Graves(A),
    valid: {R.rd.valid(~A, ds) == ok : Bool},
    -T: Data, -P: Maybe<&1, R.Rd & T> -> Data, none: P(None{}),
    -end: R.Graves(A) -> R.Dec(T),
    good: @xs: R.Graves(A) -> {Laws.dead.wf(~A, xs) == True{} : Bool} ->
      @r: R.Rd -> P(end(xs)(r)), r: R.Rd) ->
    P(R.Dec.next(R.Graves(A), T, R.rd.wf(A, ok, ds)(r), end)):
  match ok:
    case True{}:
      good(ds)(decoded.wf(~A, ds, valid))(r)
    case False{}:
      none

def read.wf(~A: Data, +ds: R.Graves(A),
    -T: Data, -P: Maybe<&1, R.Rd & T> -> Data, none: P(None{}),
    -end: R.Graves(A) -> R.Dec(T),
    good: @xs: R.Graves(A) -> {Laws.dead.wf(~A, xs) == True{} : Bool} ->
      @r: R.Rd -> P(end(xs)(r)), r: R.Rd) ->
    P(R.Dec.next(R.Graves(A), T, R.rd.wf(A, R.rd.valid(~A, ds), ds)(r), end)):
  read.wf.if(~A, R.rd.valid(~A, ds), ds, {==}, T, P, none, end, good, r)

def read.state(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    -P: Maybe<&1, R.Rd & R.State<A>> -> Data, +none: P(None{}),
    some: @s: R.State<A> -> decoded.state(A, s) -> @r: R.Rd -> P(Some{(r, s)}), +fuel: Nat, r: R.Rd) ->
    P(R.rd.state(~A, ~pdec, fuel)(r)):
  read.next(Nat, R.State<A>, P, none, R.rd.u64()(r),
    n => (do R.Dec<R.State<A>>:
      +hf : Bool <- R.rd.flag()
      +h : H.Heap<Q.Ticket<A>> <- R.rd.heap(~A, ~pdec, fuel, hf)
      +rf : Bool <- R.rd.flag()
      +run : List<&2, Q.Ticket<A>> <- R.rd.run(~A, ~pdec, fuel, rf)
      +tf : Bool <- R.rd.flag()
      +ts : O.OMap<Nat, R.Try> <- R.rd.tries(fuel, tf)
      +dk : U32 <- R.rd.u32()
      +dt : R.Graves(A) <- R.rd.graves(~A, ~pdec, fuel, U32.is_eq(dk, 0), U32.is_eq(dk, 1), U32.is_eq(dk, 2))
      +ds : R.Graves(A) <- R.rd.wf(A, R.rd.valid(~A, dt), dt)
      +bf : Bool <- R.rd.flag()
      bs : R.Breakers() <- R.rd.brks(fuel, bf, M.HMap.new(String, Retry.State))
      return R.State{Q.State{n, h, run}, ts, ds, bs}),
    +n => r => read.next(Bool, R.State<A>, P, none, R.rd.flag()(r),
      hf => (do R.Dec<R.State<A>>:
        +h : H.Heap<Q.Ticket<A>> <- R.rd.heap(~A, ~pdec, fuel, hf)
        +rf : Bool <- R.rd.flag()
        +run : List<&2, Q.Ticket<A>> <- R.rd.run(~A, ~pdec, fuel, rf)
        +tf : Bool <- R.rd.flag()
        +ts : O.OMap<Nat, R.Try> <- R.rd.tries(fuel, tf)
        +dk : U32 <- R.rd.u32()
        +dt : R.Graves(A) <- R.rd.graves(~A, ~pdec, fuel, U32.is_eq(dk, 0), U32.is_eq(dk, 1), U32.is_eq(dk, 2))
        +ds : R.Graves(A) <- R.rd.wf(A, R.rd.valid(~A, dt), dt)
        +bf : Bool <- R.rd.flag()
        bs : R.Breakers() <- R.rd.brks(fuel, bf, M.HMap.new(String, Retry.State))
        return R.State{Q.State{n, h, run}, ts, ds, bs}),
      +hf => r => read.next(H.Heap<Q.Ticket<A>>, R.State<A>, P, none, R.rd.heap(~A, ~pdec, fuel, hf)(r),
        h => (do R.Dec<R.State<A>>:
          +rf : Bool <- R.rd.flag()
          +run : List<&2, Q.Ticket<A>> <- R.rd.run(~A, ~pdec, fuel, rf)
          +tf : Bool <- R.rd.flag()
          +ts : O.OMap<Nat, R.Try> <- R.rd.tries(fuel, tf)
          +dk : U32 <- R.rd.u32()
          +dt : R.Graves(A) <- R.rd.graves(~A, ~pdec, fuel, U32.is_eq(dk, 0), U32.is_eq(dk, 1), U32.is_eq(dk, 2))
          +ds : R.Graves(A) <- R.rd.wf(A, R.rd.valid(~A, dt), dt)
          +bf : Bool <- R.rd.flag()
          bs : R.Breakers() <- R.rd.brks(fuel, bf, M.HMap.new(String, Retry.State))
          return R.State{Q.State{n, h, run}, ts, ds, bs}),
        +h => r => read.next(Bool, R.State<A>, P, none, R.rd.flag()(r),
          rf => (do R.Dec<R.State<A>>:
            +run : List<&2, Q.Ticket<A>> <- R.rd.run(~A, ~pdec, fuel, rf)
            +tf : Bool <- R.rd.flag()
            +ts : O.OMap<Nat, R.Try> <- R.rd.tries(fuel, tf)
            +dk : U32 <- R.rd.u32()
            +dt : R.Graves(A) <- R.rd.graves(~A, ~pdec, fuel, U32.is_eq(dk, 0), U32.is_eq(dk, 1), U32.is_eq(dk, 2))
            +ds : R.Graves(A) <- R.rd.wf(A, R.rd.valid(~A, dt), dt)
            +bf : Bool <- R.rd.flag()
            bs : R.Breakers() <- R.rd.brks(fuel, bf, M.HMap.new(String, Retry.State))
            return R.State{Q.State{n, h, run}, ts, ds, bs}),
          +rf => r => read.next(List<&2, Q.Ticket<A>>, R.State<A>, P, none, R.rd.run(~A, ~pdec, fuel, rf)(r),
            run => (do R.Dec<R.State<A>>:
              +tf : Bool <- R.rd.flag()
              +ts : O.OMap<Nat, R.Try> <- R.rd.tries(fuel, tf)
              +dk : U32 <- R.rd.u32()
              +dt : R.Graves(A) <- R.rd.graves(~A, ~pdec, fuel, U32.is_eq(dk, 0), U32.is_eq(dk, 1), U32.is_eq(dk, 2))
              +ds : R.Graves(A) <- R.rd.wf(A, R.rd.valid(~A, dt), dt)
              +bf : Bool <- R.rd.flag()
              bs : R.Breakers() <- R.rd.brks(fuel, bf, M.HMap.new(String, Retry.State))
              return R.State{Q.State{n, h, run}, ts, ds, bs}),
            +run => r => read.next(Bool, R.State<A>, P, none, R.rd.flag()(r),
              tf => (do R.Dec<R.State<A>>:
                +ts : O.OMap<Nat, R.Try> <- R.rd.tries(fuel, tf)
                +dk : U32 <- R.rd.u32()
                +dt : R.Graves(A) <- R.rd.graves(~A, ~pdec, fuel, U32.is_eq(dk, 0), U32.is_eq(dk, 1), U32.is_eq(dk, 2))
                +ds : R.Graves(A) <- R.rd.wf(A, R.rd.valid(~A, dt), dt)
                +bf : Bool <- R.rd.flag()
                bs : R.Breakers() <- R.rd.brks(fuel, bf, M.HMap.new(String, Retry.State))
                return R.State{Q.State{n, h, run}, ts, ds, bs}),
              +tf => r => read.next(O.OMap<Nat, R.Try>, R.State<A>, P, none, R.rd.tries(fuel, tf)(r),
                ts => (do R.Dec<R.State<A>>:
                  +dk : U32 <- R.rd.u32()
                  +dt : R.Graves(A) <- R.rd.graves(~A, ~pdec, fuel, U32.is_eq(dk, 0), U32.is_eq(dk, 1), U32.is_eq(dk, 2))
                  +ds : R.Graves(A) <- R.rd.wf(A, R.rd.valid(~A, dt), dt)
                  +bf : Bool <- R.rd.flag()
                  bs : R.Breakers() <- R.rd.brks(fuel, bf, M.HMap.new(String, Retry.State))
                  return R.State{Q.State{n, h, run}, ts, ds, bs}),
                +ts => r => read.next(U32, R.State<A>, P, none, R.rd.u32()(r),
                  dk => (do R.Dec<R.State<A>>:
                    +dt : R.Graves(A) <- R.rd.graves(~A, ~pdec, fuel, U32.is_eq(dk, 0), U32.is_eq(dk, 1), U32.is_eq(dk, 2))
                    +ds : R.Graves(A) <- R.rd.wf(A, R.rd.valid(~A, dt), dt)
                    +bf : Bool <- R.rd.flag()
                    bs : R.Breakers() <- R.rd.brks(fuel, bf, M.HMap.new(String, Retry.State))
                    return R.State{Q.State{n, h, run}, ts, ds, bs}),
                  +dk => r => read.next(R.Graves(A), R.State<A>, P, none, R.rd.graves(~A, ~pdec, fuel, U32.is_eq(dk, 0), U32.is_eq(dk, 1), U32.is_eq(dk, 2))(r),
                    dt => (do R.Dec<R.State<A>>:
                      +ds : R.Graves(A) <- R.rd.wf(A, R.rd.valid(~A, dt), dt)
                      +bf : Bool <- R.rd.flag()
                      bs : R.Breakers() <- R.rd.brks(fuel, bf, M.HMap.new(String, Retry.State))
                      return R.State{Q.State{n, h, run}, ts, ds, bs}),
                    +dt => r => read.wf(~A, dt, R.State<A>, P, none,
                      ds => (do R.Dec<R.State<A>>:
                        +bf : Bool <- R.rd.flag()
                        bs : R.Breakers() <- R.rd.brks(fuel, bf, M.HMap.new(String, Retry.State))
                        return R.State{Q.State{n, h, run}, ts, ds, bs}),
                      +ds => dwf => r => read.next(Bool, R.State<A>, P, none, R.rd.flag()(r),
                        bf => (do R.Dec<R.State<A>>:
                          bs : R.Breakers() <- R.rd.brks(fuel, bf, M.HMap.new(String, Retry.State))
                          return R.State{Q.State{n, h, run}, ts, ds, bs}),
                        +bf => r => read.brks(R.State<A>, P, none, fuel, bf, M.HMap.new(String, Retry.State), {==},
                          bs => R.Dec.pure(R.State<A>, R.State{Q.State{n, h, run}, ts, ds, bs}),
                          bs => wf => r => some(R.State{Q.State{n, h, run}, ts, ds, bs})((wf, dwf))(r), r)), r))))))))))

def decoded.maybe(-T: Data, P: T -> Data, m: Maybe<&2, T>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{x}:
      P(x)

def read.done.keep(~A: Data, keep: Bool, +s: R.State<A>, wf: decoded.state(A, s)) ->
    decoded.maybe(R.Rec<A>, r => decoded.rec(A, r),
      R.decode.snapped(A, R.rd.queue(A, Bool.pick(Maybe<&2, R.State<A>>, keep, Some{s}, None{})))):
  match keep:
    case True{}:
      split(ok => decoded.maybe(R.Rec<A>, r => decoded.rec(A, r), R.decode.snapped(A, R.rd.queue.keep(A, ok, s))),
        R.queue.valid(A, s), e => wf, e => Unit{})
    case False{}:
      Unit{}

def read.done.some(~A: Data, +len: U32, +s: R.State<A>, wf: decoded.state(A, s), r: R.Rd) ->
    decoded.maybe(R.Rec<A>, x => decoded.rec(A, x),
      R.decode.snapped(A, R.rd.queue(A, R.rd.done(R.State<A>, len, Some{(r, s)})))):
  match r:
    case R.Rd{b, +at}:
      read.done.keep(~A, U32.is_eq(at, len), s, wf)

def decode.snap.valid(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes) ->
    decoded.maybe(R.Rec<A>, r => decoded.rec(A, r), R.decode.snapped(A, R.decode.snap(~A, ~pdec, b))):
  match b:
    case Bytes.Bytes{+len, buf}:
      read.state(~A, ~pdec,
        m => decoded.maybe(R.Rec<A>, r => decoded.rec(A, r), R.decode.snapped(A, R.rd.queue(A, R.rd.done(R.State<A>, len, m)))),
        Unit{}, +s => wf => r => read.done.some(~A, len, s, wf, r),
        U32.to_nat((len / 4 + 1 : U32)), R.Rd{Bytes.Bytes{len, buf}, 4})

def decode.did.valid(~A: Data, m: Maybe<&2, R.Op<A>>) ->
    decoded.maybe(R.Rec<A>, r => decoded.rec(A, r), R.decode.did(A, m)):
  match m:
    case None{}:
      Unit{}
    case Some{op}:
      Unit{}

def decode.rec.if.valid(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, snap: Bool, b: Bytes.Bytes) ->
    decoded.maybe(R.Rec<A>, r => decoded.rec(A, r), R.decode.rec.if(~A, ~pdec, snap, b)):
  match snap:
    case True{}:
      decode.snap.valid(~A, ~pdec, b)
    case False{}:
      decode.did.valid(~A, R.decode(~A, ~pdec, b))

def decode.rec.tag.valid(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, pair: Bytes.Bytes & U32) ->
    decoded.maybe(R.Rec<A>, r => decoded.rec(A, r), R.decode.rec.tag(~A, ~pdec, pair)):
  match pair:
    case (b, +tag):
      decode.rec.if.valid(~A, ~pdec, U32.is_eq(tag, 14), b)

def decode.rec.valid(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes) ->
    decoded.maybe(R.Rec<A>, r => decoded.rec(A, r), R.decode.rec(~A, ~pdec, b)):
  decode.rec.tag.valid(~A, ~pdec, R.get.u32(Bytes.get.u32le(b, 0)))

def snapshot.state.wf(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>,
    e: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>}) ->
    decoded.state(A, s):
  %e : decoded.maybe(R.Rec<A>, r => decoded.rec(A, r), _)
  decode.rec.valid(~A, ~pdec, b)

def decoded.breaker(~A: Data, +s: R.State<A>, wf: decoded.state(A, s)) ->
    {Laws.breaker.wf(R.breakers(A, s)) == True{} : Bool}:
  match wf:
    case (bw, dw):
      bw

def decoded.dead(~A: Data, +s: R.State<A>, wf: decoded.state(A, s)) ->
    {Laws.dead.wf(~A, R.dead(A, s)) == True{} : Bool}:
  match wf:
    case (bw, dw):
      dw

def snapshot.breaker.wf(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>,
    e: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>}) ->
    {Laws.breaker.wf(R.breakers(A, s)) == True{} : Bool}:
  decoded.breaker(~A, s, snapshot.state.wf(~A, ~pdec, b, s, e))

def calm.absent(es: List<&2, M.Entry<String, Retry.State>>, +k: String) ->
    {CL.hmap_absent(~String, ~Retry.State, ~R.brk.eq, R.calm.entries(es), k) ==
     CL.hmap_absent(~String, ~Retry.State, ~R.brk.eq, es, k) : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{M.Entry{+j, b}, +rest}:
      %calm.absent(rest, k) : {Bool.not(R.brk.eq(k, j)) && CL.hmap_absent(~String, ~Retry.State, ~R.brk.eq, R.calm.entries(rest), k) == Bool.not(R.brk.eq(k, j)) && _ : Bool}
      {==}

def calm.distinct(es: List<&2, M.Entry<String, Retry.State>>) ->
    {CL.hmap_distinct(~String, ~Retry.State, ~R.brk.eq, R.calm.entries(es)) ==
     CL.hmap_distinct(~String, ~Retry.State, ~R.brk.eq, es) : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{M.Entry{+j, b}, +rest}:
      %calm.absent(rest, j) : {CL.hmap_absent(~String, ~Retry.State, ~R.brk.eq, R.calm.entries(rest), j) && CL.hmap_distinct(~String, ~Retry.State, ~R.brk.eq, R.calm.entries(rest)) == _ && CL.hmap_distinct(~String, ~Retry.State, ~R.brk.eq, rest) : Bool}
      %calm.distinct(rest) : {CL.hmap_absent(~String, ~Retry.State, ~R.brk.eq, R.calm.entries(rest), j) && CL.hmap_distinct(~String, ~Retry.State, ~R.brk.eq, R.calm.entries(rest)) == CL.hmap_absent(~String, ~Retry.State, ~R.brk.eq, R.calm.entries(rest), j) && _ : Bool}
      {==}

def calm.hashed(es: List<&2, M.Entry<String, Retry.State>>, +h: U32) ->
    {CL.hmap_hashed(~String, ~Retry.State, ~R.brk.hash, R.calm.entries(es), h) ==
     CL.hmap_hashed(~String, ~Retry.State, ~R.brk.hash, es, h) : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{M.Entry{+j, b}, +rest}:
      %calm.hashed(rest, h) : {U32.is_eq(h, R.brk.hash(j)) && CL.hmap_hashed(~String, ~Retry.State, ~R.brk.hash, R.calm.entries(rest), h) == U32.is_eq(h, R.brk.hash(j)) && _ : Bool}
      {==}

def calm.map.wf(+n: Nat, bs: R.Breakers()) ->
    {CL.hmap_wf.go(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, n, R.calm.map(bs)) ==
     CL.hmap_wf.go(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, n, bs) : Bool}:
  match n bs:
    case 0n M.HNil{}:
      {==}
    case 0n M.HLeaf{h, es}:
      calm.distinct(es)
    case 0n M.HBranch{lo, hi}:
      {==}
    case 1n+p M.HNil{}:
      {==}
    case 1n+p M.HLeaf{+h, +es}:
      %calm.hashed(es, h) : {CL.hmap_hashed(~String, ~Retry.State, ~R.brk.hash, R.calm.entries(es), h) && CL.hmap_distinct(~String, ~Retry.State, ~R.brk.eq, R.calm.entries(es)) == _ && CL.hmap_distinct(~String, ~Retry.State, ~R.brk.eq, es) : Bool}
      %calm.distinct(es) : {CL.hmap_hashed(~String, ~Retry.State, ~R.brk.hash, R.calm.entries(es), h) && CL.hmap_distinct(~String, ~Retry.State, ~R.brk.eq, R.calm.entries(es)) == CL.hmap_hashed(~String, ~Retry.State, ~R.brk.hash, R.calm.entries(es), h) && _ : Bool}
      {==}
    case 1n+p M.HBranch{+lo, +hi}:
      %calm.map.wf(p, lo) : {CL.hmap_wf.go(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, p, R.calm.map(lo)) && CL.hmap_wf.go(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, p, R.calm.map(hi)) == _ && CL.hmap_wf.go(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, p, hi) : Bool}
      %calm.map.wf(p, hi) : {CL.hmap_wf.go(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, p, R.calm.map(lo)) && CL.hmap_wf.go(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, p, R.calm.map(hi)) == CL.hmap_wf.go(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, p, R.calm.map(lo)) && _ : Bool}
      {==}

def calm.breaker.wf(~A: Data, +s: R.State<A>, wf: decoded.breakers(R.breakers(A, s))) ->
    {Laws.breaker.wf(R.breakers(A, R.calm(A, s))) == True{} : Bool}:
  match s:
    case R.State{q, ts, ds, +bs}:
      %Equal.sym(Bool, Laws.breaker.wf(R.calm.map(bs)), Laws.breaker.wf(bs), calm.map.wf(32n, bs)) :
        { _ == True{} : Bool}
      wf


def snapshot.recovered.breaker.wf(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>,
    e: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>}) ->
    {Laws.breaker.wf(R.breakers(A, R.calm(A, s))) == True{} : Bool}:
  calm.breaker.wf(~A, s, snapshot.breaker.wf(~A, ~pdec, b, s, e))

def snapshot.dead.wf(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>,
    e: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>}) ->
    {Laws.dead.wf(~A, R.dead(A, s)) == True{} : Bool}:
  decoded.dead(~A, s, snapshot.state.wf(~A, ~pdec, b, s, e))

def calm.dead(~A: Data, s: R.State<A>) ->
    {R.dead(A, R.calm(A, s)) == R.dead(A, s) : R.Graves(A)}:
  match s:
    case R.State{q, ts, ds, bs}:
      {==}

def calm.dead.wf(~A: Data, +s: R.State<A>, wf: {Laws.dead.wf(~A, R.dead(A, s)) == True{} : Bool}) ->
    {Laws.dead.wf(~A, R.dead(A, R.calm(A, s))) == True{} : Bool}:
  %Equal.sym(R.Graves(A), R.dead(A, R.calm(A, s)), R.dead(A, s), calm.dead(~A, s)) :
    {Laws.dead.wf(~A, _) == True{} : Bool}
  wf

def snapshot.recovered.dead.wf(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>,
    e: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>}) ->
    {Laws.dead.wf(~A, R.dead(A, R.calm(A, s))) == True{} : Bool}:
  calm.dead.wf(~A, s, snapshot.dead.wf(~A, ~pdec, b, s, e))

def load.rec.wf(~A: Data, m: Maybe<&2, R.Rec<A>>, +s: R.State<A>,
    valid: decoded.maybe(R.Rec<A>, r => decoded.rec(A, r), m), wf: decoded.state(A, s)) ->
    decoded.maybe(R.State<A>, t => decoded.state(A, t), R.load.rec(~A, m, s)):
  match m:
    case None{}:
      Unit{}
    case Some{R.Snap{t}}:
      valid
    case Some{R.Do{+op}}:
      (bw, dw) = wf
      (breaker.step.wf(~A, s, op, bw), step_wf(~A, s, op, dw))

def load.wf(~A: Data, +m: Maybe<&2, R.Rec<A>>, acc: Maybe<&2, R.State<A>>,
    valid: decoded.maybe(R.Rec<A>, r => decoded.rec(A, r), m),
    wf: decoded.maybe(R.State<A>, s => decoded.state(A, s), acc)) ->
    decoded.maybe(R.State<A>, s => decoded.state(A, s),
      R.load(~A, ~Maybe<&2, R.Rec<A>>, ~(x => x), acc, m)):
  match acc:
    case None{}:
      Unit{}
    case Some{s}:
      load.rec.wf(~A, m, s, valid, wf)

def decode.done.with(~A: Data, -P: Maybe<&2, R.Rec<A>> -> Data, +none: P(None{}),
    some: @x: R.Rec<A> -> decoded.rec(A, x) -> P(Some{x}),
    +len: U32, +s: R.State<A>, wf: decoded.state(A, s), r: R.Rd) ->
    P(R.decode.snapped(A, R.rd.queue(A, R.rd.done(R.State<A>, len, Some{(r, s)})))):
  match r:
    case R.Rd{b, +at}:
      split(keep => P(R.decode.snapped(A, R.rd.queue(A, Bool.pick(Maybe<&2, R.State<A>>, keep, Some{s}, None{})))),
        U32.is_eq(at, len),
        e => split(ok => P(R.decode.snapped(A, R.rd.queue.keep(A, ok, s))),
          R.queue.valid(A, s), e => some(R.Snap{s})(wf), e => none),
        e => none)

def decode.snap.with(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    -P: Maybe<&2, R.Rec<A>> -> Data, +none: P(None{}),
    some: @x: R.Rec<A> -> decoded.rec(A, x) -> P(Some{x}),
    b: Bytes.Bytes) -> P(R.decode.snapped(A, R.decode.snap(~A, ~pdec, b))):
  match b:
    case Bytes.Bytes{+len, buf}:
      read.state(~A, ~pdec, m => P(R.decode.snapped(A, R.rd.queue(A, R.rd.done(R.State<A>, len, m)))),
        none, +s => wf => r => decode.done.with(~A, P, none, some, len, s, wf, r),
        U32.to_nat((len / 4 + 1 : U32)), R.Rd{Bytes.Bytes{len, buf}, 4})

def decode.did.with(~A: Data, -P: Maybe<&2, R.Rec<A>> -> Data, none: P(None{}),
    some: @x: R.Rec<A> -> decoded.rec(A, x) -> P(Some{x}),
    m: Maybe<&2, R.Op<A>>) -> P(R.decode.did(A, m)):
  match m:
    case None{}:
      none
    case Some{+op}:
      some(R.Do{op})(Unit{})

def decode.if.with(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    -P: Maybe<&2, R.Rec<A>> -> Data, +none: P(None{}),
    some: @x: R.Rec<A> -> decoded.rec(A, x) -> P(Some{x}),
    snap: Bool, b: Bytes.Bytes) -> P(R.decode.rec.if(~A, ~pdec, snap, b)):
  match snap:
    case True{}:
      decode.snap.with(~A, ~pdec, P, none, some, b)
    case False{}:
      decode.did.with(~A, P, none, some, R.decode(~A, ~pdec, b))

def decode.tag.with(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    -P: Maybe<&2, R.Rec<A>> -> Data, +none: P(None{}),
    some: @x: R.Rec<A> -> decoded.rec(A, x) -> P(Some{x}),
    pair: Bytes.Bytes & U32) -> P(R.decode.rec.tag(~A, ~pdec, pair)):
  match pair:
    case (b, +tag):
      decode.if.with(~A, ~pdec, P, none, some, U32.is_eq(tag, 14), b)

def replay.step.wf(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    +acc: Maybe<&2, R.State<A>>, b: Bytes.Bytes,
    +wf: decoded.maybe(R.State<A>, s => decoded.state(A, s), acc)) ->
    decoded.maybe(R.State<A>, s => decoded.state(A, s), R.replay.step(~A, ~pdec, acc, b)):
  match acc:
    case None{}:
      Unit{}
    case Some{+s}:
      decode.tag.with(~A, ~pdec,
        m => decoded.maybe(R.State<A>, t => decoded.state(A, t), R.load.rec(~A, m, s)),
        Unit{}, +x => valid => load.rec.wf(~A, Some{x}, s, valid, wf), R.get.u32(Bytes.get.u32le(b, 0)))

def replay.cert(-A: Data, m: Maybe<&2, R.State<A>>) -> Data:
  +Sigma<Maybe<&2, R.State<A>>, n =>
    +Sigma<{m == n : Maybe<&2, R.State<A>>}, _ => decoded.maybe(R.State<A>, s => decoded.state(A, s), n)>>

def replay.cert.make(~A: Data, +m: Maybe<&2, R.Rec<A>>, +s: R.State<A>,
    valid: decoded.maybe(R.Rec<A>, r => decoded.rec(A, r), m), wf: decoded.state(A, s)) ->
    replay.cert(A, R.load.rec(~A, m, s)):
  (R.load.rec(~A, m, s), ({==}, load.rec.wf(~A, m, s, valid, wf)))

def replay.step.cert(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    acc: Maybe<&2, R.State<A>>, b: Bytes.Bytes,
    wf: decoded.maybe(R.State<A>, s => decoded.state(A, s), acc)) ->
    replay.cert(A, R.replay.step(~A, ~pdec, acc, b)):
  match acc:
    case None{}:
      (None{}, ({==}, Unit{}))
    case Some{+s}:
      decode.tag.with(~A, ~pdec, m => replay.cert(A, R.load.rec(~A, m, s)),
        (None{}, ({==}, Unit{})), +x => valid => replay.cert.make(~A, Some{x}, s, valid, wf),
        R.get.u32(Bytes.get.u32le(b, 0)))

def replay.cert.use(~A: Data, -m: Maybe<&2, R.State<A>>, -P: Data, cert: replay.cert(A, m),
    good: @n: Maybe<&2, R.State<A>> -> {m == n : Maybe<&2, R.State<A>>} ->
      decoded.maybe(R.State<A>, s => decoded.state(A, s), n) -> P) -> P:
  match cert:
    case (n, (eq, wf)):
      good(n)(eq)(wf)

def replay.fold(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    records: List<&1, Bytes.Bytes>, acc: Maybe<&2, R.State<A>>) -> Maybe<&2, R.State<A>>:
  match records:
    case Nil{}:
      acc
    case Con{b, rest}:
      replay.fold(~A, ~pdec, rest, R.replay.step(~A, ~pdec, acc, b))

def replay.fold.wf(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    records: List<&1, Bytes.Bytes>, +acc: Maybe<&2, R.State<A>>,
    wf: decoded.maybe(R.State<A>, s => decoded.state(A, s), acc)) ->
    decoded.maybe(R.State<A>, s => decoded.state(A, s), replay.fold(~A, ~pdec, records, acc)):
  match records:
    case Nil{}:
      wf
    case Con{b, rest}:
      replay.cert.use(~A, R.replay.step(~A, ~pdec, acc, b),
        decoded.maybe(R.State<A>, s => decoded.state(A, s), replay.fold(~A, ~pdec, rest, R.replay.step(~A, ~pdec, acc, b))),
        replay.step.cert(~A, ~pdec, acc, b, wf),
        +n => eq => valid => (
          %Equal.sym(Maybe<&2, R.State<A>>, R.replay.step(~A, ~pdec, acc, b), n, eq) :
            decoded.maybe(R.State<A>, s => decoded.state(A, s), replay.fold(~A, ~pdec, rest, _))
          replay.fold.wf(~A, ~pdec, rest, n, valid)))

def replay.fold.none(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, records: List<&1, Bytes.Bytes>) ->
    {replay.fold(~A, ~pdec, records, None{}) == None{} : Maybe<&2, R.State<A>>}:
  match records:
    case Nil{}:
      {==}
    case Con{b, rest}:
      replay.fold.none(~A, ~pdec, rest)

def load.failed(~A: Data, ~X: Type, ~dec: X -> Maybe<&2, R.Rec<A>>,
    acc: Maybe<&2, R.State<A>>, x: X, failed: {dec(x) == None{} : Maybe<&2, R.Rec<A>>}) ->
    {R.load(~A, ~X, ~dec, acc, x) == None{} : Maybe<&2, R.State<A>>}:
  match acc:
    case None{}:
      {==}
    case Some{+s}:
      %Equal.sym(Maybe<&2, R.Rec<A>>, dec(x), None{}, failed) :
        {R.load.rec(~A, _, s) == None{} : Maybe<&2, R.State<A>>}
      {==}

def replay.failed(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    b: Bytes.Bytes, rest: List<&1, Bytes.Bytes>, +acc: Maybe<&2, R.State<A>>,
    failed: {R.decode.rec(~A, ~pdec, b) == None{} : Maybe<&2, R.Rec<A>>}) ->
    {replay.fold(~A, ~pdec, Con{b, rest}, acc) == None{} : Maybe<&2, R.State<A>>}:
  %Equal.sym(Maybe<&2, R.State<A>>, R.replay.step(~A, ~pdec, acc, b), None{},
    load.failed(~A, ~Bytes.Bytes, ~(x => R.decode.rec(~A, ~pdec, x)), acc, b, failed)) :
    {replay.fold(~A, ~pdec, rest, _) == None{} : Maybe<&2, R.State<A>>}
  replay.fold.none(~A, ~pdec, rest)

def replay.accepted.wf(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    records: List<&1, Bytes.Bytes>, +s: R.State<A>, +t: R.State<A>, wf: decoded.state(A, s),
    accepted: {replay.fold(~A, ~pdec, records, Some{s}) == Some{t} : Maybe<&2, R.State<A>>}) ->
    decoded.state(A, t):
  %accepted : decoded.maybe(R.State<A>, x => decoded.state(A, x), _)
  replay.fold.wf(~A, ~pdec, records, Some{s}, wf)

def calm.state.wf(~A: Data, +s: R.State<A>, wf: decoded.state(A, s)) ->
    decoded.state(A, R.calm(A, s)):
  match wf:
    case (bw, dw):
      (calm.breaker.wf(~A, s, bw), calm.dead.wf(~A, s, dw))

def replay.recovered.wf(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    records: List<&1, Bytes.Bytes>, +s: R.State<A>, +t: R.State<A>, wf: decoded.state(A, s),
    accepted: {replay.fold(~A, ~pdec, records, Some{s}) == Some{t} : Maybe<&2, R.State<A>>}) ->
    +Sigma<decoded.state(A, t), _ => decoded.state(A, R.calm(A, t))>:
  +valid = replay.accepted.wf(~A, ~pdec, records, s, t, wf, accepted)
  (valid, calm.state.wf(~A, t, valid))

# ---- flight accounting

def flights.distinct(-A: Data, fs: List<&2, Q.Ticket<A>>) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{+t, +rest}:
      QL.Both<QL.absent.list(A, rest, Q.id(A, t)), flights.distinct(A, rest)>

def taken.count(-A: Data, tk: Q.Taken<A>) -> Nat:
  match tk:
    case Q.Taken{fs, None{}}:
      List.length(&2, Q.Ticket<A>, fs)
    case Q.Taken{fs, Some{t}}:
      1n+List.length(&2, Q.Ticket<A>, fs)

def flights.absent.id(-A: Data, +rest: List<&2, Q.Ticket<A>>, +j: Nat, +i: Nat,
    same: {Nat.is_eq(j, i) == True{} : Bool}, absent: QL.absent.list(A, rest, j)) ->
    QL.absent.list(A, rest, i):
  %MNat.eq_of_is_eq(j, i, same) : QL.absent.list(A, rest, _)
  absent

def taken.count.keep(-A: Data, b: Bool, +t: Q.Ticket<A>, +rest: List<&2, Q.Ticket<A>>, +i: Nat,
    tk: Q.Taken<A>, count: {taken.count(A, tk) == List.length(&2, Q.Ticket<A>, rest) : Nat},
    eq: {tk == Q.take.list(A, rest, i) : Q.Taken<A>},
    absent: QL.absent.list(A, rest, Q.id(A, t)), same: {Nat.is_eq(Q.id(A, t), i) == b : Bool}) ->
    {taken.count(A, Q.take.keep(A, b, t, tk)) == 1n+List.length(&2, Q.Ticket<A>, rest) : Nat}:
  match b:
    case True{}:
      %Equal.sym(Q.Taken<A>, tk, Q.take.list(A, rest, i), eq) :
        {taken.count(A, Q.take.keep(A, True{}, t, _)) == 1n+List.length(&2, Q.Ticket<A>, rest) : Nat}
      %Equal.sym(Q.Taken<A>, Q.take.list(A, rest, i), Q.Taken{rest, None{}},
        loop.take.idle(A, rest, i, flights.absent.id(A, rest, Q.id(A, t), i, same, absent))) :
        {taken.count(A, Q.take.keep(A, True{}, t, _)) == 1n+List.length(&2, Q.Ticket<A>, rest) : Nat}
      {==}
    case False{}:
      match tk:
        case Q.Taken{fs, None{}}:
          Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Q.Ticket<A>, fs), List.length(&2, Q.Ticket<A>, rest), count)
        case Q.Taken{fs, Some{f}}:
          Equal.cong(Nat, Nat, n => 1n+n, 1n+List.length(&2, Q.Ticket<A>, fs), List.length(&2, Q.Ticket<A>, rest), count)

def flights.take.count(-A: Data, +fs: List<&2, Q.Ticket<A>>, +i: Nat, distinct: flights.distinct(A, fs)) ->
    {taken.count(A, Q.take.list(A, fs, i)) == List.length(&2, Q.Ticket<A>, fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      QL.Both{absent, tail} = distinct
      taken.count.keep(A, Nat.is_eq(Q.id(A, t), i), t, rest, i, Q.take.list(A, rest, i),
        flights.take.count(A, rest, i, tail), {==}, absent, {==})

def loop.accounted(-A: Data, +s: R.Loop<A>) -> Data:
  {Res.reserved(R.loop.pool(A, s)) == List.length(&2, Q.Ticket<A>, R.loop.flights(A, s)) : Nat}

def loop.claim.accounted(~A: Data, +o: Nat, +c: Nat, +h: Nat, +s: R.State<A>, +fs: List<&2, Q.Ticket<A>>, +now: Nat,
    +same: {h == List.length(&2, Q.Ticket<A>, fs) : Nat}) ->
    loop.accounted(A, R.loop.claim(~A, R.pick(~A, Res.Pool{o, c, h}, s, now), s, fs, now)):
  pick_cases(~A, k => loop.accounted(A, R.loop.claim(~A, k, s, fs, now)), Res.Pool{o, c, h}, s, now, same,
    t => split(b => loop.accounted(A, R.loop.claim(~A, R.pick.took(A, Res.reserve.go(b, o, c, h, 1n), t), s, fs, now)),
      Nat.is_le(Nat.add(h, 1n), c),
      f => Equal.trans(Nat, Nat.add(h, 1n), 1n+h, 1n+List.length(&2, Q.Ticket<A>, fs),
        MNat.add_comm(h, 1n), Equal.cong(Nat, Nat, n => 1n+n, h, List.length(&2, Q.Ticket<A>, fs), same)),
      f => same))

def loop.release.one(+o: Nat, +c: Nat, +h: Nat) ->
    {R.loop.release(Res.release(Res.Pool{o, c, 1n+h}, Res.Grant{o, 1n})) == Res.Pool{o, c, h} : Res.Pool}:
  %MNat.add_comm(h, 1n) : {R.loop.release(Res.release(Res.Pool{o, c, _}, Res.Grant{o, 1n})) == Res.Pool{o, c, h} : Res.Pool}
  took.release.go(o, c, h)

def loop.finish.accounted(~A: Data, tk: Q.Taken<A>, +o: Nat, +c: Nat, +h: Nat, s: R.State<A>, i: Nat,
    same: {h == taken.count(A, tk) : Nat}) ->
    loop.accounted(A, R.loop.finished(~A, tk, Res.Pool{o, c, h}, s, i)):
  match tk:
    case Q.Taken{fs, None{}}:
      same
    case Q.Taken{+fs, Some{t}}:
      %Equal.sym(Nat, h, 1n+List.length(&2, Q.Ticket<A>, fs), same) :
        {Res.reserved(R.loop.release(Res.release(Res.Pool{o, c, _}, Res.Grant{o, 1n}))) == List.length(&2, Q.Ticket<A>, fs) : Nat}
      Equal.cong(Res.Pool, Nat, Res.reserved,
        R.loop.release(Res.release(Res.Pool{o, c, 1n+List.length(&2, Q.Ticket<A>, fs)}, Res.Grant{o, 1n})),
        Res.Pool{o, c, List.length(&2, Q.Ticket<A>, fs)}, loop.release.one(o, c, List.length(&2, Q.Ticket<A>, fs)))

def loop.retry.accounted(~A: Data, tk: Q.Taken<A>, +o: Nat, +c: Nat, +h: Nat, s: R.State<A>, i: Nat, d: Nat,
    same: {h == taken.count(A, tk) : Nat}) ->
    loop.accounted(A, R.loop.retried(~A, tk, Res.Pool{o, c, h}, s, i, d)):
  match tk:
    case Q.Taken{fs, None{}}:
      same
    case Q.Taken{+fs, Some{t}}:
      %Equal.sym(Nat, h, 1n+List.length(&2, Q.Ticket<A>, fs), same) :
        {Res.reserved(R.loop.release(Res.release(Res.Pool{o, c, _}, Res.Grant{o, 1n}))) == List.length(&2, Q.Ticket<A>, fs) : Nat}
      Equal.cong(Res.Pool, Nat, Res.reserved,
        R.loop.release(Res.release(Res.Pool{o, c, 1n+List.length(&2, Q.Ticket<A>, fs)}, Res.Grant{o, 1n})),
        Res.Pool{o, c, List.length(&2, Q.Ticket<A>, fs)}, loop.release.one(o, c, List.length(&2, Q.Ticket<A>, fs)))

def loop.step.accounted(~A: Data, e: R.LoopEvent, +s: R.Loop<A>,
    same: loop.accounted(A, s), distinct: flights.distinct(A, R.loop.flights(A, s))) ->
    loop.accounted(A, R.loop.step(~A, e, s)):
  match e s:
    case R.Claim{+now} R.Loop{Res.Pool{+o, +c, +h}, +s, +fs}:
      loop.claim.accounted(~A, o, c, h, s, fs, now, same)
    case R.Finish{+i} R.Loop{Res.Pool{+o, +c, +h}, +s, +fs}:
      loop.finish.accounted(~A, Q.take.list(A, fs, i), o, c, h, s, i,
        Equal.trans(Nat, h, List.length(&2, Q.Ticket<A>, fs), taken.count(A, Q.take.list(A, fs, i)),
          same, Equal.sym(Nat, taken.count(A, Q.take.list(A, fs, i)), List.length(&2, Q.Ticket<A>, fs), flights.take.count(A, fs, i, distinct))))
    case R.CancelFlight{i} R.Loop{p, s, fs}:
      same
    case R.RetrySettle{+i, d} R.Loop{Res.Pool{+o, +c, +h}, +s, +fs}:
      loop.retry.accounted(~A, Q.take.list(A, fs, i), o, c, h, s, i, d,
        Equal.trans(Nat, h, List.length(&2, Q.Ticket<A>, fs), taken.count(A, Q.take.list(A, fs, i)),
          same, Equal.sym(Nat, taken.count(A, Q.take.list(A, fs, i)), List.length(&2, Q.Ticket<A>, fs), flights.take.count(A, fs, i, distinct))))

def heap.cross(-A: Data, +a: H.Heap<Q.Ticket<A>>, +b: H.Heap<Q.Ticket<A>>) -> Data:
  QL.all.heap(A, t => QL.absent.heap(A, b, Q.id(A, t)), a)

def heap.unique(-A: Data, h: H.Heap<Q.Ticket<A>>) -> Data:
  match h:
    case H.HLeaf{}:
      Unit
    case H.HNode{n, +t, +l, +r}:
      QL.Both<QL.absent.heap(A, l, Q.id(A, t)), QL.Both<QL.absent.heap(A, r, Q.id(A, t)),
        QL.Both<heap.unique(A, l), QL.Both<heap.unique(A, r), heap.cross(A, l, r)>>>>

def heap.cross.node(-A: Data, +a: H.Heap<Q.Ticket<A>>, +t: Q.Ticket<A>, +n: Nat,
    +l: H.Heap<Q.Ticket<A>>, +r: H.Heap<Q.Ticket<A>>,
    absent: QL.absent.heap(A, a, Q.id(A, t)), left: heap.cross(A, a, l), right: heap.cross(A, a, r)) ->
    heap.cross(A, a, H.HNode{n, t, l, r}):
  match a:
    case H.HLeaf{}:
      Unit{}
    case H.HNode{size, +x, +al, +ar}:
      QL.Both{ne, QL.Both{el, er}} = absent
      QL.Both{xl, QL.Both{all, arl}} = left
      QL.Both{xr, QL.Both{alr, arr}} = right
      QL.Both{QL.Both{Equal.trans(Bool, Nat.is_eq(Q.id(A, t), Q.id(A, x)), Nat.is_eq(Q.id(A, x), Q.id(A, t)), False{}, MNat.is_eq_comm(Q.id(A, t), Q.id(A, x)), ne), QL.Both{xl, xr}},
        QL.Both{heap.cross.node(A, al, t, n, l, r, el, all, alr), heap.cross.node(A, ar, t, n, l, r, er, arl, arr)}}


def heap.cross.leaf(-A: Data, a: H.Heap<Q.Ticket<A>>) -> heap.cross(A, a, H.HLeaf{}):
  match a:
    case H.HLeaf{}:
      Unit{}
    case H.HNode{n, t, l, r}:
      QL.Both{Unit{}, QL.Both{heap.cross.leaf(A, l), heap.cross.leaf(A, r)}}

def heap.cross.sym(-A: Data, a: H.Heap<Q.Ticket<A>>, +b: H.Heap<Q.Ticket<A>>, e: heap.cross(A, a, b)) ->
    heap.cross(A, b, a):
  match a:
    case H.HLeaf{}:
      heap.cross.leaf(A, b)
    case H.HNode{+n, +t, +l, +r}:
      QL.Both{root, QL.Both{left, right}} = e
      heap.cross.node(A, b, t, n, l, r, root, heap.cross.sym(A, l, b, left), heap.cross.sym(A, r, b, right))

def heap.merge.unique(~A: Data, +fuel: Nat, +a: H.Heap<Q.Ticket<A>>, +b: H.Heap<Q.Ticket<A>>,
    +ua: heap.unique(A, a), +ub: heap.unique(A, b), +ab: heap.cross(A, a, b), +ba: heap.cross(A, b, a)) ->
    heap.unique(A, H.Heap.merge.go(~Q.Ticket<A>, ~(x => y => Q.le(A, x, y)), fuel, a, b)):
  match fuel:
    case 0n:
      ua
    case 1n+f:
      match a b:
        case H.HLeaf{} H.HLeaf{}:
          Unit{}
        case H.HLeaf{} H.HNode{n, t, l, r}:
          ub
        case H.HNode{n, t, l, r} H.HLeaf{}:
          ua
        case H.HNode{+na, +x, +al, +ar} H.HNode{+nb, +y, +bl, +br}:
          QL.Both{+xal, QL.Both{+xar, QL.Both{+ual, QL.Both{+uar, +alar}}}} = ua
          QL.Both{+ybl, QL.Both{+ybr, QL.Both{+ubl, QL.Both{+ubr, +blbr}}}} = ub
          QL.Both{+xb, QL.Both{+alb, +arb}} = ab
          QL.Both{+ya, QL.Both{+bla, +bra}} = ba
          +aa = {H.HNode{na, x, al, ar} : H.Heap<Q.Ticket<A>>}
          +bb = {H.HNode{nb, y, bl, br} : H.Heap<Q.Ticket<A>>}
          split(c => heap.unique(A, H.Heap.merge.step(~Q.Ticket<A>, ~(p => q => Q.le(A, p, q)), 1n+f,
            H.Heap.order.roots(Q.Ticket<A>, c, na, x, al, ar, nb, y, bl, br))), Q.le(A, x, y),
            e => QL.Both{QP.merge_all(~A, QL.absent.ticket(A, Q.id(A, x)), f, ar, bb, xar, xb),
              QL.Both{xal, QL.Both{heap.merge.unique(~A, f, ar, bb, uar, ub, arb, heap.cross.sym(A, ar, bb, arb)),
                QL.Both{ual, QP.merge_all(~A, t => QL.absent.heap(A, al, Q.id(A, t)), f, ar, bb,
                  heap.cross.sym(A, al, ar, alar), heap.cross.sym(A, al, bb, alb))}}}},
            e => QL.Both{QP.merge_all(~A, QL.absent.ticket(A, Q.id(A, y)), f, br, aa, ybr, ya),
              QL.Both{ybl, QL.Both{heap.merge.unique(~A, f, br, aa, ubr, ua, bra, heap.cross.sym(A, br, aa, bra)),
                QL.Both{ubl, QP.merge_all(~A, t => QL.absent.heap(A, bl, Q.id(A, t)), f, br, aa,
                  heap.cross.sym(A, bl, br, blbr), heap.cross.sym(A, bl, aa, bla))}}}})

def heap.merge.unique.full(~A: Data, +a: H.Heap<Q.Ticket<A>>, +b: H.Heap<Q.Ticket<A>>,
    ua: heap.unique(A, a), ub: heap.unique(A, b), +ab: heap.cross(A, a, b)) ->
    heap.unique(A, H.Heap.merge(~Q.Ticket<A>, ~(x => y => Q.le(A, x, y)), a, b)):
  heap.merge.unique(~A, Nat.add(H.Heap.size(Q.Ticket<A>, a), H.Heap.size(Q.Ticket<A>, b)), a, b, ua, ub, ab, heap.cross.sym(A, a, b, ab))

def heap.cross.remove.right(~A: Data, a: H.Heap<Q.Ticket<A>>, +b: H.Heap<Q.Ticket<A>>, +i: Nat, e: heap.cross(A, a, b)) ->
    heap.cross(A, a, Q.remove.heap(~A, b, i)):
  match a:
    case H.HLeaf{}:
      Unit{}
    case H.HNode{n, +t, l, r}:
      QL.Both{root, QL.Both{left, right}} = e
      QL.Both{QP.remove_all(~A, QL.absent.ticket(A, Q.id(A, t)), b, i, root),
        QL.Both{heap.cross.remove.right(~A, l, b, i, left), heap.cross.remove.right(~A, r, b, i, right)}}

def heap.remove.unique(~A: Data, +h: H.Heap<Q.Ticket<A>>, +i: Nat, u: heap.unique(A, h)) ->
    heap.unique(A, Q.remove.heap(~A, h, i)):
  match h:
    case H.HLeaf{}:
      Unit{}
    case H.HNode{n, +t, +l, +r}:
      QL.Both{el, QL.Both{er, QL.Both{ul, QL.Both{ur, lr}}}} = u
      +l2 = Q.remove.heap(~A, l, i)
      +r2 = Q.remove.heap(~A, r, i)
      +ul2 = heap.remove.unique(~A, l, i, ul)
      +ur2 = heap.remove.unique(~A, r, i, ur)
      +lr2 = QP.remove_all(~A, t => QL.absent.heap(A, r2, Q.id(A, t)), l, i,
        heap.cross.remove.right(~A, l, r, i, lr))
      split(b => heap.unique(A, Q.remove.heap.keep(~A, b, t, l2, r2)), Nat.is_eq(Q.id(A, t), i),
        e => heap.merge.unique.full(~A, l2, r2, ul2, ur2, lr2),
        e => QL.Both{QP.remove_all(~A, QL.absent.ticket(A, Q.id(A, t)), l, i, el),
          QL.Both{QP.remove_all(~A, QL.absent.ticket(A, Q.id(A, t)), r, i, er),
            QL.Both{ul2, QL.Both{ur2, lr2}}}})

def heap.push.node.unique(~A: Data, +n: Nat, +x: Q.Ticket<A>, +y: Q.Ticket<A>,
    +l: H.Heap<Q.Ticket<A>>, +r: H.Heap<Q.Ticket<A>>, xy: QL.absent.ticket(A, Q.id(A, x), y),
    xl: QL.absent.heap(A, l, Q.id(A, x)), xr: QL.absent.heap(A, r, Q.id(A, x)),
    yl: QL.absent.heap(A, l, Q.id(A, y)), yr: QL.absent.heap(A, r, Q.id(A, y)),
    ul: heap.unique(A, l), ur: heap.unique(A, r), lr: heap.cross(A, l, r)) ->
    heap.unique(A, H.Heap.push.node(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), n, x, y, l, r)):
  +one = {H.HNode{1n, y, H.HLeaf{}, H.HLeaf{}} : H.Heap<Q.Ticket<A>>}
  +apart = {QL.Both{yr, QL.Both{Unit{}, Unit{}}} : heap.cross(A, one, r)}
  QL.Both{QP.merge_all(~A, QL.absent.ticket(A, Q.id(A, x)), n, r, one, xr, QL.Both{xy, QL.Both{Unit{}, Unit{}}}),
    QL.Both{xl, QL.Both{heap.merge.unique(~A, n, r, one, ur,
      QL.Both{Unit{}, QL.Both{Unit{}, QL.Both{Unit{}, QL.Both{Unit{}, Unit{}}}}}, heap.cross.sym(A, one, r, apart), apart),
      QL.Both{ul, QP.merge_all(~A, t => QL.absent.heap(A, l, Q.id(A, t)), n, r, one,
        heap.cross.sym(A, l, r, lr), QL.Both{yl, QL.Both{Unit{}, Unit{}}})}}}}

def heap.push.unique(~A: Data, +t: Q.Ticket<A>, +h: H.Heap<Q.Ticket<A>>,
    u: heap.unique(A, h), absent: QL.absent.heap(A, h, Q.id(A, t))) ->
    heap.unique(A, H.Heap.push(~Q.Ticket<A>, ~(x => y => Q.le(A, x, y)), t, h)):
  match h:
    case H.HLeaf{}:
      QL.Both{Unit{}, QL.Both{Unit{}, QL.Both{Unit{}, QL.Both{Unit{}, Unit{}}}}}
    case H.HNode{+n, +y, +l, +r}:
      QL.Both{+yl, QL.Both{+yr, QL.Both{+ul, QL.Both{+ur, +lr}}}} = u
      QL.Both{+ty, QL.Both{+tl, +tr}} = absent
      split(c => heap.unique(A, H.Heap.push.node(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), n,
        Bool.pick(Q.Ticket<A>, c, t, y), Bool.pick(Q.Ticket<A>, c, y, t), l, r)), Q.le(A, t, y),
        e => heap.push.node.unique(~A, n, t, y, l, r, ty, tl, tr, yl, yr, ul, ur, lr),
        e => heap.push.node.unique(~A, n, y, t, l, r,
          Equal.trans(Bool, Nat.is_eq(Q.id(A, t), Q.id(A, y)), Nat.is_eq(Q.id(A, y), Q.id(A, t)), False{},
            MNat.is_eq_comm(Q.id(A, t), Q.id(A, y)), ty), yl, yr, tl, tr, ul, ur, lr))

def flights.apart(-A: Data, fs: List<&2, Q.Ticket<A>>, +h: H.Heap<Q.Ticket<A>>) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{+t, rest}:
      QL.Both<QL.absent.heap(A, h, Q.id(A, t)), flights.apart(A, rest, h)>

def flights.apart.root(-A: Data, fs: List<&2, Q.Ticket<A>>, +n: Nat, +t: Q.Ticket<A>, +l: H.Heap<Q.Ticket<A>>, +r: H.Heap<Q.Ticket<A>>,
    e: flights.apart(A, fs, H.HNode{n, t, l, r})) -> QL.absent.list(A, fs, Q.id(A, t)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+x, rest}:
      QL.Both{QL.Both{ne, QL.Both{left, right}}, tail} = e
      QL.Both{Equal.trans(Bool, Nat.is_eq(Q.id(A, x), Q.id(A, t)), Nat.is_eq(Q.id(A, t), Q.id(A, x)), False{}, MNat.is_eq_comm(Q.id(A, x), Q.id(A, t)), ne),
        flights.apart.root(A, rest, n, t, l, r, tail)}

def flights.apart.pop(~A: Data, fs: List<&2, Q.Ticket<A>>, +n: Nat, +t: Q.Ticket<A>, +l: H.Heap<Q.Ticket<A>>, +r: H.Heap<Q.Ticket<A>>,
    e: flights.apart(A, fs, H.HNode{n, t, l, r})) ->
    flights.apart(A, fs, H.Heap.merge(~Q.Ticket<A>, ~(x => y => Q.le(A, x, y)), l, r)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+x, rest}:
      QL.Both{QL.Both{ne, QL.Both{left, right}}, tail} = e
      QL.Both{QP.merge_all.full(~A, QL.absent.ticket(A, Q.id(A, x)), l, r, left, right),
        flights.apart.pop(~A, rest, n, t, l, r, tail)}

def flights.apart.cancel(~A: Data, fs: List<&2, Q.Ticket<A>>, +h: H.Heap<Q.Ticket<A>>, +i: Nat,
    e: flights.apart(A, fs, h)) -> flights.apart(A, fs, Q.remove.heap(~A, h, i)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+t, rest}:
      QL.Both{root, tail} = e
      QL.Both{QP.remove_all(~A, QL.absent.ticket(A, Q.id(A, t)), h, i, root), flights.apart.cancel(~A, rest, h, i, tail)}

def flights.remove.distinct(-A: Data, +fs: List<&2, Q.Ticket<A>>, +i: Nat, e: flights.distinct(A, fs)) ->
    flights.distinct(A, Q.remove.list(A, fs, i)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      QL.Both{+ne, tail} = e
      +tail2 = flights.remove.distinct(A, rest, i, tail)
      split(b => flights.distinct(A, Q.remove.list.keep(A, b, t, Q.remove.list(A, rest, i))), Nat.is_eq(Q.id(A, t), i),
        e => tail2, e => QL.Both{remove_keeps.list(A, rest, i, Q.id(A, t), ne), tail2})

def flights.remove.apart(-A: Data, +fs: List<&2, Q.Ticket<A>>, +h: H.Heap<Q.Ticket<A>>, +i: Nat, e: flights.apart(A, fs, h)) ->
    flights.apart(A, Q.remove.list(A, fs, i), h):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      QL.Both{+root, tail} = e
      +tail2 = flights.remove.apart(A, rest, h, i, tail)
      split(b => flights.apart(A, Q.remove.list.keep(A, b, t, Q.remove.list(A, rest, i)), h), Nat.is_eq(Q.id(A, t), i),
        e => tail2, e => QL.Both{root, tail2})

def found.heap(-A: Data, +h: H.Heap<Q.Ticket<A>>, +i: Nat, m: Maybe<&2, Q.Ticket<A>>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{t}:
      QL.absent.heap(A, h, i)

def flights.find.heap(-A: Data, +fs: List<&2, Q.Ticket<A>>, +h: H.Heap<Q.Ticket<A>>, +i: Nat, e: flights.apart(A, fs, h)) ->
    found.heap(A, h, i, Q.find.list(A, fs, i)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      QL.Both{root, tail} = e
      split(b => found.heap(A, h, i, Q.find.list.choose(A, b, t, Q.find.list(A, rest, i))), Nat.is_eq(Q.id(A, t), i),
        eq => (
          %MNat.eq_of_is_eq(Q.id(A, t), i, eq) : QL.absent.heap(A, h, _)
          root),
        eq => flights.find.heap(A, rest, h, i, tail))

def taken.ids(-A: Data, tk: Q.Taken<A>, +i: Nat) -> Data:
  match tk:
    case Q.Taken{fs, None{}}:
      Unit
    case Q.Taken{fs, Some{t}}:
      {Q.id(A, t) == i : Nat}

def taken.ids.keep(-A: Data, b: Bool, +t: Q.Ticket<A>, tk: Q.Taken<A>, +i: Nat,
    same: {Nat.is_eq(Q.id(A, t), i) == b : Bool}, tail: taken.ids(A, tk, i)) ->
    taken.ids(A, Q.take.keep(A, b, t, tk), i):
  match b tk:
    case True{} Q.Taken{fs, m}:
      MNat.eq_of_is_eq(Q.id(A, t), i, same)
    case False{} Q.Taken{fs, None{}}:
      tail
    case False{} Q.Taken{fs, Some{f}}:
      tail

def flights.take.ids(-A: Data, +fs: List<&2, Q.Ticket<A>>, +i: Nat) ->
    taken.ids(A, Q.take.list(A, fs, i), i):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      taken.ids.keep(A, Nat.is_eq(Q.id(A, t), i), t, Q.take.list(A, rest, i), i, {==}, flights.take.ids(A, rest, i))

def flights.apart.push(~A: Data, fs: List<&2, Q.Ticket<A>>, +h: H.Heap<Q.Ticket<A>>, +i: Nat, +d: Nat, +x: A,
    e: flights.apart(A, fs, h), absent: QL.absent.list(A, fs, i)) ->
    flights.apart(A, fs, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), Q.Ticket{i, d, x}, h)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+t, rest}:
      QL.Both{root, tail} = e
      QL.Both{ne, more} = absent
      QL.Both{heap.push.all(~A, QL.absent.ticket(A, Q.id(A, t)), Q.Ticket{i, d, x}, h,
        Equal.trans(Bool, Nat.is_eq(i, Q.id(A, t)), Nat.is_eq(Q.id(A, t), i), False{}, MNat.is_eq_comm(i, Q.id(A, t)), ne), root),
        flights.apart.push(~A, rest, h, i, d, x, tail, more)}

def loop.ids(-A: Data, +s: R.Loop<A>) -> Data:
  QL.Both<flights.distinct(A, R.loop.flights(A, s)),
    QL.Both<heap.unique(A, Q.pending(A, R.queue(A, R.loop.state(A, s)))),
      flights.apart(A, R.loop.flights(A, s), Q.pending(A, R.queue(A, R.loop.state(A, s))))>>

def loop.selected.ids(~A: Data, +p: Res.Pool, +n: Nat, +size: Nat, +t: Q.Ticket<A>, +l: H.Heap<Q.Ticket<A>>, +r: H.Heap<Q.Ticket<A>>,
    +rs: List<&2, Q.Ticket<A>>, +ts: R.Tries(), +ds: R.Graves(A), +bs: R.Breakers(), +fs: List<&2, Q.Ticket<A>>, +now: Nat,
    distinct: flights.distinct(A, fs), unique: heap.unique(A, H.HNode{size, t, l, r}),
    +apart: flights.apart(A, fs, H.HNode{size, t, l, r}), due: {Nat.is_le(Q.deadline(A, t), now) == True{} : Bool}) ->
    loop.ids(A, R.Loop{p, R.step(~A, R.State{Q.State{n, H.HNode{size, t, l, r}, rs}, ts, ds, bs}, R.Select{now}), Con{t, fs}}):
  QL.Both{el, QL.Both{er, QL.Both{ul, QL.Both{ur, lr}}}} = unique
  %Equal.sym(Bool, Nat.is_le(Q.deadline(A, t), now), True{}, due) :
    loop.ids(A, R.Loop{p, R.step.selected(A, Q.select.due(~A, _, n, H.HNode{size, t, l, r}, rs, t, l, r), ts, ds, bs), Con{t, fs}})
  QL.Both{QL.Both{flights.apart.root(A, fs, size, t, l, r, apart), distinct},
    QL.Both{heap.merge.unique.full(~A, l, r, ul, ur, lr),
      QL.Both{QP.merge_all.full(~A, QL.absent.ticket(A, Q.id(A, t)), l, r, el, er), flights.apart.pop(~A, fs, size, t, l, r, apart)}}}

def loop.claim.ids(~A: Data, +o: Nat, +c: Nat, +held: Nat, s: R.State<A>, +fs: List<&2, Q.Ticket<A>>, +now: Nat,
    +ids: loop.ids(A, R.Loop{Res.Pool{o, c, held}, s, fs})) ->
    loop.ids(A, R.loop.step(~A, R.Claim{now}, R.Loop{Res.Pool{o, c, held}, s, fs})):
  match s:
    case R.State{Q.State{n, H.HLeaf{}, rs}, ts, ds, bs}:
      ids
    case R.State{Q.State{+n, H.HNode{+size, +t, +l, +r}, +rs}, +ts, +ds, +bs}:
      QL.Both{+distinct, QL.Both{+unique, +apart}} = ids
      +s = {R.State{Q.State{n, H.HNode{size, t, l, r}, rs}, ts, ds, bs} : R.State<A>}
      split(b => loop.ids(A, R.loop.claim(~A,
        R.pick.sel(A, Q.select.due(~A, b, n, H.HNode{size, t, l, r}, rs, t, l, r), Res.Pool{o, c, held}), s, fs, now)),
        Nat.is_le(Q.deadline(A, t), now),
        due => split(b => loop.ids(A, R.loop.claim(~A, R.pick.took(A, Res.reserve.go(b, o, c, held, 1n), t), s, fs, now)),
          Nat.is_le(Nat.add(held, 1n), c),
          yes => loop.selected.ids(~A, Res.Pool{o, c, Nat.add(held, 1n)}, n, size, t, l, r, rs, ts, ds, bs, fs, now, distinct, unique, apart, due),
          no => ids),
        later => ids)

def loop.taken.ids(-A: Data, tk: Q.Taken<A>, +h: H.Heap<Q.Ticket<A>>, +i: Nat) -> Data:
  match tk:
    case Q.Taken{+fs, +m}:
      QL.Both<flights.distinct(A, fs), QL.Both<flights.apart(A, fs, h),
        QL.Both<found.heap(A, h, i, m), QL.absent.list(A, fs, i)>>>

def loop.take.ids(-A: Data, +fs: List<&2, Q.Ticket<A>>, +h: H.Heap<Q.Ticket<A>>, +i: Nat,
    distinct: flights.distinct(A, fs), apart: flights.apart(A, fs, h)) ->
    loop.taken.ids(A, Q.take.list(A, fs, i), h, i):
  %Equal.sym(Q.Taken<A>, Q.take.list(A, fs, i), Q.Taken{Q.remove.list(A, fs, i), Q.find.list(A, fs, i)}, QL.take_equivalent(A, fs, i)) :
    loop.taken.ids(A, _, h, i)
  +apart = apart
  QL.Both{flights.remove.distinct(A, fs, i, distinct),
    QL.Both{flights.remove.apart(A, fs, h, i, apart), QL.Both{flights.find.heap(A, fs, h, i, apart), QP.remove_absent.list(A, fs, i)}}}

def loop.finished.ids(~A: Data, tk: Q.Taken<A>, +p: Res.Pool, +n: Nat, +h: H.Heap<Q.Ticket<A>>, +rs: List<&2, Q.Ticket<A>>,
    +ts: R.Tries(), +ds: R.Graves(A), +bs: R.Breakers(), +i: Nat,
    unique: heap.unique(A, h), taken: loop.taken.ids(A, tk, h, i)) ->
    loop.ids(A, R.loop.finished(~A, tk, p, R.State{Q.State{n, h, rs}, ts, ds, bs}, i)):
  match tk p:
    case Q.Taken{fs, None{}} Res.Pool{o, c, held}:
      QL.Both{distinct, QL.Both{apart, other}} = taken
      QL.Both{distinct, QL.Both{unique, apart}}
    case Q.Taken{fs, Some{t}} Res.Pool{o, c, held}:
      QL.Both{distinct, QL.Both{apart, other}} = taken
      %Equal.sym(Q.State<A> & Maybe<&2, Q.Ticket<A>>, Q.complete(A, i, Q.State{n, h, rs}),
        QL.complete.reference(A, i, Q.State{n, h, rs}), QL.complete_equivalent(A, i, Q.State{n, h, rs})) :
        loop.ids(A, R.Loop{R.loop.release(Res.release(Res.Pool{o, c, held}, Res.Grant{o, 1n})),
          R.step.completed(A, _, R.tries.drop(ts, i), ds, bs), fs})
      QL.Both{distinct, QL.Both{unique, apart}}

def loop.retry.queue.ids(~A: Data, tk: Q.Taken<A>, +n: Nat, +h: H.Heap<Q.Ticket<A>>, +fs: List<&2, Q.Ticket<A>>,
    +ts: R.Tries(), +ds: R.Graves(A), +bs: R.Breakers(), +i: Nat, +d: Nat,
    unique: heap.unique(A, h), apart: flights.apart(A, fs, h), absent: QL.absent.list(A, fs, i),
    eh: QL.absent.heap(A, h, i), matching: taken.ids(A, tk, i)) ->
    QL.Both<heap.unique(A, Q.pending(A, R.queue(A, R.step.requeued(A, Q.requeue.completed(~A, Q.complete.taken(A, tk, n, h), d), ts, ds, bs)))),
      flights.apart(A, fs, Q.pending(A, R.queue(A, R.step.requeued(A, Q.requeue.completed(~A, Q.complete.taken(A, tk, n, h), d), ts, ds, bs))))>:
  match tk:
    case Q.Taken{rs, None{}}:
      QL.Both{unique, apart}
    case Q.Taken{rs, Some{Q.Ticket{+j, old, +x}}}:
      %Equal.sym(Nat, j, i, matching) :
        QL.Both<heap.unique(A, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), Q.Ticket{_, d, x}, h)),
          flights.apart(A, fs, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), Q.Ticket{_, d, x}, h))>
      QL.Both{heap.push.unique(~A, Q.Ticket{i, d, x}, h, unique, eh), flights.apart.push(~A, fs, h, i, d, x, apart, absent)}

def loop.retried.ids(~A: Data, tk: Q.Taken<A>, +p: Res.Pool, +n: Nat, +h: H.Heap<Q.Ticket<A>>, +rs: List<&2, Q.Ticket<A>>,
    +ts: R.Tries(), +ds: R.Graves(A), +bs: R.Breakers(), +i: Nat, +d: Nat,
    unique: heap.unique(A, h), taken: loop.taken.ids(A, tk, h, i)) ->
    loop.ids(A, R.loop.retried(~A, tk, p, R.State{Q.State{n, h, rs}, ts, ds, bs}, i, d)):
  match tk p:
    case Q.Taken{fs, None{}} Res.Pool{o, c, held}:
      QL.Both{distinct, QL.Both{apart, other}} = taken
      QL.Both{distinct, QL.Both{unique, apart}}
    case Q.Taken{+fs, Some{t}} Res.Pool{o, c, held}:
      QL.Both{distinct, QL.Both{apart, QL.Both{eh, absent}}} = taken
      QL.Both{distinct, loop.retry.queue.ids(~A, Q.take.list(A, rs, i), n, h, fs, R.tries.bump(ts, i), ds, bs, i, d,
        unique, apart, absent, eh, flights.take.ids(A, rs, i))}

def loop.step.ids(~A: Data, e: R.LoopEvent, +s: R.Loop<A>, ids: loop.ids(A, s)) ->
    loop.ids(A, R.loop.step(~A, e, s)):
  match e s:
    case R.Claim{+now} R.Loop{Res.Pool{+o, +c, +held}, +s, +fs}:
      loop.claim.ids(~A, o, c, held, s, fs, now, ids)
    case R.Finish{+i} R.Loop{+p, R.State{Q.State{+n, +h, +rs}, +ts, +ds, +bs}, +fs}:
      QL.Both{distinct, QL.Both{unique, apart}} = ids
      loop.finished.ids(~A, Q.take.list(A, fs, i), p, n, h, rs, ts, ds, bs, i, unique, loop.take.ids(A, fs, h, i, distinct, apart))
    case R.CancelFlight{+i} R.Loop{p, R.State{Q.State{n, +h, rs}, ts, ds, bs}, +fs}:
      QL.Both{distinct, QL.Both{unique, apart}} = ids
      QL.Both{distinct, QL.Both{heap.remove.unique(~A, h, i, unique), flights.apart.cancel(~A, fs, h, i, apart)}}
    case R.RetrySettle{+i, +d} R.Loop{+p, R.State{Q.State{+n, +h, +rs}, +ts, +ds, +bs}, +fs}:
      QL.Both{distinct, QL.Both{unique, apart}} = ids
      loop.retried.ids(~A, Q.take.list(A, fs, i), p, n, h, rs, ts, ds, bs, i, d, unique, loop.take.ids(A, fs, h, i, distinct, apart))

def loop.ids.fold(~A: Data, es: List<&2, R.LoopEvent>, +s: R.Loop<A>, ids: loop.ids(A, s)) ->
    loop.ids(A, R.loop.fold(~A, es, s)):
  match es:
    case Nil{}:
      ids
    case Con{+e, rest}:
      loop.ids.fold(~A, rest, R.loop.step(~A, e, s), loop.step.ids(~A, e, s, ids))

def loop.ids.distinct(-A: Data, +s: R.Loop<A>, ids: loop.ids(A, s)) ->
    flights.distinct(A, R.loop.flights(A, s)):
  QL.Both{distinct, other} = ids
  distinct

def loop.reserved_flights(~A: Data, es: List<&2, R.LoopEvent>, +s: R.Loop<A>,
    same: loop.accounted(A, s), +ids: loop.ids(A, s)) ->
    {Res.reserved(R.loop.pool(A, R.loop.fold(~A, es, s))) ==
      List.length(&2, Q.Ticket<A>, R.loop.flights(A, R.loop.fold(~A, es, s))) : Nat}:
  match es:
    case Nil{}:
      same
    case Con{+e, rest}:
      loop.reserved_flights(~A, rest, R.loop.step(~A, e, s),
        loop.step.accounted(~A, e, s, same, loop.ids.distinct(A, s, ids)), loop.step.ids(~A, e, s, ids))

def loop.reserved_prefix(~A: Data, es: List<&2, R.LoopEvent>, k: Nat, +s: R.Loop<A>,
    same: loop.accounted(A, s), ids: loop.ids(A, s)) ->
    loop.accounted(A, R.loop.fold(~A, List.take(&2, R.LoopEvent, es, k), s)):
  loop.reserved_flights(~A, List.take(&2, R.LoopEvent, es, k), s, same, ids)

def loop.live_capacity(~A: Data, +es: List<&2, R.LoopEvent>, +s: R.Loop<A>,
    same: loop.accounted(A, s), ids: loop.ids(A, s), bound: loop.bound(A, s)) ->
    MNat.le(List.length(&2, Q.Ticket<A>, R.loop.flights(A, R.loop.fold(~A, es, s))),
      Res.capacity(R.loop.pool(A, R.loop.fold(~A, es, s)))):
  %loop.reserved_flights(~A, es, s, same, ids) :
    MNat.le(_, Res.capacity(R.loop.pool(A, R.loop.fold(~A, es, s))))
  Laws.loop_capacity(~A, es, s, bound)

def loop.ids.empty(~A: Data, p: Res.Pool) -> loop.ids(A, R.Loop{p, R.new(A), Nil{}}):
  QL.Both{Unit{}, QL.Both{Unit{}, Unit{}}}

def loop.accounted.empty(~A: Data, o: Nat, c: Nat) ->
    loop.accounted(A, R.Loop{Res.Pool{o, c, 0n}, R.new(A), Nil{}}):
  {==}

def loop.fixture() -> R.Loop<Unit>:
  R.Loop{Res.Pool{7n, 1n, 0n},
    R.State{Q.State{2n, H.Heap.push(~Q.Ticket<Unit>, ~(a => b => Q.le(Unit, a, b)),
      Q.Ticket{1n, 0n, Unit{}}, H.HNode{1n, Q.Ticket{0n, 0n, Unit{}}, H.HLeaf{}, H.HLeaf{}}), Nil{}},
      R.tries(Unit, R.new(Unit)), R.dead(Unit, R.new(Unit)), R.breakers(Unit, R.new(Unit))}, Nil{}}

def loop.fixture.ids() -> loop.ids(Unit, loop.fixture()):
  QL.Both{Unit{}, QL.Both{heap.push.unique(~Unit, Q.Ticket{1n, 0n, Unit{}},
    H.HNode{1n, Q.Ticket{0n, 0n, Unit{}}, H.HLeaf{}, H.HLeaf{}},
    QL.Both{Unit{}, QL.Both{Unit{}, QL.Both{Unit{}, QL.Both{Unit{}, Unit{}}}}},
    QL.Both{{==}, QL.Both{Unit{}, Unit{}}}), Unit{}}}

def loop.fixture.events() -> List<&2, R.LoopEvent>:
  [R.Claim{0n}, R.Claim{0n}, R.CancelFlight{0n}, R.RetrySettle{0n, 4n}, R.Finish{0n},
    R.Claim{0n}, R.RetrySettle{1n, 4n}, R.RetrySettle{1n, 4n}, R.Finish{1n},
    R.Claim{3n}, R.Claim{4n}, R.Finish{1n}, R.RetrySettle{1n, 4n}, R.Finish{1n}]

def loop.fixture.accounted() ->
    loop.accounted(Unit, R.loop.fold(~Unit, loop.fixture.events(), loop.fixture())):
  loop.reserved_flights(~Unit, loop.fixture.events(), loop.fixture(), {==}, loop.fixture.ids())

def loop.fixture.empty() ->
    QL.Both<{Res.reserved(R.loop.pool(Unit, R.loop.fold(~Unit, loop.fixture.events(), loop.fixture()))) == 0n : Nat},
      {R.loop.flights(Unit, R.loop.fold(~Unit, loop.fixture.events(), loop.fixture())) == Nil{} : List<&2, Q.Ticket<Unit>>}>:
  QL.Both{{==}, {==}}

# ---- accepted snapshot queue ids

def queue.not.false(+b: Bool, e: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  Equal.trans(Bool, b, Bool.not(Bool.not(b)), False{},
    Equal.sym(Bool, Bool.not(Bool.not(b)), b, MBool.not_not(b)),
    Equal.cong(Bool, Bool, Bool.not, Bool.not(b), True{}, e))

# Snapshot ID index. Its membership agrees with scanning every ticket, even
# after an insertion has detected a duplicate.
def seen.tree(+s: R.Seen) -> Data:
  {CL.searchtree(~Nat, ~Unit, ~Nat.cmp, R.seen.ids(s)) == True{} : Bool}

def seen.put(+s: R.Seen, +k: Nat, tree: seen.tree(s)) -> seen.tree(R.seen.add(s, k)):
  CL.omap_put_searchtree(~Nat, ~Unit, ~Nat.cmp, ~CP.ncmp_refl, ~CP.ncmp_eq, ~CP.ncmp_flip, ~CP.ncmp_trans,
    R.seen.ids(s), tree, k, Unit{})

def seen.heap.tree(-A: Data, +h: H.Heap<Q.Ticket<A>>, +s: R.Seen, tree: seen.tree(s)) -> seen.tree(R.seen.heap(A, h, s)):
  match h:
    case H.HLeaf{}:
      tree
    case H.HNode{n, t, +l, +r}:
      seen.put(R.seen.heap(A, l, R.seen.heap(A, r, s)), Q.id(A, t),
        seen.heap.tree(A, l, R.seen.heap(A, r, s), seen.heap.tree(A, r, s, tree)))

def seen.list.tree(-A: Data, +xs: List<&2, Q.Ticket<A>>, +s: R.Seen, tree: seen.tree(s)) -> seen.tree(R.seen.list(A, xs, s)):
  match xs:
    case Nil{}:
      tree
    case Con{t, +rest}:
      seen.put(R.seen.list(A, rest, s), Q.id(A, t), seen.list.tree(A, rest, s, tree))

def seen.add(+s: R.Seen, +k: Nat, +i: Nat, +tree: seen.tree(s)) ->
    {R.seen.absent(R.seen.add(s, k), i) == Bool.not(Nat.is_eq(k, i)) && R.seen.absent(s, i) : Bool}:
  split(b => {R.seen.absent(R.seen.add(s, k), i) == Bool.not(b) && R.seen.absent(s, i) : Bool}, Nat.is_eq(k, i),
    e => Equal.trans(Bool, R.seen.absent(R.seen.add(s, k), i), R.seen.absent(R.seen.add(s, k), k), False{},
      Equal.cong(Nat, Bool, j => R.seen.absent(R.seen.add(s, k), j), i, k, Equal.sym(Nat, k, i, MNat.eq_of_is_eq(k, i, e))),
      Equal.cong(Maybe<&2, Unit>, Bool, R.seen.missing,
        O.OMap.get(~Nat, ~Unit, ~Nat.cmp, R.seen.ids(R.seen.add(s, k)), k), Some{Unit{}},
        CL.omap_get_put_same(~Nat, ~Unit, ~Nat.cmp, ~CP.ncmp_refl, ~CP.ncmp_eq, ~CP.ncmp_flip, ~CP.ncmp_trans,
          R.seen.ids(s), tree, k, Unit{}))),
    e => Equal.cong(Maybe<&2, Unit>, Bool, R.seen.missing,
      O.OMap.get(~Nat, ~Unit, ~Nat.cmp, R.seen.ids(R.seen.add(s, k)), i), O.OMap.get(~Nat, ~Unit, ~Nat.cmp, R.seen.ids(s), i),
      CL.omap_get_put_other_key(~Nat, ~Unit, ~Nat.cmp, ~CP.ncmp_refl, ~CP.ncmp_eq, ~CP.ncmp_flip, ~CP.ncmp_trans,
        R.seen.ids(s), tree, k, i, eq => ne_of(k, i, e)(CP.ncmp_eq(k, i, eq)), Unit{})))

def seen.node(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool, +h: Bool, +i: Bool) ->
    {((a && (b && c)) && (d && ((e && f) && (g && (h && i))))) == ((a && (b && (d && (g && e)))) && ((c && (f && h)) && i)) : Bool}:
  match a b c d e f g h i:
    case False{} _ _ _ _ _ _ _ _:
      {==}
    case True{} False{} _ _ _ _ _ _ _:
      {==}
    case True{} True{} False{} False{} _ _ _ _ _:
      {==}
    case True{} True{} False{} True{} False{} False{} False{} _ _:
      {==}
    case True{} True{} False{} True{} False{} False{} True{} _ _:
      {==}
    case True{} True{} False{} True{} False{} True{} False{} _ _:
      {==}
    case True{} True{} False{} True{} False{} True{} True{} _ _:
      {==}
    case True{} True{} False{} True{} True{} False{} False{} _ _:
      {==}
    case True{} True{} False{} True{} True{} False{} True{} _ _:
      {==}
    case True{} True{} False{} True{} True{} True{} False{} _ _:
      {==}
    case True{} True{} False{} True{} True{} True{} True{} _ _:
      {==}
    case True{} True{} True{} False{} _ _ _ _ _:
      {==}
    case True{} True{} True{} True{} False{} False{} False{} _ _:
      {==}
    case True{} True{} True{} True{} False{} False{} True{} _ _:
      {==}
    case True{} True{} True{} True{} False{} True{} False{} _ _:
      {==}
    case True{} True{} True{} True{} False{} True{} True{} _ _:
      {==}
    case True{} True{} True{} True{} True{} False{} False{} _ _:
      {==}
    case True{} True{} True{} True{} True{} False{} True{} _ _:
      {==}
    case True{} True{} True{} True{} True{} True{} False{} _ _:
      {==}
    case True{} True{} True{} True{} True{} True{} True{} _ _:
      {==}

def seen.cross(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool) ->
    {((a && b) && ((c && d) && (e && f))) == ((a && (c && e)) && (b && (d && f))) : Bool}:
  match a b c d e f:
    case False{} _ _ _ _ _:
      {==}
    case True{} False{} False{} _ _ _:
      {==}
    case True{} False{} True{} False{} False{} _:
      {==}
    case True{} False{} True{} False{} True{} _:
      {==}
    case True{} False{} True{} True{} False{} _:
      {==}
    case True{} False{} True{} True{} True{} _:
      {==}
    case True{} True{} False{} _ _ _:
      {==}
    case True{} True{} True{} False{} False{} _:
      {==}
    case True{} True{} True{} False{} True{} _:
      {==}
    case True{} True{} True{} True{} _ _:
      {==}

def seen.cons(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool) ->
    {((a && b) && (c && (d && e))) == ((a && c) && ((b && d) && e)) : Bool}:
  match a b c d e:
    case False{} _ _ _ _:
      {==}
    case True{} False{} False{} _ _:
      {==}
    case True{} False{} True{} _ _:
      {==}
    case True{} True{} _ _ _:
      {==}

def seen.assoc(+a: Bool, +b: Bool, +c: Bool) ->
    {(a && (b && c)) == ((a && b) && c) : Bool}:
  match a b c:
    case False{} _ _:
      {==}
    case True{} _ _:
      {==}

def seen.finish(+a: Bool, +b: Bool, +c: Bool) ->
    {(a && (b && c)) == (a && (c && b)) : Bool}:
  match a b c:
    case False{} _ _:
      {==}
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      {==}

def seen.heap.absent(-A: Data, +h: H.Heap<Q.Ticket<A>>, +s: R.Seen, +i: Nat, +tree: seen.tree(s)) ->
    {R.seen.absent(R.seen.heap(A, h, s), i) == R.queue.absent.heap(A, h, i) && R.seen.absent(s, i) : Bool}:
  match h:
    case H.HLeaf{}:
      {==}
    case H.HNode{n, +t, +l, +r}:
      +rs = R.seen.heap(A, r, s)
      +ls = R.seen.heap(A, l, rs)
      +rt = seen.heap.tree(A, r, s, tree)
      +x = Bool.not(Nat.is_eq(Q.id(A, t), i))
      +a = R.queue.absent.heap(A, l, i)
      +b = R.queue.absent.heap(A, r, i)
      +c = R.seen.absent(s, i)
      %seen.assoc(x, a && b, c) : {R.seen.absent(R.seen.add(ls, Q.id(A, t)), i) == _ : Bool}
      %seen.assoc(a, b, c) : {R.seen.absent(R.seen.add(ls, Q.id(A, t)), i) == x && _ : Bool}
      %seen.heap.absent(A, r, s, i, tree) : {R.seen.absent(R.seen.add(ls, Q.id(A, t)), i) == x && (a && _) : Bool}
      %seen.heap.absent(A, l, rs, i, rt) : {R.seen.absent(R.seen.add(ls, Q.id(A, t)), i) == x && _ : Bool}
      seen.add(ls, Q.id(A, t), i, seen.heap.tree(A, l, rs, rt))

def seen.list.absent(-A: Data, +xs: List<&2, Q.Ticket<A>>, +s: R.Seen, +i: Nat, +tree: seen.tree(s)) ->
    {R.seen.absent(R.seen.list(A, xs, s), i) == R.queue.absent.list(A, xs, i) && R.seen.absent(s, i) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      +rs = R.seen.list(A, rest, s)
      +x = Bool.not(Nat.is_eq(Q.id(A, t), i))
      %seen.assoc(x, R.queue.absent.list(A, rest, i), R.seen.absent(s, i)) : {R.seen.absent(R.seen.add(rs, Q.id(A, t)), i) == _ : Bool}
      %seen.list.absent(A, rest, s, i, tree) : {R.seen.absent(R.seen.add(rs, Q.id(A, t)), i) == x && _ : Bool}
      seen.add(rs, Q.id(A, t), i, seen.list.tree(A, rest, s, tree))

def seen.apart(-A: Data, h: H.Heap<Q.Ticket<A>>, +s: R.Seen) -> Bool:
  match h:
    case H.HLeaf{}:
      True{}
    case H.HNode{n, t, l, r}:
      R.seen.absent(s, Q.id(A, t)) && (seen.apart(A, l, s) && seen.apart(A, r, s))

def seen.disjoint(-A: Data, +h: H.Heap<Q.Ticket<A>>, +b: H.Heap<Q.Ticket<A>>, +s: R.Seen, +tree: seen.tree(s)) ->
    {seen.apart(A, h, R.seen.heap(A, b, s)) == R.queue.cross(A, h, b) && seen.apart(A, h, s) : Bool}:
  match h:
    case H.HLeaf{}:
      {==}
    case H.HNode{n, +t, +l, +r}:
      +i = Q.id(A, t)
      +ids = R.seen.heap(A, b, s)
      +p = R.seen.absent(ids, i) && (seen.apart(A, l, ids) && seen.apart(A, r, ids))
      +x = R.queue.absent.heap(A, b, i) && R.seen.absent(s, i)
      +y = R.queue.cross(A, l, b) && seen.apart(A, l, s)
      %seen.cross(R.queue.absent.heap(A, b, i), R.seen.absent(s, i), R.queue.cross(A, l, b),
        seen.apart(A, l, s), R.queue.cross(A, r, b), seen.apart(A, r, s)) : {p == _ : Bool}
      %seen.disjoint(A, r, b, s, tree) : {p == x && (y && _) : Bool}
      %seen.disjoint(A, l, b, s, tree) : {p == x && (_ && seen.apart(A, r, ids)) : Bool}
      %seen.heap.absent(A, b, s, i, tree) : {p == _ && (seen.apart(A, l, ids) && seen.apart(A, r, ids)) : Bool}
      {==}

# A subtree contributes no duplicates iff its own IDs are unique and
# disjoint from the input set. Insert right, left, then root.
def seen.heap.unique(-A: Data, +h: H.Heap<Q.Ticket<A>>, +s: R.Seen, +tree: seen.tree(s)) ->
    {R.seen.unique(R.seen.heap(A, h, s)) == R.queue.unique.heap(A, h) && (seen.apart(A, h, s) && R.seen.unique(s)) : Bool}:
  match h:
    case H.HLeaf{}:
      {==}
    case H.HNode{n, +t, +l, +r}:
      +i = Q.id(A, t)
      +rs = R.seen.heap(A, r, s)
      +ls = R.seen.heap(A, l, rs)
      +rt = seen.heap.tree(A, r, s, tree)
      +p = R.seen.absent(ls, i) && R.seen.unique(ls)
      +a = R.queue.absent.heap(A, l, i)
      +b = R.queue.absent.heap(A, r, i)
      +c = R.seen.absent(s, i)
      +x = a && (b && c)
      +u = R.queue.unique.heap(A, l)
      +v = R.queue.unique.heap(A, r)
      %seen.node(a, b, c, u, R.queue.cross(A, l, r), seen.apart(A, l, s), v, seen.apart(A, r, s), R.seen.unique(s)) : {p == _ : Bool}
      %seen.heap.unique(A, r, s, tree) : {p == x && (u && ((R.queue.cross(A, l, r) && seen.apart(A, l, s)) && _)) : Bool}
      %seen.disjoint(A, l, r, s, tree) : {p == x && (u && (_ && R.seen.unique(rs))) : Bool}
      %seen.heap.unique(A, l, rs, rt) : {p == x && _ : Bool}
      %seen.heap.absent(A, r, s, i, tree) : {p == (a && _) && R.seen.unique(ls) : Bool}
      %seen.heap.absent(A, l, rs, i, rt) : {p == _ && R.seen.unique(ls) : Bool}
      {==}

def seen.empty() -> R.Seen:
  R.Seen{O.OTip{}, True{}}

def seen.empty.apart(-A: Data, +h: H.Heap<Q.Ticket<A>>) -> {True{} == seen.apart(A, h, seen.empty()) : Bool}:
  match h:
    case H.HLeaf{}:
      {==}
    case H.HNode{n, t, +l, +r}:
      %seen.empty.apart(A, l) : {True{} == _ && seen.apart(A, r, seen.empty()) : Bool}
      seen.empty.apart(A, r)

def seen.right(+a: Bool) -> {a && True{} == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def seen.pending.finish(+u: Bool, +a: Bool, e: {True{} == a : Bool}) -> {u && (a && True{}) == u : Bool}:
  %e : {u && (_ && True{}) == u : Bool}
  seen.right(u)

def seen.pending(-A: Data, +h: H.Heap<Q.Ticket<A>>) ->
    {R.seen.unique(R.seen.heap(A, h, seen.empty())) == R.queue.unique.heap(A, h) : Bool}:
  +u = R.queue.unique.heap(A, h)
  +ok = R.seen.unique(R.seen.heap(A, h, seen.empty()))
  Equal.trans(Bool, ok, u && (seen.apart(A, h, seen.empty()) && True{}), u,
    seen.heap.unique(A, h, seen.empty(), {==}), seen.pending.finish(u, seen.apart(A, h, seen.empty()), seen.empty.apart(A, h)))

def seen.all(-A: Data, h: H.Heap<Q.Ticket<A>>, xs: List<&2, Q.Ticket<A>>) -> R.Seen:
  R.seen.list(A, xs, R.seen.heap(A, h, seen.empty()))

def seen.absent(-A: Data, +h: H.Heap<Q.Ticket<A>>, +xs: List<&2, Q.Ticket<A>>, +i: Nat) ->
    {R.seen.absent(seen.all(A, h, xs), i) == R.queue.absent.list(A, xs, i) && R.queue.absent.heap(A, h, i) : Bool}:
  +p = R.seen.absent(seen.all(A, h, xs), i)
  +a = R.queue.absent.list(A, xs, i)
  %seen.right(R.queue.absent.heap(A, h, i)) : {p == a && _ : Bool}
  %seen.heap.absent(A, h, seen.empty(), i, {==}) : {p == a && _ : Bool}
  seen.list.absent(A, xs, R.seen.heap(A, h, seen.empty()), i, seen.heap.tree(A, h, seen.empty(), {==}))

def seen.running(-A: Data, +xs: List<&2, Q.Ticket<A>>, +h: H.Heap<Q.Ticket<A>>) ->
    {R.seen.unique(seen.all(A, h, xs)) == R.queue.unique.list(A, xs) && (R.queue.apart(A, xs, h) && R.queue.unique.heap(A, h)) : Bool}:
  match xs:
    case Nil{}:
      seen.pending(A, h)
    case Con{+t, +rest}:
      +i = Q.id(A, t)
      +rs = seen.all(A, h, rest)
      +p = R.seen.absent(rs, i) && R.seen.unique(rs)
      +a = R.queue.absent.list(A, rest, i)
      +b = R.queue.absent.heap(A, h, i)
      %seen.cons(a, b, R.queue.unique.list(A, rest), R.queue.apart(A, rest, h), R.queue.unique.heap(A, h)) : {p == _ : Bool}
      %seen.running(A, rest, h) : {p == (a && b) && _ : Bool}
      %seen.absent(A, h, rest, i) : {p == _ && R.seen.unique(rs) : Bool}
      {==}

def seen.unique(-A: Data, +h: H.Heap<Q.Ticket<A>>, +xs: List<&2, Q.Ticket<A>>) ->
    {R.seen.unique(seen.all(A, h, xs)) == R.queue.unique.list(A, xs) && (R.queue.unique.heap(A, h) && R.queue.apart(A, xs, h)) : Bool}:
  %seen.finish(R.queue.unique.list(A, xs), R.queue.apart(A, xs, h), R.queue.unique.heap(A, h)) :
    {R.seen.unique(seen.all(A, h, xs)) == _ : Bool}
  seen.running(A, xs, h)

def seen.swap(+a: Bool, +b: Bool) ->
    {(a && b) == (b && a) : Bool}:
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def seen.missing(-A: Data, +h: H.Heap<Q.Ticket<A>>, +xs: List<&2, Q.Ticket<A>>, +i: Nat) ->
    {R.seen.absent(seen.all(A, h, xs), i) == R.queue.absent.heap(A, h, i) && R.queue.absent.list(A, xs, i) : Bool}:
  %seen.swap(R.queue.absent.list(A, xs, i), R.queue.absent.heap(A, h, i)) :
    {R.seen.absent(seen.all(A, h, xs), i) == _ : Bool}
  seen.absent(A, h, xs, i)

def seen.entries(-A: Data, +es: List<&2, M.Entry<Nat, R.Dead<A>>>, +h: H.Heap<Q.Ticket<A>>, +xs: List<&2, Q.Ticket<A>>) ->
    {R.seen.entries(A, es, seen.all(A, h, xs)) == R.registry.entries(A, es, h, xs) : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{M.Entry{+k, R.Dead{+t, w, at}}, +rest}:
      +ids = seen.all(A, h, xs)
      +a = Nat.is_eq(k, Q.id(A, t))
      +b = R.queue.absent.heap(A, h, k)
      +c = R.queue.absent.list(A, xs, k)
      +d = R.seen.entries(A, rest, ids)
      +p = a && (R.seen.absent(ids, k) && d)
      %seen.entries(A, rest, h, xs) : {p == a && (b && (c && _)) : Bool}
      %Equal.sym(Bool, b && (c && d), (b && c) && d, seen.assoc(b, c, d)) : {p == a && _ : Bool}
      %seen.missing(A, h, xs, k) : {p == a && (_ && d) : Bool}
      {==}

def seen.graves(-A: Data, +ds: R.Graves(A), +h: H.Heap<Q.Ticket<A>>, +xs: List<&2, Q.Ticket<A>>) ->
    {R.seen.graves(A, ds, seen.all(A, h, xs)) == R.registry.graves(A, ds, h, xs) : Bool}:
  match ds:
    case M.HNil{}:
      {==}
    case M.HLeaf{hash, es}:
      seen.entries(A, es, h, xs)
    case M.HBranch{+lo, +hi}:
      +a = R.seen.graves(A, lo, seen.all(A, h, xs))
      +b = R.seen.graves(A, hi, seen.all(A, h, xs))
      %seen.graves(A, lo, h, xs) : {a && b == _ && R.registry.graves(A, hi, h, xs) : Bool}
      %seen.graves(A, hi, h, xs) : {a && b == a && _ : Bool}
      {==}

# Reference reverse coverage check: no retry key is orphaned.
def seen.live(-A: Data, +ts: R.Tries(), +h: H.Heap<Q.Ticket<A>>, +xs: List<&2, Q.Ticket<A>>) ->
    {R.seen.live(ts, seen.all(A, h, xs)) == R.tries.live(A, ts, h, xs) : Bool}:
  match ts:
    case O.OTip{}:
      {==}
    case O.OBin{n, +k, t, +lo, +hi}:
      +ids = seen.all(A, h, xs)
      +a = Bool.not(R.seen.absent(ids, k))
      +b = R.seen.live(lo, ids)
      +p = a && (b && R.seen.live(hi, ids))
      %seen.missing(A, h, xs, k) : {p == Bool.not(_) && (R.tries.live(A, lo, h, xs) && R.tries.live(A, hi, h, xs)) : Bool}
      %seen.live(A, lo, h, xs) : {p == a && (_ && R.tries.live(A, hi, h, xs)) : Bool}
      %seen.live(A, hi, h, xs) : {p == a && (b && _) : Bool}
      {==}

def seen.coverage(-A: Data, +h: H.Heap<Q.Ticket<A>>, +run: List<&2, Q.Ticket<A>>, +ts: R.Tries(),
    e: {CL.searchtree(~Nat, ~R.Try, ~Nat.cmp, ts) && (R.tries.sized(ts) && (R.tries.heap(A, h, ts) &&
      (R.tries.list(A, run, ts) && R.seen.live(ts, seen.all(A, h, run))))) == True{} : Bool}) ->
    {CL.searchtree(~Nat, ~R.Try, ~Nat.cmp, ts) && (R.tries.sized(ts) && (R.tries.heap(A, h, ts) &&
      (R.tries.list(A, run, ts) && R.tries.live(A, ts, h, run)))) == True{} : Bool}:
  %seen.live(A, ts, h, run) : {CL.searchtree(~Nat, ~R.Try, ~Nat.cmp, ts) && (R.tries.sized(ts) &&
    (R.tries.heap(A, h, ts) && (R.tries.list(A, run, ts) && _))) == True{} : Bool}
  e
def queue.absent.heap(-A: Data, +h: H.Heap<Q.Ticket<A>>, +i: Nat,
    +e: {R.queue.absent.heap(A, h, i) == True{} : Bool}) -> QL.absent.heap(A, h, i):
  match h:
    case H.HLeaf{}:
      Unit{}
    case H.HNode{n, +t, +l, +r}:
      +tail = MBool.eq_true_of_and_right(Bool.not(Nat.is_eq(Q.id(A, t), i)),
        R.queue.absent.heap(A, l, i) && R.queue.absent.heap(A, r, i), e)
      QL.Both{queue.not.false(Nat.is_eq(Q.id(A, t), i),
        MBool.eq_true_of_and_left(Bool.not(Nat.is_eq(Q.id(A, t), i)),
          R.queue.absent.heap(A, l, i) && R.queue.absent.heap(A, r, i), e)),
        QL.Both{queue.absent.heap(A, l, i, MBool.eq_true_of_and_left(R.queue.absent.heap(A, l, i), R.queue.absent.heap(A, r, i), tail)),
          queue.absent.heap(A, r, i, MBool.eq_true_of_and_right(R.queue.absent.heap(A, l, i), R.queue.absent.heap(A, r, i), tail))}}

def queue.cross(-A: Data, +a: H.Heap<Q.Ticket<A>>, +b: H.Heap<Q.Ticket<A>>,
    +e: {R.queue.cross(A, a, b) == True{} : Bool}) -> heap.cross(A, a, b):
  match a:
    case H.HLeaf{}:
      Unit{}
    case H.HNode{n, +t, +l, +r}:
      +tail = MBool.eq_true_of_and_right(R.queue.absent.heap(A, b, Q.id(A, t)),
        R.queue.cross(A, l, b) && R.queue.cross(A, r, b), e)
      QL.Both{queue.absent.heap(A, b, Q.id(A, t),
        MBool.eq_true_of_and_left(R.queue.absent.heap(A, b, Q.id(A, t)), R.queue.cross(A, l, b) && R.queue.cross(A, r, b), e)),
        QL.Both{queue.cross(A, l, b, MBool.eq_true_of_and_left(R.queue.cross(A, l, b), R.queue.cross(A, r, b), tail)),
          queue.cross(A, r, b, MBool.eq_true_of_and_right(R.queue.cross(A, l, b), R.queue.cross(A, r, b), tail))}}

def queue.unique.heap(-A: Data, +h: H.Heap<Q.Ticket<A>>,
    +e: {R.queue.unique.heap(A, h) == True{} : Bool}) -> heap.unique(A, h):
  match h:
    case H.HLeaf{}:
      Unit{}
    case H.HNode{n, +t, +l, +r}:
      +i = Q.id(A, t)
      +tail = MBool.eq_true_of_and_right(R.queue.absent.heap(A, l, i),
        R.queue.absent.heap(A, r, i) && (R.queue.unique.heap(A, l) && (R.queue.unique.heap(A, r) && R.queue.cross(A, l, r))), e)
      +trees = MBool.eq_true_of_and_right(R.queue.absent.heap(A, r, i),
        R.queue.unique.heap(A, l) && (R.queue.unique.heap(A, r) && R.queue.cross(A, l, r)), tail)
      +right = MBool.eq_true_of_and_right(R.queue.unique.heap(A, l), R.queue.unique.heap(A, r) && R.queue.cross(A, l, r), trees)
      QL.Both{queue.absent.heap(A, l, i, MBool.eq_true_of_and_left(R.queue.absent.heap(A, l, i),
        R.queue.absent.heap(A, r, i) && (R.queue.unique.heap(A, l) && (R.queue.unique.heap(A, r) && R.queue.cross(A, l, r))), e)),
        QL.Both{queue.absent.heap(A, r, i, MBool.eq_true_of_and_left(R.queue.absent.heap(A, r, i),
          R.queue.unique.heap(A, l) && (R.queue.unique.heap(A, r) && R.queue.cross(A, l, r)), tail)),
          QL.Both{queue.unique.heap(A, l, MBool.eq_true_of_and_left(R.queue.unique.heap(A, l), R.queue.unique.heap(A, r) && R.queue.cross(A, l, r), trees)),
            QL.Both{queue.unique.heap(A, r, MBool.eq_true_of_and_left(R.queue.unique.heap(A, r), R.queue.cross(A, l, r), right)),
              queue.cross(A, l, r, MBool.eq_true_of_and_right(R.queue.unique.heap(A, r), R.queue.cross(A, l, r), right))}}}}

def queue.absent.list(-A: Data, +xs: List<&2, Q.Ticket<A>>, +i: Nat,
    +e: {R.queue.absent.list(A, xs, i) == True{} : Bool}) -> QL.absent.list(A, xs, i):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      QL.Both{queue.not.false(Nat.is_eq(Q.id(A, t), i),
        MBool.eq_true_of_and_left(Bool.not(Nat.is_eq(Q.id(A, t), i)), R.queue.absent.list(A, rest, i), e)),
        queue.absent.list(A, rest, i, MBool.eq_true_of_and_right(Bool.not(Nat.is_eq(Q.id(A, t), i)), R.queue.absent.list(A, rest, i), e))}

def queue.unique.list(-A: Data, +xs: List<&2, Q.Ticket<A>>,
    +e: {R.queue.unique.list(A, xs) == True{} : Bool}) -> flights.distinct(A, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      QL.Both{queue.absent.list(A, rest, Q.id(A, t),
        MBool.eq_true_of_and_left(R.queue.absent.list(A, rest, Q.id(A, t)), R.queue.unique.list(A, rest), e)),
        queue.unique.list(A, rest, MBool.eq_true_of_and_right(R.queue.absent.list(A, rest, Q.id(A, t)), R.queue.unique.list(A, rest), e))}

def queue.apart(-A: Data, +xs: List<&2, Q.Ticket<A>>, +h: H.Heap<Q.Ticket<A>>,
    +e: {R.queue.apart(A, xs, h) == True{} : Bool}) -> flights.apart(A, xs, h):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      QL.Both{queue.absent.heap(A, h, Q.id(A, t),
        MBool.eq_true_of_and_left(R.queue.absent.heap(A, h, Q.id(A, t)), R.queue.apart(A, rest, h), e)),
        queue.apart(A, rest, h, MBool.eq_true_of_and_right(R.queue.absent.heap(A, h, Q.id(A, t)), R.queue.apart(A, rest, h), e))}

def queue.ids(-A: Data, +s: R.State<A>) -> Data:
  QL.Both<flights.distinct(A, Q.running(A, R.queue(A, s))),
    QL.Both<heap.unique(A, Q.pending(A, R.queue(A, s))),
      flights.apart(A, Q.running(A, R.queue(A, s)), Q.pending(A, R.queue(A, s)))>>

def queue.unique.ids(-A: Data, +s: R.State<A>, +e: {R.queue.unique(A, s) == True{} : Bool}) -> queue.ids(A, s):
  match s:
    case R.State{Q.State{n, +h, +run}, ts, ds, bs}:
      +e = Equal.trans(Bool, R.queue.unique.list(A, run) && (R.queue.unique.heap(A, h) && R.queue.apart(A, run, h)),
        R.seen.unique(seen.all(A, h, run)), True{}, Equal.sym(Bool, R.seen.unique(seen.all(A, h, run)),
          R.queue.unique.list(A, run) && (R.queue.unique.heap(A, h) && R.queue.apart(A, run, h)), seen.unique(A, h, run)), e)
      +tail = MBool.eq_true_of_and_right(R.queue.unique.list(A, run), R.queue.unique.heap(A, h) && R.queue.apart(A, run, h), e)
      QL.Both{queue.unique.list(A, run, MBool.eq_true_of_and_left(R.queue.unique.list(A, run), R.queue.unique.heap(A, h) && R.queue.apart(A, run, h), e)),
        QL.Both{queue.unique.heap(A, h, MBool.eq_true_of_and_left(R.queue.unique.heap(A, h), R.queue.apart(A, run, h), tail)),
          queue.apart(A, run, h, MBool.eq_true_of_and_right(R.queue.unique.heap(A, h), R.queue.apart(A, run, h), tail))}}

def queue.kept(-A: Data, ok: Bool, +s: R.State<A>, e: {R.queue.valid(A, s) == ok : Bool}) ->
    decoded.maybe(R.State<A>, t => queue.ids(A, t), R.rd.queue.keep(A, ok, s)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      e = MBool.eq_true_of_and_left(
        R.queue.unique(A, s) && (R.fresh(A, s) && (R.registry.valid(A, s) && R.queue.heap.valid(A, s))),
        R.tries.valid(A, s), e)
      queue.unique.ids(A, s, MBool.eq_true_of_and_left(R.queue.unique(A, s), R.fresh(A, s) && (R.registry.valid(A, s) && R.queue.heap.valid(A, s)), e))

def queue.decoded(-A: Data, m: Maybe<&2, R.State<A>>) ->
    decoded.maybe(R.State<A>, s => queue.ids(A, s), R.rd.queue(A, m)):
  match m:
    case None{}:
      Unit{}
    case Some{+s}:
      queue.kept(A, R.queue.valid(A, s), s, {==})

def queue.rec(-A: Data, r: R.Rec<A>) -> Data:
  match r:
    case R.Snap{s}:
      queue.ids(A, s)
    case R.Do{op}:
      Unit

def queue.snapped(-A: Data, m: Maybe<&2, R.State<A>>, e: decoded.maybe(R.State<A>, s => queue.ids(A, s), m)) ->
    decoded.maybe(R.Rec<A>, r => queue.rec(A, r), R.decode.snapped(A, m)):
  match m:
    case None{}:
      Unit{}
    case Some{s}:
      e

def queue.snap(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes) ->
    decoded.maybe(R.Rec<A>, r => queue.rec(A, r), R.decode.snapped(A, R.decode.snap(~A, ~pdec, b))):
  match b:
    case Bytes.Bytes{+len, buf}:
      +m = R.rd.done(R.State<A>, len, R.rd.state(~A, ~pdec, U32.to_nat((len / 4 + 1 : U32)))(R.Rd{Bytes.Bytes{len, buf}, 4}))
      queue.snapped(A, R.rd.queue(A, m), queue.decoded(A, m))

def queue.did(-A: Data, m: Maybe<&2, R.Op<A>>) ->
    decoded.maybe(R.Rec<A>, r => queue.rec(A, r), R.decode.did(A, m)):
  match m:
    case None{}:
      Unit{}
    case Some{op}:
      Unit{}

def queue.if(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, snap: Bool, b: Bytes.Bytes) ->
    decoded.maybe(R.Rec<A>, r => queue.rec(A, r), R.decode.rec.if(~A, ~pdec, snap, b)):
  match snap:
    case True{}:
      queue.snap(~A, ~pdec, b)
    case False{}:
      queue.did(A, R.decode(~A, ~pdec, b))

def queue.tag(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, pair: Bytes.Bytes & U32) ->
    decoded.maybe(R.Rec<A>, r => queue.rec(A, r), R.decode.rec.tag(~A, ~pdec, pair)):
  match pair:
    case (b, +tag):
      queue.if(~A, ~pdec, U32.is_eq(tag, 14), b)

def snapshot.queue.ids(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>,
    e: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>}) -> queue.ids(A, s):
  %e : decoded.maybe(R.Rec<A>, r => queue.rec(A, r), _)
  queue.tag(~A, ~pdec, R.get.u32(Bytes.get.u32le(b, 0)))


def recovery.state(~A: Data, run: List<&2, Q.Ticket<A>>, +now: Nat, n: Nat,
    h: H.Heap<Q.Ticket<A>>, ts: R.Tries(), ds: R.Graves(A), bs: R.Breakers()) -> R.State<A>:
  match run:
    case Nil{}:
      R.State{Q.State{n, h, Nil{}}, ts, ds, bs}
    case Con{Q.Ticket{+i, old, x}, rest}:
      recovery.state(~A, rest, now, n, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), Q.Ticket{i, now, x}, h),
        R.tries.bump(ts, i), ds, bs)

def recovery.ops(-A: Data, run: List<&2, Q.Ticket<A>>, +now: Nat) -> List<&2, R.Op<A>>:
  match run:
    case Nil{}:
      Nil{}
    case Con{Q.Ticket{i, old, x}, rest}:
      R.Requeue{i, now} <> recovery.ops(A, rest, now)

def recovery.head(~A: Data, +i: Nat, +old: Nat, +x: A, +rest: List<&2, Q.Ticket<A>>, +now: Nat, +n: Nat,
    +h: H.Heap<Q.Ticket<A>>, +ts: R.Tries(), +ds: R.Graves(A), +bs: R.Breakers(), absent: QL.absent.list(A, rest, i)) ->
    {R.step(~A, R.State{Q.State{n, h, Q.Ticket{i, old, x} <> rest}, ts, ds, bs}, R.Requeue{i, now}) ==
      R.State{Q.State{n, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), Q.Ticket{i, now, x}, h), rest},
        R.tries.bump(ts, i), ds, bs} : R.State<A>}:
  %Equal.sym(Bool, Nat.is_eq(i, i), True{}, MNat.is_eq_refl(i)) :
    {R.step.requeued(A, Q.requeue.completed(~A, Q.complete.taken(A,
      Q.take.keep(A, _, Q.Ticket{i, old, x}, Q.take.list(A, rest, i)), n, h), now), R.tries.bump(ts, i), ds, bs) ==
      R.State{Q.State{n, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), Q.Ticket{i, now, x}, h), rest},
        R.tries.bump(ts, i), ds, bs} : R.State<A>}
  %Equal.sym(Q.Taken<A>, Q.take.list(A, rest, i), Q.Taken{rest, None{}}, loop.take.idle(A, rest, i, absent)) :
    {R.step.requeued(A, Q.requeue.completed(~A, Q.complete.taken(A,
      Q.take.keep(A, True{}, Q.Ticket{i, old, x}, _), n, h), now), R.tries.bump(ts, i), ds, bs) ==
      R.State{Q.State{n, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), Q.Ticket{i, now, x}, h), rest},
        R.tries.bump(ts, i), ds, bs} : R.State<A>}
  {==}

def recovery.live(~A: Data, +run: List<&2, Q.Ticket<A>>, +now: Nat, +n: Nat,
    +h: H.Heap<Q.Ticket<A>>, +ts: R.Tries(), +ds: R.Graves(A), +bs: R.Breakers(), distinct: flights.distinct(A, run)) ->
    {Laws.live(~A, recovery.ops(A, run, now), R.State{Q.State{n, h, run}, ts, ds, bs}) ==
      recovery.state(~A, run, now, n, h, ts, ds, bs) : R.State<A>}:
  match run:
    case Nil{}:
      {==}
    case Con{Q.Ticket{+i, +old, +x}, +rest}:
      QL.Both{absent, tail} = distinct
      %Equal.sym(R.State<A>,
        R.step(~A, R.State{Q.State{n, h, Q.Ticket{i, old, x} <> rest}, ts, ds, bs}, R.Requeue{i, now}),
        R.State{Q.State{n, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), Q.Ticket{i, now, x}, h), rest}, R.tries.bump(ts, i), ds, bs},
        recovery.head(~A, i, old, x, rest, now, n, h, ts, ds, bs, absent)) :
        {Laws.live(~A, recovery.ops(A, rest, now), _) == recovery.state(~A, run, now, n, h, ts, ds, bs) : R.State<A>}
      recovery.live(~A, rest, now, n, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), Q.Ticket{i, now, x}, h),
        R.tries.bump(ts, i), ds, bs, tail)

def recovery.ids(~A: Data, +run: List<&2, Q.Ticket<A>>, +now: Nat, +n: Nat,
    +h: H.Heap<Q.Ticket<A>>, +ts: R.Tries(), +ds: R.Graves(A), +bs: R.Breakers(),
    distinct: flights.distinct(A, run), unique: heap.unique(A, h), apart: flights.apart(A, run, h), p: Res.Pool) ->
    loop.ids(A, R.Loop{p, recovery.state(~A, run, now, n, h, ts, ds, bs), Nil{}}):
  match run:
    case Nil{}:
      QL.Both{Unit{}, QL.Both{unique, Unit{}}}
    case Con{Q.Ticket{+i, old, +x}, +rest}:
      QL.Both{+absent, tail} = distinct
      QL.Both{eh, more} = apart
      recovery.ids(~A, rest, now, n, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), Q.Ticket{i, now, x}, h),
        R.tries.bump(ts, i), ds, bs, tail, heap.push.unique(~A, Q.Ticket{i, now, x}, h, unique, eh),
        flights.apart.push(~A, rest, h, i, now, x, more, absent), p)

def recovery.from.ids(~A: Data, +s: R.State<A>, +now: Nat, p: Res.Pool, ids: queue.ids(A, s)) ->
    loop.ids(A, R.Loop{p, Laws.live(~A, recovery.ops(A, Q.running(A, R.queue(A, s)), now), R.calm(A, s)), Nil{}}):
  match s:
    case R.State{Q.State{+n, +h, +run}, +ts, +ds, +bs}:
      QL.Both{+distinct, QL.Both{unique, apart}} = ids
      %Equal.sym(R.State<A>,
        Laws.live(~A, recovery.ops(A, run, now), R.calm(A, R.State{Q.State{n, h, run}, ts, ds, bs})),
        recovery.state(~A, run, now, n, h, ts, ds, R.calm.map(bs)),
        recovery.live(~A, run, now, n, h, ts, ds, R.calm.map(bs), distinct)) :
        loop.ids(A, R.Loop{p, _, Nil{}})
      recovery.ids(~A, run, now, n, h, ts, ds, R.calm.map(bs), distinct, unique, apart, p)

def snapshot.recovery.ids(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>, now: Nat, p: Res.Pool,
    e: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>}) ->
    loop.ids(A, R.Loop{p, Laws.live(~A, recovery.ops(A, Q.running(A, R.queue(A, s)), now), R.calm(A, s)), Nil{}}):
  recovery.from.ids(~A, s, now, p, snapshot.queue.ids(~A, ~pdec, b, s, e))

def fresh.checked(-A: Data, +s: R.State<A>) -> Data:
  QL.Both<queue.ids(A, s), QL.Both<{R.fresh(A, s) == True{} : Bool},
    QL.Both<{R.registry.valid(A, s) == True{} : Bool},
      QL.Both<{R.queue.heap.valid(A, s) == True{} : Bool}, {R.tries.valid(A, s) == True{} : Bool}>>>>

def fresh.kept(-A: Data, ok: Bool, +s: R.State<A>, +e: {R.queue.valid(A, s) == ok : Bool}) ->
    decoded.maybe(R.State<A>, t => fresh.checked(A, t), R.rd.queue.keep(A, ok, s)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      +retry = MBool.eq_true_of_and_right(
        R.queue.unique(A, s) && (R.fresh(A, s) && (R.registry.valid(A, s) && R.queue.heap.valid(A, s))),
        R.tries.valid(A, s), e)
      +e = MBool.eq_true_of_and_left(
        R.queue.unique(A, s) && (R.fresh(A, s) && (R.registry.valid(A, s) && R.queue.heap.valid(A, s))),
        R.tries.valid(A, s), e)
      +tail = MBool.eq_true_of_and_right(R.queue.unique(A, s), R.fresh(A, s) && (R.registry.valid(A, s) && R.queue.heap.valid(A, s)), e)
      +checks = MBool.eq_true_of_and_right(R.fresh(A, s), R.registry.valid(A, s) && R.queue.heap.valid(A, s), tail)
      QL.Both{queue.unique.ids(A, s, MBool.eq_true_of_and_left(R.queue.unique(A, s), R.fresh(A, s) && (R.registry.valid(A, s) && R.queue.heap.valid(A, s)), e)),
        QL.Both{MBool.eq_true_of_and_left(R.fresh(A, s), R.registry.valid(A, s) && R.queue.heap.valid(A, s), tail),
          QL.Both{MBool.eq_true_of_and_left(R.registry.valid(A, s), R.queue.heap.valid(A, s), checks),
            QL.Both{MBool.eq_true_of_and_right(R.registry.valid(A, s), R.queue.heap.valid(A, s), checks), retry}}}}

def fresh.decoded(-A: Data, m: Maybe<&2, R.State<A>>) ->
    decoded.maybe(R.State<A>, s => fresh.checked(A, s), R.rd.queue(A, m)):
  match m:
    case None{}:
      Unit{}
    case Some{+s}:
      fresh.kept(A, R.queue.valid(A, s), s, {==})

def fresh.rec(-A: Data, r: R.Rec<A>) -> Data:
  match r:
    case R.Snap{s}:
      fresh.checked(A, s)
    case R.Do{op}:
      Unit

def fresh.snapped(-A: Data, m: Maybe<&2, R.State<A>>,
    e: decoded.maybe(R.State<A>, s => fresh.checked(A, s), m)) ->
    decoded.maybe(R.Rec<A>, r => fresh.rec(A, r), R.decode.snapped(A, m)):
  match m:
    case None{}:
      Unit{}
    case Some{s}:
      e

def fresh.snap(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes) ->
    decoded.maybe(R.Rec<A>, r => fresh.rec(A, r), R.decode.snapped(A, R.decode.snap(~A, ~pdec, b))):
  match b:
    case Bytes.Bytes{+len, buf}:
      +m = R.rd.done(R.State<A>, len, R.rd.state(~A, ~pdec, U32.to_nat((len / 4 + 1 : U32)))(R.Rd{Bytes.Bytes{len, buf}, 4}))
      fresh.snapped(A, R.rd.queue(A, m), fresh.decoded(A, m))

def fresh.did(-A: Data, m: Maybe<&2, R.Op<A>>) ->
    decoded.maybe(R.Rec<A>, r => fresh.rec(A, r), R.decode.did(A, m)):
  match m:
    case None{}:
      Unit{}
    case Some{op}:
      Unit{}

def fresh.if(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, snap: Bool, b: Bytes.Bytes) ->
    decoded.maybe(R.Rec<A>, r => fresh.rec(A, r), R.decode.rec.if(~A, ~pdec, snap, b)):
  match snap:
    case True{}:
      fresh.snap(~A, ~pdec, b)
    case False{}:
      fresh.did(A, R.decode(~A, ~pdec, b))

def fresh.tag(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, pair: Bytes.Bytes & U32) ->
    decoded.maybe(R.Rec<A>, r => fresh.rec(A, r), R.decode.rec.tag(~A, ~pdec, pair)):
  match pair:
    case (b, +tag):
      fresh.if(~A, ~pdec, U32.is_eq(tag, 14), b)

def snapshot.checked(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>,
    e: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>}) -> fresh.checked(A, s):
  %e : decoded.maybe(R.Rec<A>, r => fresh.rec(A, r), _)
  fresh.tag(~A, ~pdec, R.get.u32(Bytes.get.u32le(b, 0)))

def fresh.checked.right(-A: Data, +s: R.State<A>, e: fresh.checked(A, s)) -> {R.fresh(A, s) == True{} : Bool}:
  match e:
    case QL.Both{ids, QL.Both{fresh, checks}}:
      fresh

def snapshot.fresh(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>,
    e: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>}) -> {R.fresh(A, s) == True{} : Bool}:
  fresh.checked.right(A, s, snapshot.checked(~A, ~pdec, b, s, e))

def fresh.ticket(-A: Data, +n: Nat, t: Q.Ticket<A>) -> Data:
  {Nat.is_lt(Q.id(A, t), n) == True{} : Bool}

def fresh.heap(-A: Data, +h: H.Heap<Q.Ticket<A>>, +n: Nat,
    +e: {R.fresh.heap(A, h, n) == True{} : Bool}) -> QL.all.heap(A, fresh.ticket(A, n), h):
  match h:
    case H.HLeaf{}:
      Unit{}
    case H.HNode{size, +t, +l, +r}:
      +tail = MBool.eq_true_of_and_right(Nat.is_lt(Q.id(A, t), n), R.fresh.heap(A, l, n) && R.fresh.heap(A, r, n), e)
      QL.Both{MBool.eq_true_of_and_left(Nat.is_lt(Q.id(A, t), n), R.fresh.heap(A, l, n) && R.fresh.heap(A, r, n), e),
        QL.Both{fresh.heap(A, l, n, MBool.eq_true_of_and_left(R.fresh.heap(A, l, n), R.fresh.heap(A, r, n), tail)),
          fresh.heap(A, r, n, MBool.eq_true_of_and_right(R.fresh.heap(A, l, n), R.fresh.heap(A, r, n), tail))}}

def fresh.heap.bool(-A: Data, +h: H.Heap<Q.Ticket<A>>, +n: Nat,
    e: QL.all.heap(A, fresh.ticket(A, n), h)) -> {R.fresh.heap(A, h, n) == True{} : Bool}:
  match h:
    case H.HLeaf{}:
      {==}
    case H.HNode{size, +t, +l, +r}:
      QL.Both{head, QL.Both{left, right}} = e
      MBool.and_eq_true(Nat.is_lt(Q.id(A, t), n), R.fresh.heap(A, l, n) && R.fresh.heap(A, r, n), head,
        MBool.and_eq_true(R.fresh.heap(A, l, n), R.fresh.heap(A, r, n), fresh.heap.bool(A, l, n, left), fresh.heap.bool(A, r, n, right)))

def fresh.push(~A: Data, +h: H.Heap<Q.Ticket<A>>, +n: Nat, +t: Q.Ticket<A>,
    head: fresh.ticket(A, n, t), tail: {R.fresh.heap(A, h, n) == True{} : Bool}) ->
    {R.fresh.heap(A, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), t, h), n) == True{} : Bool}:
  fresh.heap.bool(A, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), t, h), n,
    heap.push.all(~A, fresh.ticket(A, n), t, h, head, fresh.heap(A, h, n, tail)))

def recovery.fresh(~A: Data, +run: List<&2, Q.Ticket<A>>, +now: Nat, +n: Nat,
    +h: H.Heap<Q.Ticket<A>>, +ts: R.Tries(), +ds: R.Graves(A), +bs: R.Breakers(),
    +eh: {R.fresh.heap(A, h, n) == True{} : Bool}, +er: {R.fresh.list(A, run, n) == True{} : Bool},
    ed: {R.fresh.graves(A, ds, n) == True{} : Bool}) ->
    {R.fresh(A, recovery.state(~A, run, now, n, h, ts, ds, bs)) == True{} : Bool}:
  match run:
    case Nil{}:
      MBool.and_eq_true(R.fresh.heap(A, h, n), True{} && R.fresh.graves(A, ds, n), eh, ed)
    case Con{Q.Ticket{+i, old, +x}, +rest}:
      recovery.fresh(~A, rest, now, n, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), Q.Ticket{i, now, x}, h),
        R.tries.bump(ts, i), ds, bs,
        fresh.push(~A, h, n, Q.Ticket{i, now, x}, MBool.eq_true_of_and_left(Nat.is_lt(i, n), R.fresh.list(A, rest, n), er), eh),
        MBool.eq_true_of_and_right(Nat.is_lt(i, n), R.fresh.list(A, rest, n), er), ed)

def recovery.from.fresh(~A: Data, +s: R.State<A>, +now: Nat, ids: queue.ids(A, s),
    +e: {R.fresh(A, s) == True{} : Bool}) ->
    {R.fresh(A, Laws.live(~A, recovery.ops(A, Q.running(A, R.queue(A, s)), now), R.calm(A, s))) == True{} : Bool}:
  match s:
    case R.State{Q.State{+n, +h, +run}, +ts, +ds, +bs}:
      QL.Both{distinct, rest} = ids
      +tail = MBool.eq_true_of_and_right(R.fresh.heap(A, h, n), R.fresh.list(A, run, n) && R.fresh.graves(A, ds, n), e)
      %Equal.sym(R.State<A>,
        Laws.live(~A, recovery.ops(A, run, now), R.calm(A, R.State{Q.State{n, h, run}, ts, ds, bs})),
        recovery.state(~A, run, now, n, h, ts, ds, R.calm.map(bs)),
        recovery.live(~A, run, now, n, h, ts, ds, R.calm.map(bs), distinct)) :
        {R.fresh(A, _) == True{} : Bool}
      recovery.fresh(~A, run, now, n, h, ts, ds, R.calm.map(bs),
        MBool.eq_true_of_and_left(R.fresh.heap(A, h, n), R.fresh.list(A, run, n) && R.fresh.graves(A, ds, n), e),
        MBool.eq_true_of_and_left(R.fresh.list(A, run, n), R.fresh.graves(A, ds, n), tail),
        MBool.eq_true_of_and_right(R.fresh.list(A, run, n), R.fresh.graves(A, ds, n), tail))

def recovery.checked(~A: Data, +s: R.State<A>, now: Nat, e: fresh.checked(A, s)) ->
    {R.fresh(A, Laws.live(~A, recovery.ops(A, Q.running(A, R.queue(A, s)), now), R.calm(A, s))) == True{} : Bool}:
  match e:
    case QL.Both{ids, QL.Both{fresh, registry}}:
      recovery.from.fresh(~A, s, now, ids, fresh)

def snapshot.recovery.fresh(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>, now: Nat,
    +e: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>}) ->
    {R.fresh(A, Laws.live(~A, recovery.ops(A, Q.running(A, R.queue(A, s)), now), R.calm(A, s))) == True{} : Bool}:
  recovery.checked(~A, s, now, snapshot.checked(~A, ~pdec, b, s, e))

def enqueue.assigned(-A: Data, r: Q.State<A> & Nat) -> Nat:
  (s, i) = r
  i

def enqueue.next(~A: Data, +s: R.State<A>, d: Nat, x: A) ->
    {enqueue.assigned(A, Q.enqueue(~A, d, x, R.queue(A, s))) == Q.next_id(A, R.queue(A, s)) : Nat}:
  match s:
    case R.State{Q.State{n, h, run}, ts, ds, bs}:
      {==}

def snapshot.enqueue.fresh(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>, d: Nat, x: A,
    e: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>}) ->
    QL.Both<{enqueue.assigned(A, Q.enqueue(~A, d, x, R.queue(A, s))) == Q.next_id(A, R.queue(A, s)) : Nat},
      {R.fresh(A, s) == True{} : Bool}>:
  QL.Both{enqueue.next(~A, s, d, x), snapshot.fresh(~A, ~pdec, b, s, e)}

def registry.checked(-A: Data, +s: R.State<A>, e: fresh.checked(A, s)) -> {R.registry.valid(A, s) == True{} : Bool}:
  match e:
    case QL.Both{ids, QL.Both{fresh, QL.Both{registry, heap}}}:
      registry

def snapshot.registry(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>,
    e: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>}) -> {R.registry.valid(A, s) == True{} : Bool}:
  registry.checked(A, s, snapshot.checked(~A, ~pdec, b, s, e))

def registry.hit(-A: Data, +h: H.Heap<Q.Ticket<A>>, +run: List<&2, Q.Ticket<A>>, +i: Nat, m: Maybe<&2, R.Dead<A>>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{R.Dead{t, w, at}}:
      QL.Both<{i == Q.id(A, t) : Nat}, QL.Both<QL.absent.heap(A, h, i), QL.absent.list(A, run, i)>>

def registry.head(-A: Data, +h: H.Heap<Q.Ticket<A>>, +run: List<&2, Q.Ticket<A>>, +i: Nat, +k: Nat,
    +t: Q.Ticket<A>, w: R.Why, at: Nat, same: {Nat.is_eq(i, k) == True{} : Bool},
    key: {Nat.is_eq(k, Q.id(A, t)) == True{} : Bool},
    eh: {R.queue.absent.heap(A, h, k) == True{} : Bool}, er: {R.queue.absent.list(A, run, k) == True{} : Bool}) ->
    registry.hit(A, h, run, i, Some{R.Dead{t, w, at}}):
  %Equal.sym(Nat, i, k, MNat.eq_of_is_eq(i, k, same)) : registry.hit(A, h, run, _, Some{R.Dead{t, w, at}})
  QL.Both{MNat.eq_of_is_eq(k, Q.id(A, t), key), QL.Both{queue.absent.heap(A, h, k, eh), queue.absent.list(A, run, k, er)}}

def registry.entries(~A: Data, +es: List<&2, M.Entry<Nat, R.Dead<A>>>, +h: H.Heap<Q.Ticket<A>>, +run: List<&2, Q.Ticket<A>>, +i: Nat,
    +e: {R.registry.entries(A, es, h, run) == True{} : Bool}) ->
    registry.hit(A, h, run, i, M.HMap.entries.get(~Nat, ~R.Dead<A>, ~Nat.is_eq, es, i)):
  match es:
    case Nil{}:
      Unit{}
    case Con{M.Entry{+k, R.Dead{+t, +w, +at}}, +rest}:
      +tail = MBool.eq_true_of_and_right(Nat.is_eq(k, Q.id(A, t)),
        R.queue.absent.heap(A, h, k) && (R.queue.absent.list(A, run, k) && R.registry.entries(A, rest, h, run)), e)
      +more = MBool.eq_true_of_and_right(R.queue.absent.heap(A, h, k),
        R.queue.absent.list(A, run, k) && R.registry.entries(A, rest, h, run), tail)
      split(b => registry.hit(A, h, run, i, M.HMap.entries.get.go(~Nat, ~R.Dead<A>, ~Nat.is_eq,
        M.Entry{k, R.Dead{t, w, at}} <> rest, b, i)),
        Nat.is_eq(i, k),
        same => registry.head(A, h, run, i, k, t, w, at, same,
          MBool.eq_true_of_and_left(Nat.is_eq(k, Q.id(A, t)), R.queue.absent.heap(A, h, k) &&
            (R.queue.absent.list(A, run, k) && R.registry.entries(A, rest, h, run)), e),
          MBool.eq_true_of_and_left(R.queue.absent.heap(A, h, k), R.queue.absent.list(A, run, k) && R.registry.entries(A, rest, h, run), tail),
          MBool.eq_true_of_and_left(R.queue.absent.list(A, run, k), R.registry.entries(A, rest, h, run), more)),
        different => registry.entries(~A, rest, h, run, i,
          MBool.eq_true_of_and_right(R.queue.absent.list(A, run, k), R.registry.entries(A, rest, h, run), more)))

def registry.get(~A: Data, +n: Nat, +mask: U32, +ds: R.Graves(A), +hash: U32, +h: H.Heap<Q.Ticket<A>>,
    +run: List<&2, Q.Ticket<A>>, +i: Nat, +e: {R.registry.graves(A, ds, h, run) == True{} : Bool}) ->
    registry.hit(A, h, run, i, M.HMap.get.go(~Nat, ~R.Dead<A>, ~Nat.is_eq, n, mask, ds, hash, i)):
  match n:
    case 0n:
      match ds:
        case M.HNil{}:
          Unit{}
        case M.HLeaf{oldhash, +es}:
          registry.entries(~A, es, h, run, i, e)
        case M.HBranch{lo, hi}:
          Unit{}
    case 1n+p:
      match ds:
        case M.HNil{}:
          Unit{}
        case M.HLeaf{+oldhash, +es}:
          split(b => registry.hit(A, h, run, i, M.HMap.get.leaf(~Nat, ~R.Dead<A>, ~Nat.is_eq, b, es, i)),
            U32.is_eq(oldhash, hash), same => registry.entries(~A, es, h, run, i, e), different => Unit{})
        case M.HBranch{+lo, +hi}:
          split(b => registry.hit(A, h, run, i, M.HMap.get.step(~Nat, ~R.Dead<A>, ~Nat.is_eq,
            1n+p, mask, M.HBranch{lo, hi}, b, hash, i)),
            U32.is_eq((hash .&. mask : U32), 0),
            left => registry.get(~A, p, (mask << 1n : U32), lo, hash, h, run, i,
              MBool.eq_true_of_and_left(R.registry.graves(A, lo, h, run), R.registry.graves(A, hi, h, run), e)),
            right => registry.get(~A, p, (mask << 1n : U32), hi, hash, h, run, i,
              MBool.eq_true_of_and_right(R.registry.graves(A, lo, h, run), R.registry.graves(A, hi, h, run), e)))

def registry.lookup(~A: Data, +s: R.State<A>, +i: Nat, e: {R.registry.valid(A, s) == True{} : Bool}) ->
    registry.hit(A, Q.pending(A, R.queue(A, s)), Q.running(A, R.queue(A, s)), i, R.dead.get(~A, R.dead(A, s), i)):
  match s:
    case R.State{Q.State{n, +h, +run}, ts, +ds, bs}:
      registry.get(~A, 32n, 1, ds, R.dead.hash(i), h, run, i,
        Equal.trans(Bool, R.registry.graves(A, ds, h, run), R.seen.graves(A, ds, seen.all(A, h, run)), True{},
          Equal.sym(Bool, R.seen.graves(A, ds, seen.all(A, h, run)), R.registry.graves(A, ds, h, run), seen.graves(A, ds, h, run)), e))

def snapshot.revive.assumptions(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>, +i: Nat,
    e: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>}) ->
    registry.hit(A, Q.pending(A, R.queue(A, s)), Q.running(A, R.queue(A, s)), i, R.dead.get(~A, R.dead(A, s), i)):
  registry.lookup(~A, s, i, snapshot.registry(~A, ~pdec, b, s, e))

def registry.revived.ids(~A: Data, +m: Maybe<&2, R.Dead<A>>, +i: Nat, +n: Nat, +h: H.Heap<Q.Ticket<A>>,
    +run: List<&2, Q.Ticket<A>>, +ts: R.Tries(), +ds: R.Graves(A), +bs: R.Breakers(), +d: Nat,
    ids: queue.ids(A, R.State{Q.State{n, h, run}, ts, ds, bs}), hit: registry.hit(A, h, run, i, m)) ->
    queue.ids(A, R.step.revived(~A, m, i, n, h, run, ts, ds, bs, d)):
  match m:
    case None{}:
      ids
    case Some{R.Dead{Q.Ticket{k, old, +x}, w, at}}:
      QL.Both{distinct, QL.Both{unique, apart}} = ids
      QL.Both{same, QL.Both{+eh, +er}} = hit
      QL.Both{distinct, QL.Both{heap.push.unique(~A, Q.Ticket{i, d, x}, h, unique, eh),
        flights.apart.push(~A, run, h, i, d, x, apart, er)}}

def registry.revive.ids(~A: Data, +s: R.State<A>, +i: Nat, +d: Nat, ids: queue.ids(A, s),
    hit: registry.hit(A, Q.pending(A, R.queue(A, s)), Q.running(A, R.queue(A, s)), i, R.dead.get(~A, R.dead(A, s), i))) ->
    queue.ids(A, R.step(~A, s, R.Revive{i, d})):
  match s:
    case R.State{Q.State{+n, +h, +run}, +ts, +ds, +bs}:
      registry.revived.ids(~A, R.dead.get(~A, ds, i), i, n, h, run, ts, ds, bs, d, ids, hit)

def registry.checked.revive(~A: Data, +s: R.State<A>, +i: Nat, d: Nat, e: fresh.checked(A, s)) ->
    queue.ids(A, R.step(~A, s, R.Revive{i, d})):
  match e:
    case QL.Both{ids, QL.Both{fresh, QL.Both{registry, heap}}}:
      registry.revive.ids(~A, s, i, d, ids, registry.lookup(~A, s, i, registry))

def snapshot.revive.ids(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>, +i: Nat, d: Nat,
    +e: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>}) ->
    queue.ids(A, R.step(~A, s, R.Revive{i, d})):
  registry.checked.revive(~A, s, i, d, snapshot.checked(~A, ~pdec, b, s, e))

def heap.sized(-A: Data, h: H.Heap<Q.Ticket<A>>) -> Data:
  match h:
    case H.HLeaf{}:
      Unit
    case H.HNode{n, t, +l, +r}:
      QL.Both<{n == 1n+Nat.add(H.Heap.size(Q.Ticket<A>, l), H.Heap.size(Q.Ticket<A>, r)) : Nat},
        QL.Both<heap.sized(A, l), heap.sized(A, r)>>

def heap.below.root(-A: Data, h: H.Heap<Q.Ticket<A>>, +t: Q.Ticket<A>,
    root: {R.heap.root.le(A, t, h) == True{} : Bool}, ordered: QL.ordered(A, h)) -> QL.below(A, h, t):
  match h:
    case H.HLeaf{}:
      Unit{}
    case H.HNode{n, +x, l, r}:
      QL.Both{QL.Both{left, right}, children} = ordered
      +root = root
      QL.Both{root, QL.Both{QP.below_trans(A, l, t, x, root, left), QP.below_trans(A, r, t, x, root, right)}}

def heap.checked.node(-A: Data, +n: Nat, +t: Q.Ticket<A>, +l: H.Heap<Q.Ticket<A>>, +r: H.Heap<Q.Ticket<A>>,
    size: {n == 1n+Nat.add(H.Heap.size(Q.Ticket<A>, l), H.Heap.size(Q.Ticket<A>, r)) : Nat},
    left: {R.heap.root.le(A, t, l) == True{} : Bool}, right: {R.heap.root.le(A, t, r) == True{} : Bool},
    lc: QL.Both<QL.ordered(A, l), heap.sized(A, l)>, rc: QL.Both<QL.ordered(A, r), heap.sized(A, r)>) ->
    QL.Both<QL.ordered(A, H.HNode{n, t, l, r}), heap.sized(A, H.HNode{n, t, l, r})>:
  match lc rc:
    case QL.Both{+lo, ls} QL.Both{+ro, rs}:
      QL.Both{QL.Both{QL.Both{heap.below.root(A, l, t, left, lo), heap.below.root(A, r, t, right, ro)}, QL.Both{lo, ro}},
        QL.Both{size, QL.Both{ls, rs}}}

def heap.checked(-A: Data, +h: H.Heap<Q.Ticket<A>>, +e: {R.heap.valid(A, h) == True{} : Bool}) ->
    QL.Both<QL.ordered(A, h), heap.sized(A, h)>:
  match h:
    case H.HLeaf{}:
      QL.Both{Unit{}, Unit{}}
    case H.HNode{+n, +t, +l, +r}:
      +size = Nat.is_eq(n, 1n+Nat.add(H.Heap.size(Q.Ticket<A>, l), H.Heap.size(Q.Ticket<A>, r)))
      +left = R.heap.root.le(A, t, l)
      +right = R.heap.root.le(A, t, r)
      +lv = R.heap.valid(A, l)
      +rv = R.heap.valid(A, r)
      +roots = MBool.eq_true_of_and_right(size, left && (right && (lv && rv)), e)
      +tail = MBool.eq_true_of_and_right(left, right && (lv && rv), roots)
      +trees = MBool.eq_true_of_and_right(right, lv && rv, tail)
      heap.checked.node(A, n, t, l, r,
        MNat.eq_of_is_eq(n, 1n+Nat.add(H.Heap.size(Q.Ticket<A>, l), H.Heap.size(Q.Ticket<A>, r)),
          MBool.eq_true_of_and_left(size, left && (right && (lv && rv)), e)),
        MBool.eq_true_of_and_left(left, right && (lv && rv), roots),
        MBool.eq_true_of_and_left(right, lv && rv, tail),
        heap.checked(A, l, MBool.eq_true_of_and_left(lv, rv, trees)),
        heap.checked(A, r, MBool.eq_true_of_and_right(lv, rv, trees)))

def heap.count(-A: Data, h: H.Heap<Q.Ticket<A>>) -> Nat:
  match h:
    case H.HLeaf{}:
      0n
    case H.HNode{n, t, l, r}:
      1n+Nat.add(heap.count(A, l), heap.count(A, r))

def heap.size.count(-A: Data, +h: H.Heap<Q.Ticket<A>>, e: heap.sized(A, h)) ->
    {H.Heap.size(Q.Ticket<A>, h) == heap.count(A, h) : Nat}:
  match h:
    case H.HLeaf{}:
      {==}
    case H.HNode{+n, t, +l, +r}:
      QL.Both{size, QL.Both{ls, rs}} = e
      %heap.size.count(A, l, ls) : {n == 1n+Nat.add(_, heap.count(A, r)) : Nat}
      %heap.size.count(A, r, rs) : {n == 1n+Nat.add(H.Heap.size(Q.Ticket<A>, l), _) : Nat}
      size

def heap.state.checked(-A: Data, +s: R.State<A>, e: fresh.checked(A, s)) ->
    QL.Both<QL.ordered(A, Q.pending(A, R.queue(A, s))), heap.sized(A, Q.pending(A, R.queue(A, s)))>:
  match s:
    case R.State{Q.State{n, +h, run}, ts, ds, bs}:
      QL.Both{ids, QL.Both{fresh, QL.Both{registry, QL.Both{valid, retry}}}} = e
      heap.checked(A, h, valid)

def snapshot.heap(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>,
    e: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>}) ->
    QL.Both<QL.ordered(A, Q.pending(A, R.queue(A, s))), heap.sized(A, Q.pending(A, R.queue(A, s)))>:
  heap.state.checked(A, s, snapshot.checked(~A, ~pdec, b, s, e))

def tries.checked(-A: Data, +s: R.State<A>, e: fresh.checked(A, s)) -> {R.tries.valid(A, s) == True{} : Bool}:
  QL.Both{ids, QL.Both{fresh, QL.Both{registry, QL.Both{heap, retry}}}} = e
  retry

def snapshot.tries(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>,
    e: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>}) ->
    {R.tries.valid(A, s) == True{} : Bool}:
  tries.checked(A, s, snapshot.checked(~A, ~pdec, b, s, e))

def tries.searchtree(-A: Data, +s: R.State<A>, e: {R.tries.valid(A, s) == True{} : Bool}) ->
    {CL.searchtree(~Nat, ~R.Try, ~Nat.cmp, R.tries(A, s)) == True{} : Bool}:
  match s:
    case R.State{Q.State{n, +h, +run}, +ts, ds, bs}:
      +e = seen.coverage(A, h, run, ts, e)
      MBool.eq_true_of_and_left(CL.searchtree(~Nat, ~R.Try, ~Nat.cmp, ts),
        R.tries.sized(ts) && (R.tries.heap(A, h, ts) && (R.tries.list(A, run, ts) && R.tries.live(A, ts, h, run))), e)

def snapshot.tries.lookup(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>,
    e: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>}) ->
    {CL.searchtree(~Nat, ~R.Try, ~Nat.cmp, R.tries(A, s)) == True{} : Bool}:
  tries.searchtree(A, s, snapshot.tries(~A, ~pdec, b, s, e))

def tries.get.node(n: U32, k: Nat, +v: R.Try, +l: R.Tries(), +r: R.Tries(), +i: Nat, c: Cmp) -> Maybe<&2, R.Try>:
  O.OMap.get.go(~Nat, ~R.Try, ~Nat.cmp, O.OBin{n, k, v, l, r}, c, i)

def tries.bumped(v: Maybe<&2, R.Try>) -> Maybe<&2, R.Try>:
  match v:
    case None{}:
      None{}
    case Some{x}:
      Some{R.tries.increment(x)}

def tries.bump.path(+ts: R.Tries(), +c: Cmp, +i: Nat, e: {R.tries.compare(ts, i) == c : Cmp}) ->
    {R.tries.get(R.tries.bump.at(ts, c, i), i) == tries.bumped(R.tries.get(ts, i)) : Maybe<&2, R.Try>}:
  match ts c:
    case O.OTip{} _:
      {==}
    case O.OBin{+n, +k, +v, +l, +r} LT{}:
      %Equal.sym(Cmp, Nat.cmp(i, k), LT{}, e) :
        {tries.get.node(n, k, v, R.tries.bump(l, i), r, i, _) == tries.bumped(tries.get.node(n, k, v, l, r, i, _)) : Maybe<&2, R.Try>}
      tries.bump.path(l, R.tries.compare(l, i), i, {==})
    case O.OBin{+n, +k, +v, +l, +r} EQ{}:
      %Equal.sym(Cmp, Nat.cmp(i, k), EQ{}, e) :
        {tries.get.node(n, k, R.tries.increment(v), l, r, i, _) == tries.bumped(tries.get.node(n, k, v, l, r, i, _)) : Maybe<&2, R.Try>}
      {==}
    case O.OBin{+n, +k, +v, +l, +r} GT{}:
      %Equal.sym(Cmp, Nat.cmp(i, k), GT{}, e) :
        {tries.get.node(n, k, v, l, R.tries.bump(r, i), i, _) == tries.bumped(tries.get.node(n, k, v, l, r, i, _)) : Maybe<&2, R.Try>}
      tries.bump.path(r, R.tries.compare(r, i), i, {==})

def tries.bump.lookup(+ts: R.Tries(), +i: Nat, +f: Nat, +st: Nat,
    found: {R.tries.get(ts, i) == Some{R.Try{f, st}} : Maybe<&2, R.Try>}) ->
    {R.tries.get(R.tries.bump(ts, i), i) == Some{R.Try{1n+f, st}} : Maybe<&2, R.Try>}:
  %found : {R.tries.get(R.tries.bump(ts, i), i) == tries.bumped(_) : Maybe<&2, R.Try>}
  tries.bump.path(ts, R.tries.compare(ts, i), i, {==})

def snapshot.tries.bump(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>,
    +i: Nat, +f: Nat, +st: Nat,
    accepted: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>},
    found: {R.tries.get(R.tries(A, s), i) == Some{R.Try{f, st}} : Maybe<&2, R.Try>}) ->
    {R.tries.get(R.tries.bump(R.tries(A, s), i), i) == Some{R.Try{1n+f, st}} : Maybe<&2, R.Try>}:
  tries.bump.lookup(R.tries(A, s), i, f, st, found)

def tries.budget(+attempts: Nat, +f: Nat, +st: Nat, +ms: Nat) ->
    {R.budget.of(attempts, Some{R.Try{f, st}}, Some{ms}) ==
      Retry.Budget{Nat.sub(attempts, f), Some{Nat.add(st, ms)}} : Retry.Budget}:
  {==}

def tries.hit(+m: Maybe<&2, R.Try>) -> Data:
  Sigma<&2, &2, Nat, f => Sigma<&2, &2, Nat, st => {m == Some{R.Try{f, st}} : Maybe<&2, R.Try>}>>

def tries.present(+m: Maybe<&2, R.Try>, e: {R.tries.present(m) == True{} : Bool}) -> tries.hit(m):
  match m:
    case None{}:
      Empty.absurd(tries.hit(None{}), MBool.false_ne_true(e))
    case Some{R.Try{+f, +st}}:
      (f, (st, {==}))

def tries.heap.lookups(-A: Data, +h: H.Heap<Q.Ticket<A>>, +ts: R.Tries(),
    +e: {R.tries.heap(A, h, ts) == True{} : Bool}) ->
    QL.all.heap(A, t => tries.hit(R.tries.get(ts, Q.id(A, t))), h):
  match h:
    case H.HLeaf{}:
      Unit{}
    case H.HNode{n, +t, +l, +r}:
      +tail = MBool.eq_true_of_and_right(R.tries.present(R.tries.get(ts, Q.id(A, t))),
        R.tries.heap(A, l, ts) && R.tries.heap(A, r, ts), e)
      QL.Both{tries.present(R.tries.get(ts, Q.id(A, t)),
        MBool.eq_true_of_and_left(R.tries.present(R.tries.get(ts, Q.id(A, t))),
          R.tries.heap(A, l, ts) && R.tries.heap(A, r, ts), e)),
        QL.Both{tries.heap.lookups(A, l, ts, MBool.eq_true_of_and_left(R.tries.heap(A, l, ts), R.tries.heap(A, r, ts), tail)),
          tries.heap.lookups(A, r, ts, MBool.eq_true_of_and_right(R.tries.heap(A, l, ts), R.tries.heap(A, r, ts), tail))}}

def tries.all.list(-A: Data, -P: Q.Ticket<A> -> Data, run: List<&2, Q.Ticket<A>>) -> Data:
  match run:
    case Nil{}:
      Unit
    case Con{t, rest}:
      QL.Both<P(t), tries.all.list(A, P, rest)>

def tries.list.lookups(-A: Data, +run: List<&2, Q.Ticket<A>>, +ts: R.Tries(),
    +e: {R.tries.list(A, run, ts) == True{} : Bool}) ->
    tries.all.list(A, t => tries.hit(R.tries.get(ts, Q.id(A, t))), run):
  match run:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      QL.Both{tries.present(R.tries.get(ts, Q.id(A, t)),
        MBool.eq_true_of_and_left(R.tries.present(R.tries.get(ts, Q.id(A, t))), R.tries.list(A, rest, ts), e)),
        tries.list.lookups(A, rest, ts,
          MBool.eq_true_of_and_right(R.tries.present(R.tries.get(ts, Q.id(A, t))), R.tries.list(A, rest, ts), e))}

def tries.covered(-A: Data, +s: R.State<A>, +e: {R.tries.valid(A, s) == True{} : Bool}) ->
    QL.Both<QL.all.heap(A, t => tries.hit(R.tries.get(R.tries(A, s), Q.id(A, t))), Q.pending(A, R.queue(A, s))),
      tries.all.list(A, t => tries.hit(R.tries.get(R.tries(A, s), Q.id(A, t))), Q.running(A, R.queue(A, s)))>:
  match s:
    case R.State{Q.State{n, +h, +run}, +ts, ds, bs}:
      +e = seen.coverage(A, h, run, ts, e)
      +tail = MBool.eq_true_of_and_right(CL.searchtree(~Nat, ~R.Try, ~Nat.cmp, ts),
        R.tries.sized(ts) && (R.tries.heap(A, h, ts) && (R.tries.list(A, run, ts) && R.tries.live(A, ts, h, run))), e)
      +covered = MBool.eq_true_of_and_right(R.tries.sized(ts),
        R.tries.heap(A, h, ts) && (R.tries.list(A, run, ts) && R.tries.live(A, ts, h, run)), tail)
      +lists = MBool.eq_true_of_and_right(R.tries.heap(A, h, ts), R.tries.list(A, run, ts) && R.tries.live(A, ts, h, run), covered)
      QL.Both{tries.heap.lookups(A, h, ts,
        MBool.eq_true_of_and_left(R.tries.heap(A, h, ts), R.tries.list(A, run, ts) && R.tries.live(A, ts, h, run), covered)),
        tries.list.lookups(A, run, ts, MBool.eq_true_of_and_left(R.tries.list(A, run, ts), R.tries.live(A, ts, h, run), lists))}

def snapshot.tries.covered(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +s: R.State<A>,
    e: {R.decode.rec(~A, ~pdec, b) == Some{R.Snap{s}} : Maybe<&2, R.Rec<A>>}) ->
    QL.Both<QL.all.heap(A, t => tries.hit(R.tries.get(R.tries(A, s), Q.id(A, t))), Q.pending(A, R.queue(A, s))),
      tries.all.list(A, t => tries.hit(R.tries.get(R.tries(A, s), Q.id(A, t))), Q.running(A, R.queue(A, s)))>:
  tries.covered(A, s, snapshot.tries(~A, ~pdec, b, s, e))
