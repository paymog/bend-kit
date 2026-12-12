import Base
import ./json.bend as Json
import ./scan-proof.bend as Scan
import ./number-scan-proof.bend as NumScan
import ./list-proof.bend as Wire
import ./structure-proof.bend as Tr
import ./value-model.bend as Model
import ./encoder-proof.bend as Enc
import ./writer-proof.bend as Writer
import ./grow-proof.bend as Grow
import ./value-step-proof.bend as Seg
import ./value-lead-proof.bend as Step
import ./value-scan-proof.bend as V
import ./value-walk-proof.bend as Walk
import ./size-proof.bend as Size
import ../lemmas/array.bend as AT
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as LocalBytes
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def some.type(m: Maybe<&1, Json.Val>) -> Type:
  match m:
    case None{}:
      Empty
    case Some{x}:
      Unit

def none.some(-v: Json.Val, h: {None{} == Some{v} : Maybe<&1, Json.Val>}) -> Empty:
  %Equal.sym(Maybe<&1, Json.Val>, None{}, Some{v}, h) : some.type(_)
  Unit{}

# A parse that answers with f steps answers the same with more.
def mono(f: Nat, +k: Nat, +g: Nat, r: Array<U32> & Json.Sb & U32, +len: U32, +strict: Bool, +cap: U32, -v: Json.Val, h: {Json.runb(f, g, r, len, strict, cap) == Some{v} : Maybe<&1, Json.Val>}) ->
  {Json.runb(Nat.add(f, k), g, r, len, strict, cap) == Some{v} : Maybe<&1, Json.Val>}:
  match f:
    case 0n:
      Empty.absurd({Json.runb(k, g, r, len, strict, cap) == Some{v} : Maybe<&1, Json.Val>}, none.some(v, h))
    case 1n+p:
      (a, sb, depth) = r
      match sb:
        case Json.BOk{w}:
          h
        case Json.BFail{}:
          Empty.absurd({None{} == Some{v} : Maybe<&1, Json.Val>}, none.some(v, h))
        case Json.BValue{+i, stack}:
          mono(p, k, g, Json.level.r(depth, Json.value.r(len, stack, Json.run(~Json.is_ws, g, a, len, i))), len, strict, cap, v, h)
        case Json.BFirst{+i, open, stack}:
          mono(p, k, g, Json.first.limit(cap, depth, open, stack, Json.run(~Json.is_ws, g, a, len, i)), len, strict, cap, v, h)
        case Json.BKey{+i, stack}:
          mono(p, k, g, Json.level.r(depth, Json.key.r(stack, Json.run(~Json.is_ws, g, a, len, i))), len, strict, cap, v, h)
        case Json.BColon{key, +i, stack}:
          mono(p, k, g, Json.level.r(depth, Json.colon.r(key, stack, Json.run(~Json.is_ws, g, a, len, i))), len, strict, cap, v, h)
        case Json.BEsc{+i, acc, kk, stack}:
          mono(p, k, g, Json.level.r(depth, Json.esc.r(strict, len, i, acc, kk, stack, Json.run(~Json.plain, g, a, len, i))), len, strict, cap, v, h)
        case Json.BNum{+i, +s, +st, stack}:
          mono(p, k, g, Json.level.r(depth, Json.num.r(s, st, stack, Json.num.run(U32.is_eq(st, 3) || U32.is_eq(st, 5) || U32.is_eq(st, 8), g, a, len, i))), len, strict, cap, v, h)
        case Json.BAfter{w, +i, stack}:
          mono(p, k, g, (a, Json.after.b(w, i, stack), depth), len, strict, cap, v, h)
        case Json.BSep{+i, open, stack}:
          mono(p, k, g, Json.sep.r(depth, open, stack, Json.run(~Json.is_ws, g, a, len, i)), len, strict, cap, v, h)
        case Json.BEnd{w, +i}:
          mono(p, k, g, Json.level.r(depth, Json.end.r(w, Json.run(~Json.is_ws, g, a, len, i))), len, strict, cap, v, h)

def at.reads(+xs: List<&2, U32>, +t: AT.Tree<U32>, +i: U32, r: Packed.Reads(Model.byte.text(xs), t, i)) -> Scan.At(xs, t, i):
  match xs:
    case Nil{}:
      Unit{}
    case +c <> +rest:
      match r:
        case Tuple{e, more}:
          (e, at.reads(rest, t, U32.add(i, 1), more))

# The two public parser entry points differ only in this configuration.
def parse(cfg: NumScan.Config, b: Bytes.Bytes) -> Maybe<&1, Json.Val>:
  match cfg:
    case NumScan.Loose{}:
      Json.parse.bytes(b)
    case NumScan.Strict{cap}:
      Json.parse.strict.bytes(b, cap)

def entry(cfg: NumScan.Config, +f: Nat, +n: U32, -a: Array<U32>, fuel: {Nat.add(Nat.mul(U32.to_nat(n), 4n), 4n) == f : Nat}) ->
  {Json.runb(f, f, (a, Json.BValue{0, Nil{}}, 0), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == parse(cfg, Bytes.Bytes{n, a}) : Maybe<&1, Json.Val>}:
  match cfg:
    case NumScan.Loose{}:
      %fuel : {Json.runb(_, _, (a, Json.BValue{0, Nil{}}, 0), n, False{}, n) == Json.parse.bytes(Bytes.Bytes{n, a}) : Maybe<&1, Json.Val>}
      {==}
    case NumScan.Strict{cap}:
      %fuel : {Json.runb(_, _, (a, Json.BValue{0, Nil{}}, 0), n, True{}, cap) == Json.parse.strict.bytes(Bytes.Bytes{n, a}, cap) : Maybe<&1, Json.Val>}
      {==}

# Parsing undoes encoding for every valid model value whose encoding fits.
def model.roundtrip(+m: Tr.Value, +valid: Wire.Value.valid(m), +pay: Model.payloads(m), +P: Nat, +hu: MNat.le(P, Lemmas.pow2(32n)), +size: MNat.lt(Nat.add(Scan.len(Wire.encode(m)), 3n), P), +cfg: NumScan.Config, depth: V.Depth(m, cfg, 0)) ->
  {parse(cfg, Json.encode.bytes(Model.reify(m))) == Some{Model.reify(m)} : Maybe<&1, Json.Val>}:
  +E = Wire.encode(m)
  +S = Model.byte.text(E)
  +octs : Model.octets(E) = Size.octets.render(m, True{}, Nil{}, pay, Unit{})
  +elen : {String.length(S) == Scan.len(E) : Nat} = Seg.text.len(E)
  +fitS : MNat.lt(Nat.add(String.length(S), 3n), P) = (%Equal.sym(Nat, String.length(S), Scan.len(E), elen) : MNat.lt(Nat.add(_, 3n), P); size)
  +enc : {Json.w.done(Writer.feed(E, Json.w.new())) == Json.encode.bytes(Model.reify(m)) : Bytes.Bytes} = Enc.output(m, P, hu, Size.inputs.of(m, True{}, Nil{}, P, pay, size))
  +grow : {Json.w.done(Writer.feed(E, Json.w.new())) == Bytes.from_string(S) : Bytes.Bytes} = Grow.written(E, octs, P, fitS, hu)
  +cnt = LocalBytes.count(S, 0)
  +T = Packed.from_string(S)
  +canon : {Bytes.Bytes{cnt, AT.reify(U32, T)} == Bytes.from_string(S) : Bytes.Bytes} = Writer.canonical(S)
  +ein : {Json.encode.bytes(Model.reify(m)) == Bytes.Bytes{cnt, AT.reify(U32, T)} : Bytes.Bytes} =
    Equal.trans(Bytes.Bytes, Json.encode.bytes(Model.reify(m)), Json.w.done(Writer.feed(E, Json.w.new())), Bytes.Bytes{cnt, AT.reify(U32, T)},
      Equal.sym(Bytes.Bytes, Json.w.done(Writer.feed(E, Json.w.new())), Json.encode.bytes(Model.reify(m)), enc),
      Equal.trans(Bytes.Bytes, Json.w.done(Writer.feed(E, Json.w.new())), Bytes.from_string(S), Bytes.Bytes{cnt, AT.reify(U32, T)}, grow, Equal.sym(Bytes.Bytes, Bytes.Bytes{cnt, AT.reify(U32, T)}, Bytes.from_string(S), canon)))
  +N = U32.to_nat(cnt)
  +ecnt : {N == Scan.len(E) : Nat} = Equal.trans(Nat, N, String.length(S), Scan.len(E), Packed.canonical_length(S, P, fitS, hu), elen)
  +fuel = Nat.add(Nat.mul(N, 4n), 4n)
  reads : Packed.Reads(S, T, 0) = (%Writer.mask.octets(E, octs) : Packed.Reads(_, T, 0); Packed.canonical_reads(S, SNil{}, P, fitS, hu))
  +cur : Scan.Cur(E, T, cnt, 0) = (at.reads(E, T, 0, reads), Equal.trans(Nat, Nat.add(Scan.len(E), 0n), Scan.len(E), N, MNat.add_zero(Scan.len(E)), Equal.sym(Nat, N, Scan.len(E), ecnt)))
  +big : MNat.lt(Nat.add(N, 3n), P) = (%Equal.sym(Nat, N, Scan.len(E), ecnt) : MNat.lt(Nat.add(_, 3n), P); size)
  +hng : MNat.le(N, fuel) = MNat.le_trans(N, Nat.mul(N, 4n), fuel, Size.mul4.ge(N), MNat.le_add_right(Nat.mul(N, 4n), 4n))
  +s0 = V.vsteps(m, True{}, 3n)
  -v = Model.reify(m)
  +walk : {NumScan.R(cfg, s0, fuel, T, cnt, Json.BValue{0, Nil{}}, 0) == NumScan.R(cfg, 3n, fuel, T, cnt, Json.BAfter{v, cnt, Nil{}}, 0) : Maybe<&1, Json.Val>} =
    Walk.scan(cfg, m, V.WholeS{}, Nil{}, Nil{}, Nil{}, Nil{}, T, cnt, fuel, 3n, 0, cnt, 0, P, hu, big, hng, cur, {==}, {==}, valid, pay, Wire.eof.boundary, depth)
  +done : {NumScan.R(cfg, s0, fuel, T, cnt, Json.BValue{0, Nil{}}, 0) == Some{v} : Maybe<&1, Json.Val>} =
    Equal.trans(Maybe<&1, Json.Val>, NumScan.R(cfg, s0, fuel, T, cnt, Json.BValue{0, Nil{}}, 0), NumScan.R(cfg, 3n, fuel, T, cnt, Json.BAfter{v, cnt, Nil{}}, 0), Some{v}, walk, Step.end.step(cfg, 0n, fuel, T, cnt, cnt, v, 0, {==}))
  +hs : MNat.le(s0, fuel) = MNat.le_trans(s0, Nat.add(Size.c4(E), 3n), fuel, Size.vbound(m, True{}, 3n, valid),
    (%ecnt : MNat.le(Nat.add(Nat.mul(_, 4n), 3n), fuel); MNat.add_le_add_left(3n, 4n, Nat.mul(N, 4n), {==})))
  %Equal.sym(Bytes.Bytes, Json.encode.bytes(Model.reify(m)), Bytes.Bytes{cnt, AT.reify(U32, T)}, ein) : {parse(cfg, _) == Some{v} : Maybe<&1, Json.Val>}
  %entry(cfg, fuel, cnt, AT.reify(U32, T), {==}) : {_ == Some{v} : Maybe<&1, Json.Val>}
  %MNat.add_sub_of_le(s0, fuel, hs) : {NumScan.R(cfg, _, fuel, T, cnt, Json.BValue{0, Nil{}}, 0) == Some{v} : Maybe<&1, Json.Val>}
  mono(s0, Nat.sub(fuel, s0), fuel, (AT.reify(U32, T), Json.BValue{0, Nil{}}, 0), cnt, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, cnt), v, done)
