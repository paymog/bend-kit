import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/bool.bend as BoolP
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./huff-assign-proof.bend as Assign
import ./huff-build-proof.bend as Build
import ./huff-cursors-proof.bend as C
import ./huff-decode-sequence-proof.bend as Seq
import ./huff-encoding-proof.bend as Meta
import ./huff-length-proof.bend as Len
import ./huff-lookup-plan-proof.bend as Lookup
import ./huff-lookup-tape-proof.bend as Tape
import ./huff-protected-root-fold-proof.bend as Valid

type Accepted<-xs: List<&2, B.Code>, -es: List<&2, B.Encoding>, -limit: Nat> is Data:
  EncoderReady{cursor: A.Tree, valid: Valid.Valid<xs, cursor, limit>, plan: {C.ordered(xs, cursor) == es : List<&2, B.Encoding>}}

def reject(+es: List<&2, B.Encoding>, e: {None{} == Some{es} : Maybe<&2, List<&2, B.Encoding>>}) -> Empty:
  BoolP.false_ne_true()(Equal.cong(Maybe<&2, List<&2, B.Encoding>>, Bool, Meta.accepted, None{}, Some{es}, e))

def length_ok(+xs: List<&2, B.Code>, e: {U32.is_le(B.lens.max(xs, 0), 16) == True{} : Bool}) -> {Len.lengths(xs) == True{} : Bool}:
  %Len.max_exact(xs, 0) : {_ == True{} : Bool}
  e

def decoded(m: Maybe<&2, List<&2, B.Encoding>>) -> List<&2, B.Encoding>:
  match m:
    case None{}: Nil{}
    case Some{es}: es

def cursor(c: C.Cursors, +xs: List<&2, B.Code>, +es: List<&2, B.Encoding>, +limit: Nat,
    word: {L.pow2(32n) == limit : Nat}, room: N.lt(List.length(&2, B.Code, xs), limit), width: {Len.lengths(xs) == True{} : Bool},
    actual: {C.build(xs) == c : C.Cursors}, eq: {Build.model_encoder(xs, c) == Some{es} : Maybe<&2, List<&2, B.Encoding>>}) -> Accepted<xs, es, limit>:
  match c:
    case C.CursorTable{n, False{}}: Empty.absurd(Accepted<xs, es, limit>, reject(es, eq))
    case C.CursorTable{+n, True{}}:
      EncoderReady{n, Valid.Accepted{word, room, width, actual}, Equal.cong(Maybe<&2, List<&2, B.Encoding>>, List<&2, B.Encoding>, decoded,
        Some{C.ordered(xs, n)}, Some{es}, eq)}

def allowed(ok: Bool, +xs: List<&2, B.Code>, +es: List<&2, B.Encoding>, +limit: Nat,
    word: {L.pow2(32n) == limit : Nat}, room: N.lt(List.length(&2, B.Code, xs), limit), width: {U32.is_le(B.lens.max(xs, 0), 16) == ok : Bool},
    eq: {Build.model_encode_short(ok, xs) == Some{es} : Maybe<&2, List<&2, B.Encoding>>}) -> Accepted<xs, es, limit>:
  match ok:
    case False{}: Empty.absurd(Accepted<xs, es, limit>, reject(es, eq))
    case True{}: cursor(C.build(xs), xs, es, limit, word, room, length_ok(xs, width), {==}, eq)

def accept(+xs: List<&2, B.Code>, +es: List<&2, B.Encoding>, +limit: Nat,
    word: {L.pow2(32n) == limit : Nat}, room: N.lt(List.length(&2, B.Code, xs), limit), eq: {B.Huff.encode_codes(xs) == Some{es} : Maybe<&2, List<&2, B.Encoding>>}) -> Accepted<xs, es, limit>:
  +ok = U32.is_le(B.lens.max(xs, 0), 16)
  allowed(ok, xs, es, limit, word, room, {==}, Equal.trans(Maybe<&2, List<&2, B.Encoding>>, Build.model_encode_short(ok, xs), B.Huff.encode_codes(xs), Some{es},
    Equal.sym(Maybe<&2, List<&2, B.Encoding>>, B.Huff.encode_codes(xs), Build.model_encode_short(ok, xs), Build.encoder(xs)), eq))

def box(+msb: Bool, +max: U32, tabs: Assign.Tables) -> {B.build.done(msb, max, Assign.reify(tabs)) == Seq.box(msb, max, Lookup.root(tabs), Lookup.sub(tabs)) : B.Huff}:
  match tabs:
    case Assign.Tables{left, right}: {==}

def decoder(+msb: Bool, +xs: List<&2, B.Code>, +n: A.Tree, +limit: Nat, valid: Valid.Valid<xs, n, limit>) ->
    {B.Huff.from_codes(msb, xs) == Some{Seq.box(msb, B.lens.max(xs, 0), Lookup.root(Tape.native_table(msb, xs, n)), Lookup.sub(Tape.native_table(msb, xs, n)))} : Maybe<&1, B.Huff>}:
  Valid.Accepted{word, room, width, ready} = valid
  +max = B.lens.max(xs, 0)
  +ok = U32.is_le(max, 16)
  +t = Tape.native_table(msb, xs, n)
  -out = Seq.box(msb, max, Lookup.root(t), Lookup.sub(t))
  %Equal.sym(Maybe<&1, B.Huff>, B.Huff.from_codes(msb, xs), Build.model_short(ok, msb, max, xs), Build.decoder(msb, xs)) : {_ == Some{out} : Maybe<&1, B.Huff>}
  %Equal.sym(Bool, ok, True{}, (%Equal.sym(Bool, ok, Bool.and(U32.is_le(0, 16), Len.lengths(xs)), Len.max_exact(xs, 0)) : {_ == True{} : Bool}; width)) :
    {Build.model_short(_, msb, max, xs) == Some{out} : Maybe<&1, B.Huff>}
  %Equal.sym(C.Cursors, C.build(xs), C.CursorTable{n, True{}}, ready) : {Build.model_huff(msb, max, xs, _) == Some{out} : Maybe<&1, B.Huff>}
  Equal.cong(B.Huff, Maybe<&1, B.Huff>, x => Some{x}, B.build.done(msb, max, Assign.reify(t)), out, box(msb, max, t))

def symbols(xs: List<&2, B.Code>, +acc: List<&2, Maybe<&2, U32>>) -> List<&2, Maybe<&2, U32>>:
  match xs:
    case Nil{}: List.reverse(&2, Maybe<&2, U32>, acc)
    case Con{B.Code{+sym, len}, tail}: symbols(tail, Some{sym} <> acc)

def output(es: List<&2, B.Encoding>, +acc: List<&2, Maybe<&2, U32>>) ->
    {Seq.outputs(es, acc) == symbols(Meta.metadata(es), acc) : List<&2, Maybe<&2, U32>>}:
  match es:
    case Nil{}: {==}
    case Con{B.Encoding{+sym, len, code}, tail}: output(tail, Some{sym} <> acc)

def selected(+xs: List<&2, B.Code>, +es: List<&2, B.Encoding>, encode: {B.Huff.encode_codes(xs) == Some{es} : Maybe<&2, List<&2, B.Encoding>>}) ->
    {Meta.metadata(es) == Meta.select(xs, Nil{}) : List<&2, B.Code>}:
  %encode : {Meta.output(_) == Bool.pick(List<&2, B.Code>, Meta.accepted(_), Meta.select(xs, Nil{}), Nil{}) : List<&2, B.Code>}
  Meta.encode_codes(xs)

def FitsCodes(xs: List<&2, B.Code>) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{B.Code{+sym, len}, tail}: {U32.and(sym, B.mask(27)) == sym : U32} & FitsCodes(tail)

def fits(es: List<&2, B.Encoding>, h: FitsCodes(Meta.metadata(es))) -> Tape.Fits(es):
  match es:
    case Nil{}: Unit{}
    case Con{B.Encoding{sym, len, code}, tail}:
      (sym_fit, rest) = h
      (sym_fit, fits(tail, rest))
