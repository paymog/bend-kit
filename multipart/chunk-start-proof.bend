import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/search-proof.bend as Search
import ../bytes/search-hit-proof.bend as Hit
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-search-extend-proof.bend as Find
import ./packed-concat-proof.bend as Cat
import ./packed-wire-proof.bend as Packet
import ./chunk-concat-proof.bend as Chunk
import ./decode-all-proof.bend as Lead
import ./collect-frame-proof.bend as Empty
import ./collect-empty-proof.bend as Unit
import ./wire-frame-proof.bend as Wire
import ./delimiter-width-proof.bend as Width
import ./keep-proof.bend as Keep
import ./pause-frame-proof.bend as Pause
import ./parser-step-proof.bend as Step
import ./chunk-list-proof.bend as Chunks
import ./chunk-run-proof.bend as Run
import ./go-items-proof.bend as Go

def first_miss(+b: String) -> {Search.seek(Bytes.observe(Lead.lead()), Wire.delimiter(b), 0n) == None{} : Maybe<&2, Nat>}:
  +s = Bytes.observe(Lead.lead())
  +d = Wire.delimiter(b)
  +n = Nat.sub(String.length(s), String.length(d))
  short : {Nat.is_lt(String.length(s), String.length(d)) == True{} : Bool} = {==}
  %Equal.sym(Bool, Nat.is_lt(String.length(s), String.length(d)), True{}, short) :
    {Search.first_range(_, Nat.is_lt(n, 0n), Nat.sub(n, 0n), d, s, 0n) == None{} : Maybe<&2, Nat>}
  Hit.short_none(Nat.is_lt(n, 0n), Nat.sub(n, 0n), d, s, 0n)

def uncut(+b: String, +w: U32, size: {U32.to_nat(w) == String.length(Wire.delimiter(b)) : Nat}) ->
    {Keep.cut(Lead.lead(), U32.sub(w, 1)) == 0 : U32}:
  +k = U32.sub(w, 1)
  +j = Keep.cut(Lead.lead(), k)
  L.u32_to_nat_inj(j, 0,
    (%Equal.sym(Nat, U32.to_nat(j), Nat.sub(2n, U32.to_nat(k)), Keep.cut_nat(Lead.lead(), k)) : {_ == 0n : Nat}
     N.sub_eq_zero_of_le(2n, U32.to_nat(k), Width.small_prefix(b, w, size))))

def unchanged_step(+b: String, +w: U32, +bound: Nat, +room: Bytes.room(2n, bound), +wide: N.le(bound, L.pow2(32n)),
    nf: N.lt(String.length(Wire.delimiter(b)), bound), width: {U32.to_nat(w) == String.length(Wire.delimiter(b)) : Nat}) ->
    {Mp.step(Mp.Pre{}, Wire.delimiter(b), w, Bytes.wire(Lead.lead()), Nil{}) == Mp.Pause{Mp.Pre{}, Bytes.wire(Lead.lead()), Nil{}} : Mp.Step}:
  +a = Lead.lead()
  +d = Wire.delimiter(b)
  +j = Keep.cut(a, U32.sub(w, 1))
  -s = Mp.step(Mp.Pre{}, d, w, Bytes.wire(a), Nil{})
  +miss = Find.miss(a, d, bound, Lead.lead_canonical(), room, wide, nf, first_miss(b))
  %Equal.sym(Mp.Step, s, Mp.Pause{Mp.Pre{}, Bytes.wire(Slice.drop(a, j)), Nil{}}, Pause.absent_step(True{}, a, d, w, Nil{}, miss)) :
    {_ == Mp.Pause{Mp.Pre{}, Bytes.wire(a), Nil{}} : Mp.Step}
  %Equal.sym(U32, j, 0, uncut(b, w, width)) : {Mp.Pause{Mp.Pre{}, Bytes.wire(Slice.drop(a, _)), Nil{}} == Mp.Pause{Mp.Pre{}, Bytes.wire(a), Nil{}} : Mp.Step}
  %Equal.sym(B.Bytes, Bytes.wire(Slice.drop(a, 0)), Bytes.wire(a), Slice.drop_zero(a, bound, Lead.lead_canonical(), room, wide)) :
    {Mp.Pause{Mp.Pre{}, _, Nil{}} == Mp.Pause{Mp.Pre{}, Bytes.wire(a), Nil{}} : Mp.Step}
  {==}

def joined_empty(+bound: Nat, room: Bytes.room(2n, bound), wide: N.le(bound, L.pow2(32n))) ->
    {B.append(Bytes.wire(Lead.lead()), Bytes.wire(Slice.packed(""))) == Bytes.wire(Lead.lead()) : B.Bytes}:
  %Empty.empty_bytes() : {B.append(Bytes.wire(Lead.lead()), _) == Bytes.wire(Lead.lead()) : B.Bytes}
  Unit.right_unit(Lead.lead(), bound, Lead.lead_canonical(), room, wide)

def idle(+b: String, +bound: Nat, +room: Bytes.room(2n, bound), +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(Wire.delimiter(b)), bound)) ->
    {Chunks.first(b, Bytes.wire(Slice.packed(""))) == Chunks.start(b) : Chunks.State()}:
  +d = Wire.delimiter(b)
  +w = B.count(d, 0)
  +a = Lead.lead()
  +w_eq = Width.word(b, bound, wide, nf)
  %Equal.sym(B.Bytes, B.from_string("\r\n"), Bytes.wire(a), Slice.from_string("\r\n")) :
    {Mp.chunks.fed(Mp.feed(Mp.Dec{d, w, Mp.Pre{}, _}, Bytes.wire(Slice.packed(""))), Nil{}) == Done{(Mp.Dec{d, w, Mp.Pre{}, _}, Nil{})} : Chunks.State()}
  %Equal.sym(B.Bytes, B.append(Bytes.wire(a), Bytes.wire(Slice.packed(""))), Bytes.wire(a), joined_empty(bound, room, wide)) :
    {Mp.chunks.fed(Mp.feed.go(d, w, Mp.Pre{}, B.length(_)), Nil{}) == Done{(Mp.Dec{d, w, Mp.Pre{}, Bytes.wire(a)}, Nil{})} : Chunks.State()}
  %Equal.sym(Go.ResultItems(), Mp.feed.go(d, w, Mp.Pre{}, B.length(Bytes.wire(a))), Step.run(Mp.Pre{}, d, w, a), Step.feed_go(a, Mp.Pre{}, d, w)) :
    {Mp.chunks.fed(_, Nil{}) == Done{(Mp.Dec{d, w, Mp.Pre{}, Bytes.wire(a)}, Nil{})} : Chunks.State()}
  Run.pause(9n, Mp.Pre{}, d, w, a, Mp.Pre{}, Bytes.wire(a), Nil{}, Nil{}, Nil{}, unchanged_step(b, w, bound, room, wide, nf, w_eq), {==})

def prepend_empty(+xs: List<&2, Bytes.View>, +bound: Nat, +fit: Bytes.room(Packet.total(xs), bound), wide: N.le(bound, L.pow2(32n)),
    h: Chunk.Facts(xs)) -> {B.append(Bytes.wire(Slice.packed("")), B.concat(Cat.wires(xs))) == B.concat(Cat.wires(xs)) : B.Bytes}:
  (len, (text, clean)) = h
  +wire = Cat.concat(xs)
  +r = Packet.total(xs)
  %Equal.sym(B.Bytes, B.concat(Cat.wires(xs)), Bytes.wire(wire), Cat.bridge(xs)) : {B.append(Bytes.wire(Slice.packed("")), _) == _ : B.Bytes}
  %Equal.sym(B.Bytes, Bytes.wire(Slice.packed("")), B.new(0), Equal.sym(B.Bytes, B.new(0), Bytes.wire(Slice.packed("")), Empty.empty_bytes())) :
    {B.append(_, Bytes.wire(wire)) == Bytes.wire(wire) : B.Bytes}
  Empty.app(wire, bound, clean,
    (%Equal.sym(Nat, Bytes.count(wire), r, len) : Bytes.room(_, bound); fit), wide)

def merge_ready(~merge: @+b:String -> @+bound:Nat -> Chunks.Merge(b, bound), +b: String, +bound: Nat, +xs: List<&2, Bytes.View>,
    +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(Wire.delimiter(b)), bound), +fit: Chunks.Fit(Packet.total(xs), bound),
    safe: Chunk.Safe(xs) & Chunk.Safe(xs)) ->
    {Mp.decode.chunks(b, Cat.wires(xs)) == Mp.decode(b, B.concat(Cat.wires(xs))) : Chunks.Output()}:
  (left, right) = safe
  +v = Slice.packed("")
  +n = Packet.total(xs)
  +room = Chunks.room(n, bound, fit)
  +lead_room = N.lt_of_le_of_lt(5n, Nat.add(n, 10n), bound, N.le_trans(5n, 10n, Nat.add(n, 10n), {==}, N.le_add_left(10n, n)), fit)
  %idle(b, bound, lead_room, wide, nf) :
    {Mp.chunks.go(Cat.wires(xs), _) == Mp.chunks.end(Chunks.first(b, B.concat(Cat.wires(xs)))) : Chunks.Output()}
  %prepend_empty(xs, bound, room, wide, Chunk.facts(xs, bound, wide, room, right)) :
    {Mp.chunks.go(Cat.wires(xs), Chunks.first(b, Bytes.wire(v))) == Mp.chunks.end(Chunks.first(b, _)) : Chunks.Output()}
  Chunks.fold(~merge, b, bound, xs, v, wide, nf, Empty.empty_clean(), fit, left)
