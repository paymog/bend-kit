import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/list.bend as ListProof
import ../bytes/hub-proof.bend as Hub
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./encode-frame-proof.bend as Enc
import ./decode-run-proof.bend as Run
import ./body-frame-proof.bend as Body

def empty_bytes() -> {B.new(0) == Bytes.wire(Slice.packed("")) : B.Bytes}:
  %Hub.alloc.model(0) : {B.Bytes{0, _} == Bytes.wire(Slice.packed("")) : B.Bytes}
  {==}

def no_text(s: String, len: {String.length(s) == 0n : Nat}) -> {s == "" : String}:
  match s:
    case SNil{}: {==}
    case SCon{c, +t}: Empty.absurd({SCon{c, t} == "" : String}, N.succ_ne_zero(String.length(t))(len))

def empty_clean() -> Bytes.Canonical(Slice.packed("")):
  {==}

def empty_observed() -> {Bytes.observe(Slice.packed("")) == "" : String}:
  {==}

def same_empty(+p: Bytes.View, +bound: Nat, +clean: Bytes.Canonical(p), +fit: Bytes.room(Bytes.count(p), bound),
    +wide: N.le(bound, L.pow2(32n)), zero: {U32.is_eq(Slice.width_of(p), 0) == True{} : Bool}) ->
    {B.new(0) == Bytes.wire(p) : B.Bytes}:
  +empty = Slice.packed("")
  +n = Bytes.count(p)
  eqn : {n == 0n : Nat} = (
    %Equal.sym(Nat, n, U32.to_nat(Slice.width_of(p)), Body.width_count(p)) : {_ == 0n : Nat}
    N.eq_of_is_eq(U32.to_nat(Slice.width_of(p)), 0n,
      (%L.u32_is_eq_nat(Slice.width_of(p), 0) : {_ == True{} : Bool}; zero)))
  er : Bytes.room(Bytes.count(empty), bound) = Bytes.room_le(Bytes.count(empty), n, bound, N.zero_le(n), fit)
  e : {Bytes.observe(empty) == Bytes.observe(p) : String} = Equal.trans(String, Bytes.observe(empty), "", Bytes.observe(p), empty_observed(),
    Equal.sym(String, Bytes.observe(p), "", no_text(Bytes.observe(p), Equal.trans(Nat, String.length(Bytes.observe(p)), n, 0n, Bytes.visible_length(p, bound, clean, fit, wide), eqn))))
  %Equal.sym(B.Bytes, B.new(0), Bytes.wire(empty), empty_bytes()) : {_ == Bytes.wire(p) : B.Bytes}
  Bytes.ext(empty, p, empty_clean(), clean, bound, er, fit, wide, e)

def append_empty(+p: Bytes.View, +bound: Nat, +clean: Bytes.Canonical(p), +fit: Bytes.room(Bytes.count(p), bound), +wide: N.le(bound, L.pow2(32n)),
    joined: Bytes.Facts(Slice.packed(""), p)) -> {B.append(B.new(0), Bytes.wire(p)) == Bytes.wire(p) : B.Bytes}:
  (len, (text, canon)) = joined
  +empty = Slice.packed("")
  +a = Bytes.append(empty, p)
  %Equal.sym(B.Bytes, B.new(0), Bytes.wire(empty), empty_bytes()) : {B.append(_, Bytes.wire(p)) == Bytes.wire(p) : B.Bytes}
  %Equal.sym(B.Bytes, B.append(Bytes.wire(empty), Bytes.wire(p)), Bytes.wire(a), Bytes.bridge(empty, p)) : {_ == Bytes.wire(p) : B.Bytes}
  Bytes.ext(a, p, canon, clean, bound,
    (%Equal.sym(Nat, Bytes.count(a), Bytes.count(p), len) : Bytes.room(_, bound); fit), fit, wide, text)

def app(+p: Bytes.View, +bound: Nat, +clean: Bytes.Canonical(p), +fit: Bytes.room(Bytes.count(p), bound), +wide: N.le(bound, L.pow2(32n))) ->
    {B.append(B.new(0), Bytes.wire(p)) == Bytes.wire(p) : B.Bytes}:
  append_empty(p, bound, clean, fit, wide, Bytes.facts(Slice.packed(""), p, bound, empty_clean(), clean, fit, wide))

def emit_body(empty: Bool, +p: Bytes.View, +bound: Nat, +clean: Bytes.Canonical(p), +fit: Bytes.room(Bytes.count(p), bound),
    +wide: N.le(bound, L.pow2(32n)), test: {U32.is_eq(Slice.width_of(p), 0) == empty : Bool}) ->
    {Bool.pick(B.Bytes, empty, B.new(0), B.append(B.new(0), Bytes.wire(p))) == Bytes.wire(p) : B.Bytes}:
  match empty:
    case True{}: same_empty(p, bound, clean, fit, wide, test)
    case False{}: app(p, bound, clean, fit, wide)

def Inv(-out: List<&1, Mp.Item>, -prior: List<&1, Mp.Part>) -> Type:
  @-more: List<&1, Mp.Item> ->
    {Mp.collect(List.reverse.go(&1, Mp.Item, out, more), Nil{}) == Mp.collect(more, prior) : List<&1, Mp.Part>}

def grow_flag(flag: Bool, +n: String, +f: Maybe<&2, String>, +c: Maybe<&2, String>, +p: Bytes.View,
    -out: List<&1, Mp.Item>, -prior: List<&1, Mp.Part>, old: Inv(out, prior),
    body: {Bool.pick(B.Bytes, flag, B.new(0), B.append(B.new(0), Bytes.wire(p))) == Bytes.wire(p) : B.Bytes}) ->
    Inv(Con{Mp.Tail{}, Mp.emit(flag, Bytes.wire(p), Con{Mp.Head{n, f, c}, out})}, Con{Mp.Part{n, f, c, Bytes.wire(p)}, prior}):
  match flag:
    case True{}:
      more =>
        -items : List<&1, Mp.Item> = Con{Mp.Head{n, f, c}, Con{Mp.Tail{}, more}}
        %body : {Mp.collect(List.reverse.go(&1, Mp.Item, out, items), Nil{}) == Mp.collect(more, Con{Mp.Part{n, f, c, _}, prior}) : List<&1, Mp.Part>}
        old(items)
    case False{}:
      more =>
        -items : List<&1, Mp.Item> = Con{Mp.Head{n, f, c}, Con{Mp.Body{Bytes.wire(p)}, Con{Mp.Tail{}, more}}}
        %body : {Mp.collect(List.reverse.go(&1, Mp.Item, out, items), Nil{}) == Mp.collect(more, Con{Mp.Part{n, f, c, _}, prior}) : List<&1, Mp.Part>}
        old(items)

def grow(+part: Enc.Part, -out: List<&1, Mp.Item>, -prior: List<&1, Mp.Part>, +bound: Nat, clean: Bytes.Canonical(Run.payload(part)),
    fit: Bytes.room(Bytes.count(Run.payload(part)), bound), wide: N.le(bound, L.pow2(32n)), old: Inv(out, prior)) ->
    Inv(Run.add_items(part, out), Con{Enc.wire(part), prior}):
  Enc.Part{+n, +f, +c, +p} = part
  +flag = U32.is_eq(Slice.width_of(p), 0)
  grow_flag(flag, n, f, c, p, out, prior, old, emit_body(flag, p, bound, clean, fit, wide, {==}))

def gather(+ps: List<&2, Enc.Part>, -out: List<&1, Mp.Item>, -prior: List<&1, Mp.Part>, +delim: String, +bound: Nat,
    +wide: N.le(bound, L.pow2(32n)), allowed: Enc.Allowed(ps, delim, bound), inv: Inv(out, prior)) ->
    {Mp.collect(List.reverse(&1, Mp.Item, Run.items_rev(ps, out)), Nil{}) ==
      List.reverse.go(&1, Mp.Part, Enc.parts(ps), prior) : List<&1, Mp.Part>}:
  match ps allowed:
    case Nil{} Unit{}: inv(Nil{})
    case Con{Enc.Part{+n, +f, +c, +body}, +tail} Tuple{ct, Tuple{miss, Tuple{clean, Tuple{fit, ht}}}}:
      +part : Enc.Part = Enc.Part{n, f, c, body}
      gather(tail, Run.add_items(part, out), Con{Enc.wire(part), prior}, delim, bound, wide, ht,
        grow(part, out, prior, bound, clean, fit, wide, inv))

def finish(+ps: List<&2, Enc.Part>, +delim: String, +dlen: U32, +bound: Nat, wide: N.le(bound, L.pow2(32n)), allowed: Enc.Allowed(ps, delim, bound)) ->
    {Mp.chunks.end(Mp.chunks.fed(Run.done(delim, dlen, Run.items_rev(ps, Nil{})), Nil{})) == Done{Enc.parts(ps)} :
      Result<&1, &1, String, List<&1, Mp.Part>>}:
  %Equal.sym(List<&1, Mp.Part>, Mp.collect(List.reverse(&1, Mp.Item, Run.items_rev(ps, Nil{})), Nil{}), List.reverse(&1, Mp.Part, Enc.parts(ps)),
      gather(ps, Nil{}, Nil{}, delim, bound, wide, allowed, more => {==})) :
    {Done{List.reverse(&1, Mp.Part, _)} == Done{Enc.parts(ps)} : Result<&1, &1, String, List<&1, Mp.Part>>}
  %Equal.sym(List<&1, Mp.Part>, List.reverse(&1, Mp.Part, List.reverse(&1, Mp.Part, Enc.parts(ps))), Enc.parts(ps),
      ListProof.reverse_reverse(&1, Mp.Part, Enc.parts(ps))) : {Done{_} == Done{Enc.parts(ps)} : Result<&1, &1, String, List<&1, Mp.Part>>}
  {==}
