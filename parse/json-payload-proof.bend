import Base
import ../encoding/utf8-spec.bend as Utf8
import bend-kit-json@0.7.3.3/json.bend as Json
import ./json-valid.bend as Domain
import ../json/value-model.bend as Model
import ../json/hub/grow-proof.bend as Grow
import ../json/hub/writer-proof.bend as Writer
import ../encoding/encoding.bend as E
import ../encoding/utf8-decode-proof.bend as Decode
import ../encoding/utf8-roundtrip-proof.bend as Round
import ../encoding/utf8-read-proof.bend as Read
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def feed(s: String, w: Json.W) -> Json.W:
  match s:
    case SNil{}: w
    case SCon{Chr{c},t}: feed(t,Json.w.put(w,c))

def feed_three(small: Bool, +c: U32, -tail: String, -w: Json.W) ->
    {feed(Utf8.point.three(small,c,tail),w) == feed(tail,Json.w.cp.of(Bool.pick(U32,small,3,4),c,w)) : Json.W}:
  match small:
    case True{}: {==}
    case False{}: {==}

def feed_two(small: Bool, +c: U32, -tail: String, -w: Json.W) ->
    {feed(Utf8.point.two(small,c,tail),w) ==
      feed(tail,Json.w.cp.of(Bool.pick(U32,small,2,Bool.pick(U32,U32.is_lt(c,65536),3,4)),c,w)) : Json.W}:
  match small:
    case True{}: {==}
    case False{}: feed_three(U32.is_lt(c,65536),c,tail,w)

def feed_point(ascii: Bool, +c: U32, -tail: String, -w: Json.W) ->
    {feed(Utf8.point(ascii,c,tail),w) ==
      feed(tail,Json.w.cp.of(Bool.pick(U32,ascii,1,Bool.pick(U32,U32.is_lt(c,2048),2,Bool.pick(U32,U32.is_lt(c,65536),3,4))),c,w)) : Json.W}:
  match ascii:
    case True{}: {==}
    case False{}: feed_two(U32.is_lt(c,2048),c,tail,w)

def feed_text(s: String, -w: Json.W) -> {feed(Utf8.encode(s),w) == Json.w.text(s,w) : Json.W}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c},+t}:
      %Equal.sym(Json.W,feed(Utf8.encode(SCon{Chr{c},t}),w),feed(Utf8.encode(t),Json.w.cp(c,w)),
        feed_point(U32.is_lt(c,128),c,Utf8.encode(t),w)) :
        {_ == Json.w.text(t,Json.w.cp(c,w)) : Json.W}
      feed_text(t,Json.w.cp(c,w))

def byte_text(s: String) -> {Model.byte.text(Domain.codes(s)) == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c},+tail}:
      Equal.cong(String,String,x => SCon{Chr{c},x},Model.byte.text(Domain.codes(tail)),tail,byte_text(tail))

def feed_codes(s: String, -w: Json.W) -> {Writer.feed(Domain.codes(s),w) == feed(s,w) : Json.W}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{c},tail}: feed_codes(tail,Json.w.put(w,c))

def head(s: String) -> U32:
  match s:
    case SNil{}: 0
    case SCon{Chr{c},t}: c

def tail(s: String) -> String:
  match s:
    case SNil{}: SNil{}
    case SCon{c,t}: t

def mask_octets(s: String, +h: {Packed.mask(s) == s : String}) -> Model.octets(Domain.codes(s)):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+c},+t}:
      +left : String = SCon{Chr{Bytes.b8(c)},Packed.mask(t)}
      +right : String = SCon{Chr{c},t}
      (Equal.cong(String,U32,head,left,right,h),mask_octets(t,Equal.cong(String,String,tail,left,right,h)))

def pack_change(-o: Json.W, +r: String, +raw: String, +same: {raw == r : String},
    h: {Json.w.done(o) == Bytes.from_string(raw) : Bytes.Bytes}) ->
    {Json.w.done(o) == Bytes.from_string(r) : Bytes.Bytes}:
  %same : {Json.w.done(o) == Bytes.from_string(_) : Bytes.Bytes}
  h

def byte_bound(+xs: List<&2,U32>, +r: String, +lim: Nat, same: {Model.byte.text(xs) == r : String},
    h: N.lt(Nat.add(String.length(r),3n),lim)) ->
    N.lt(Nat.add(String.length(Model.byte.text(xs)),3n),lim):
  %Equal.cong(String,Nat,String.length,r,Model.byte.text(xs),Equal.sym(String,Model.byte.text(xs),r,same)) : N.lt(Nat.add(_,3n),lim)
  h

def packed_with(-out: Json.W, -packed_out: Json.W, +r: String,
    same: {packed_out == out : Json.W}, h: {Json.w.done(packed_out) == Bytes.from_string(r) : Bytes.Bytes}) ->
    {Json.w.done(out) == Bytes.from_string(r) : Bytes.Bytes}:
  Equal.trans(Bytes.Bytes,Json.w.done(out),Json.w.done(packed_out),Bytes.from_string(r),
    Equal.cong(Json.W,Bytes.Bytes,Json.w.done,out,packed_out,Equal.sym(Json.W,packed_out,out,same)),h)

def packed(+s: String, +lim: Nat, cap: N.le(lim,L.pow2(32n)), h: Domain.Text(s,lim)) ->
    {Json.utf8(s) == Bytes.from_string(Utf8.encode(s)) : Bytes.Bytes}:
  (valid,bound) = h
  +r = Utf8.encode(s)
  packed_with(Json.w.text(s,Json.w.new()),Writer.feed(Domain.codes(r),Json.w.new()),r,
    Equal.trans(Json.W,Writer.feed(Domain.codes(r),Json.w.new()),feed(r,Json.w.new()),Json.w.text(s,Json.w.new()),
      feed_codes(r,Json.w.new()),feed_text(s,Json.w.new())),
    pack_change(Writer.feed(Domain.codes(r),Json.w.new()),r,Model.byte.text(Domain.codes(r)),byte_text(r),
      Grow.written(Domain.codes(r),mask_octets(r,Round.mask(s,valid)),lim,byte_bound(Domain.codes(r),r,lim,byte_text(r),bound),cap)))

def readback(+s: String, +lim: Nat, +cap: N.le(lim,L.pow2(32n)), +h: Domain.Text(s,lim)) ->
    {E.utf8.decode(Json.utf8(s)) == s : String}:
  (valid,bound) = h
  +r = Utf8.encode(s)
  %Equal.sym(Bytes.Bytes,Json.utf8(s),Bytes.from_string(r),packed(s,lim,cap,h)) : {E.utf8.decode(_) == s : String}
  %Equal.sym(String,E.utf8.decode(Bytes.from_string(r)),Utf8.decode(Utf8.octets(Bytes.from_string(r))),Decode.agrees(Bytes.from_string(r))) :
    {_ == s : String}
  %Equal.sym(String,Utf8.octets(Bytes.from_string(r)),Packed.mask(r),Read.from_string(r,lim,cap,bound)) : {Utf8.decode(_) == s : String}
  %Equal.sym(String,Packed.mask(r),r,Round.mask(s,valid)) : {Utf8.decode(_) == s : String}
  Round.model(s,valid)
