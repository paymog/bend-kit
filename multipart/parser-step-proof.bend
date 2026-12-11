import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/hub-proof.bend as Hub
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice

def observe(v: Bytes.View) -> {B.to_string(Bytes.wire(v)) == Bytes.observe(v) : String}:
  Bytes.View{n, t} = v
  Hub.to_string.same(n, t)

def text_of(+v: Bytes.View, +start: U32, +width: U32) -> String:
  String.take(String.drop(Bytes.observe(v), U32.to_nat(start)), U32.to_nat(width))

def text_loaded(+v: Bytes.View, +start: U32, +width: U32, h: {Bytes.observe(Slice.slice(v, start, width)) == text_of(v, start, width) : String} & Bytes.Canonical(Slice.slice(v, start, width))) ->
    {B.to_string(Bytes.wire(Slice.slice(v, start, width))) == text_of(v, start, width) : String}:
  (text, canonical) = h
  Equal.trans(String, B.to_string(Bytes.wire(Slice.slice(v, start, width))), Bytes.observe(Slice.slice(v, start, width)), text_of(v, start, width),
    observe(Slice.slice(v, start, width)), text)

def dropped(+v: Bytes.View, +start: U32) -> {Mp.drop(Bytes.wire(v), start) == Bytes.wire(Slice.slice(v, start, 4294967295)) : B.Bytes}:
  %Equal.sym(B.Bytes & B.Bytes, B.slice(Bytes.wire(v), start, 4294967295), (Bytes.wire(v), Bytes.wire(Slice.slice(v, start, 4294967295))), Slice.bridge(v, start, 4294967295)) :
    {B.snd(_) == Bytes.wire(Slice.slice(v, start, 4294967295)) : B.Bytes}
  {==}

def suffix(+v: Bytes.View, +i: U32, +dlen: U32, +bound: Nat, valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n))) ->
    {Mp.suffix.at(Bytes.wire(v), i, dlen) == (Bytes.wire(v), Mp.suffix.win(text_of(v, U32.add(i, dlen), 64))) : B.Bytes & U32}:
  +start = U32.add(i, dlen)
  +w = Slice.slice(v, start, 64)
  %Equal.sym(B.Bytes & B.Bytes, B.slice(Bytes.wire(v), start, 64), (Bytes.wire(v), Bytes.wire(w)), Slice.bridge(v, start, 64)) :
    {Mp.suffix.of(_) == (Bytes.wire(v), Mp.suffix.win(text_of(v, start, 64))) : B.Bytes & U32}
  %Equal.sym(String, B.to_string(Bytes.wire(w)), text_of(v, start, 64), text_loaded(v, start, 64, Slice.window(v, start, 64, bound, valid, room, wide))) :
    {(Bytes.wire(v), Mp.suffix.win(_)) == (Bytes.wire(v), Mp.suffix.win(text_of(v, start, 64))) : B.Bytes & U32}
  {==}

def heads_model(big: Bool, +v: Bytes.View, +j: U32, out: List<&1, Mp.Item>) -> Mp.Step:
  match big:
    case True{}: Mp.Bad{"multipart: header block or boundary line too long"}
    case False{}:
      +raw = text_of(v, 2, U32.sub(U32.max(j, 2), 2))
      Mp.heads.item(Mp.head.parse(raw), Bytes.wire(Slice.slice(v, U32.add(j, 4), 4294967295)), out)

def heads(big: Bool, +v: Bytes.View, +j: U32, -out: List<&1, Mp.Item>, +bound: Nat,
    valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n))) ->
    {Mp.heads.checked(big, Bytes.wire(v), j, out) == heads_model(big, v, j, out) : Mp.Step}:
  match big:
    case True{}: {==}
    case False{}:
      +width = U32.sub(U32.max(j, 2), 2)
      +w = Slice.slice(v, 2, width)
      +rest = U32.add(j, 4)
      %Equal.sym(B.Bytes & B.Bytes, B.slice(Bytes.wire(v), 2, width), (Bytes.wire(v), Bytes.wire(w)), Slice.bridge(v, 2, width)) :
        {Mp.heads.cut(j, _, out) == heads_model(False{}, v, j, out) : Mp.Step}
      %Equal.sym(B.Bytes, Mp.drop(Bytes.wire(v), rest), Bytes.wire(Slice.slice(v, rest, 4294967295)), dropped(v, rest)) :
        {Mp.heads.item(Mp.head.parse(B.to_string(Bytes.wire(w))), _, out) == heads_model(False{}, v, j, out) : Mp.Step}
      %Equal.sym(String, B.to_string(Bytes.wire(w)), text_of(v, 2, width), text_loaded(v, 2, width, Slice.window(v, 2, width, bound, valid, room, wide))) :
        {Mp.heads.item(Mp.head.parse(_), Bytes.wire(Slice.slice(v, rest, 4294967295)), out) == heads_model(False{}, v, j, out) : Mp.Step}
      {==}

def run(+stage: Mp.Stage, +delim: String, +dlen: U32, v: Bytes.View) -> Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>:
  Bytes.View{+n, t} = v
  Mp.go(U32.to_nat(U32.add(n, 8)), delim, dlen, Mp.More{stage, Bytes.wire(Bytes.View{n, t}), Nil{}})

def feed_go(v: Bytes.View, +stage: Mp.Stage, +delim: String, +dlen: U32) ->
    {Mp.feed.go(delim, dlen, stage, B.length(Bytes.wire(v))) == run(stage, delim, dlen, v) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}:
  Bytes.View{n, t} = v
  {==}

def feed(+stage: Mp.Stage, +delim: String, +dlen: U32, +pending: Bytes.View, +chunk: Bytes.View) ->
    {Mp.feed(Mp.Dec{delim, dlen, stage, Bytes.wire(pending)}, Bytes.wire(chunk)) ==
      run(stage, delim, dlen, Bytes.append(pending, chunk)) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}:
  +v = Bytes.append(pending, chunk)
  %Equal.sym(B.Bytes, B.append(Bytes.wire(pending), Bytes.wire(chunk)), Bytes.wire(v), Bytes.bridge(pending, chunk)) :
    {Mp.feed.go(delim, dlen, stage, B.length(_)) == run(stage, delim, dlen, v) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}
  feed_go(v, stage, delim, dlen)
