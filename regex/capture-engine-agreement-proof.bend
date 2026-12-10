import Base
import ./regex.bend as R
import ./capture-str-restart-proof.bend as Text
import ./capture-byte-entry-proof.bend as Byte
import ./capture-dfa-advance-proof.bend as A
import ./capture-dfa-replay-proof.bend as Replay
import ./byte-pike-run-proof.bend as Input
import ./dfa-byte-skip-proof.bend as Place
import ./capture-proof.bend as Cap
import ./capture-loop-compiled-proof.bend as Compile
import ./lex-token-proof.bend as Lex
import ../encoding/encoding.bend as Encoding
import ../encoding/utf8-spec.bend as Utf8
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def begin(+pat: String, +re: R.Regex, +s: String, +limit: Nat,
    lim: {limit == L.pow2(32n) : Nat}, fit: N.lt(String.length(s), limit), made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}) ->
    {Text.exec.at(re, 0, s) == Text.finish(s, 0, Text.engine(re), Text.init(re)) : A.Answer()}:
  Text.at.compiled(pat, re, 0, s, limit, lim, fit, N.zero_le(String.length(s)), made, {==})

def wanted(+src: Input.Source, re: R.Regex) ->
    {Byte.run.want(src, re) == R.exec.bytes.fin(Input.source.len(src),
      Input.output(Input.source.whole(src), Text.finish(Input.source.whole(src), 0, Text.engine(re), Text.init(re)))) : Bytes.Bytes & A.Answer()}:
  Input.Source{_, _, _} = src
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  {==}

def restore(+s: String, +len: U32, -a: Array<U32>, +answer: A.Answer(), same: {Encoding.utf8.encode(s) == Bytes.Bytes{len, a} : Bytes.Bytes}) ->
    {(Bytes.Bytes{len, a}, Cap.best(Cap.Utf8Offsets{s}, answer)) ==
      (Encoding.utf8.encode(s), Cap.best(Cap.Utf8Offsets{s}, answer)) : Bytes.Bytes & A.Answer()}:
  Equal.cong(Bytes.Bytes, Bytes.Bytes & A.Answer(), b => (b, Cap.best(Cap.Utf8Offsets{s}, answer)), Bytes.Bytes{len, a}, Encoding.utf8.encode(s),
    Equal.sym(Bytes.Bytes, Encoding.utf8.encode(s), Bytes.Bytes{len, a}, same))

def encoded(src: Input.Source, +answer: A.Answer(), bound: Input.Bound(src)) ->
    {R.exec.bytes.fin(Input.source.len(src), Input.output(Input.source.whole(src), answer)) ==
      (Encoding.utf8.encode(Input.source.whole(src)), Cap.best(Cap.Utf8Offsets{Input.source.whole(src)}, answer)) : Bytes.Bytes & A.Answer()}:
  Input.Source{+s, +len, +limit} = src
  (_, (_, (_, (_, same)))) = bound
  restore(s, len, Place.buffer(Input.Source{s, len, limit}), answer, same)

# Compare the shipped entry points before either literal filter can relocate them.
def run(+src: Input.Source, +limit: Nat, +lim31: Nat, +pat: String, +re: R.Regex,
    +top: {limit == L.pow2(32n) : Nat}, valid: Utf8.scalars(Input.source.whole(src)), +ready: Replay.Ready(src, re, pat, lim31),
    fit: N.lt(String.length(Input.source.whole(src)), limit), made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>},
    bound: Input.Bound(src)) ->
    {Byte.run.actual(src, re) == (Encoding.utf8.encode(Input.source.whole(src)),
      Cap.best(Cap.Utf8Offsets{Input.source.whole(src)}, Text.exec.at(re, 0, Input.source.whole(src)))) : Bytes.Bytes & A.Answer()}:
  +s = Input.source.whole(src)
  -want = Byte.run.want(src, re)
  -raw = Byte.run.actual(src, re)
  +model = Text.finish(s, 0, Text.engine(re), Text.init(re))
  +actual = Text.exec.at(re, 0, s)
  -frame = R.exec.bytes.fin(Input.source.len(src), Input.output(s, model))
  -out : Bytes.Bytes & A.Answer() = (Encoding.utf8.encode(s), Cap.best(Cap.Utf8Offsets{s}, model))
  -mapped : Bytes.Bytes & A.Answer() = (Encoding.utf8.encode(s), Cap.best(Cap.Utf8Offsets{s}, actual))
  same : {model == actual : A.Answer()} = Equal.sym(A.Answer(), actual, model, begin(pat, re, s, limit, top, fit, made))
  exact : {out == mapped : Bytes.Bytes & A.Answer()} =
    Equal.cong(A.Answer(), Bytes.Bytes & A.Answer(), a => (Encoding.utf8.encode(s), Cap.best(Cap.Utf8Offsets{s}, a)), model, actual, same)
  Equal.trans(Bytes.Bytes & A.Answer(), raw, want, mapped, Byte.run(src, re, pat, lim31, limit, top, valid, ready),
    Equal.trans(Bytes.Bytes & A.Answer(), want, frame, mapped, wanted(src, re),
      Equal.trans(Bytes.Bytes & A.Answer(), frame, out, mapped, encoded(src, model, bound), exact)))

def compiled(+src: Input.Source, +pat: String, +re: R.Regex, +limit: Nat, +half: Nat, +lim31: Nat,
    top: {limit == L.pow2(32n) : Nat}, fit: N.lt(String.length(Input.source.whole(src)), limit), +valid: Utf8.scalars(Input.source.whole(src)),
    power: {Nat.double(half) == L.pow2(32n) : Nat}, room: N.lt(Nat.add(Nat.add(String.length(pat), 2n), 1n), half),
    size: N.lt(Compile.cfuel(re), lim31), lim: {lim31 == L.pow2(31n) : Nat},
    +made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, +bounds: Input.Bound(src)) ->
    {Byte.run.actual(src, re) == (Encoding.utf8.encode(Input.source.whole(src)),
      Cap.best(Cap.Utf8Offsets{Input.source.whole(src)}, Text.exec.at(re, 0, Input.source.whole(src)))) : Bytes.Bytes & A.Answer()}:
  run(src, limit, lim31, pat, re, top, valid,
    (lim, (size, (Lex.compile(pat, re, half, power, room, made), (made, (valid, bounds))))), fit, made, bounds)

def Spans() -> Type:
  Bytes.Bytes & Maybe<&2, List<&2, Maybe<&2, R.Span>>>

def spans.pack(+s: String, +m: A.Answer(), -b: Bytes.Bytes) ->
    {R.find.bytes.fin((b, Cap.best(Cap.Utf8Offsets{s}, m))) == (b, Cap.result(s, R.find.spans(m))) : Spans()}:
  Equal.cong(Maybe<&2, List<&2, Maybe<&2, R.Span>>>, Spans(), x => (b, x),
    R.find.spans(Cap.best(Cap.Utf8Offsets{s}, m)), Cap.result(s, R.find.spans(m)), Cap.find.spans(s, m))

def spans(+s: String, +m: A.Answer(), -r: Bytes.Bytes & A.Answer(),
    eq: {r == (Encoding.utf8.encode(s), Cap.best(Cap.Utf8Offsets{s}, m)) : Bytes.Bytes & A.Answer()}) ->
    {R.find.bytes.fin(r) == (Encoding.utf8.encode(s), Cap.result(s, R.find.spans(m))) : Spans()}:
  %Equal.sym(Bytes.Bytes & A.Answer(), r, (Encoding.utf8.encode(s), Cap.best(Cap.Utf8Offsets{s}, m)), eq) :
    {R.find.bytes.fin(_) == (Encoding.utf8.encode(s), Cap.result(s, R.find.spans(m))) : Spans()}
  spans.pack(s, m, Encoding.utf8.encode(s))
