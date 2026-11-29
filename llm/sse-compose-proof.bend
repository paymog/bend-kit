import Base
import ./LAWS.bend as Laws
import ./sse.bend as Sse
import ./sse-next-proof.bend as Next
import ./sse-budget-proof.bend as Budget
import ./sse-drain-proof.bend as Drain
import ./sse-offset-proof.bend as Offset
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ../lemmas/array.bend as Tree
import ./sse-boundary-proof.bend as Boundary
import ./sse-reader-proof.bend as Reader
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ./sse-feed-proof.bend as Feed
import ./sse-packed-proof.bend as Packed
import ../bytes/append-proof.bend as Model
import ./sse-buffer-proof.bend as Buffer
import ./sse-refinement-proof.bend as Refinement
import ./sse-scan-proof.bend as Scan
import ./sse-field-proof.bend as Field
import ../bits/array-proof.bend as Bound
import ../bytes/bytes.bend as Local
import ./sse-state-proof.bend as State
import ./sse-line-proof.bend as Line
import bend-mathlib@0.8.0.0/bool.bend as MBool

def reader_length(rd: Sse.Reader) -> U32:
  Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st} = rd
  len

def result_length(result: Sse.Reader & Sse.Next) -> U32:
  (rd, next) = result
  reader_length(rd)

def stop_length(line: Sse.Line, +len: U32) -> {result_length(Sse.stop(line, len)) == len : U32}:
  match line:
    case Sse.LMore{a, pos, cr, st}: {==}
    case Sse.LWant{a, pos, cr, st}: {==}
    case Sse.LGot{a, pos, cr, st, message}: {==}

def loop_length(fuel: Nat, line: Sse.Line, +len: U32) -> {result_length(Sse.loop(fuel, line, len)) == len : U32}:
  match fuel:
    case 0n: stop_length(line, len)
    case 1n+p:
      match line:
        case Sse.LMore{a, +pos, cr, st}: loop_length(p, Sse.line(a, len, pos, pos, cr, st), len)
        case Sse.LWant{a, pos, cr, st}: {==}
        case Sse.LGot{a, pos, cr, st, message}: {==}

def next_at_length(+len: U32, +seen: U32, st: Sse.St, skipped: Array<U32> & U32 & Bool) ->
  {result_length(Sse.next.at(len, seen, st, skipped)) == len : U32}:
  (a, +pos, cr) = skipped
  loop_length(Nat.add(U32.to_nat((len - pos : U32)), 2n), Sse.line(a, len, pos, seen, cr, st), len)

def next_length(rd: Sse.Reader) -> {result_length(Sse.next(rd)) == reader_length(rd) : U32}:
  Sse.Reader{Bytes.Bytes{+len, a}, +pos, +seen, cr, st} = rd
  next_at_length(len, seen, st, Sse.skip(cr, a, len, pos))

def reader_line(rd: Sse.Reader) -> Sse.Line:
  Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st} = rd
  Sse.LMore{a, pos, cr, st}

def reader_valid(rd: Sse.Reader, +limit: Nat) -> Type:
  Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st} = rd
  Drain.buffer_valid(len, a, pos, seen, limit) & Drain.state_valid(st, limit)

def stripped(view: Budget.view_type()) -> Budget.view_type():
  (tag, tail, cr, state, message) = view
  (0, tail, cr, state, None{})

def reader_view(rd: Sse.Reader) -> Budget.view_type():
  Sse.Reader{Bytes.Bytes{+len, a}, +pos, seen, cr, st} = rd
  Drain.line_view(len, Sse.LMore{a, pos, cr, st})

def result_reader(result: Sse.Reader & Sse.Next) -> Sse.Reader:
  (rd, next) = result
  rd

def result_valid(n: Sse.Next, +len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  canonical: Budget.canonical_seen((Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, n)),
  valid: Drain.line_valid(len, Budget.result_line((Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, n)), limit)) ->
  reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit):
  match n:
    case Sse.Want{}:
      %Equal.sym(U32, seen, len, canonical) : reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, _, cr, st}, limit)
      valid
    case Sse.Got{message}:
      (buffer, state, event) = valid
      %Equal.sym(U32, seen, pos, canonical) : reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, _, cr, st}, limit)
      (buffer, state)

def reader_relation(+len: U32, +other: U32, -left: Sse.Reader, -right: Sse.Reader, +limit: Nat) -> Type:
  {reader_length(left) == len : U32} & {reader_length(right) == other : U32} &
    {reader_view(left) == reader_view(right) : Budget.view_type()} &
    reader_valid(left, limit) & reader_valid(right, limit) &
    Budget.line_reserved(len, reader_line(left), limit)

def drain_relation(+len: U32, +other: U32, left: Sse.Reader & List<&1, Sse.Message>, right: Sse.Reader & List<&1, Sse.Message>, +limit: Nat) -> Type:
  (rd, acc) = left
  (other_rd, other_acc) = right
  reader_relation(len, other, rd, other_rd, limit) & {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}

def result_facts(n: Sse.Next, +len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  canonical: Budget.canonical_seen((Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, n)),
  valid: Drain.line_valid(len, Budget.result_line((Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, n)), limit)) ->
  reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit) &
    {stripped(Drain.line_view(len, Budget.result_line((Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, n)))) ==
      reader_view(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}) : Budget.view_type()} &
    {Budget.line_mass(len, Budget.result_line((Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, n))) ==
      Budget.line_mass(len, Sse.LMore{a, pos, cr, st}) : Nat}:
  match n:
    case Sse.Want{}:
      (result_valid(Sse.Want{}, len, a, pos, seen, cr, st, limit, canonical, valid), {==}, {==})
    case Sse.Got{message}:
      (result_valid(Sse.Got{message}, len, a, pos, seen, cr, st, limit, canonical, valid), {==}, {==})

def result_readers_facts(+len: U32, +other: U32, -a: Array<U32>, -b: Array<U32>, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  -n: Sse.Next, -m: Sse.Next, +limit: Nat,
  views: {Drain.line_view(len, Budget.result_line((Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, n))) ==
    Drain.line_view(other, Budget.result_line((Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, m))) : Budget.view_type()},
  reserve: Budget.line_reserved(len, Budget.result_line((Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, n)), limit),
  left: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, limit) &
    {stripped(Drain.line_view(len, Budget.result_line((Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, n)))) ==
      reader_view(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}) : Budget.view_type()} &
    {Budget.line_mass(len, Budget.result_line((Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, n))) == Budget.line_mass(len, Sse.LMore{a, s, cr, st}) : Nat},
  right: reader_valid(Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, limit) &
    {stripped(Drain.line_view(other, Budget.result_line((Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, m)))) ==
      reader_view(Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}) : Budget.view_type()} &
    {Budget.line_mass(other, Budget.result_line((Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, m))) == Budget.line_mass(other, Sse.LMore{b, t, other_cr, next}) : Nat}) ->
  reader_relation(len, other, Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st},
    Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, limit):
  (left_valid, left_view, mass) = left
  (right_valid, right_view, other_mass) = right
  ({==}, {==},
    Equal.trans(Budget.view_type(), reader_view(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}),
      stripped(Drain.line_view(len, Budget.result_line((Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, n)))),
      reader_view(Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}),
      Equal.sym(Budget.view_type(), stripped(Drain.line_view(len, Budget.result_line((Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, n)))),
        reader_view(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}), left_view),
      Equal.trans(Budget.view_type(),
        stripped(Drain.line_view(len, Budget.result_line((Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, n)))),
        stripped(Drain.line_view(other, Budget.result_line((Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, m)))),
        reader_view(Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}),
        Equal.cong(Budget.view_type(), Budget.view_type(), stripped,
          Drain.line_view(len, Budget.result_line((Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, n))),
          Drain.line_view(other, Budget.result_line((Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, m))), views), right_view)),
    left_valid, right_valid,
    (%mass : MNat.lt(Nat.add(Nat.add(_, 1n), 3n), limit); reserve))

def result_readers(+len: U32, +other: U32, -a: Array<U32>, -b: Array<U32>, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  n: Sse.Next, m: Sse.Next, +limit: Nat,
  certificate: Budget.next_certificate(len, other, (Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, n),
    (Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, m), limit)) ->
  reader_relation(len, other, Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st},
    Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, limit):
  (((views, left_valid, right_valid), reserve), left_seen, right_seen) = certificate
  result_readers_facts(len, other, a, b, s, t, seen, other_seen, cr, other_cr, st, next, n, m, limit,
    views, reserve, result_facts(n, len, a, s, seen, cr, st, limit, left_seen, left_valid),
    result_facts(m, other, b, t, other_seen, other_cr, next, limit, right_seen, right_valid))

def next_reader_relation(+len: U32, +other: U32, left: Sse.Reader & Sse.Next, right: Sse.Reader & Sse.Next, +limit: Nat,
  +left_length: {result_length(left) == len : U32}, +right_length: {result_length(right) == other : U32},
  certificate: Budget.next_certificate(len, other, left, right, limit)) ->
  reader_relation(len, other, result_reader(left), result_reader(right), limit):
  (Sse.Reader{Bytes.Bytes{+la, a}, +s, +seen, +cr, st}, n) = left
  (Sse.Reader{Bytes.Bytes{+lb, b}, +t, +other_seen, +other_cr, next}, m) = right
  %left_length : reader_relation(_, other, Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st},
    Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, limit)
  %right_length : reader_relation(la, _, Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st},
    Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, limit)
  result_readers(la, lb, a, b, s, t, seen, other_seen, cr, other_cr, st, next, n, m, limit,
    (%Equal.sym(U32, la, len, left_length) : Budget.next_certificate(_, lb,
      (Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}, n),
      (Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, m), limit)
     %Equal.sym(U32, lb, other, right_length) : Budget.next_certificate(len, _,
      (Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}, n),
      (Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, m), limit)
     certificate))

def next_length_keep(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  valid: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit)) ->
  {result_length(Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st})) == len : U32} &
    reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit):
  ((+src, prefix, tail, +ea, buffer), (+name, +old, +id, +retry, (+data_len, +data, +eq, shape, length, bound, reads))) = valid
  ((%Equal.sym(Array<U32>, a, Tree.reify(U32, src), ea) :
      {result_length(Sse.next(Sse.Reader{Bytes.Bytes{len, _}, pos, seen, cr, st})) == len : U32}
    %Equal.sym(Sse.St, st, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, eq) :
      {result_length(Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, _})) == len : U32}
    next_length(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr,
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}})),
    ((src, prefix, tail, ea, buffer), (name, old, id, retry, (data_len, data, eq, shape, length, bound, reads))))

def got_next_lengths(+len: U32, +other: U32, -a: Array<U32>, -b: Array<U32>, +s: U32, +t: U32,
  +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  views: {Drain.line_view(len, Sse.LMore{a, s, cr, st}) == Drain.line_view(other, Sse.LMore{b, t, other_cr, next}) : Budget.view_type()},
  reserve: Budget.line_reserved(len, Sse.LMore{a, s, cr, st}, limit),
  left: {result_length(Sse.next(Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st})) == len : U32} &
    reader_valid(Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}, limit),
  right: {result_length(Sse.next(Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next})) == other : U32} &
    reader_valid(Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next}, limit)) ->
  {result_length(Sse.next(Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st})) == len : U32} &
    {result_length(Sse.next(Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next})) == other : U32} &
    Budget.next_certificate(len, other,
      Sse.next(Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}),
      Sse.next(Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next}), limit):
  (left_length, left_valid) = left
  (right_length, right_valid) = right
  (left_length, right_length, Next.next_ready(len, other, a, b, s, t, cr, other_cr, st, next, delta, limit,
    hu, ends, reserve, (views, left_valid, right_valid)))

def after_next(+len: U32, +other: U32, -left: Sse.Reader, -right: Sse.Reader, +limit: Nat) -> Type:
  {result_length(Sse.next(left)) == len : U32} & {result_length(Sse.next(right)) == other : U32} &
    Budget.next_certificate(len, other, Sse.next(left), Sse.next(right), limit)

def got_next_restarted(+len: U32, +other: U32, -a: Array<U32>, -b: Array<U32>, +s: U32, +t: U32,
  +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  -event: Sse.Message, -other_event: Sse.Message, +delta: Nat, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  certificate: Budget.next_certificate(len, other,
    (Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}, Sse.Got{event}),
    (Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next}, Sse.Got{other_event}), limit)) ->
  after_next(len, other, Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st},
    Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next}, limit):
  (((views, (left_buffer, left_state, left_message), (right_buffer, right_state, right_message)), reserve), left_seen, right_seen) = certificate
  got_next_lengths(len, other, a, b, s, t, cr, other_cr, st, next, delta, limit, hu, ends,
    Equal.cong(Budget.view_type(), Budget.view_type(), stripped,
      Drain.line_view(len, Sse.LGot{a, s, cr, st, event}), Drain.line_view(other, Sse.LGot{b, t, other_cr, next, other_event}), views),
    reserve,
    next_length_keep(len, a, s, s, cr, st, limit, (left_buffer, left_state)),
    next_length_keep(other, b, t, t, other_cr, next, limit, (right_buffer, right_state)))

# Transport readers before next: https://github.com/bendlang/bend/issues/1071.
def after_next_transport(+len: U32, +other: U32, -left: Sse.Reader, -right: Sse.Reader,
  -normalized_left: Sse.Reader, -normalized_right: Sse.Reader, +limit: Nat,
  ea: {left == normalized_left : Sse.Reader}, eb: {right == normalized_right : Sse.Reader},
  certificate: after_next(len, other, normalized_left, normalized_right, limit)) ->
  after_next(len, other, left, right, limit):
  %Equal.sym(Sse.Reader, left, normalized_left, ea) : after_next(len, other, _, right, limit)
  %Equal.sym(Sse.Reader, right, normalized_right, eb) : after_next(len, other, normalized_left, _, limit)
  certificate

def got_next(+len: U32, +other: U32, -a: Array<U32>, -b: Array<U32>, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  -event: Sse.Message, -other_event: Sse.Message, +delta: Nat, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  certificate: Budget.next_certificate(len, other,
    (Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, Sse.Got{event}),
    (Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, Sse.Got{other_event}), limit)) ->
  after_next(len, other, Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st},
    Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, limit):
  (((views, left_valid, right_valid), reserve), left_seen, right_seen) = certificate
  after_next_transport(len, other,
    Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next},
    Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}, Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next}, limit,
    Equal.cong(U32, Sse.Reader, x => Sse.Reader{Bytes.Bytes{len, a}, s, x, cr, st}, seen, s, left_seen),
    Equal.cong(U32, Sse.Reader, x => Sse.Reader{Bytes.Bytes{other, b}, t, x, other_cr, next}, other_seen, t, right_seen),
    got_next_restarted(len, other, a, b, s, t, cr, other_cr, st, next, event, other_event, delta, limit,
      hu, ends, (((views, left_valid, right_valid), reserve), {==}, {==})))

def certificate_retarget(+len: U32, +other: U32, +la: U32, +lb: U32,
  -left: Sse.Reader & Sse.Next, -right: Sse.Reader & Sse.Next, +limit: Nat,
  ea: {la == len : U32}, eb: {lb == other : U32},
  certificate: Budget.next_certificate(len, other, left, right, limit)) ->
  Budget.next_certificate(la, lb, left, right, limit):
  %Equal.sym(U32, la, len, ea) : Budget.next_certificate(_, lb, left, right, limit)
  %Equal.sym(U32, lb, other, eb) : Budget.next_certificate(len, _, left, right, limit)
  certificate

def after_next_retarget(+len: U32, +other: U32, +la: U32, +lb: U32,
  -left: Sse.Reader, -right: Sse.Reader, +limit: Nat,
  ea: {la == len : U32}, eb: {lb == other : U32},
  certificate: after_next(la, lb, left, right, limit)) -> after_next(len, other, left, right, limit):
  %ea : after_next(_, other, left, right, limit)
  %eb : after_next(la, _, left, right, limit)
  certificate

def got_next_fixed(+len: U32, +other: U32, +la: U32, +lb: U32,
  -a: Array<U32>, -b: Array<U32>, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  -event: Sse.Message, -other_event: Sse.Message, +delta: Nat, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  +ea: {la == len : U32}, +eb: {lb == other : U32},
  certificate: Budget.next_certificate(len, other,
    (Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}, Sse.Got{event}),
    (Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, Sse.Got{other_event}), limit)) ->
  after_next(len, other, Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st},
    Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, limit):
  after_next_retarget(len, other, la, lb,
    Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}, Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, limit, ea, eb,
    got_next(la, lb, a, b, s, t, seen, other_seen, cr, other_cr, st, next, event, other_event, delta, limit,
      hu, (%Equal.sym(U32, la, len, ea) : Offset.offset(delta, _, lb);
        %Equal.sym(U32, lb, other, eb) : Offset.offset(delta, len, _); ends),
      certificate_retarget(len, other, la, lb,
        (Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}, Sse.Got{event}),
        (Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, Sse.Got{other_event}), limit, ea, eb, certificate)))

def render_maybe(message: Maybe<&1, String & String & String>) -> String:
  match message:
    case None{}: ""
    case Some{(name, data, id)}: name ++ "|" ++ data ++ "|" ++ id

def render_view(view: Budget.view_type()) -> String:
  (tag, tail, cr, state, message) = view
  render_maybe(message)

def prepend_equal(+name: String, -data: Bytes.Bytes, +id: String,
  +other_name: String, -other_data: Bytes.Bytes, +other_id: String,
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  event: {name ++ "|" ++ Bytes.to_string(data) ++ "|" ++ id ==
    other_name ++ "|" ++ Bytes.to_string(other_data) ++ "|" ++ other_id : String},
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  {Laws.show(Con{Sse.Message{name, data, id}, acc}) ==
    Laws.show(Con{Sse.Message{other_name, other_data, other_id}, other_acc}) : List<&2, String>}:
  Equal.trans(List<&2, String>,
    Con{name ++ "|" ++ Bytes.to_string(data) ++ "|" ++ id, Laws.show(acc)},
    Con{other_name ++ "|" ++ Bytes.to_string(other_data) ++ "|" ++ other_id, Laws.show(acc)},
    Con{other_name ++ "|" ++ Bytes.to_string(other_data) ++ "|" ++ other_id, Laws.show(other_acc)},
    Equal.cong(String, List<&2, String>, x => Con{x, Laws.show(acc)},
      name ++ "|" ++ Bytes.to_string(data) ++ "|" ++ id,
      other_name ++ "|" ++ Bytes.to_string(other_data) ++ "|" ++ other_id, event),
    Equal.cong(List<&2, String>, List<&2, String>,
      xs => Con{other_name ++ "|" ++ Bytes.to_string(other_data) ++ "|" ++ other_id, xs},
      Laws.show(acc), Laws.show(other_acc), same))

def drain_goal(+fuel: Nat, +len: U32, +other: U32, -left: Sse.Reader & Sse.Next, -right: Sse.Reader & Sse.Next, +limit: Nat) -> Type:
  @-acc: List<&1, Sse.Message> -> @-other_acc: List<&1, Sse.Message> ->
    {result_length(left) == len : U32} -> {result_length(right) == other : U32} ->
    Budget.next_certificate(len, other, left, right, limit) ->
    {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>} ->
    drain_relation(len, other, Laws.drain(fuel, left, acc), Laws.drain(fuel, right, other_acc), limit)

def drain_continue(+fuel: Nat, +len: U32, +other: U32, -left: Sse.Reader, -right: Sse.Reader, +limit: Nat,
  continue: drain_goal(fuel, len, other, Sse.next(left), Sse.next(right), limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  facts: after_next(len, other, left, right, limit),
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(len, other, Laws.drain(fuel, Sse.next(left), acc), Laws.drain(fuel, Sse.next(right), other_acc), limit):
  (left_length, right_length, certificate) = facts
  continue(acc, other_acc, left_length, right_length, certificate, same)

def drain_got_step(-P: Type, +len: U32, +other: U32, +la: U32, +lb: U32,
  -a: Array<U32>, -b: Array<U32>, +s: U32, +t: U32, +seen: U32, +other_seen: U32,
  +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  +name: String, -data: Bytes.Bytes, +id: String, +other_name: String, -other_data: Bytes.Bytes, +other_id: String,
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>, +delta: Nat, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  ea: {la == len : U32}, eb: {lb == other : U32},
  continue: after_next(len, other, Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st},
      Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, limit) ->
    {Laws.show(Con{Sse.Message{name, data, id}, acc}) ==
      Laws.show(Con{Sse.Message{other_name, other_data, other_id}, other_acc}) : List<&2, String>} -> P,
  certificate: Budget.next_certificate(len, other,
    (Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}, Sse.Got{Sse.Message{name, data, id}}),
    (Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, Sse.Got{Sse.Message{other_name, other_data, other_id}}), limit),
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) -> P:
  (((+views, left_valid, right_valid), reserve), left_seen, right_seen) = certificate
  continue(
    got_next_fixed(len, other, la, lb, a, b, s, t, seen, other_seen, cr, other_cr, st, next,
      Sse.Message{name, data, id}, Sse.Message{other_name, other_data, other_id}, delta, limit, hu, ends, ea, eb,
      (((views, left_valid, right_valid), reserve), left_seen, right_seen)),
    prepend_equal(name, data, id, other_name, other_data, other_id, acc, other_acc,
      Equal.cong(Budget.view_type(), String, render_view,
        Drain.line_view(len, Sse.LGot{a, s, cr, st, Sse.Message{name, data, id}}),
        Drain.line_view(other, Sse.LGot{b, t, other_cr, next, Sse.Message{other_name, other_data, other_id}}), views), same))

def drain_mismatch(-P: Type, +len: U32, +other: U32, -left: Sse.Reader & Sse.Next, -right: Sse.Reader & Sse.Next,
  +limit: Nat, +i: U32, +j: U32,
  left_tag: {Budget.view_tag(Drain.line_view(len, Budget.result_line(left))) == i : U32},
  right_tag: {Budget.view_tag(Drain.line_view(other, Budget.result_line(right))) == j : U32},
  different: {Nat.is_eq(U32.to_nat(i), U32.to_nat(j)) == False{} : Bool},
  certificate: Budget.next_certificate(len, other, left, right, limit)) -> P:
  (((views, left_valid, right_valid), reserve), left_seen, right_seen) = certificate
  Empty.absurd(P, Budget.unequal_tags(i, j, different,
    Equal.trans(U32, i, Budget.view_tag(Drain.line_view(len, Budget.result_line(left))), j,
      Equal.sym(U32, Budget.view_tag(Drain.line_view(len, Budget.result_line(left))), i, left_tag),
      Equal.trans(U32, Budget.view_tag(Drain.line_view(len, Budget.result_line(left))),
        Budget.view_tag(Drain.line_view(other, Budget.result_line(right))), j,
        Equal.cong(Budget.view_type(), U32, Budget.view_tag,
          Drain.line_view(len, Budget.result_line(left)), Drain.line_view(other, Budget.result_line(right)), views), right_tag))))

def drain_zero(+len: U32, +other: U32, left: Sse.Reader & Sse.Next, right: Sse.Reader & Sse.Next, +limit: Nat) ->
  drain_goal(0n, len, other, left, right, limit):
  (rd, n) = left
  (other_rd, m) = right
  acc => other_acc => left_length => right_length => certificate => same =>
    (next_reader_relation(len, other, (rd, n), (other_rd, m), limit, left_length, right_length, certificate), same)

def drain_pair_succ(+fuel: Nat, +len: U32, +other: U32, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +ends: Offset.offset(delta, len, other),
  ih: @left: Sse.Reader & Sse.Next -> @right: Sse.Reader & Sse.Next -> drain_goal(fuel, len, other, left, right, limit),
  left: Sse.Reader & Sse.Next, right: Sse.Reader & Sse.Next) -> drain_goal(1n+fuel, len, other, left, right, limit):
  match left right:
    case Tuple{Sse.Reader{Bytes.Bytes{+la, a}, +s, +seen, +cr, st}, Sse.Want{}} Tuple{Sse.Reader{Bytes.Bytes{+lb, b}, +t, +other_seen, +other_cr, next}, Sse.Want{}}:
      acc => other_acc => ea => eb => certificate => same =>
        (next_reader_relation(len, other,
          (Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}, Sse.Want{}),
          (Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, Sse.Want{}), limit, ea, eb, certificate), same)
    case Tuple{Sse.Reader{Bytes.Bytes{+la, a}, +s, +seen, +cr, st}, Sse.Want{}} Tuple{Sse.Reader{Bytes.Bytes{+lb, b}, +t, +other_seen, +other_cr, next}, Sse.Got{message}}:
      acc => other_acc => ea => eb => certificate => same =>
        drain_mismatch(drain_relation(len, other,
          Laws.drain(1n+fuel, (Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}, Sse.Want{}), acc),
          Laws.drain(1n+fuel, (Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, Sse.Got{message}), other_acc), limit),
          len, other, (Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}, Sse.Want{}),
          (Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, Sse.Got{message}), limit, 1, 2, {==}, {==}, {==}, certificate)
    case Tuple{Sse.Reader{Bytes.Bytes{+la, a}, +s, +seen, +cr, st}, Sse.Got{message}} Tuple{Sse.Reader{Bytes.Bytes{+lb, b}, +t, +other_seen, +other_cr, next}, Sse.Want{}}:
      acc => other_acc => ea => eb => certificate => same =>
        drain_mismatch(drain_relation(len, other,
          Laws.drain(1n+fuel, (Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}, Sse.Got{message}), acc),
          Laws.drain(1n+fuel, (Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, Sse.Want{}), other_acc), limit),
          len, other, (Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}, Sse.Got{message}),
          (Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, Sse.Want{}), limit, 2, 1, {==}, {==}, {==}, certificate)
    case Tuple{Sse.Reader{Bytes.Bytes{+la, a}, +s, +seen, +cr, st}, Sse.Got{Sse.Message{+name, data, +id}}} Tuple{Sse.Reader{Bytes.Bytes{+lb, b}, +t, +other_seen, +other_cr, next}, Sse.Got{Sse.Message{+other_name, other_data, +other_id}}}:
      acc => other_acc => ea => eb => certificate => same =>
        drain_got_step(drain_relation(len, other,
          Laws.drain(fuel, Sse.next(Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}), Con{Sse.Message{name, data, id}, acc}),
          Laws.drain(fuel, Sse.next(Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}), Con{Sse.Message{other_name, other_data, other_id}, other_acc}), limit),
          len, other, la, lb, a, b, s, t, seen, other_seen, cr, other_cr, st, next,
          name, data, id, other_name, other_data, other_id, acc, other_acc, delta, limit, hu, ends, ea, eb,
          facts => messages => drain_continue(fuel, len, other,
            Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}, Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, limit,
            ih(Sse.next(Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}), Sse.next(Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next})),
            Con{Sse.Message{name, data, id}, acc}, Con{Sse.Message{other_name, other_data, other_id}, other_acc}, facts, messages),
          certificate, same)

def drain_refines(fuel: Nat, +len: U32, +other: U32, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +ends: Offset.offset(delta, len, other)) ->
  @left: Sse.Reader & Sse.Next -> @right: Sse.Reader & Sse.Next -> drain_goal(fuel, len, other, left, right, limit):
  match fuel:
    case 0n: left => right => drain_zero(len, other, left, right, limit)
    case 1n+ +p:
      left => right => drain_pair_succ(p, len, other, delta, limit, hu, ends,
        drain_refines(p, len, other, delta, limit, hu, ends), left, right)

def started_next(+len: U32, +other: U32, -a: Array<U32>, -b: Array<U32>, +s: U32, +t: U32,
  +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  reserve: Budget.line_reserved(len, Sse.LMore{a, s, cr, st}, limit),
  relation: Drain.line_relation(len, other, Sse.LMore{a, s, cr, st}, Sse.LMore{b, t, other_cr, next}, limit)) ->
  after_next(len, other, Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st},
    Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next}, limit):
  (views, left_valid, right_valid) = relation
  got_next_lengths(len, other, a, b, s, t, cr, other_cr, st, next, delta, limit, hu, ends, views, reserve,
    next_length_keep(len, a, s, s, cr, st, limit, left_valid),
    next_length_keep(other, b, t, t, other_cr, next, limit, right_valid))

def drain_started_refines(+fuel: Nat, +len: U32, +other: U32, a: Array<U32>, b: Array<U32>, +s: U32, +t: U32,
  +cr: Bool, +other_cr: Bool, st: Sse.St, next: Sse.St, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +ends: Offset.offset(delta, len, other),
  reserve: Budget.line_reserved(len, Sse.LMore{a, s, cr, st}, limit),
  relation: Drain.line_relation(len, other, Sse.LMore{a, s, cr, st}, Sse.LMore{b, t, other_cr, next}, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(len, other,
    Laws.drain(fuel, Sse.next(Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}), acc),
    Laws.drain(fuel, Sse.next(Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next}), other_acc), limit):
  drain_continue(fuel, len, other,
    Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}, Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next}, limit,
    drain_refines(fuel, len, other, delta, limit, hu, ends)(
      Sse.next(Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}),
      Sse.next(Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next})),
    acc, other_acc,
    started_next(len, other, a, b, s, t, cr, other_cr, st, next, delta, limit, hu, ends, reserve, relation), same)

def normalize_tree_copies(+prefix: String, +tail: String, +len: U32, +src: Tree.Tree<U32>, +pos: U32, +seen: U32,
  +cr: Bool, -st: Sse.St, +limit: Nat, hu: MNat.le(limit, Lemmas.pow2(32n)),
  copies: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit) &
    Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit)) ->
  {Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}) ==
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, pos, cr, st}) : Sse.Reader & Sse.Next} &
    Reader.valid_buffer("", Drain.restarted_tail(len, src, pos), len, src, pos, pos, limit):
  (for_restart, (shape, hl, lower, upper, width, length, reads, clean)) = copies
  (Next.next_restart(cr, prefix, tail, len, src, pos, seen, st, limit, hu, for_restart),
    Drain.restarted_buffer(len, src, pos, limit, shape, hl,
      MNat.le_trans(U32.to_nat(pos), U32.to_nat(seen), U32.to_nat(len), lower, upper)))

def normalize_tree(+prefix: String, +tail: String, +len: U32, +src: Tree.Tree<U32>, +pos: U32, +seen: U32,
  +cr: Bool, -st: Sse.St, +limit: Nat, hu: MNat.le(limit, Lemmas.pow2(32n)),
  valid: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit)) ->
  {Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}) ==
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, pos, cr, st}) : Sse.Reader & Sse.Next} &
    Reader.valid_buffer("", Drain.restarted_tail(len, src, pos), len, src, pos, pos, limit):
  normalize_tree_copies(prefix, tail, len, src, pos, seen, cr, st, limit, hu,
    Boundary.duplicate_valid(prefix, tail, len, src, pos, seen, limit, valid))

def normalize_reader_parts(+len: U32, +src: Tree.Tree<U32>, +pos: U32, +seen: U32,
  +cr: Bool, -st: Sse.St, +limit: Nat, -a: Array<U32>, +ea: {a == Tree.reify(U32, src) : Array<U32>},
  state: Drain.state_valid(st, limit),
  normalized: {Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}) ==
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, pos, cr, st}) : Sse.Reader & Sse.Next} &
    Reader.valid_buffer("", Drain.restarted_tail(len, src, pos), len, src, pos, pos, limit)) ->
  {Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}) ==
    Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, pos, cr, st}) : Sse.Reader & Sse.Next} &
    Drain.line_valid(len, Sse.LMore{a, pos, cr, st}, limit):
  (eq, buffer) = normalized
  ((%Equal.sym(Array<U32>, a, Tree.reify(U32, src), ea) :
    {Sse.next(Sse.Reader{Bytes.Bytes{len, _}, pos, seen, cr, st}) ==
      Sse.next(Sse.Reader{Bytes.Bytes{len, _}, pos, pos, cr, st}) : Sse.Reader & Sse.Next}; eq),
    ((src, "", Drain.restarted_tail(len, src, pos), ea, buffer), state))

def normalize_reader(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32,
  +cr: Bool, -st: Sse.St, +limit: Nat, hu: MNat.le(limit, Lemmas.pow2(32n)),
  valid: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit)) ->
  {Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}) ==
    Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, pos, cr, st}) : Sse.Reader & Sse.Next} &
    Drain.line_valid(len, Sse.LMore{a, pos, cr, st}, limit):
  ((+src, +prefix, +tail, ea, buffer), state) = valid
  normalize_reader_parts(len, src, pos, seen, cr, st, limit, a, ea, state,
    normalize_tree(prefix, tail, len, src, pos, seen, cr, st, limit, hu, buffer))

def after_next_results(+len: U32, +other: U32, -left: Sse.Reader, -right: Sse.Reader,
  -normalized_left: Sse.Reader, -normalized_right: Sse.Reader, +limit: Nat,
  +ea: {Sse.next(left) == Sse.next(normalized_left) : Sse.Reader & Sse.Next},
  +eb: {Sse.next(right) == Sse.next(normalized_right) : Sse.Reader & Sse.Next},
  certificate: after_next(len, other, normalized_left, normalized_right, limit)) ->
  after_next(len, other, left, right, limit):
  (left_length, right_length, paired) = certificate
  (Equal.trans(U32, result_length(Sse.next(left)), result_length(Sse.next(normalized_left)), len,
      Equal.cong(Sse.Reader & Sse.Next, U32, result_length, Sse.next(left), Sse.next(normalized_left), ea), left_length),
    Equal.trans(U32, result_length(Sse.next(right)), result_length(Sse.next(normalized_right)), other,
      Equal.cong(Sse.Reader & Sse.Next, U32, result_length, Sse.next(right), Sse.next(normalized_right), eb), right_length),
    Budget.next_transport(len, other, Sse.next(left), Sse.next(right), Sse.next(normalized_left), Sse.next(normalized_right), limit, ea, eb, paired))

def started_seen_parts(+len: U32, +other: U32, -a: Array<U32>, -b: Array<U32>, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  views: {Drain.line_view(len, Sse.LMore{a, s, cr, st}) == Drain.line_view(other, Sse.LMore{b, t, other_cr, next}) : Budget.view_type()},
  reserve: Budget.line_reserved(len, Sse.LMore{a, s, cr, st}, limit),
  left: {Sse.next(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}) ==
    Sse.next(Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}) : Sse.Reader & Sse.Next} & Drain.line_valid(len, Sse.LMore{a, s, cr, st}, limit),
  right: {Sse.next(Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}) ==
    Sse.next(Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next}) : Sse.Reader & Sse.Next} & Drain.line_valid(other, Sse.LMore{b, t, other_cr, next}, limit)) ->
  after_next(len, other, Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st},
    Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, limit):
  (ea, left_valid) = left
  (eb, right_valid) = right
  after_next_results(len, other,
    Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next},
    Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}, Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next}, limit, ea, eb,
    started_next(len, other, a, b, s, t, cr, other_cr, st, next, delta, limit, hu, ends, reserve, (views, left_valid, right_valid)))

def started_seen(+len: U32, +other: U32, -a: Array<U32>, -b: Array<U32>, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  relation: reader_relation(len, other, Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st},
    Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, limit)) ->
  after_next(len, other, Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st},
    Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, limit):
  (left_length, right_length, views, left_valid, right_valid, reserve) = relation
  started_seen_parts(len, other, a, b, s, t, seen, other_seen, cr, other_cr, st, next, delta, limit, hu, ends,
    views, reserve, normalize_reader(len, a, s, seen, cr, st, limit, hu, left_valid),
    normalize_reader(other, b, t, other_seen, other_cr, next, limit, hu, right_valid))

def feed_drain_refines(+len: U32, a: Array<U32>, b: Array<U32>, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, st: Sse.St, next: Sse.St, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  relation: reader_relation(len, len, Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st},
    Sse.Reader{Bytes.Bytes{len, b}, t, other_seen, other_cr, next}, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(len, len,
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, acc),
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, b}, t, other_seen, other_cr, next}, other_acc), limit):
  drain_continue(Nat.add(U32.to_nat(len), 1n), len, len,
    Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, Sse.Reader{Bytes.Bytes{len, b}, t, other_seen, other_cr, next}, limit,
    drain_refines(Nat.add(U32.to_nat(len), 1n), len, len, 0n, limit, hu, {==})(
      Sse.next(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}),
      Sse.next(Sse.Reader{Bytes.Bytes{len, b}, t, other_seen, other_cr, next})),
    acc, other_acc,
    started_seen(len, len, a, b, s, t, seen, other_seen, cr, other_cr, st, next, 0n, limit, hu, {==}, relation), same)

def zero_width(+len: U32) -> {U32.to_nat((len - 0 : U32)) == U32.to_nat(len) : Nat}:
  Equal.trans(Nat, U32.to_nat((len - 0 : U32)), Nat.sub(U32.to_nat(len), 0n), U32.to_nat(len),
    Lemmas.u32_sub_nat(len, 0, MNat.zero_le(U32.to_nat(len))), MNat.sub_zero(U32.to_nat(len)))

def zero_reader_view(+prefix: String, +tail: String, +len: U32, +src: Tree.Tree<U32>,
  +seen: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  valid: Reader.valid_buffer(prefix, tail, len, src, 0, seen, limit)) ->
  {reader_view(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, 0, seen, cr, st}) ==
    (0, prefix ++ tail, cr, Drain.state_view(st), None{}) : Budget.view_type()}:
  (shape, hl, hp, hs, ep, +length, reads, clean) = valid
  Equal.cong(String, Budget.view_type(), text => (0, text, cr, Drain.state_view(st), None{}),
    Buffer.observed(U32.to_nat((len - 0 : U32)), Bytes.peek(Tree.reify(U32, src), 0), 0), prefix ++ tail,
    (%Equal.sym(Nat, U32.to_nat((len - 0 : U32)), U32.to_nat(len), zero_width(len)) :
      {Buffer.observed(_, Bytes.peek(Tree.reify(U32, src), 0), 0) == prefix ++ tail : String}
     %Equal.sym(Nat, U32.to_nat(len), String.length(prefix ++ tail), length) :
      {Buffer.observed(_, Bytes.peek(Tree.reify(U32, src), 0), 0) == prefix ++ tail : String}
     Packed.reads_observed(prefix ++ tail, src, 0, reads)))

def zero_reader_certificate(+prefix: String, +tail: String, +len: U32, +src: Tree.Tree<U32>,
  +seen: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), String.length(prefix ++ tail)), 1n), 3n), limit),
  state: Drain.state_valid(st, limit),
  buffers: Reader.valid_buffer(prefix, tail, len, src, 0, seen, limit) &
    Reader.valid_buffer(prefix, tail, len, src, 0, seen, limit)) ->
  {reader_view(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, 0, seen, cr, st}) ==
    (0, prefix ++ tail, cr, Drain.state_view(st), None{}) : Budget.view_type()} &
    reader_valid(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, 0, seen, cr, st}, limit) &
    Budget.line_reserved(len, Sse.LMore{Tree.reify(U32, src), 0, cr, st}, limit):
  (observe, (shape, +hl, +hp, +hs, +ep, +length, reads, clean)) = buffers
  (zero_reader_view(prefix, tail, len, src, seen, cr, st, limit, observe),
    ((src, prefix, tail, {==}, shape, hl, hp, hs, ep, length, reads, clean), state),
    (%Equal.sym(Nat, U32.to_nat((len - 0 : U32)), U32.to_nat(len), zero_width(len)) :
      MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), _), 1n), 3n), limit)
     %Equal.sym(Nat, U32.to_nat(len), String.length(prefix ++ tail), length) :
      MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), _), 1n), 3n), limit)
     reserve))

def feed_room(+size: Nat, +width: Nat, +limit: Nat,
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(size, width), 1n), 3n), limit)) ->
  MNat.lt(Nat.add(width, 3n), limit):
  MNat.lt_of_le_of_lt(Nat.add(width, 3n), Nat.add(Nat.add(Nat.add(size, width), 1n), 3n), limit,
    MNat.add_le_add_right(width, Nat.add(Nat.add(size, width), 1n), 3n,
      MNat.le_trans(width, Nat.add(size, width), Nat.add(Nat.add(size, width), 1n),
        MNat.le_add_left(width, size), MNat.le_add_right(Nat.add(size, width), 1n))), reserve)

def feed_certificate(+len: U32, +text: String, +cr: Bool, -st: Sse.St, -rd: Sse.Reader, +limit: Nat) -> Type:
  {reader_length(rd) == len : U32} &
    {U32.to_nat(len) == String.length(text) : Nat} &
    {reader_view(rd) == (0, text, cr, Drain.state_view(st), None{}) : Budget.view_type()} &
    reader_valid(rd, limit) & Budget.line_reserved(len, reader_line(rd), limit)

def feed_certificate_transport(+len: U32, +text: String, +cr: Bool, -st: Sse.St,
  -actual: Sse.Reader, -normalized: Sse.Reader, +limit: Nat,
  eq: {actual == normalized : Sse.Reader},
  certificate: feed_certificate(len, text, cr, st, normalized, limit)) ->
  feed_certificate(len, text, cr, st, actual, limit):
  %Equal.sym(Sse.Reader, actual, normalized, eq) : feed_certificate(len, text, cr, st, _, limit)
  certificate

def feed_output_certificate(+prefix: String, +tail: String, +len: U32, +src: Tree.Tree<U32>,
  +seen: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), String.length(prefix ++ tail)), 1n), 3n), limit),
  state: Drain.state_valid(st, limit),
  buffers: Reader.valid_buffer(prefix, tail, len, src, 0, seen, limit) &
    Reader.valid_buffer(prefix, tail, len, src, 0, seen, limit)) ->
  feed_certificate(len, prefix ++ tail, cr, st, Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, 0, seen, cr, st}, limit):
  (observe, (shape, +hl, +hp, +hs, +ep, +length, reads, clean)) = buffers
  ({==}, length, zero_reader_certificate(prefix, tail, len, src, seen, cr, st, limit, reserve, state,
    (observe, (shape, hl, hp, hs, ep, length, reads, clean))))

def feed_snapshot_certificate(+prefix: String, +tail: String, +chunk: String, +len: U32, +src: Tree.Tree<U32>,
  +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St, +lb: U32, +right: Tree.Tree<U32>, +limit: Nat,
  +reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), String.length(prefix ++ (tail ++ chunk))), 1n), 3n), limit),
  state: Drain.state_valid(st, limit),
  snapshot: Reader.valid_feed_type(prefix, tail, chunk, len, src, pos, seen, cr, st, lb, right, limit)) ->
  feed_certificate((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), prefix ++ (tail ++ chunk), cr, st,
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, right)}), limit):
  (+out, (eq, valid)) = snapshot
  +n = (Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32)
  +output_seen = Feed.output_seen(U32.is_zero(pos), seen, pos)
  feed_certificate_transport(n, prefix ++ (tail ++ chunk), cr, st,
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, right)}),
    Sse.Reader{Bytes.Bytes{n, Tree.reify(U32, out)}, 0, output_seen, cr, st}, limit, eq,
    feed_output_certificate(prefix, tail ++ chunk, n, out, output_seen, cr, st, limit, reserve, state,
      Boundary.duplicate_valid(prefix, tail ++ chunk, n, out, 0, output_seen, limit, valid)))

def feed_valid_certificate_parts(+prefix: String, +tail: String, +chunk: String, +len: U32, +src: Tree.Tree<U32>,
  +pos: U32, +seen: U32, +cr: Bool, st: Sse.St, +lb: U32, +right: Tree.Tree<U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +eb: {U32.to_nat(lb) == String.length(chunk) : Nat},
  +reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), String.length(prefix ++ (tail ++ chunk))), 1n), 3n), limit),
  state: Drain.state_valid(st, limit), chunk_reads: Model.Reads(chunk, right, 0),
  buffers: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit) &
    Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit)) ->
  feed_certificate((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), prefix ++ (tail ++ chunk), cr, st,
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, right)}), limit):
  ((shape, hl, hp, hs, ep, +length, reads, clean), keep) = buffers
  feed_snapshot_certificate(prefix, tail, chunk, len, src, pos, seen, cr, st, lb, right, limit, reserve, state,
    Reader.feed_valid(prefix, tail, chunk, len, src, pos, seen, cr, st, lb, right, limit, hu, eb,
      (%Equal.sym(Nat, U32.to_nat(Feed.input_length(U32.is_zero(pos), len, pos)), String.length(prefix ++ tail), length) :
        MNat.lt(Nat.add(Nat.add(_, U32.to_nat(lb)), 3n), limit)
       %Equal.sym(Nat, U32.to_nat(lb), String.length(chunk), eb) :
        MNat.lt(Nat.add(Nat.add(String.length(prefix ++ tail), _), 3n), limit)
       %Equal.sym(Nat, Nat.add(String.length(prefix ++ tail), String.length(chunk)), String.length((prefix ++ tail) ++ chunk),
         Equal.sym(Nat, String.length((prefix ++ tail) ++ chunk), Nat.add(String.length(prefix ++ tail), String.length(chunk)), Model.length_append(prefix ++ tail, chunk))) :
        MNat.lt(Nat.add(_, 3n), limit)
       %Equal.sym(String, (prefix ++ tail) ++ chunk, prefix ++ (tail ++ chunk), Model.append_assoc(prefix, tail, chunk)) :
        MNat.lt(Nat.add(String.length(_), 3n), limit)
       feed_room(Budget.state_size(st), String.length(prefix ++ (tail ++ chunk)), limit, reserve)),
      chunk_reads, keep))

def feed_valid_certificate(+prefix: String, +tail: String, +chunk: String, +len: U32, +src: Tree.Tree<U32>,
  +pos: U32, +seen: U32, +cr: Bool, st: Sse.St, +lb: U32, +right: Tree.Tree<U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +eb: {U32.to_nat(lb) == String.length(chunk) : Nat},
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), String.length(prefix ++ (tail ++ chunk))), 1n), 3n), limit),
  state: Drain.state_valid(st, limit), chunk_reads: Model.Reads(chunk, right, 0),
  buffer: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit)) ->
  feed_certificate((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), prefix ++ (tail ++ chunk), cr, st,
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, right)}), limit):
  feed_valid_certificate_parts(prefix, tail, chunk, len, src, pos, seen, cr, st, lb, right, limit, hu, eb, reserve, state,
    chunk_reads, Boundary.duplicate_valid(prefix, tail, len, src, pos, seen, limit, buffer))

def feed_certificates_related(+len: U32, +other: U32, +text: String, +cr: Bool,
  -st: Sse.St, -next: Sse.St, -left: Sse.Reader, -right: Sse.Reader, +limit: Nat,
  states: {Drain.state_view(st) == Drain.state_view(next) : String & String & String & Maybe<&2, U32>},
  a: feed_certificate(len, text, cr, st, left, limit),
  b: feed_certificate(other, text, cr, next, right, limit)) ->
  reader_relation(len, len, left, right, limit):
  (left_length, +left_width, left_view, left_valid, reserve) = a
  (right_length, +right_width, right_view, right_valid, other_reserve) = b
  +ends = Lemmas.u32_to_nat_inj(other, len,
    Equal.trans(Nat, U32.to_nat(other), String.length(text), U32.to_nat(len),
      right_width, Equal.sym(Nat, U32.to_nat(len), String.length(text), left_width)))
  (left_length, Equal.trans(U32, reader_length(right), other, len, right_length, ends),
    Equal.trans(Budget.view_type(), reader_view(left), (0, text, cr, Drain.state_view(st), None{}), reader_view(right),
      left_view, Equal.trans(Budget.view_type(), (0, text, cr, Drain.state_view(st), None{}),
        (0, text, cr, Drain.state_view(next), None{}), reader_view(right),
        Equal.cong(String & String & String & Maybe<&2, U32>, Budget.view_type(),
          value => (0, text, cr, value, None{}), Drain.state_view(st), Drain.state_view(next), states),
        Equal.sym(Budget.view_type(), reader_view(right), (0, text, cr, Drain.state_view(next), None{}), right_view))),
    left_valid, right_valid, reserve)

def feed_drain_related(+len: U32, left: Sse.Reader, right: Sse.Reader, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), relation: reader_relation(len, len, left, right, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(len, len, Laws.feed_drain(left, acc), Laws.feed_drain(right, other_acc), limit):
  Sse.Reader{Bytes.Bytes{+la, a}, +s, +seen, +cr, st} = left
  Sse.Reader{Bytes.Bytes{+lb, b}, +t, +other_seen, +other_cr, next} = right
  (+ea, +eb, views, left_valid, right_valid, reserve) = relation
  %Equal.sym(U32, la, len, ea) : drain_relation(len, len,
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{_, a}, s, seen, cr, st}, acc),
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, other_acc), limit)
  %Equal.sym(U32, lb, len, eb) : drain_relation(len, len,
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, acc),
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{_, b}, t, other_seen, other_cr, next}, other_acc), limit)
  feed_drain_refines(len, a, b, s, t, seen, other_seen, cr, other_cr, st, next, limit, hu,
    (%ea : reader_relation(len, len,
      Sse.Reader{Bytes.Bytes{_, a}, s, seen, cr, st}, Sse.Reader{Bytes.Bytes{len, b}, t, other_seen, other_cr, next}, limit)
     %eb : reader_relation(len, len,
      Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}, Sse.Reader{Bytes.Bytes{_, b}, t, other_seen, other_cr, next}, limit)
     (ea, eb, views, left_valid, right_valid, reserve)), acc, other_acc, same)

def feed_valid_certificate_erased(+prefix: String, +tail: String, +chunk: String, +len: U32, +src: Tree.Tree<U32>,
  +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St, +lb: U32, +right: Tree.Tree<U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +eb: {U32.to_nat(lb) == String.length(chunk) : Nat},
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), String.length(prefix ++ (tail ++ chunk))), 1n), 3n), limit),
  state: Drain.state_valid(st, limit), chunk_reads: Model.Reads(chunk, right, 0),
  buffer: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit)) ->
  feed_certificate((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), prefix ++ (tail ++ chunk), cr, st,
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, right)}), limit):
  (+name, +old, +id, +retry, (+data_len, +data, +eq, shape, length, bound, reads)) = state
  %Equal.sym(Sse.St, st, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, eq) :
    feed_certificate((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), prefix ++ (tail ++ chunk), cr, _,
      Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, _}, Bytes.Bytes{lb, Tree.reify(U32, right)}), limit)
  feed_valid_certificate(prefix, tail, chunk, len, src, pos, seen, cr,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, lb, right, limit, hu, eb,
    (%eq : MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(_), String.length(prefix ++ (tail ++ chunk))), 1n), 3n), limit); reserve),
    (name, old, id, retry, data_len, data, {==}, shape, length, bound, reads), chunk_reads, buffer)

def appended_text(+prefix: String, +tail: String, +text: String, +chunk: String,
  same: {prefix ++ tail == text : String}) ->
  {prefix ++ (tail ++ chunk) == text ++ chunk : String}:
  Equal.trans(String, prefix ++ (tail ++ chunk), (prefix ++ tail) ++ chunk, text ++ chunk,
    Equal.sym(String, (prefix ++ tail) ++ chunk, prefix ++ (tail ++ chunk), Model.append_assoc(prefix, tail, chunk)),
    Equal.cong(String, String, value => value ++ chunk, prefix ++ tail, text, same))

def feed_observed_certificate(+prefix: String, +tail: String, +text: String, +chunk: String, +len: U32, +src: Tree.Tree<U32>,
  +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St, +lb: U32, +right: Tree.Tree<U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +eb: {U32.to_nat(lb) == String.length(chunk) : Nat},
  +same: {prefix ++ tail == text : String},
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), String.length(text ++ chunk)), 1n), 3n), limit),
  state: Drain.state_valid(st, limit), chunk_reads: Model.Reads(chunk, right, 0),
  buffer: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit)) ->
  feed_certificate((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), text ++ chunk, cr, st,
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, right)}), limit):
  +eq = appended_text(prefix, tail, text, chunk, same)
  %eq : feed_certificate((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), _, cr, st,
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, right)}), limit)
  feed_valid_certificate_erased(prefix, tail, chunk, len, src, pos, seen, cr, st, lb, right, limit, hu, eb,
    (%Equal.sym(String, prefix ++ (tail ++ chunk), text ++ chunk, eq) :
      MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), String.length(_)), 1n), 3n), limit); reserve),
    state, chunk_reads, buffer)

def feed_pair_refines_reads(+prefix: String, +tail: String, +other_prefix: String, +other_tail: String, +text: String, +chunk: String,
  +len: U32, +other: U32, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +seen: U32, +other_seen: U32, +cr: Bool, -st: Sse.St, -next: Sse.St,
  +lb: U32, +right: Tree.Tree<U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +eb: {U32.to_nat(lb) == String.length(chunk) : Nat},
  left_text: {prefix ++ tail == text : String}, right_text: {other_prefix ++ other_tail == text : String},
  states: {Drain.state_view(st) == Drain.state_view(next) : String & String & String & Maybe<&2, U32>},
  left_reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), String.length(text ++ chunk)), 1n), 3n), limit),
  right_reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(next), String.length(text ++ chunk)), 1n), 3n), limit),
  left_state: Drain.state_valid(st, limit), right_state: Drain.state_valid(next, limit),
  left_buffer: Reader.valid_buffer(prefix, tail, len, a, s, seen, limit),
  right_buffer: Reader.valid_buffer(other_prefix, other_tail, other, b, t, other_seen, limit),
  reads: Model.Reads(chunk, right, 0) & Model.Reads(chunk, right, 0)) ->
  reader_relation((Feed.input_length(U32.is_zero(s), len, s) + lb : U32), (Feed.input_length(U32.is_zero(s), len, s) + lb : U32),
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, right)}),
    Sse.feed(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, cr, next}, Bytes.Bytes{lb, Tree.reify(U32, right)}), limit):
  (ra, rb) = reads
  feed_certificates_related((Feed.input_length(U32.is_zero(s), len, s) + lb : U32),
    (Feed.input_length(U32.is_zero(t), other, t) + lb : U32), text ++ chunk, cr, st, next,
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, right)}),
    Sse.feed(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, cr, next}, Bytes.Bytes{lb, Tree.reify(U32, right)}), limit, states,
    feed_observed_certificate(prefix, tail, text, chunk, len, a, s, seen, cr, st, lb, right, limit, hu, eb, left_text,
      left_reserve, left_state, ra, left_buffer),
    feed_observed_certificate(other_prefix, other_tail, text, chunk, other, b, t, other_seen, cr, next, lb, right, limit, hu, eb, right_text,
      right_reserve, right_state, rb, right_buffer))

def feed_pair_refines(+prefix: String, +tail: String, +other_prefix: String, +other_tail: String, +text: String, +chunk: String,
  +len: U32, +other: U32, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +seen: U32, +other_seen: U32, +cr: Bool, -st: Sse.St, -next: Sse.St,
  +lb: U32, +right: Tree.Tree<U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +eb: {U32.to_nat(lb) == String.length(chunk) : Nat},
  left_text: {prefix ++ tail == text : String}, right_text: {other_prefix ++ other_tail == text : String},
  states: {Drain.state_view(st) == Drain.state_view(next) : String & String & String & Maybe<&2, U32>},
  left_reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), String.length(text ++ chunk)), 1n), 3n), limit),
  right_reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(next), String.length(text ++ chunk)), 1n), 3n), limit),
  left_state: Drain.state_valid(st, limit), right_state: Drain.state_valid(next, limit),
  left_buffer: Reader.valid_buffer(prefix, tail, len, a, s, seen, limit),
  right_buffer: Reader.valid_buffer(other_prefix, other_tail, other, b, t, other_seen, limit),
  reads: Model.Reads(chunk, right, 0)) ->
  reader_relation((Feed.input_length(U32.is_zero(s), len, s) + lb : U32), (Feed.input_length(U32.is_zero(s), len, s) + lb : U32),
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, right)}),
    Sse.feed(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, cr, next}, Bytes.Bytes{lb, Tree.reify(U32, right)}), limit):
  feed_pair_refines_reads(prefix, tail, other_prefix, other_tail, text, chunk, len, other, a, b, s, t, seen, other_seen,
    cr, st, next, lb, right, limit, hu, eb, left_text, right_text, states, left_reserve, right_reserve,
    left_state, right_state, left_buffer, right_buffer, Offset.reads_duplicate(chunk, right, 0, reads))

def feed_pair_drain_refines(+prefix: String, +tail: String, +other_prefix: String, +other_tail: String, +text: String, +chunk: String,
  +len: U32, +other: U32, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +seen: U32, +other_seen: U32, +cr: Bool, st: Sse.St, next: Sse.St,
  +lb: U32, +right: Tree.Tree<U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +eb: {U32.to_nat(lb) == String.length(chunk) : Nat},
  left_text: {prefix ++ tail == text : String}, right_text: {other_prefix ++ other_tail == text : String},
  states: {Drain.state_view(st) == Drain.state_view(next) : String & String & String & Maybe<&2, U32>},
  left_reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), String.length(text ++ chunk)), 1n), 3n), limit),
  right_reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(next), String.length(text ++ chunk)), 1n), 3n), limit),
  left_state: Drain.state_valid(st, limit), right_state: Drain.state_valid(next, limit),
  left_buffer: Reader.valid_buffer(prefix, tail, len, a, s, seen, limit),
  right_buffer: Reader.valid_buffer(other_prefix, other_tail, other, b, t, other_seen, limit),
  reads: Model.Reads(chunk, right, 0),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation((Feed.input_length(U32.is_zero(s), len, s) + lb : U32), (Feed.input_length(U32.is_zero(s), len, s) + lb : U32),
    Laws.feed_drain(Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, right)}), acc),
    Laws.feed_drain(Sse.feed(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, cr, next}, Bytes.Bytes{lb, Tree.reify(U32, right)}), other_acc), limit):
  feed_drain_related((Feed.input_length(U32.is_zero(s), len, s) + lb : U32),
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, right)}),
    Sse.feed(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, cr, next}, Bytes.Bytes{lb, Tree.reify(U32, right)}), limit, hu,
    feed_pair_refines(prefix, tail, other_prefix, other_tail, text, chunk, len, other, a, b, s, t, seen, other_seen, cr, st, next,
      lb, right, limit, hu, eb, left_text, right_text, states, left_reserve, right_reserve, left_state, right_state, left_buffer, right_buffer, reads),
    acc, other_acc, same)

def reserve_cursor(+size: Nat, +len: U32, +s: U32, +pos: U32, +limit: Nat,
  lower: MNat.le(U32.to_nat(s), U32.to_nat(pos)), upper: MNat.le(U32.to_nat(pos), U32.to_nat(len)),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(size, U32.to_nat((len - s : U32))), 1n), 3n), limit)) ->
  MNat.lt(Nat.add(Nat.add(Nat.add(size, U32.to_nat((len - pos : U32))), 1n), 3n), limit):
  MNat.lt_of_le_of_lt(Nat.add(Nat.add(Nat.add(size, U32.to_nat((len - pos : U32))), 1n), 3n),
    Nat.add(Nat.add(Nat.add(size, U32.to_nat((len - s : U32))), 1n), 3n), limit,
    MNat.add_le_add_right(Nat.add(Nat.add(size, U32.to_nat((len - pos : U32))), 1n),
      Nat.add(Nat.add(size, U32.to_nat((len - s : U32))), 1n), 3n,
      MNat.add_le_add_right(Nat.add(size, U32.to_nat((len - pos : U32))),
        Nat.add(size, U32.to_nat((len - s : U32))), 1n,
        MNat.add_le_add_left(U32.to_nat((len - pos : U32)), U32.to_nat((len - s : U32)), size,
          Refinement.suffix_length_le(s, pos, len, lower, upper)))), reserve)

def pending_progress_lf_bounds(+len: U32, +src: Tree.Tree<U32>, +s: U32, -st: Sse.St, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +available: {U32.is_lt(s, len) == True{} : Bool},
  lf: {Model.peek(src, s) == 10 : U32},
  reserve: Budget.line_reserved(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st}, limit),
  state: Drain.state_valid(st, limit),
  buffer: Drain.buffer_valid(len, Tree.reify(U32, src), (s + 1 : U32), (s + 1 : U32), limit),
  bounds: MNat.le(U32.to_nat(s), U32.to_nat((s + 1 : U32))) & MNat.le(U32.to_nat((s + 1 : U32)), U32.to_nat(len))) ->
  Budget.result_progress(s, len, Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, True{}, st})):
  (+name, +old, +id, +retry, +data_len, +data, +eq, shape, length, bound, reads) = state
  (+lower, +upper) = bounds
  %Equal.sym(Sse.St, st, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, eq) :
    Budget.result_progress(s, len, Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, True{}, _}))
  Budget.result_progress_transport(s, len,
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, True{},
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}),
    Sse.next.at(len, (s + 1 : U32), Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry},
      (Tree.reify(U32, src), (s + 1 : U32), False{})),
    Drain.next_pending_restart(len, s, src, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, available, lf, lower),
    Budget.result_progress_trans(s, (s + 1 : U32), len,
      Sse.next.at(len, (s + 1 : U32), Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry},
        (Tree.reify(U32, src), (s + 1 : U32), False{})), lower,
      Budget.next_at_progress_valid(len, Tree.reify(U32, src), (s + 1 : U32), False{},
        Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit, hu,
        reserve_cursor(U32.to_nat(data_len), len, s, (s + 1 : U32), limit, lower, upper,
          (%eq : Budget.line_reserved(len, Sse.LMore{Tree.reify(U32, src), s, True{}, _}, limit); reserve)),
        (buffer, name, old, id, retry, data_len, data, {==}, shape, length, bound, reads))))

def pending_progress_lf(+len: U32, +src: Tree.Tree<U32>, +s: U32, -st: Sse.St, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +available: {U32.is_lt(s, len) == True{} : Bool},
  lf: {Model.peek(src, s) == 10 : U32},
  reserve: Budget.line_reserved(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st}, limit),
  valid: Drain.line_valid(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st}, limit)) ->
  Budget.result_progress(s, len, Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, True{}, st})):
  ((+tree, prefix, tail, +ea, (shape, +hl, lower, upper, width, length, reads, clean)), state) = valid
  pending_progress_lf_bounds(len, src, s, st, limit, hu, available, lf, reserve, state,
    (tree, "", Drain.restarted_tail(len, tree, (s + 1 : U32)), ea,
      Drain.restarted_buffer(len, tree, (s + 1 : U32), limit, shape, hl,
        Pair.snd(MNat.le(U32.to_nat(s), U32.to_nat((s + 1 : U32))), MNat.le(U32.to_nat((s + 1 : U32)), U32.to_nat(len)),
          Drain.cursor_step(s, len, limit,
            Equal.trans(Bool, Nat.is_lt(U32.to_nat(s), U32.to_nat(len)), U32.is_lt(s, len), True{},
              Equal.sym(Bool, U32.is_lt(s, len), Nat.is_lt(U32.to_nat(s), U32.to_nat(len)), Lemmas.u32_is_lt_nat(s, len)), available),
            MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl), hu)))),
    Drain.cursor_step(s, len, limit,
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(s), U32.to_nat(len)), U32.is_lt(s, len), True{},
        Equal.sym(Bool, U32.is_lt(s, len), Nat.is_lt(U32.to_nat(s), U32.to_nat(len)), Lemmas.u32_is_lt_nat(s, len)), available),
      MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl), hu))

def pending_progress_byte(lf: Bool, +len: U32, +src: Tree.Tree<U32>, +s: U32, -st: Sse.St, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), +available: {U32.is_lt(s, len) == True{} : Bool},
  selected: {U32.is_eq(Model.peek(src, s), 10) == lf : Bool},
  reserve: Budget.line_reserved(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st}, limit),
  valid: Drain.line_valid(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st}, limit)) ->
  Budget.result_progress(s, len, Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, True{}, st})):
  match lf:
    case True{}:
      pending_progress_lf(len, src, s, st, limit, hu, available, Next.byte_eq(Model.peek(src, s), 10, selected), reserve, valid)
    case False{}:
      Budget.result_progress_transport(s, len,
        Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, True{}, st}),
        Sse.next.at(len, s, st, (Tree.reify(U32, src), s, False{})),
        Drain.next_pending_non_lf(len, s, s, src, st, available, selected),
        Budget.next_at_progress_valid(len, Tree.reify(U32, src), s, False{}, st, limit, hu, reserve, valid))

def pending_progress_available(available: Bool, +len: U32, +src: Tree.Tree<U32>, +s: U32, -st: Sse.St, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), selected: {U32.is_lt(s, len) == available : Bool},
  reserve: Budget.line_reserved(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st}, limit),
  valid: Drain.line_valid(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st}, limit)) ->
  Budget.result_progress(s, len, Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, True{}, st})):
  match available:
    case True{}:
      pending_progress_byte(U32.is_eq(Model.peek(src, s), 10), len, src, s, st, limit, hu, selected, {==}, reserve, valid)
    case False{}:
      %Equal.sym(Bool, U32.is_lt(s, len), False{}, selected) :
        Budget.result_progress(s, len, Sse.next.at(len, s, st, Sse.skip.at(_, Tree.reify(U32, src), s)))
      Budget.next_at_progress_valid(len, Tree.reify(U32, src), s, True{}, st, limit, hu, reserve, valid)

def restarted_next_progress(cr: Bool, +len: U32, -a: Array<U32>, +s: U32, -st: Sse.St, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(len, Sse.LMore{a, s, cr, st}, limit),
  valid: Drain.line_valid(len, Sse.LMore{a, s, cr, st}, limit)) ->
  Budget.result_progress(s, len, Sse.next(Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st})):
  match cr:
    case False{}: Budget.next_at_progress_valid(len, a, s, False{}, st, limit, hu, reserve, valid)
    case True{}:
      ((+src, +prefix, +tail, +eq, buffer), state) = valid
      %Equal.sym(Array<U32>, a, Tree.reify(U32, src), eq) :
        Budget.result_progress(s, len, Sse.next(Sse.Reader{Bytes.Bytes{len, _}, s, s, True{}, st}))
      pending_progress_available(U32.is_lt(s, len), len, src, s, st, limit, hu, {==},
        (%eq : Budget.line_reserved(len, Sse.LMore{_, s, True{}, st}, limit); reserve),
        ((src, prefix, tail, {==}, buffer), state))

def next_progress_normalized(+len: U32, -a: Array<U32>, +s: U32, +seen: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(len, Sse.LMore{a, s, cr, st}, limit),
  normalized: {Sse.next(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}) ==
    Sse.next(Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}) : Sse.Reader & Sse.Next} &
    Drain.line_valid(len, Sse.LMore{a, s, cr, st}, limit)) ->
  Budget.result_progress(s, len, Sse.next(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st})):
  (eq, valid) = normalized
  Budget.result_progress_transport(s, len,
    Sse.next(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}),
    Sse.next(Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}), eq,
    restarted_next_progress(cr, len, a, s, st, limit, hu, reserve, valid))

def next_progress(+len: U32, -a: Array<U32>, +s: U32, +seen: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(len, Sse.LMore{a, s, cr, st}, limit),
  valid: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, limit)) ->
  Budget.result_progress(s, len, Sse.next(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st})):
  next_progress_normalized(len, a, s, seen, cr, st, limit, hu, reserve,
    normalize_reader(len, a, s, seen, cr, st, limit, hu, valid))

def reader_valid_copies(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St,
  +src: Tree.Tree<U32>, +prefix: String, +tail: String, +limit: Nat,
  +eq: {a == Tree.reify(U32, src) : Array<U32>},
  buffers: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit) &
    Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit),
  +name: String, +old: String, +id: String, +retry: Maybe<&2, U32>,
  states: Budget.snapshot_for_view((name, old, id, retry), st, limit) &
    Budget.snapshot_for_view((name, old, id, retry), st, limit)) ->
  reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit) &
    reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit):
  (left_buffer, right_buffer) = buffers
  (left_state, right_state) = states
  (((src, prefix, tail, eq, left_buffer), name, old, id, retry, left_state),
    ((src, prefix, tail, eq, right_buffer), name, old, id, retry, right_state))

def reader_valid_copy(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  valid: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit)) ->
  reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit) &
    reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit):
  ((+src, +prefix, +tail, eq, buffer), +name, +old, +id, +retry, state) = valid
  reader_valid_copies(len, a, pos, seen, cr, st, src, prefix, tail, limit, eq,
    Boundary.duplicate_valid(prefix, tail, len, src, pos, seen, limit, buffer), name, old, id, retry,
    Budget.snapshot_copy(old, name, id, retry, st, limit, state))

def self_next_copies(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), reserve: Budget.line_reserved(len, Sse.LMore{a, pos, cr, st}, limit),
  copies: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit) &
    reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit)) ->
  after_next(len, len, Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit):
  (left, right) = copies
  started_seen(len, len, a, a, pos, pos, seen, seen, cr, cr, st, st, 0n, limit, hu, {==},
    ({==}, {==}, {==}, left, right, reserve))

def self_next(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), reserve: Budget.line_reserved(len, Sse.LMore{a, pos, cr, st}, limit),
  valid: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit)) ->
  after_next(len, len, Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit):
  self_next_copies(len, a, pos, seen, cr, st, limit, hu, reserve, reader_valid_copy(len, a, pos, seen, cr, st, limit, valid))

def drain_room(+fuel: Nat, +len: U32, -result: Sse.Reader & Sse.Next) -> Type:
  {Budget.is_got(Budget.result_line(result)) == True{} : Bool} ->
    MNat.lt(U32.to_nat((len - Budget.line_position(Budget.result_line(result)) : U32)), fuel)

def drain_room_after(+fuel: Nat, +len: U32, +s: U32, -result: Sse.Reader & Sse.Next,
  before: MNat.lt(U32.to_nat((len - s : U32)), 1n+fuel),
  progress: Budget.result_progress(s, len, result)) -> drain_room(fuel, len, result):
  match progress:
    case Inl{no_event}:
      event => Empty.absurd(MNat.lt(U32.to_nat((len - Budget.line_position(Budget.result_line(result)) : U32)), fuel),
        MNat.internal_false_ne_true(Equal.trans(Bool, False{}, Budget.is_got(Budget.result_line(result)), True{},
          Equal.sym(Bool, Budget.is_got(Budget.result_line(result)), False{}, no_event), event)))
    case Inr{(+pos, eq, strict, upper)}:
      event => (
        %Equal.sym(U32, Budget.line_position(Budget.result_line(result)), pos, eq) :
          MNat.lt(U32.to_nat((len - _ : U32)), fuel)
        MNat.lt_of_lt_of_le(U32.to_nat((len - pos : U32)), U32.to_nat((len - s : U32)), fuel,
          Budget.remaining_strict(len, s, pos, strict, upper),
          MNat.le_of_lt_succ(U32.to_nat((len - s : U32)), fuel, before)))

def event_advance(fuel: Nat, result: Sse.Reader & Sse.Next) -> Sse.Reader & Sse.Next:
  match fuel:
    case 0n: result
    case 1n+p:
      (rd, next) = result
      match next:
        case Sse.Want{}: (rd, Sse.Want{})
        case Sse.Got{message}: event_advance(p, Sse.next(rd))

# Keep the terminal equation folded: https://github.com/bendlang/bend/issues/1071.
type EventHalted<-fuel: Nat, -result: Sse.Reader & Sse.Next> is Type:
  EventHalted{proof: {Budget.is_got(Budget.result_line(event_advance(fuel, result))) == False{} : Bool}}

def event_halted(+fuel: Nat, -result: Sse.Reader & Sse.Next) -> Type:
  EventHalted<fuel, result>

def event_valid(+len: U32, -result: Sse.Reader & Sse.Next, +limit: Nat) -> Type:
  {reader_length(result_reader(result)) == len : U32} &
    reader_valid(result_reader(result), limit) &
    Budget.line_reserved(len, reader_line(result_reader(result)), limit)

def event_result_facts(+len: U32, -result: Sse.Reader & Sse.Next, +limit: Nat,
  length: {reader_length(result_reader(result)) == len : U32},
  reserve: Budget.line_reserved(len, Budget.result_line(result), limit),
  facts: reader_valid(result_reader(result), limit) &
    {stripped(Drain.line_view(len, Budget.result_line(result))) == reader_view(result_reader(result)) : Budget.view_type()} &
    {Budget.line_mass(len, Budget.result_line(result)) == Budget.line_mass(len, reader_line(result_reader(result))) : Nat}) ->
  event_valid(len, result, limit):
  (valid, view, mass) = facts
  (length, valid,
    (%mass : MNat.lt(Nat.add(Nat.add(_, 1n), 3n), limit); reserve))

def event_from_certificate_actual(result: Sse.Reader & Sse.Next, +limit: Nat,
  certificate: Budget.next_certificate(result_length(result), result_length(result), result, result, limit)) ->
  event_valid(result_length(result), result, limit):
  (Sse.Reader{Bytes.Bytes{+la, a}, +pos, +seen, +cr, st}, n) = result
  (((views, valid, other_valid), reserve), canonical, other_canonical) = certificate
  event_result_facts(la, (Sse.Reader{Bytes.Bytes{la, a}, pos, seen, cr, st}, n), limit, {==}, reserve,
    result_facts(n, la, a, pos, seen, cr, st, limit, canonical, valid))

def event_from_certificate(+len: U32, result: Sse.Reader & Sse.Next, +limit: Nat,
  +length: {result_length(result) == len : U32},
  certificate: Budget.next_certificate(len, len, result, result, limit)) -> event_valid(len, result, limit):
  %length : event_valid(_, result, limit)
  event_from_certificate_actual(result, limit,
    (%Equal.sym(U32, result_length(result), len, length) :
      Budget.next_certificate(_, _, result, result, limit); certificate))

def next_event_valid(+len: U32, rd: Sse.Reader, +limit: Nat,
  facts: after_next(len, len, rd, rd, limit)) -> event_valid(len, Sse.next(rd), limit):
  (left_length, right_length, certificate) = facts
  event_from_certificate(len, Sse.next(rd), limit, left_length, certificate)

type ReaderSeed is Data:
  ReaderSeed{len: U32, src: Tree.Tree<U32>, pos: U32, seen: U32, cr: Bool,
    name: String, data_len: U32, data: Tree.Tree<U32>, id: String, retry: Maybe<&2, U32>}

def seed_length(seed: ReaderSeed) -> U32:
  ReaderSeed{len, src, pos, seen, cr, name, data_len, data, id, retry} = seed
  len

def seed_reader(seed: ReaderSeed) -> Sse.Reader:
  ReaderSeed{len, src, pos, seen, cr, name, data_len, data, id, retry} = seed
  Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}

def seed_self(+seed: ReaderSeed, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  valid: reader_valid(seed_reader(seed), limit)) ->
  after_next(seed_length(seed), seed_length(seed), seed_reader(seed), seed_reader(seed), limit):
  ReaderSeed{+len, +src, +pos, +seen, +cr, +name, +data_len, +data, +id, +retry} = seed
  self_next(len, Tree.reify(U32, src), pos, seen, cr,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit, hu, reserve, valid)

def seed_event_valid(+seed: ReaderSeed, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  valid: reader_valid(seed_reader(seed), limit)) ->
  event_valid(seed_length(seed), Sse.next(seed_reader(seed)), limit):
  next_event_valid(seed_length(seed), seed_reader(seed), limit, seed_self(seed, limit, hu, reserve, valid))
def reader_rebuild(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St,
  +src: Tree.Tree<U32>, +name: String, +data_len: U32, +data: Tree.Tree<U32>, +id: String, +retry: Maybe<&2, U32>,
  ea: {a == Tree.reify(U32, src) : Array<U32>},
  eq: {st == Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry} : Sse.St}) ->
  {Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st} ==
    seed_reader(ReaderSeed{len, src, pos, seen, cr, name, data_len, data, id, retry}) : Sse.Reader}:
  Equal.trans(Sse.Reader, Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st},
    Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st},
    Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr,
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}},
    Equal.cong(Array<U32>, Sse.Reader, x => Sse.Reader{Bytes.Bytes{len, x}, pos, seen, cr, st},
      a, Tree.reify(U32, src), ea),
    Equal.cong(Sse.St, Sse.Reader, x => Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, x},
      st, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, eq))

def seed_inputs(+len: U32, -rd: Sse.Reader, +limit: Nat) -> Type:
  &seed: ReaderSeed ->
    {len == seed_length(seed) : U32} & {rd == seed_reader(seed) : Sse.Reader} &
    reader_valid(seed_reader(seed), limit) &
    Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit)

def seed_inputs_reserved(+len: U32, -rd: Sse.Reader, +seed: ReaderSeed, +limit: Nat,
  +length: {len == seed_length(seed) : U32}, +eq: {rd == seed_reader(seed) : Sse.Reader},
  reserve: Budget.line_reserved(len, reader_line(rd), limit), valid: reader_valid(seed_reader(seed), limit)) ->
  seed_inputs(len, rd, limit):
  (seed, length, eq, valid,
    (%length : Budget.line_reserved(_, reader_line(seed_reader(seed)), limit);
     %eq : Budget.line_reserved(len, reader_line(_), limit); reserve))

def reader_seed(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  reserve: Budget.line_reserved(len, Sse.LMore{a, pos, cr, st}, limit),
  valid: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit)) ->
  seed_inputs(len, Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit):
  ((+src, +prefix, +tail, +ea, buffer), +name, +old, +id, +retry, +data_len, +data, +eq, shape, length, bound, reads) = valid
  seed_inputs_reserved(len, Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st},
    ReaderSeed{len, src, pos, seen, cr, name, data_len, data, id, retry}, limit, {==},
    reader_rebuild(len, a, pos, seen, cr, st, src, name, data_len, data, id, retry, ea, eq), reserve,
    ((src, prefix, tail, {==}, buffer), name, old, id, retry, data_len, data, {==}, shape, length, bound, reads))

def event_from_seed(+len: U32, -rd: Sse.Reader, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), inputs: seed_inputs(len, rd, limit)) ->
  event_valid(len, Sse.next(rd), limit):
  (+seed, length, eq, valid, reserve) = inputs
  %Equal.sym(U32, len, seed_length(seed), length) : event_valid(_, Sse.next(rd), limit)
  %Equal.sym(Sse.Reader, rd, seed_reader(seed), eq) : event_valid(seed_length(seed), Sse.next(_), limit)
  seed_event_valid(seed, limit, hu, reserve, valid)

def event_next_valid(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(len, Sse.LMore{a, pos, cr, st}, limit),
  valid: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit)) ->
  event_valid(len, Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}), limit):
  event_from_seed(len, Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit, hu,
    reader_seed(len, a, pos, seen, cr, st, limit, reserve, valid))
def seed_next_progress(+seed: ReaderSeed, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  valid: reader_valid(seed_reader(seed), limit)) ->
  Budget.result_progress(Budget.line_position(reader_line(seed_reader(seed))), seed_length(seed), Sse.next(seed_reader(seed))):
  ReaderSeed{+len, +src, +pos, +seen, +cr, +name, +data_len, +data, +id, +retry} = seed
  next_progress(len, Tree.reify(U32, src), pos, seen, cr,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit, hu, reserve, valid)

def seed_valid_copy(+seed: ReaderSeed, +limit: Nat, valid: reader_valid(seed_reader(seed), limit)) ->
  reader_valid(seed_reader(seed), limit) & reader_valid(seed_reader(seed), limit):
  ReaderSeed{+len, +src, +pos, +seen, +cr, +name, +data_len, +data, +id, +retry} = seed
  reader_valid_copy(len, Tree.reify(U32, src), pos, seen, cr,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit, valid)

def progress_room_scalars(+fuel: Nat, +len: U32, +s: U32, +got: Bool, +at: U32,
  before: MNat.lt(U32.to_nat((len - s : U32)), 1n+fuel),
  progress: {got == False{} : Bool} |
    (&pos: U32 -> {at == pos : U32} & MNat.lt(U32.to_nat(s), U32.to_nat(pos)) &
      MNat.le(U32.to_nat(pos), U32.to_nat(len)))) ->
  {got == True{} : Bool} -> MNat.lt(U32.to_nat((len - at : U32)), fuel):
  match progress:
    case Inl{no_event}:
      event => Empty.absurd(MNat.lt(U32.to_nat((len - at : U32)), fuel),
        MNat.internal_false_ne_true(Equal.trans(Bool, False{}, got, True{},
          Equal.sym(Bool, got, False{}, no_event), event)))
    case Inr{(+pos, eq, strict, upper)}:
      event => (
        %Equal.sym(U32, at, pos, eq) : MNat.lt(U32.to_nat((len - _ : U32)), fuel)
        MNat.lt_of_lt_of_le(U32.to_nat((len - pos : U32)), U32.to_nat((len - s : U32)), fuel,
          Budget.remaining_strict(len, s, pos, strict, upper),
          MNat.le_of_lt_succ(U32.to_nat((len - s : U32)), fuel, before)))

def seed_room(+fuel: Nat, +seed: ReaderSeed, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  before: MNat.lt(U32.to_nat((seed_length(seed) - Budget.line_position(reader_line(seed_reader(seed))) : U32)), 1n+fuel),
  reserve: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  valid: reader_valid(seed_reader(seed), limit)) ->
  drain_room(fuel, seed_length(seed), Sse.next(seed_reader(seed))):
  progress_room_scalars(fuel, seed_length(seed), Budget.line_position(reader_line(seed_reader(seed))),
    Budget.is_got(Budget.result_line(Sse.next(seed_reader(seed)))),
    Budget.line_position(Budget.result_line(Sse.next(seed_reader(seed)))), before,
    seed_next_progress(seed, limit, hu, reserve, valid))
def seed_halts_goal(+fuel: Nat, +seed: ReaderSeed, +limit: Nat) -> Type:
  MNat.lt(U32.to_nat((seed_length(seed) - Budget.line_position(reader_line(seed_reader(seed))) : U32)), fuel) ->
    Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit) ->
    reader_valid(seed_reader(seed), limit) -> event_halted(fuel, Sse.next(seed_reader(seed)))

def event_halts_from_seed(+fuel: Nat, +len: U32, -rd: Sse.Reader, +limit: Nat,
  ih: @seed: ReaderSeed -> seed_halts_goal(fuel, seed, limit),
  before: MNat.lt(U32.to_nat((len - Budget.line_position(reader_line(rd)) : U32)), fuel),
  inputs: seed_inputs(len, rd, limit)) -> event_halted(fuel, Sse.next(rd)):
  (+seed, +length, +eq, valid, reserve) = inputs
  %Equal.sym(Sse.Reader, rd, seed_reader(seed), eq) : event_halted(fuel, Sse.next(_))
  ih(seed,
    (%length : MNat.lt(U32.to_nat((_ - Budget.line_position(reader_line(seed_reader(seed))) : U32)), fuel);
     %eq : MNat.lt(U32.to_nat((len - Budget.line_position(reader_line(_)) : U32)), fuel); before),
    reserve, valid)

def reader_seed_any(+len: U32, rd: Sse.Reader, +limit: Nat,
  +length: {reader_length(rd) == len : U32},
  reserve: Budget.line_reserved(len, reader_line(rd), limit), valid: reader_valid(rd, limit)) ->
  seed_inputs(len, rd, limit):
  Sse.Reader{Bytes.Bytes{+la, a}, +pos, +seen, +cr, st} = rd
  %length : seed_inputs(_, Sse.Reader{Bytes.Bytes{la, a}, pos, seen, cr, st}, limit)
  reader_seed(la, a, pos, seen, cr, st, limit,
    (%Equal.sym(U32, la, len, length) : Budget.line_reserved(_, Sse.LMore{a, pos, cr, st}, limit); reserve), valid)

def event_halts_reader(+fuel: Nat, +len: U32, rd: Sse.Reader, +limit: Nat,
  ih: @seed: ReaderSeed -> seed_halts_goal(fuel, seed, limit),
  before: MNat.lt(U32.to_nat((len - Budget.line_position(reader_line(rd)) : U32)), fuel),
  facts: {reader_length(rd) == len : U32} & reader_valid(rd, limit) &
    Budget.line_reserved(len, reader_line(rd), limit)) -> event_halted(fuel, Sse.next(rd)):
  (length, valid, reserve) = facts
  event_halts_from_seed(fuel, len, rd, limit, ih, before, reader_seed_any(len, rd, limit, length, reserve, valid))

def event_got_box(+fuel: Nat, -rd: Sse.Reader, -message: Sse.Message,
  proof: event_halted(fuel, Sse.next(rd))) -> event_halted(1n+fuel, (rd, Sse.Got{message})):
  EventHalted{eq} = proof
  EventHalted{eq}

def event_halts_result(+fuel: Nat, +len: U32, result: Sse.Reader & Sse.Next, +limit: Nat,
  ih: @seed: ReaderSeed -> seed_halts_goal(fuel, seed, limit),
  facts: drain_room(fuel, len, result) & event_valid(len, result, limit)) -> event_halted(1n+fuel, result):
  (Sse.Reader{Bytes.Bytes{+la, a}, +pos, +seen, +cr, st}, next) = result
  match next:
    case Sse.Want{}:
      EventHalted{{==}}
    case Sse.Got{message}:
      (room, valid) = facts
      event_got_box(fuel, Sse.Reader{Bytes.Bytes{la, a}, pos, seen, cr, st}, message,
        event_halts_reader(fuel, len, Sse.Reader{Bytes.Bytes{la, a}, pos, seen, cr, st}, limit, ih, room({==}), valid))

def event_halted_transport(+fuel: Nat, -left: Sse.Reader & Sse.Next, -right: Sse.Reader & Sse.Next,
  eq: {left == right : Sse.Reader & Sse.Next}, proof: event_halted(fuel, right)) -> event_halted(fuel, left):
  %Equal.sym(Sse.Reader & Sse.Next, left, right, eq) : event_halted(fuel, _)
  proof

def seed_halts_succ_abstract(+fuel: Nat, +seed: ReaderSeed, result: Sse.Reader & Sse.Next, +limit: Nat,
  +eq: {Sse.next(seed_reader(seed)) == result : Sse.Reader & Sse.Next},
  ih: @next: ReaderSeed -> seed_halts_goal(fuel, next, limit),
  facts: drain_room(fuel, seed_length(seed), Sse.next(seed_reader(seed))) &
    event_valid(seed_length(seed), Sse.next(seed_reader(seed)), limit)) ->
  event_halted(1n+fuel, Sse.next(seed_reader(seed))):
  event_halted_transport(1n+fuel, Sse.next(seed_reader(seed)), result, eq,
    event_halts_result(fuel, seed_length(seed), result, limit, ih,
      (%eq : drain_room(fuel, seed_length(seed), _) & event_valid(seed_length(seed), _, limit); facts)))

def seed_halts_with_facts(+fuel: Nat, +seed: ReaderSeed, +limit: Nat,
  ih: @next: ReaderSeed -> seed_halts_goal(fuel, next, limit),
  room: drain_room(fuel, seed_length(seed), Sse.next(seed_reader(seed))),
  valid: event_valid(seed_length(seed), Sse.next(seed_reader(seed)), limit)) ->
  event_halted(1n+fuel, Sse.next(seed_reader(seed))):
  seed_halts_succ_abstract(fuel, seed, Sse.next(seed_reader(seed)), limit, {==}, ih, (room, valid))

def seed_halts_succ_copies(+fuel: Nat, +seed: ReaderSeed, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  ih: @next: ReaderSeed -> seed_halts_goal(fuel, next, limit),
  before: MNat.lt(U32.to_nat((seed_length(seed) - Budget.line_position(reader_line(seed_reader(seed))) : U32)), 1n+fuel),
  reserves: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit) &
    Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  copies: reader_valid(seed_reader(seed), limit) & reader_valid(seed_reader(seed), limit)) ->
  event_halted(1n+fuel, Sse.next(seed_reader(seed))):
  (left_reserve, right_reserve) = reserves
  (left, right) = copies
  seed_halts_with_facts(fuel, seed, limit, ih,
    seed_room(fuel, seed, limit, hu, before, left_reserve, left),
    seed_event_valid(seed, limit, hu, right_reserve, right))
def reserve_copies(+mass: Nat, +limit: Nat, +bound: MNat.lt(Nat.add(Nat.add(mass, 1n), 3n), limit)) ->
  MNat.lt(Nat.add(Nat.add(mass, 1n), 3n), limit) & MNat.lt(Nat.add(Nat.add(mass, 1n), 3n), limit):
  (bound, bound)

def seed_halts_succ(+fuel: Nat, +seed: ReaderSeed, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  ih: @next: ReaderSeed -> seed_halts_goal(fuel, next, limit)) -> seed_halts_goal(1n+fuel, seed, limit):
  before => reserve => valid =>
    seed_halts_succ_copies(fuel, seed, limit, hu, ih, before,
      reserve_copies(Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed))), limit, reserve),
      seed_valid_copy(seed, limit, valid))

def seed_halts(fuel: Nat, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n))) ->
  @seed: ReaderSeed -> seed_halts_goal(fuel, seed, limit):
  match fuel:
    case 0n:
      +seed => before => reserve => valid =>
        Empty.absurd(event_halted(0n, Sse.next(seed_reader(seed))),
          MNat.lt_zero(U32.to_nat((seed_length(seed) - Budget.line_position(reader_line(seed_reader(seed))) : U32)))(before))
    case 1n+ +p:
      seed => seed_halts_succ(p, seed, limit, hu, seed_halts(p, limit, hu))

def event_halted_tail(+fuel: Nat, -rd: Sse.Reader, -message: Sse.Message,
  proof: event_halted(1n+fuel, (rd, Sse.Got{message}))) -> event_halted(fuel, Sse.next(rd)):
  EventHalted{eq} = proof
  EventHalted{eq}

def drain_want(fuel: Nat, -rd: Sse.Reader, -acc: List<&1, Sse.Message>) ->
  {Laws.drain(fuel, (rd, Sse.Want{}), acc) == (rd, acc) : Sse.Reader & List<&1, Sse.Message>}:
  match fuel:
    case 0n: {==}
    case 1n+p: {==}

def drain_sufficient(fuel: Nat, +extra: Nat, result: Sse.Reader & Sse.Next, -acc: List<&1, Sse.Message>,
  halted: event_halted(fuel, result)) ->
  {Laws.drain(Nat.add(fuel, extra), result, acc) == Laws.drain(fuel, result, acc) : Sse.Reader & List<&1, Sse.Message>}:
  match fuel:
    case 0n:
      (Sse.Reader{Bytes.Bytes{+len, a}, +pos, +seen, +cr, st}, next) = result
      match next:
        case Sse.Want{}:
          drain_want(extra, Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, acc)
        case Sse.Got{message}:
          EventHalted{eq} = halted
          Empty.absurd({Laws.drain(extra, (Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, Sse.Got{message}), acc) ==
            (Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, acc) : Sse.Reader & List<&1, Sse.Message>},
            MNat.internal_false_ne_true(Equal.sym(Bool, True{}, False{}, eq)))
    case 1n+ +p:
      (rd, next) = result
      match next:
        case Sse.Want{}: {==}
        case Sse.Got{message}:
          drain_sufficient(p, extra, Sse.next(rd), Con{message, acc}, event_halted_tail(p, rd, message, halted))

def runtime_room(+len: U32, +pos: U32, lower: MNat.le(U32.to_nat(pos), U32.to_nat(len))) ->
  MNat.lt(U32.to_nat((len - pos : U32)), Nat.add(U32.to_nat(len), 1n)):
  %Equal.sym(Nat, Nat.add(U32.to_nat(len), 1n), 1n+U32.to_nat(len),
    Equal.trans(Nat, Nat.add(U32.to_nat(len), 1n), 1n+Nat.add(U32.to_nat(len), 0n), 1n+U32.to_nat(len),
      MNat.add_succ(U32.to_nat(len), 0n),
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(U32.to_nat(len), 0n), U32.to_nat(len), MNat.add_zero(U32.to_nat(len))))) :
    MNat.lt(U32.to_nat((len - pos : U32)), _)
  %Equal.sym(Nat, U32.to_nat((len - pos : U32)), Nat.sub(U32.to_nat(len), U32.to_nat(pos)),
    Lemmas.u32_sub_nat(len, pos, lower)) : MNat.lt(_, 1n+U32.to_nat(len))
  MNat.lt_of_le_of_lt(Nat.sub(U32.to_nat(len), U32.to_nat(pos)), U32.to_nat(len), 1n+U32.to_nat(len),
    MNat.sub_le(U32.to_nat(len), U32.to_nat(pos)), MNat.lt_succ_self(U32.to_nat(len)))

def runtime_room_valid(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  valid: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit)) ->
  MNat.lt(U32.to_nat((len - pos : U32)), Nat.add(U32.to_nat(len), 1n)):
  ((src, prefix, tail, eq, (shape, hl, lower, upper, width, length, reads, clean)), state) = valid
  runtime_room(len, pos, MNat.le_trans(U32.to_nat(pos), U32.to_nat(seen), U32.to_nat(len), lower, upper))

def runtime_halts_copies(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(len, Sse.LMore{a, pos, cr, st}, limit),
  copies: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit) &
    reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit)) ->
  event_halted(Nat.add(U32.to_nat(len), 1n), Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st})):
  (left, right) = copies
  event_halts_from_seed(Nat.add(U32.to_nat(len), 1n), len, Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit,
    seed_halts(Nat.add(U32.to_nat(len), 1n), limit, hu),
    runtime_room_valid(len, a, pos, seen, cr, st, limit, left),
    reader_seed(len, a, pos, seen, cr, st, limit, reserve, right))

def runtime_halts(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(len, Sse.LMore{a, pos, cr, st}, limit),
  valid: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit)) ->
  event_halted(Nat.add(U32.to_nat(len), 1n), Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st})):
  runtime_halts_copies(len, a, pos, seen, cr, st, limit, hu, reserve,
    reader_valid_copy(len, a, pos, seen, cr, st, limit, valid))

def seed_runtime_halts(+seed: ReaderSeed, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  valid: reader_valid(seed_reader(seed), limit)) ->
  event_halted(Nat.add(U32.to_nat(seed_length(seed)), 1n), Sse.next(seed_reader(seed))):
  ReaderSeed{+len, +src, +pos, +seen, +cr, +name, +data_len, +data, +id, +retry} = seed
  runtime_halts(len, Tree.reify(U32, src), pos, seen, cr,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit, hu, reserve, valid)

def seed_feed_drain(+seed: ReaderSeed, -acc: List<&1, Sse.Message>) ->
  {Laws.feed_drain(seed_reader(seed), acc) ==
    Laws.drain(Nat.add(U32.to_nat(seed_length(seed)), 1n), Sse.next(seed_reader(seed)), acc) :
    Sse.Reader & List<&1, Sse.Message>}:
  ReaderSeed{len, src, pos, seen, cr, name, data_len, data, id, retry} = seed
  {==}

def seed_feed_drain_sufficient(+seed: ReaderSeed, +extra: Nat, -acc: List<&1, Sse.Message>, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  valid: reader_valid(seed_reader(seed), limit)) ->
  {Laws.drain(Nat.add(Nat.add(U32.to_nat(seed_length(seed)), 1n), extra), Sse.next(seed_reader(seed)), acc) ==
    Laws.feed_drain(seed_reader(seed), acc) : Sse.Reader & List<&1, Sse.Message>}:
  Equal.trans(Sse.Reader & List<&1, Sse.Message>,
    Laws.drain(Nat.add(Nat.add(U32.to_nat(seed_length(seed)), 1n), extra), Sse.next(seed_reader(seed)), acc),
    Laws.drain(Nat.add(U32.to_nat(seed_length(seed)), 1n), Sse.next(seed_reader(seed)), acc),
    Laws.feed_drain(seed_reader(seed), acc),
    drain_sufficient(Nat.add(U32.to_nat(seed_length(seed)), 1n), extra, Sse.next(seed_reader(seed)), acc,
      seed_runtime_halts(seed, limit, hu, reserve, valid)),
    Equal.sym(Sse.Reader & List<&1, Sse.Message>,
      Laws.feed_drain(seed_reader(seed), acc),
      Laws.drain(Nat.add(U32.to_nat(seed_length(seed)), 1n), Sse.next(seed_reader(seed)), acc),
      seed_feed_drain(seed, acc)))

def feed_drain_sufficient_from_seed(+len: U32, -rd: Sse.Reader, +extra: Nat, -acc: List<&1, Sse.Message>, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), inputs: seed_inputs(len, rd, limit)) ->
  {Laws.drain(Nat.add(Nat.add(U32.to_nat(len), 1n), extra), Sse.next(rd), acc) ==
    Laws.feed_drain(rd, acc) : Sse.Reader & List<&1, Sse.Message>}:
  (+seed, length, eq, valid, reserve) = inputs
  %Equal.sym(U32, len, seed_length(seed), length) :
    {Laws.drain(Nat.add(Nat.add(U32.to_nat(_), 1n), extra), Sse.next(rd), acc) ==
      Laws.feed_drain(rd, acc) : Sse.Reader & List<&1, Sse.Message>}
  %Equal.sym(Sse.Reader, rd, seed_reader(seed), eq) :
    {Laws.drain(Nat.add(Nat.add(U32.to_nat(seed_length(seed)), 1n), extra), Sse.next(_), acc) ==
      Laws.feed_drain(_, acc) : Sse.Reader & List<&1, Sse.Message>}
  seed_feed_drain_sufficient(seed, extra, acc, limit, hu, reserve, valid)

def feed_drain_sufficient(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St,
  +extra: Nat, -acc: List<&1, Sse.Message>, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(len, Sse.LMore{a, pos, cr, st}, limit),
  valid: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit)) ->
  {Laws.drain(Nat.add(Nat.add(U32.to_nat(len), 1n), extra), Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}), acc) ==
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, acc) : Sse.Reader & List<&1, Sse.Message>}:
  feed_drain_sufficient_from_seed(len, Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, extra, acc, limit, hu,
    reader_seed(len, a, pos, seen, cr, st, limit, reserve, valid))

def drain_relation_transport(+len: U32, +other: U32, +limit: Nat,
  -left: Sse.Reader & List<&1, Sse.Message>, -right: Sse.Reader & List<&1, Sse.Message>,
  -normalized_left: Sse.Reader & List<&1, Sse.Message>, -normalized_right: Sse.Reader & List<&1, Sse.Message>,
  ea: {left == normalized_left : Sse.Reader & List<&1, Sse.Message>},
  eb: {right == normalized_right : Sse.Reader & List<&1, Sse.Message>},
  relation: drain_relation(len, other, normalized_left, normalized_right, limit)) ->
  drain_relation(len, other, left, right, limit):
  %Equal.sym(Sse.Reader & List<&1, Sse.Message>, left, normalized_left, ea) :
    drain_relation(len, other, _, right, limit)
  %Equal.sym(Sse.Reader & List<&1, Sse.Message>, right, normalized_right, eb) :
    drain_relation(len, other, normalized_left, _, limit)
  relation

def seed_started_seen(+left: ReaderSeed, +right: ReaderSeed, +delta: Nat, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, seed_length(left), seed_length(right)),
  relation: reader_relation(seed_length(left), seed_length(right), seed_reader(left), seed_reader(right), limit)) ->
  after_next(seed_length(left), seed_length(right), seed_reader(left), seed_reader(right), limit):
  ReaderSeed{+len, +a, +s, +seen, +cr, +name, +data_len, +data, +id, +retry} = left
  ReaderSeed{+other, +b, +t, +other_seen, +other_cr, +other_name, +other_data_len, +other_data, +other_id, +other_retry} = right
  started_seen(len, other, Tree.reify(U32, a), Tree.reify(U32, b), s, t, seen, other_seen, cr, other_cr,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry},
    Sse.St{other_name, Bytes.Bytes{other_data_len, Tree.reify(U32, other_data)}, other_id, other_retry},
    delta, limit, hu, ends, relation)

def seed_common_budget(+left: ReaderSeed, +right: ReaderSeed, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +ends: Offset.offset(delta, seed_length(left), seed_length(right)),
  relation: reader_relation(seed_length(left), seed_length(right), seed_reader(left), seed_reader(right), limit),
  left_reserve: Budget.line_reserved(seed_length(left), reader_line(seed_reader(left)), limit),
  right_reserve: Budget.line_reserved(seed_length(right), reader_line(seed_reader(right)), limit),
  left_valid: reader_valid(seed_reader(left), limit), right_valid: reader_valid(seed_reader(right), limit),
  acc: List<&1, Sse.Message>, other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(seed_length(left), seed_length(right),
    Laws.feed_drain(seed_reader(left), acc), Laws.feed_drain(seed_reader(right), other_acc), limit):
  +a = Nat.add(U32.to_nat(seed_length(left)), 1n)
  +b = Nat.add(U32.to_nat(seed_length(right)), 1n)
  drain_relation_transport(seed_length(left), seed_length(right), limit,
    Laws.feed_drain(seed_reader(left), acc), Laws.feed_drain(seed_reader(right), other_acc),
    Laws.drain(Nat.add(a, b), Sse.next(seed_reader(left)), acc),
    Laws.drain(Nat.add(a, b), Sse.next(seed_reader(right)), other_acc),
    Equal.sym(Sse.Reader & List<&1, Sse.Message>,
      Laws.drain(Nat.add(a, b), Sse.next(seed_reader(left)), acc), Laws.feed_drain(seed_reader(left), acc),
      seed_feed_drain_sufficient(left, b, acc, limit, hu, left_reserve, left_valid)),
    Equal.sym(Sse.Reader & List<&1, Sse.Message>,
      Laws.drain(Nat.add(a, b), Sse.next(seed_reader(right)), other_acc), Laws.feed_drain(seed_reader(right), other_acc),
      (%Equal.sym(Nat, Nat.add(a, b), Nat.add(b, a), MNat.add_comm(a, b)) :
        {Laws.drain(_, Sse.next(seed_reader(right)), other_acc) == Laws.feed_drain(seed_reader(right), other_acc) :
          Sse.Reader & List<&1, Sse.Message>}
       seed_feed_drain_sufficient(right, a, other_acc, limit, hu, right_reserve, right_valid))),
    drain_continue(Nat.add(a, b), seed_length(left), seed_length(right), seed_reader(left), seed_reader(right), limit,
      drain_refines(Nat.add(a, b), seed_length(left), seed_length(right), delta, limit, hu, ends)(
        Sse.next(seed_reader(left)), Sse.next(seed_reader(right))), acc, other_acc,
      seed_started_seen(left, right, delta, limit, hu, ends, relation), same))

def seed_feed_drain_copies(+left: ReaderSeed, +right: ReaderSeed, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +ends: Offset.offset(delta, seed_length(left), seed_length(right)),
  ea: {reader_length(seed_reader(left)) == seed_length(left) : U32},
  eb: {reader_length(seed_reader(right)) == seed_length(right) : U32},
  views: {reader_view(seed_reader(left)) == reader_view(seed_reader(right)) : Budget.view_type()},
  left_copies: reader_valid(seed_reader(left), limit) & reader_valid(seed_reader(left), limit),
  right_copies: reader_valid(seed_reader(right), limit) & reader_valid(seed_reader(right), limit),
  reserves: Budget.line_reserved(seed_length(left), reader_line(seed_reader(left)), limit) &
    Budget.line_reserved(seed_length(left), reader_line(seed_reader(left)), limit),
  right_reserve: Budget.line_reserved(seed_length(right), reader_line(seed_reader(right)), limit),
  acc: List<&1, Sse.Message>, other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(seed_length(left), seed_length(right),
    Laws.feed_drain(seed_reader(left), acc), Laws.feed_drain(seed_reader(right), other_acc), limit):
  (left_valid, left_keep) = left_copies
  (right_valid, right_keep) = right_copies
  (reserve, keep) = reserves
  seed_common_budget(left, right, delta, limit, hu, ends,
    (ea, eb, views, left_valid, right_valid, reserve), keep, right_reserve, left_keep, right_keep, acc, other_acc, same)

def seed_feed_drain_refines(+left: ReaderSeed, +right: ReaderSeed, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +ends: Offset.offset(delta, seed_length(left), seed_length(right)),
  relation: reader_relation(seed_length(left), seed_length(right), seed_reader(left), seed_reader(right), limit),
  right_reserve: Budget.line_reserved(seed_length(right), reader_line(seed_reader(right)), limit),
  acc: List<&1, Sse.Message>, other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(seed_length(left), seed_length(right),
    Laws.feed_drain(seed_reader(left), acc), Laws.feed_drain(seed_reader(right), other_acc), limit):
  (ea, eb, views, left_valid, right_valid, reserve) = relation
  seed_feed_drain_copies(left, right, delta, limit, hu, ends, ea, eb, views,
    seed_valid_copy(left, limit, left_valid), seed_valid_copy(right, limit, right_valid),
    reserve_copies(Budget.line_mass(seed_length(left), reader_line(seed_reader(left))), limit, reserve),
    right_reserve, acc, other_acc, same)

def scanner_not_exhausted_step(+p: Nat, +s: U32, -e: U32, +limit: Nat,
  hn: MNat.lt(Nat.add(1n+p, U32.to_nat(s)), limit), hu: MNat.le(limit, Lemmas.pow2(32n)),
  stopped: {U32.to_nat(e) != Nat.add(1n+p, U32.to_nat(s)) : Nat}) ->
  {U32.to_nat(e) != Nat.add(p, U32.to_nat((s + 1 : U32))) : Nat}:
  +total = Drain.scan_total_step(p, s, limit, hn, hu)
  eq => stopped(Equal.trans(Nat, U32.to_nat(e), Nat.add(p, U32.to_nat((s + 1 : U32))),
    Nat.add(1n+p, U32.to_nat(s)), eq,
    Equal.sym(Nat, Nat.add(1n+p, U32.to_nat(s)), Nat.add(p, U32.to_nat((s + 1 : U32))), total)))

def scanner_stopped_extend(fuel: Nat, +extra: Nat, r: Array<U32> & U32, +s: U32, +limit: Nat,
  +hn: MNat.lt(Nat.add(fuel, U32.to_nat(s)), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  stopped: {U32.to_nat(Buffer.index(Sse.eol(fuel, r, s))) != Nat.add(fuel, U32.to_nat(s)) : Nat}) ->
  {Sse.eol(Nat.add(fuel, extra), r, s) == Sse.eol(fuel, r, s) : Array<U32> & U32}:
  match fuel:
    case 0n:
      (a, c) = r
      Empty.absurd({Sse.eol(extra, (a, c), s) == (a, s) : Array<U32> & U32}, stopped({==}))
    case 1n+ +p:
      (a, +c) = r
      Scan.eol_elim(x =>
        {U32.to_nat(Buffer.index(x)) != Nat.add(1n+p, U32.to_nat(s)) : Nat} ->
          {Sse.eol(1n+Nat.add(p, extra), (a, c), s) == x : Array<U32> & U32},
        p, a, c, s,
        lf => no_end => (
          %Equal.sym(U32, c, 10, lf) : {Sse.eol(1n+Nat.add(p, extra), (a, _), s) == (a, s) : Array<U32> & U32}
          {==}),
        cr => no_end => (
          %Equal.sym(U32, c, 13, cr) : {Sse.eol(1n+Nat.add(p, extra), (a, _), s) == (a, s) : Array<U32> & U32}
          {==}),
        good => no_end =>
          Equal.trans(Array<U32> & U32,
            Sse.eol(1n+Nat.add(p, extra), (a, c), s),
            Sse.eol(Nat.add(p, extra), Bytes.peek(a, (s + 1 : U32)), (s + 1 : U32)),
            Sse.eol(p, Bytes.peek(a, (s + 1 : U32)), (s + 1 : U32)),
            Scan.eol_step(Nat.add(p, extra), a, c, s, good),
            scanner_stopped_extend(p, extra, Bytes.peek(a, (s + 1 : U32)), (s + 1 : U32), limit,
              Offset.tail_bound(p, s, limit, hu, hn), hu,
              scanner_not_exhausted_step(p, s,
                Buffer.index(Sse.eol(p, Bytes.peek(a, (s + 1 : U32)), (s + 1 : U32))), limit, hn, hu, no_end))))(stopped)

def text_terminated(text: String) -> Type:
  match text:
    case SNil{}: Empty
    case SCon{Chr{c}, tail}: Scan.clean(c) -> text_terminated(tail)

def terminated_clean_step(+tail: String, +src: Tree.Tree<U32>, +s: U32, +c: U32,
  head: {Model.peek(src, s) == c : U32}, terminated: Scan.clean(c) -> text_terminated(tail),
  clean: Scan.clean(Model.peek(src, s)) &
    Scan.clean_prefix(String.length(tail), Bytes.peek(Tree.reify(U32, src), (s + 1 : U32)), (s + 1 : U32)),
  continue: text_terminated(tail) ->
    Scan.clean_prefix(String.length(tail), Bytes.peek(Tree.reify(U32, src), (s + 1 : U32)), (s + 1 : U32)) -> Empty) -> Empty:
  (good, remaining) = clean
  continue(terminated((%head : Scan.clean(_); good)))(remaining)

def terminated_clean_absurd(text: String, +src: Tree.Tree<U32>, +s: U32,
  reads: Model.Reads(text, src, s), terminated: text_terminated(text),
  clean: Scan.clean_prefix(String.length(text), Bytes.peek(Tree.reify(U32, src), s), s)) -> Empty:
  match text:
    case SNil{}: terminated
    case SCon{Chr{+c}, +tail}:
      (head, rest) = reads
      terminated_clean_step(tail, src, s, c, head, terminated,
        (%Buffer.tree_peek(src, s) : Scan.clean_prefix(1n+String.length(tail), _, s); clean),
        terminated_clean_absurd(tail, src, (s + 1 : U32), rest))

def scanner_terminated_extend(+text: String, +extra: Nat, +src: Tree.Tree<U32>, +s: U32, +limit: Nat,
  +hn: MNat.lt(Nat.add(String.length(text), U32.to_nat(s)), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  reads: Model.Reads(text, src, s), terminated: text_terminated(text)) ->
  {Sse.eol(Nat.add(String.length(text), extra), Bytes.peek(Tree.reify(U32, src), s), s) ==
    Sse.eol(String.length(text), Bytes.peek(Tree.reify(U32, src), s), s) : Array<U32> & U32}:
  scanner_stopped_extend(String.length(text), extra, Bytes.peek(Tree.reify(U32, src), s), s, limit, hn, hu,
    eq => terminated_clean_absurd(text, src, s, reads, terminated,
      Drain.eol_exhausted(String.length(text), Bytes.peek(Tree.reify(U32, src), s), s, limit, hn, hu)(eq)))

def scanner_prefix_relocated_copies(+text: String, +extra: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +delta: Nat, +limit: Nat,
  ha: MNat.lt(Nat.add(String.length(text), U32.to_nat(s)), limit),
  +hb: MNat.lt(Nat.add(String.length(text), U32.to_nat(t)), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  here: Offset.offset(delta, s, t), left: Model.Reads(text, a, s),
  rights: Model.Reads(text, b, t) & Model.Reads(text, b, t), terminated: text_terminated(text)) ->
  Offset.offset(delta, Refinement.eol_index(String.length(text), a, s),
    Refinement.eol_index(Nat.add(String.length(text), extra), b, t)):
  (right, keep) = rights
  Refinement.offset_right(delta, Refinement.eol_index(String.length(text), a, s),
    Refinement.eol_index(String.length(text), b, t), Refinement.eol_index(Nat.add(String.length(text), extra), b, t),
    Offset.scans_read(text, a, b, delta, s, t, limit, ha, hb, hu, here, left, right),
    Equal.sym(U32, Refinement.eol_index(Nat.add(String.length(text), extra), b, t),
      Refinement.eol_index(String.length(text), b, t),
      Equal.cong(Array<U32> & U32, U32, Buffer.index,
        Sse.eol(Nat.add(String.length(text), extra), Bytes.peek(Tree.reify(U32, b), t), t),
        Sse.eol(String.length(text), Bytes.peek(Tree.reify(U32, b), t), t),
        scanner_terminated_extend(text, extra, b, t, limit, hb, hu, keep, terminated))))

def scanner_prefix_relocated(+text: String, +extra: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +delta: Nat, +limit: Nat,
  ha: MNat.lt(Nat.add(String.length(text), U32.to_nat(s)), limit),
  hb: MNat.lt(Nat.add(String.length(text), U32.to_nat(t)), limit), hu: MNat.le(limit, Lemmas.pow2(32n)),
  here: Offset.offset(delta, s, t), left: Model.Reads(text, a, s), right: Model.Reads(text, b, t),
  terminated: text_terminated(text)) ->
  Offset.offset(delta, Refinement.eol_index(String.length(text), a, s),
    Refinement.eol_index(Nat.add(String.length(text), extra), b, t)):
  scanner_prefix_relocated_copies(text, extra, a, b, s, t, delta, limit, ha, hb, hu, here, left,
    Offset.reads_duplicate(text, b, t, right), terminated)

def seed_reader_length(+seed: ReaderSeed) -> {reader_length(seed_reader(seed)) == seed_length(seed) : U32}:
  ReaderSeed{len, src, pos, seen, cr, name, data_len, data, id, retry} = seed
  {==}

def feed_drain_seed_pair(+len: U32, +other: U32, -left: Sse.Reader, -right: Sse.Reader, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +ends: Offset.offset(delta, len, other),
  views: {reader_view(left) == reader_view(right) : Budget.view_type()},
  left_inputs: seed_inputs(len, left, limit), right_inputs: seed_inputs(other, right, limit),
  acc: List<&1, Sse.Message>, other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(len, other, Laws.feed_drain(left, acc), Laws.feed_drain(right, other_acc), limit):
  (+a, +la, +ea, left_valid, left_reserve) = left_inputs
  (+b, +lb, +eb, right_valid, right_reserve) = right_inputs
  %Equal.sym(U32, len, seed_length(a), la) :
    drain_relation(_, other, Laws.feed_drain(left, acc), Laws.feed_drain(right, other_acc), limit)
  %Equal.sym(U32, other, seed_length(b), lb) :
    drain_relation(seed_length(a), _, Laws.feed_drain(left, acc), Laws.feed_drain(right, other_acc), limit)
  %Equal.sym(Sse.Reader, left, seed_reader(a), ea) :
    drain_relation(seed_length(a), seed_length(b), Laws.feed_drain(_, acc), Laws.feed_drain(right, other_acc), limit)
  %Equal.sym(Sse.Reader, right, seed_reader(b), eb) :
    drain_relation(seed_length(a), seed_length(b), Laws.feed_drain(seed_reader(a), acc), Laws.feed_drain(_, other_acc), limit)
  seed_feed_drain_refines(a, b, delta, limit, hu,
    (%la : Offset.offset(delta, _, seed_length(b)); %lb : Offset.offset(delta, len, _); ends),
    (seed_reader_length(a), seed_reader_length(b),
      (%ea : {reader_view(_) == reader_view(seed_reader(b)) : Budget.view_type()}
       %eb : {reader_view(left) == reader_view(_) : Budget.view_type()}; views),
      left_valid, right_valid, left_reserve), right_reserve, acc, other_acc, same)

def feed_drain_relocated(+len: U32, +other: U32, -a: Array<U32>, -b: Array<U32>, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  +delta: Nat, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +ends: Offset.offset(delta, len, other),
  relation: reader_relation(len, other, Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st},
    Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, limit),
  right_reserve: Budget.line_reserved(other, Sse.LMore{b, t, other_cr, next}, limit),
  acc: List<&1, Sse.Message>, other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(len, other,
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, acc),
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, other_acc), limit):
  (ea, eb, views, left_valid, right_valid, reserve) = relation
  feed_drain_seed_pair(len, other,
    Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next},
    delta, limit, hu, ends, views,
    reader_seed(len, a, s, seen, cr, st, limit, reserve, left_valid),
    reader_seed(other, b, t, other_seen, other_cr, next, limit, right_reserve, right_valid), acc, other_acc, same)

def extend_view(+future: String, view: Budget.view_type()) -> Budget.view_type():
  (tag, tail, cr, state, message) = view
  (tag, tail ++ future, cr, state, message)

def prefix_line_relation(+future: String, +len: U32, +other: U32,
  -left: Sse.Line, -right: Sse.Line, +limit: Nat) -> Type:
  {extend_view(future, Drain.line_view(len, left)) == Drain.line_view(other, right) : Budget.view_type()} &
    Drain.line_valid(len, left, limit) & Drain.line_valid(other, right, limit)

def prefix_line_transport(+future: String, +len: U32, +other: U32,
  -left: Sse.Line, -right: Sse.Line, -normalized_left: Sse.Line, -normalized_right: Sse.Line, +limit: Nat,
  ea: {left == normalized_left : Sse.Line}, eb: {right == normalized_right : Sse.Line},
  relation: prefix_line_relation(future, len, other, normalized_left, normalized_right, limit)) ->
  prefix_line_relation(future, len, other, left, right, limit):
  %Equal.sym(Sse.Line, left, normalized_left, ea) : prefix_line_relation(future, len, other, _, right, limit)
  %Equal.sym(Sse.Line, right, normalized_right, eb) : prefix_line_relation(future, len, other, normalized_left, _, limit)
  relation

def more_prefix_parts(+future: String, +len: U32, +other: U32, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +s: U32, +t: U32,
  +cr: Bool, -st: Sse.St, -next: Sse.St, -view: String & String & String & Maybe<&2, U32>, +limit: Nat,
  same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_buffer: Drain.buffer_valid(len, Tree.reify(U32, a), s, s, limit),
  right_buffer: Drain.buffer_valid(other, Tree.reify(U32, b), t, t, limit),
  left_state: {Drain.state_view(st) == view : String & String & String & Maybe<&2, U32>} & Drain.state_valid(st, limit),
  right_state: {Drain.state_view(next) == view : String & String & String & Maybe<&2, U32>} & Drain.state_valid(next, limit)) ->
  prefix_line_relation(future, len, other,
    Sse.LMore{Tree.reify(U32, a), s, cr, st}, Sse.LMore{Tree.reify(U32, b), t, cr, next}, limit):
  (left_eq, left_valid) = left_state
  (right_eq, right_valid) = right_state
  +left = Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future
  +right = Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)
  (Equal.trans(Budget.view_type(), (0, left, cr, Drain.state_view(st), None{}),
    (0, left, cr, view, None{}), (0, right, cr, Drain.state_view(next), None{}),
    Equal.cong(String & String & String & Maybe<&2, U32>, Budget.view_type(), x => (0, left, cr, x, None{}),
      Drain.state_view(st), view, left_eq),
    Equal.trans(Budget.view_type(), (0, left, cr, view, None{}), (0, right, cr, view, None{}),
      (0, right, cr, Drain.state_view(next), None{}),
      Equal.cong(String, Budget.view_type(), x => (0, x, cr, view, None{}), left, right, same),
      Equal.sym(Budget.view_type(), (0, right, cr, Drain.state_view(next), None{}), (0, right, cr, view, None{}),
        Equal.cong(String & String & String & Maybe<&2, U32>, Budget.view_type(), x => (0, right, cr, x, None{}),
          Drain.state_view(next), view, right_eq)))),
    (left_buffer, left_valid), (right_buffer, right_valid))

def field_prefix_finish(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32,
  +s: U32, +t: U32, +e: U32, +f: U32, +pos: U32, +next_pos: U32, +cr: Bool,
  -st: Sse.St, -next: Sse.St, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  pl: MNat.le(U32.to_nat(pos), U32.to_nat(len)), qo: MNat.le(U32.to_nat(next_pos), U32.to_nat(other)),
  same: {Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos) ++ future ==
    Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos) : String},
  cert: Drain.line_field_refines_type(old, name, id, retry, a, b, len, other, s, t, e, f, pos, next_pos, cr, cr, st, next, limit)) ->
  prefix_line_relation(future, len, other,
    Sse.line.body(False{}, Tree.reify(U32, a), len, s, e, pos, cr, st),
    Sse.line.body(False{}, Tree.reify(U32, b), other, t, f, next_pos, cr, next), limit):
  (+value, left, right) = cert
  prefix_line_transport(future, len, other,
    Sse.line.body(False{}, Tree.reify(U32, a), len, s, e, pos, cr, st),
    Sse.line.body(False{}, Tree.reify(U32, b), other, t, f, next_pos, cr, next),
    Sse.LMore{Tree.reify(U32, a), pos, cr, Field.field_state_result(len, a, s, e, st)},
    Sse.LMore{Tree.reify(U32, b), next_pos, cr, Field.field_state_result(other, b, t, f, next)}, limit,
    Drain.line_field_pair(a, len, s, e, pos, cr, st), Drain.line_field_pair(b, other, t, f, next_pos, cr, next),
    more_prefix_parts(future, len, other, a, b, pos, next_pos, cr,
      Field.field_state_result(len, a, s, e, st), Field.field_state_result(other, b, t, f, next),
      Field.text_set(Field.field_kind(a, s, e), value, old, name, id, retry), limit, same,
      (a, "", Drain.restarted_tail(len, a, pos), {==}, Drain.restarted_buffer(len, a, pos, limit, left_shape, hl, pl)),
      (b, "", Drain.restarted_tail(other, b, next_pos), {==}, Drain.restarted_buffer(other, b, next_pos, limit, right_shape, hr, qo)),
      Drain.set_snapshot_observe(Field.field_kind(a, s, e), old, value, name, id, retry,
        Field.field_state_result(len, a, s, e, st), limit, hu,
        Drain.field_result_snapshot(Field.field_kind(a, s, e), old, value, name, id, retry, a, len, s, e, pos, cr, st, limit, left)),
      Drain.set_snapshot_observe(Field.field_kind(a, s, e), old, value, name, id, retry,
        Field.field_state_result(other, b, t, f, next), limit, hu,
        Drain.field_result_snapshot(Field.field_kind(a, s, e), old, value, name, id, retry, b, other, t, f, next_pos, cr, next, limit, right))))

def field_prefix_refines(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +pos: U32, +next_pos: U32, +cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  se: MNat.le(U32.to_nat(s), U32.to_nat(e)), tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  el: MNat.le(U32.to_nat(e), U32.to_nat(len)), fo: MNat.le(U32.to_nat(f), U32.to_nat(other)),
  pl: MNat.le(U32.to_nat(pos), U32.to_nat(len)), qo: MNat.le(U32.to_nat(next_pos), U32.to_nat(other)),
  starts: Offset.offset(delta, s, t), ends: Offset.offset(delta, e, f),
  hn: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((e - s : U32))), 1n), 3n), limit),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  body: {Buffer.observed(U32.to_nat((e - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ==
    Buffer.observed(U32.to_nat((f - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  suffix: {Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos) ++ future ==
    Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos) : String}) ->
  prefix_line_relation(future, len, other,
    Sse.line.body(False{}, Tree.reify(U32, a), len, s, e, pos, cr, st),
    Sse.line.body(False{}, Tree.reify(U32, b), other, t, f, next_pos, cr, next), limit):
  field_prefix_finish(future, old, name, id, retry, a, b, len, other, s, t, e, f, pos, next_pos, cr, st, next, limit,
    left_shape, right_shape, hl, hr, hu, pl, qo, suffix,
    Drain.line_field_refines(old, name, id, retry, a, b, len, other, s, t, e, f, pos, next_pos, cr, cr,
      st, next, delta, limit, hl, hr, hu, se, tf, el, fo, starts, ends, hn, left_state, right_state, body))

def clean_scanner_end(+len: U32, +src: Tree.Tree<U32>, +s: U32, +limit: Nat,
  +sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), hl: MNat.lt(U32.to_nat(len), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  clean: Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s)) ->
  {Sse.eol(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s) == (Tree.reify(U32, src), len) :
    Array<U32> & U32}:
  +n = U32.to_nat((len - s : U32))
  %MNat.add_zero(n) :
    {Sse.eol(_, Bytes.peek(Tree.reify(U32, src), s), s) == (Tree.reify(U32, src), len) : Array<U32> & U32}
  Equal.trans(Array<U32> & U32,
    Sse.eol(Nat.add(n, 0n), Bytes.peek(Tree.reify(U32, src), s), s),
    Sse.eol(0n, Bytes.peek(Tree.reify(U32, src), len), len), (Tree.reify(U32, src), len),
    Reader.restart_scan(n, 0n, src, s, len, limit, hu,
      Refinement.endpoint_bound(n, s, len, len, limit, Field.span_end(s, len, sl), MNat.le_refl(U32.to_nat(len)), hl),
      Field.span_end(s, len, sl), clean),
    (%Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, src), len),
      (Tree.reify(U32, src), Model.peek(src, len)), Buffer.tree_peek(src, len)) :
      {Sse.eol(0n, _, len) == (Tree.reify(U32, src), len) : Array<U32> & U32}; {==}))

def clean_next(+len: U32, +src: Tree.Tree<U32>, +s: U32, -st: Sse.St, +limit: Nat,
  sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), hl: MNat.lt(U32.to_nat(len), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  clean: Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s)) ->
  {Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, False{}, st}) ==
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{}, st}, Sse.Want{}) : Sse.Reader & Sse.Next}:
  +fuel = Nat.add(U32.to_nat((len - s : U32)), 2n)
  Equal.trans(Sse.Reader & Sse.Next,
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, False{}, st}),
    Sse.loop(fuel, Sse.LWant{Tree.reify(U32, src), s, False{}, st}, len),
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{}, st}, Sse.Want{}),
    Equal.cong(Sse.Line, Sse.Reader & Sse.Next, line => Sse.loop(fuel, line, len),
      Sse.line(Tree.reify(U32, src), len, s, s, False{}, st), Sse.LWant{Tree.reify(U32, src), s, False{}, st},
      Drain.line_want_scanned(src, len, s, False{}, st,
        Equal.cong(Array<U32> & U32, U32, Buffer.index,
          Sse.eol(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s), (Tree.reify(U32, src), len),
          clean_scanner_end(len, src, s, limit, sl, hl, hu, clean)))),
    Drain.loop_want(fuel, Tree.reify(U32, src), len, s, False{}, st))

def clean_feed_drain(+len: U32, +src: Tree.Tree<U32>, +s: U32, -st: Sse.St, +limit: Nat,
  sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), hl: MNat.lt(U32.to_nat(len), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  clean: Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s),
  -acc: List<&1, Sse.Message>) ->
  {Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, False{}, st}, acc) ==
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{}, st}, acc) : Sse.Reader & List<&1, Sse.Message>}:
  Equal.trans(Sse.Reader & List<&1, Sse.Message>,
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, False{}, st}, acc),
    Laws.drain(Nat.add(U32.to_nat(len), 1n), (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{}, st}, Sse.Want{}), acc),
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{}, st}, acc),
    Equal.cong(Sse.Reader & Sse.Next, Sse.Reader & List<&1, Sse.Message>, result => Laws.drain(Nat.add(U32.to_nat(len), 1n), result, acc),
      Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, False{}, st}),
      (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{}, st}, Sse.Want{}),
      clean_next(len, src, s, st, limit, sl, hl, hu, clean)),
    drain_want(Nat.add(U32.to_nat(len), 1n), Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{}, st}, acc))

def scanner_lf(fuel: Nat, +src: Tree.Tree<U32>, +e: U32,
  positive: MNat.lt(0n, fuel), lf: {Model.peek(src, e) == 10 : U32}) ->
  {Sse.eol(fuel, Bytes.peek(Tree.reify(U32, src), e), e) == (Tree.reify(U32, src), e) : Array<U32> & U32}:
  match fuel:
    case 0n:
      Empty.absurd({Sse.eol(0n, Bytes.peek(Tree.reify(U32, src), e), e) == (Tree.reify(U32, src), e) : Array<U32> & U32},
        MNat.lt_zero(0n, positive))
    case 1n+p:
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, src), e),
        (Tree.reify(U32, src), Model.peek(src, e)), Buffer.tree_peek(src, e)) :
        {Sse.eol(1n+p, _, e) == (Tree.reify(U32, src), e) : Array<U32> & U32}
      %Equal.sym(U32, Model.peek(src, e), 10, lf) :
        {Sse.eol(1n+p, (Tree.reify(U32, src), _), e) == (Tree.reify(U32, src), e) : Array<U32> & U32}
      {==}

def clean_lf_scanner(+len: U32, +src: Tree.Tree<U32>, +s: U32, +e: U32, +limit: Nat,
  +se: MNat.le(U32.to_nat(s), U32.to_nat(e)), +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)),
  hl: MNat.lt(U32.to_nat(len), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  clean: Scan.clean_prefix(U32.to_nat((e - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s),
  lf: {Model.peek(src, e) == 10 : U32}) ->
  {Sse.eol(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s) == (Tree.reify(U32, src), e) :
    Array<U32> & U32}:
  +n = U32.to_nat((e - s : U32))
  +g = U32.to_nat((len - e : U32))
  %Refinement.split_span(s, e, len, se, MNat.le_of_lt(U32.to_nat(e), U32.to_nat(len), el)) :
    {Sse.eol(_, Bytes.peek(Tree.reify(U32, src), s), s) == (Tree.reify(U32, src), e) : Array<U32> & U32}
  Equal.trans(Array<U32> & U32,
    Sse.eol(Nat.add(n, g), Bytes.peek(Tree.reify(U32, src), s), s),
    Sse.eol(g, Bytes.peek(Tree.reify(U32, src), e), e), (Tree.reify(U32, src), e),
    Reader.restart_scan(n, g, src, s, e, limit, hu,
      Refinement.endpoint_bound(n, s, e, len, limit, Field.span_end(s, e, se),
        MNat.le_of_lt(U32.to_nat(e), U32.to_nat(len), el), hl), Field.span_end(s, e, se), clean),
    scanner_lf(g, src, e,
      (%Equal.sym(Nat, g, Nat.sub(U32.to_nat(len), U32.to_nat(e)),
        Lemmas.u32_sub_nat(len, e, MNat.le_of_lt(U32.to_nat(e), U32.to_nat(len), el))) : MNat.lt(0n, _)
       MNat.sub_pos_of_lt(U32.to_nat(e), U32.to_nat(len), el)), lf))

def line_lf_prefix_refines(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +se: MNat.le(U32.to_nat(s), U32.to_nat(e)), +tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), +fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  starts: Offset.offset(delta, s, t), ends: Offset.offset(delta, e, f),
  hn: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((e - s : U32))), 1n), 3n), limit),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  left_clean: Scan.clean_prefix(U32.to_nat((e - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s),
  right_clean: Scan.clean_prefix(U32.to_nat((f - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t),
  +left_lf: {Model.peek(a, e) == 10 : U32}, +right_lf: {Model.peek(b, f) == 10 : U32},
  left_nonblank: {U32.is_eq(s, e) == False{} : Bool}, right_nonblank: {U32.is_eq(t, f) == False{} : Bool},
  body: {Buffer.observed(U32.to_nat((e - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ==
    Buffer.observed(U32.to_nat((f - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  suffix: {Buffer.observed(U32.to_nat((len - (e + 1 : U32) : U32)), Bytes.peek(Tree.reify(U32, a), (e + 1 : U32)), (e + 1 : U32)) ++ future ==
    Buffer.observed(U32.to_nat((other - (f + 1 : U32) : U32)), Bytes.peek(Tree.reify(U32, b), (f + 1 : U32)), (f + 1 : U32)) : String}) ->
  prefix_line_relation(future, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  +left_bound = MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl)
  +right_bound = MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit, MNat.le_add_right(U32.to_nat(other), 3n), hr)
  prefix_line_transport(future, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next),
    Sse.line.body(False{}, Tree.reify(U32, a), len, s, e, (e + 1 : U32), False{}, st),
    Sse.line.body(False{}, Tree.reify(U32, b), other, t, f, (f + 1 : U32), False{}, next), limit,
    Drain.line_scanned_lf(a, len, s, e, cr, st,
      Equal.cong(Array<U32> & U32, U32, Buffer.index,
        Sse.eol(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s), (Tree.reify(U32, a), e),
        clean_lf_scanner(len, a, s, e, limit, se, el, left_bound, hu, left_clean, left_lf)),
      el, left_lf, left_nonblank),
    Drain.line_scanned_lf(b, other, t, f, cr, next,
      Equal.cong(Array<U32> & U32, U32, Buffer.index,
        Sse.eol(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t), (Tree.reify(U32, b), f),
        clean_lf_scanner(other, b, t, f, limit, tf, fo, right_bound, hu, right_clean, right_lf)),
      fo, right_lf, right_nonblank),
    field_prefix_refines(future, old, name, id, retry, a, b, len, other, s, t, e, f, (e + 1 : U32), (f + 1 : U32), False{},
      st, next, delta, limit, left_shape, right_shape, hl, hr, hu, se, tf,
      MNat.le_of_lt(U32.to_nat(e), U32.to_nat(len), el), MNat.le_of_lt(U32.to_nat(f), U32.to_nat(other), fo),
      Pair.snd(MNat.le(U32.to_nat(e), U32.to_nat((e + 1 : U32))), MNat.le(U32.to_nat((e + 1 : U32)), U32.to_nat(len)),
        Drain.cursor_step(e, len, limit, el, left_bound, hu)),
      Pair.snd(MNat.le(U32.to_nat(f), U32.to_nat((f + 1 : U32))), MNat.le(U32.to_nat((f + 1 : U32)), U32.to_nat(other)),
        Drain.cursor_step(f, other, limit, fo, right_bound, hu)),
      starts, ends, hn, left_state, right_state, body, suffix))

def clean_next_seen_parts(+prefix: String, +tail: String, +len: U32, +src: Tree.Tree<U32>,
  +s: U32, +seen: U32, -st: Sse.St, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  clean: Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s),
  copies: Reader.valid_buffer(prefix, tail, len, src, s, seen, limit) &
    Reader.valid_buffer(prefix, tail, len, src, s, seen, limit)) ->
  {Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, False{}, st}) ==
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{}, st}, Sse.Want{}) : Sse.Reader & Sse.Next}:
  (restart, (shape, hl, lower, upper, width, length, reads, scanned)) = copies
  Equal.trans(Sse.Reader & Sse.Next,
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, False{}, st}),
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, False{}, st}),
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{}, st}, Sse.Want{}),
    Next.next_restart(False{}, prefix, tail, len, src, s, seen, st, limit, hu, restart),
    clean_next(len, src, s, st, limit,
      MNat.le_trans(U32.to_nat(s), U32.to_nat(seen), U32.to_nat(len), lower, upper),
      MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit,
        MNat.le_add_right(U32.to_nat(len), 3n), hl), hu, clean))

def clean_next_seen(+prefix: String, +tail: String, +len: U32, +src: Tree.Tree<U32>,
  +s: U32, +seen: U32, -st: Sse.St, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  valid: Reader.valid_buffer(prefix, tail, len, src, s, seen, limit),
  clean: Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s)) ->
  {Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, False{}, st}) ==
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{}, st}, Sse.Want{}) : Sse.Reader & Sse.Next}:
  clean_next_seen_parts(prefix, tail, len, src, s, seen, st, limit, hu, clean,
    Boundary.duplicate_valid(prefix, tail, len, src, s, seen, limit, valid))

def clean_feed_drain_seen(+prefix: String, +tail: String, +len: U32, +src: Tree.Tree<U32>,
  +s: U32, +seen: U32, -st: Sse.St, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  valid: Reader.valid_buffer(prefix, tail, len, src, s, seen, limit),
  clean: Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s),
  -acc: List<&1, Sse.Message>) ->
  {Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, False{}, st}, acc) ==
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{}, st}, acc) : Sse.Reader & List<&1, Sse.Message>}:
  Equal.trans(Sse.Reader & List<&1, Sse.Message>,
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, False{}, st}, acc),
    Laws.drain(Nat.add(U32.to_nat(len), 1n),
      (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{}, st}, Sse.Want{}), acc),
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{}, st}, acc),
    Equal.cong(Sse.Reader & Sse.Next, Sse.Reader & List<&1, Sse.Message>,
      result => Laws.drain(Nat.add(U32.to_nat(len), 1n), result, acc),
      Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, False{}, st}),
      (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{}, st}, Sse.Want{}),
      clean_next_seen(prefix, tail, len, src, s, seen, st, limit, hu, valid, clean)),
    drain_want(Nat.add(U32.to_nat(len), 1n), Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{}, st}, acc))

def clean_want_buffer(+prefix: String, +tail: String, +len: U32, +src: Tree.Tree<U32>,
  +s: U32, +seen: U32, +limit: Nat,
  +full: {U32.to_nat((len - s : U32)) == String.length(prefix ++ tail) : Nat},
  valid: Reader.valid_buffer(prefix, tail, len, src, s, seen, limit),
  clean: Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s)) ->
  Reader.valid_buffer(prefix ++ tail, "", len, src, s, len, limit):
  (shape, hl, +lower, +upper, width, +length, reads, scanned) = valid
  +bound = MNat.le_trans(U32.to_nat(s), U32.to_nat(seen), U32.to_nat(len), lower, upper)
  (shape, hl, bound, MNat.le_refl(U32.to_nat(len)),
    Equal.trans(Nat, Nat.sub(U32.to_nat(len), U32.to_nat(s)), U32.to_nat((len - s : U32)), String.length(prefix ++ tail),
      Equal.sym(Nat, U32.to_nat((len - s : U32)), Nat.sub(U32.to_nat(len), U32.to_nat(s)), Lemmas.u32_sub_nat(len, s, bound)), full),
    (%Equal.sym(String, (prefix ++ tail) ++ "", prefix ++ tail, Model.append_nil(prefix ++ tail)) :
      {U32.to_nat(Feed.input_length(U32.is_zero(s), len, s)) == String.length(_) : Nat}; length),
    (%Equal.sym(String, (prefix ++ tail) ++ "", prefix ++ tail, Model.append_nil(prefix ++ tail)) :
      Model.Reads(_, src, s); reads),
    (%full : Scan.clean_prefix(_, Bytes.peek(Tree.reify(U32, src), s), s); clean))

def feed_after(+lb: U32, +right: Tree.Tree<U32>, pair: Sse.Reader & List<&1, Sse.Message>) ->
  Sse.Reader & List<&1, Sse.Message>:
  (rd, acc) = pair
  Laws.feed_drain(Sse.feed(rd, Bytes.Bytes{lb, Tree.reify(U32, right)}), acc)

def clean_feed_boundary_parts(+prefix: String, +tail: String, +chunk: String,
  +len: U32, +src: Tree.Tree<U32>, +s: U32, +seen: U32,
  +name: String, +data_len: U32, +data: Tree.Tree<U32>, +id: String, +retry: Maybe<&2, U32>,
  +lb: U32, +right: Tree.Tree<U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +eb: {U32.to_nat(lb) == String.length(chunk) : Nat},
  +full: {U32.to_nat((len - s : U32)) == String.length(prefix ++ tail) : Nat},
  +reserve: MNat.lt(Nat.add(Nat.add(Nat.add(U32.to_nat(data_len), String.length((prefix ++ tail) ++ chunk)), 1n), 3n), limit),
  states: Drain.state_valid(Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit) &
    Drain.state_valid(Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit),
  buffers: Reader.valid_buffer(prefix, tail, len, src, s, seen, limit) &
    Reader.valid_buffer(prefix, tail, len, src, s, seen, limit),
  clean: Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s),
  reads: Model.Reads(chunk, right, 0),
  acc: List<&1, Sse.Message>, other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation((Feed.input_length(U32.is_zero(s), len, s) + lb : U32),
    (Feed.input_length(U32.is_zero(s), len, s) + lb : U32),
    Laws.feed_drain(Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{},
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, Bytes.Bytes{lb, Tree.reify(U32, right)}), acc),
    Laws.feed_drain(Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, False{},
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, Bytes.Bytes{lb, Tree.reify(U32, right)}), other_acc), limit):
  (left_state, right_state) = states
  (post_buffer, original_buffer) = buffers
  feed_pair_drain_refines(prefix ++ tail, "", prefix, tail, prefix ++ tail, chunk,
    len, len, src, src, s, s, len, seen, False{},
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry},
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry},
    lb, right, limit, hu, eb, Model.append_nil(prefix ++ tail), {==}, {==},
    reserve, reserve, left_state, right_state,
    clean_want_buffer(prefix, tail, len, src, s, seen, limit, full, post_buffer, clean),
    original_buffer, reads, acc, other_acc, same)

def clean_feed_boundary(+prefix: String, +tail: String, +chunk: String,
  +len: U32, +src: Tree.Tree<U32>, +s: U32, +seen: U32,
  +name: String, +data_len: U32, +data: Tree.Tree<U32>, +id: String, +retry: Maybe<&2, U32>,
  +lb: U32, +right: Tree.Tree<U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +eb: {U32.to_nat(lb) == String.length(chunk) : Nat},
  +full: {U32.to_nat((len - s : U32)) == String.length(prefix ++ tail) : Nat},
  +reserve: MNat.lt(Nat.add(Nat.add(Nat.add(U32.to_nat(data_len), String.length((prefix ++ tail) ++ chunk)), 1n), 3n), limit),
  states: Drain.state_valid(Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit) &
    Drain.state_valid(Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit),
  buffer: Reader.valid_buffer(prefix, tail, len, src, s, seen, limit),
  clean: Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s),
  reads: Model.Reads(chunk, right, 0),
  acc: List<&1, Sse.Message>, other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation((Feed.input_length(U32.is_zero(s), len, s) + lb : U32),
    (Feed.input_length(U32.is_zero(s), len, s) + lb : U32),
    Laws.feed_drain(Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{},
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, Bytes.Bytes{lb, Tree.reify(U32, right)}), acc),
    Laws.feed_drain(Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, False{},
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, Bytes.Bytes{lb, Tree.reify(U32, right)}), other_acc), limit):
  clean_feed_boundary_parts(prefix, tail, chunk, len, src, s, seen, name, data_len, data, id, retry,
    lb, right, limit, hu, eb, full, reserve, states,
    Boundary.duplicate_valid(prefix, tail, len, src, s, seen, limit, buffer), clean, reads, acc, other_acc, same)

def clean_feed_commutes_parts(+prefix: String, +tail: String, +chunk: String,
  +len: U32, +src: Tree.Tree<U32>, +s: U32, +seen: U32,
  +name: String, +data_len: U32, +data: Tree.Tree<U32>, +id: String, +retry: Maybe<&2, U32>,
  +lb: U32, +right: Tree.Tree<U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +eb: {U32.to_nat(lb) == String.length(chunk) : Nat},
  +full: {U32.to_nat((len - s : U32)) == String.length(prefix ++ tail) : Nat},
  +reserve: MNat.lt(Nat.add(Nat.add(Nat.add(U32.to_nat(data_len), String.length((prefix ++ tail) ++ chunk)), 1n), 3n), limit),
  states: Drain.state_valid(Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit) &
    Drain.state_valid(Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit),
  buffers: Reader.valid_buffer(prefix, tail, len, src, s, seen, limit) &
    Reader.valid_buffer(prefix, tail, len, src, s, seen, limit),
  cleans: Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s) &
    Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s),
  reads: Model.Reads(chunk, right, 0),
  acc: List<&1, Sse.Message>, other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation((Feed.input_length(U32.is_zero(s), len, s) + lb : U32),
    (Feed.input_length(U32.is_zero(s), len, s) + lb : U32),
    feed_after(lb, right, Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, False{},
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, acc)),
    feed_after(lb, right, (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, False{},
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, other_acc)), limit):
  (first_buffer, keep_buffer) = buffers
  (first_clean, keep_clean) = cleans
  +n = (Feed.input_length(U32.is_zero(s), len, s) + lb : U32)
  drain_relation_transport(n, n, limit,
    feed_after(lb, right, Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, False{},
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, acc)),
    feed_after(lb, right, (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, False{},
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, other_acc)),
    feed_after(lb, right, (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{},
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, acc)),
    feed_after(lb, right, (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, False{},
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, other_acc)),
    Equal.cong(Sse.Reader & List<&1, Sse.Message>, Sse.Reader & List<&1, Sse.Message>, feed_after(lb, right),
      Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, False{},
        Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, acc),
      (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, len, False{},
        Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, acc),
      clean_feed_drain_seen(prefix, tail, len, src, s, seen,
        Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit, hu, first_buffer, first_clean, acc)),
    {==},
    clean_feed_boundary(prefix, tail, chunk, len, src, s, seen, name, data_len, data, id, retry,
      lb, right, limit, hu, eb, full, reserve, states, keep_buffer, keep_clean, reads, acc, other_acc, same))

def clean_feed_commutes(+prefix: String, +tail: String, +chunk: String,
  +len: U32, +src: Tree.Tree<U32>, +s: U32, +seen: U32,
  +name: String, +data_len: U32, +data: Tree.Tree<U32>, +id: String, +retry: Maybe<&2, U32>,
  +lb: U32, +right: Tree.Tree<U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +eb: {U32.to_nat(lb) == String.length(chunk) : Nat},
  observation: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s) == prefix ++ tail : String},
  +reserve: MNat.lt(Nat.add(Nat.add(Nat.add(U32.to_nat(data_len), String.length((prefix ++ tail) ++ chunk)), 1n), 3n), limit),
  states: Drain.state_valid(Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit) &
    Drain.state_valid(Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit),
  buffer: Reader.valid_buffer(prefix, tail, len, src, s, seen, limit),
  clean: Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s),
  reads: Model.Reads(chunk, right, 0),
  acc: List<&1, Sse.Message>, other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation((Feed.input_length(U32.is_zero(s), len, s) + lb : U32),
    (Feed.input_length(U32.is_zero(s), len, s) + lb : U32),
    feed_after(lb, right, Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, False{},
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, acc)),
    feed_after(lb, right, (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, False{},
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, other_acc)), limit):
  clean_feed_commutes_parts(prefix, tail, chunk, len, src, s, seen, name, data_len, data, id, retry,
    lb, right, limit, hu, eb, Next.observed_width(prefix ++ tail, src, s, len, observation), reserve, states,
    Boundary.duplicate_valid(prefix, tail, len, src, s, seen, limit, buffer),
    Boundary.duplicate_clean(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s, clean),
    reads, acc, other_acc, same)

def got_prefix_views(+future: String, +len: U32, +other: U32, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +cr: Bool, +id: String, +retry: Maybe<&2, U32>,
  -left: Sse.Message, -right: Sse.Message, -view: Maybe<&1, String & String & String>, +limit: Nat,
  same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_buffer: Drain.buffer_valid(len, Tree.reify(U32, a), s, s, limit),
  right_buffer: Drain.buffer_valid(other, Tree.reify(U32, b), t, t, limit),
  +bound: MNat.lt(3n, limit),
  left_message: {Line.message_text(Some{left}) == view : Maybe<&1, String & String & String>} & Drain.message_valid(left, limit),
  right_message: {Line.message_text(Some{right}) == view : Maybe<&1, String & String & String>} & Drain.message_valid(right, limit)) ->
  prefix_line_relation(future, len, other,
    Sse.LGot{Tree.reify(U32, a), s, cr, Sse.St{"", Bytes.new(0), id, retry}, left},
    Sse.LGot{Tree.reify(U32, b), t, cr, Sse.St{"", Bytes.new(0), id, retry}, right}, limit):
  (ea, va) = left_message
  (eb, vb) = right_message
  +unread_left = Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future
  +unread_right = Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)
  -state = Drain.state_view(Sse.St{"", Bytes.new(0), id, retry})
  (Equal.trans(Budget.view_type(),
    (2, unread_left, cr, state, Line.message_text(Some{left})), (2, unread_left, cr, state, view),
    (2, unread_right, cr, state, Line.message_text(Some{right})),
    Equal.cong(Maybe<&1, String & String & String>, Budget.view_type(), x => (2, unread_left, cr, state, x),
      Line.message_text(Some{left}), view, ea),
    Equal.trans(Budget.view_type(), (2, unread_left, cr, state, view), (2, unread_right, cr, state, view),
      (2, unread_right, cr, state, Line.message_text(Some{right})),
      Equal.cong(String, Budget.view_type(), x => (2, x, cr, state, view), unread_left, unread_right, same),
      Equal.sym(Budget.view_type(), (2, unread_right, cr, state, Line.message_text(Some{right})), (2, unread_right, cr, state, view),
        Equal.cong(Maybe<&1, String & String & String>, Budget.view_type(), x => (2, unread_right, cr, state, x),
          Line.message_text(Some{right}), view, eb)))),
    (left_buffer, Drain.reset_state_valid(id, retry, limit, bound), va),
    (right_buffer, Drain.reset_state_valid(id, retry, limit, bound), vb))

def blank_emitted_prefix(+future: String, +text: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +data_len: U32, +next_data_len: U32, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +len: U32, +other: U32, +pos: U32, +next_pos: U32, +cr: Bool,
  -left: Sse.Line, -right: Sse.Line, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(3n, limit),
  pl: MNat.le(U32.to_nat(pos), U32.to_nat(len)), qo: MNat.le(U32.to_nat(next_pos), U32.to_nat(other)),
  left_length: {U32.to_nat((data_len - 1 : U32)) == String.length(text) : Nat},
  right_length: {U32.to_nat((next_data_len - 1 : U32)) == String.length(text) : Nat},
  left_bound: MNat.lt(U32.to_nat((data_len - 1 : U32)), limit),
  right_bound: MNat.lt(U32.to_nat((next_data_len - 1 : U32)), limit),
  same: {Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos) ++ future ==
    Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos) : String},
  left_snapshot: Drain.line_blank_emitted_type(text, name, id, retry, data_len, a, pos, cr, left),
  right_snapshot: Drain.line_blank_emitted_type(text, name, id, retry, next_data_len, b, next_pos, cr, right)) ->
  prefix_line_relation(future, len, other, left, right, limit):
  (+out, left_eq, left_reads) = left_snapshot
  (+next_out, right_eq, right_reads) = right_snapshot
  +event_name = Bool.pick(String, String.is_empty(name), "message", name)
  prefix_line_transport(future, len, other, left, right,
    Sse.LGot{Tree.reify(U32, a), pos, cr, Sse.St{"", Bytes.new(0), id, retry},
      Sse.Message{event_name, Bytes.Bytes{(data_len - 1 : U32), Tree.reify(U32, out)}, id}},
    Sse.LGot{Tree.reify(U32, b), next_pos, cr, Sse.St{"", Bytes.new(0), id, retry},
      Sse.Message{event_name, Bytes.Bytes{(next_data_len - 1 : U32), Tree.reify(U32, next_out)}, id}},
    limit, left_eq, right_eq,
    got_prefix_views(future, len, other, a, b, pos, next_pos, cr, id, retry,
      Sse.Message{event_name, Bytes.Bytes{(data_len - 1 : U32), Tree.reify(U32, out)}, id},
      Sse.Message{event_name, Bytes.Bytes{(next_data_len - 1 : U32), Tree.reify(U32, next_out)}, id},
      Some{(event_name, text, id)}, limit, same,
      (a, "", Drain.restarted_tail(len, a, pos), {==}, Drain.restarted_buffer(len, a, pos, limit, left_shape, hl, pl)),
      (b, "", Drain.restarted_tail(other, b, next_pos), {==}, Drain.restarted_buffer(other, b, next_pos, limit, right_shape, hr, qo)),
      bound,
      Drain.message_observe(event_name, text, id, (data_len - 1 : U32), out, limit, left_length, left_bound, hu, left_reads),
      Drain.message_observe(event_name, text, id, (next_data_len - 1 : U32), next_out, limit, right_length, right_bound, hu, right_reads)))

def blank_empty_prefix(+future: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +pos: U32, +next_pos: U32, +cr: Bool, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  state_left_shape: Bound.shape(Local.depth(Local.words(0)), Model.as_bits(src)),
  state_right_shape: Bound.shape(Local.depth(Local.words(0)), Model.as_bits(dst)),
  hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +bound: MNat.lt(3n, limit),
  pl: MNat.le(U32.to_nat(pos), U32.to_nat(len)), qo: MNat.le(U32.to_nat(next_pos), U32.to_nat(other)),
  same: {Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos) ++ future ==
    Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos) : String}) ->
  prefix_line_relation(future, len, other,
    Sse.line.body(True{}, Tree.reify(U32, a), len, s, e, pos, cr,
      Sse.St{name, Bytes.Bytes{0, Tree.reify(U32, src)}, id, retry}),
    Sse.line.body(True{}, Tree.reify(U32, b), other, t, f, next_pos, cr,
      Sse.St{name, Bytes.Bytes{0, Tree.reify(U32, dst)}, id, retry}), limit):
  prefix_line_transport(future, len, other,
    Sse.line.body(True{}, Tree.reify(U32, a), len, s, e, pos, cr,
      Sse.St{name, Bytes.Bytes{0, Tree.reify(U32, src)}, id, retry}),
    Sse.line.body(True{}, Tree.reify(U32, b), other, t, f, next_pos, cr,
      Sse.St{name, Bytes.Bytes{0, Tree.reify(U32, dst)}, id, retry}),
    Sse.LMore{Tree.reify(U32, a), pos, cr, Sse.St{"", Bytes.Bytes{0, Tree.reify(U32, src)}, id, retry}},
    Sse.LMore{Tree.reify(U32, b), next_pos, cr, Sse.St{"", Bytes.Bytes{0, Tree.reify(U32, dst)}, id, retry}}, limit,
    Drain.line_blank_empty(name, id, retry, src, a, len, s, e, pos, cr),
    Drain.line_blank_empty(name, id, retry, dst, b, other, t, f, next_pos, cr),
    more_prefix_parts(future, len, other, a, b, pos, next_pos, cr,
      Sse.St{"", Bytes.Bytes{0, Tree.reify(U32, src)}, id, retry},
      Sse.St{"", Bytes.Bytes{0, Tree.reify(U32, dst)}, id, retry}, ("", "", id, retry), limit, same,
      (a, "", Drain.restarted_tail(len, a, pos), {==}, Drain.restarted_buffer(len, a, pos, limit, left_shape, hl, pl)),
      (b, "", Drain.restarted_tail(other, b, next_pos), {==}, Drain.restarted_buffer(other, b, next_pos, limit, right_shape, hr, qo)),
      Drain.snapshot_observe("", "", id, retry, Sse.St{"", Bytes.Bytes{0, Tree.reify(U32, src)}, id, retry}, limit, hu,
        Drain.empty_state_snapshot("", id, retry, src, limit, state_left_shape, bound)),
      Drain.snapshot_observe("", "", id, retry, Sse.St{"", Bytes.Bytes{0, Tree.reify(U32, dst)}, id, retry}, limit, hu,
        Drain.empty_state_snapshot("", id, retry, dst, limit, state_right_shape, bound))))

def blank_nonempty_prefix(+future: String, +a: State.Scanner, +b: State.Scanner,
  +e: U32, +f: U32, +pos: U32, +next_pos: U32, +cr: Bool,
  +name: String, +id: String, +retry: Maybe<&2, U32>,
  +data_len: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(a))), Model.as_bits(State.scanner_source(a))),
  right_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(b))), Model.as_bits(State.scanner_source(b))),
  hl: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(a)), 3n), limit),
  hr: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(b)), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(3n, limit),
  pl: MNat.le(U32.to_nat(pos), U32.to_nat(State.scanner_length(a))),
  qo: MNat.le(U32.to_nat(next_pos), U32.to_nat(State.scanner_length(b))),
  +nonempty: {U32.is_zero(data_len) == False{} : Bool}, +one: MNat.le(1n, U32.to_nat(data_len)),
  left_data_shape: Bound.shape(Local.depth(Local.words(data_len)), Model.as_bits(src)),
  right_data_shape: Bound.shape(Local.depth(Local.words(data_len)), Model.as_bits(dst)),
  +data_bound: MNat.lt(Nat.add(U32.to_nat(data_len), 3n), limit),
  same: {Buffer.observed(U32.to_nat((State.scanner_length(a) - pos : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(a)), pos), pos) ++ future ==
    Buffer.observed(U32.to_nat((State.scanner_length(b) - next_pos : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(b)), next_pos), next_pos) : String},
  prefix: &short: String -> {U32.to_nat((data_len - 1 : U32)) == String.length(short) : Nat} &
    Model.Reads(short, src, 0) & Model.Reads(short, dst, 0)) ->
  prefix_line_relation(future, State.scanner_length(a), State.scanner_length(b),
    State.scanner_body(a, e, pos, cr, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, src)}, id, retry}),
    State.scanner_body(b, f, next_pos, cr, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, dst)}, id, retry}), limit):
  (+short, +length, left_reads, right_reads) = prefix
  blank_emitted_prefix(future, short, name, id, retry, data_len, data_len,
    State.scanner_source(a), State.scanner_source(b), State.scanner_length(a), State.scanner_length(b), pos, next_pos, cr,
    State.scanner_body(a, e, pos, cr, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, src)}, id, retry}),
    State.scanner_body(b, f, next_pos, cr, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, dst)}, id, retry}), limit,
    left_shape, right_shape, hl, hr, hu, bound, pl, qo, length, length,
    State.trim_bound(data_len, limit, one, data_bound), State.trim_bound(data_len, limit, one, data_bound), same,
    State.blank_prefix_snapshot(short, name, id, retry, data_len, src, a, e, pos, cr, limit,
      nonempty, one, left_data_shape, length, data_bound, hu, left_reads),
    State.blank_prefix_snapshot(short, name, id, retry, data_len, dst, b, f, next_pos, cr, limit,
      nonempty, one, right_data_shape, length, data_bound, hu, right_reads))

def blank_empty_scanner_prefix(+future: String, +a: State.Scanner, +b: State.Scanner,
  +e: U32, +f: U32, +pos: U32, +next_pos: U32, +cr: Bool,
  +name: String, +id: String, +retry: Maybe<&2, U32>, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(a))), Model.as_bits(State.scanner_source(a))),
  right_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(b))), Model.as_bits(State.scanner_source(b))),
  hl: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(a)), 3n), limit),
  hr: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(b)), 3n), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(3n, limit),
  pl: MNat.le(U32.to_nat(pos), U32.to_nat(State.scanner_length(a))),
  qo: MNat.le(U32.to_nat(next_pos), U32.to_nat(State.scanner_length(b))),
  left_data_shape: Bound.shape(Local.depth(Local.words(0)), Model.as_bits(src)),
  right_data_shape: Bound.shape(Local.depth(Local.words(0)), Model.as_bits(dst)),
  same: {Buffer.observed(U32.to_nat((State.scanner_length(a) - pos : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(a)), pos), pos) ++ future ==
    Buffer.observed(U32.to_nat((State.scanner_length(b) - next_pos : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(b)), next_pos), next_pos) : String}) ->
  prefix_line_relation(future, State.scanner_length(a), State.scanner_length(b),
    State.scanner_body(a, e, pos, cr, Sse.St{name, Bytes.Bytes{0, Tree.reify(U32, src)}, id, retry}),
    State.scanner_body(b, f, next_pos, cr, Sse.St{name, Bytes.Bytes{0, Tree.reify(U32, dst)}, id, retry}), limit):
  State.Scanner{left, len, s, pending} = a
  State.Scanner{right, other, t, next_pending} = b
  blank_empty_prefix(future, name, id, retry, src, dst, left, right, len, other, s, t, e, f,
    pos, next_pos, cr, limit, left_shape, right_shape, left_data_shape, right_data_shape,
    hl, hr, hu, bound, pl, qo, same)

def blank_prefix_cases(+data_len: U32, choice: {data_len == 0 : U32} | MNat.le(1n, U32.to_nat(data_len)),
  +future: String, +text: String, +a: State.Scanner, +b: State.Scanner,
  +e: U32, +f: U32, +pos: U32, +next_pos: U32, +cr: Bool,
  +name: String, +id: String, +retry: Maybe<&2, U32>, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(a))), Model.as_bits(State.scanner_source(a))),
  right_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(b))), Model.as_bits(State.scanner_source(b))),
  hl: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(a)), 3n), limit),
  hr: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(b)), 3n), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(3n, limit),
  pl: MNat.le(U32.to_nat(pos), U32.to_nat(State.scanner_length(a))),
  qo: MNat.le(U32.to_nat(next_pos), U32.to_nat(State.scanner_length(b))),
  +length: {U32.to_nat(data_len) == String.length(text) : Nat},
  left_data_shape: Bound.shape(Local.depth(Local.words(data_len)), Model.as_bits(src)),
  right_data_shape: Bound.shape(Local.depth(Local.words(data_len)), Model.as_bits(dst)),
  data_bound: MNat.lt(Nat.add(U32.to_nat(data_len), 3n), limit),
  left_reads: Model.Reads(text, src, 0), right_reads: Model.Reads(text, dst, 0),
  same: {Buffer.observed(U32.to_nat((State.scanner_length(a) - pos : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(a)), pos), pos) ++ future ==
    Buffer.observed(U32.to_nat((State.scanner_length(b) - next_pos : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(b)), next_pos), next_pos) : String}) ->
  prefix_line_relation(future, State.scanner_length(a), State.scanner_length(b),
    State.scanner_body(a, e, pos, cr, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, src)}, id, retry}),
    State.scanner_body(b, f, next_pos, cr, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, dst)}, id, retry}), limit):
  match choice:
    case Inl{+zero}:
      %Equal.sym(U32, data_len, 0, zero) :
        prefix_line_relation(future, State.scanner_length(a), State.scanner_length(b),
          State.scanner_body(a, e, pos, cr, Sse.St{name, Bytes.Bytes{_, Tree.reify(U32, src)}, id, retry}),
          State.scanner_body(b, f, next_pos, cr, Sse.St{name, Bytes.Bytes{_, Tree.reify(U32, dst)}, id, retry}), limit)
      blank_empty_scanner_prefix(future, a, b, e, f, pos, next_pos, cr, name, id, retry, src, dst, limit,
        left_shape, right_shape, hl, hr, hu, bound, pl, qo,
        (%zero : Bound.shape(Local.depth(Local.words(_)), Model.as_bits(src)); left_data_shape),
        (%zero : Bound.shape(Local.depth(Local.words(_)), Model.as_bits(dst)); right_data_shape), same)
    case Inr{+one}:
      blank_nonempty_prefix(future, a, b, e, f, pos, next_pos, cr, name, id, retry, data_len, src, dst, limit,
        left_shape, right_shape, hl, hr, hu, bound, pl, qo,
        Lemmas.u32_nonzero(data_len, MNat.lt_of_succ_le(0n, U32.to_nat(data_len), one)), one,
        left_data_shape, right_data_shape, data_bound, same,
        State.common_trimmed_prefix(text, data_len, src, dst, length, one, left_reads, right_reads))

def blank_body_prefix(+future: String, +a: State.Scanner, +b: State.Scanner,
  +e: U32, +f: U32, +pos: U32, +next_pos: U32, +cr: Bool,
  +text: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  -st: Sse.St, -next: Sse.St, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(a))), Model.as_bits(State.scanner_source(a))),
  right_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(b))), Model.as_bits(State.scanner_source(b))),
  hl: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(a)), 3n), limit),
  hr: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(b)), 3n), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(3n, limit),
  pl: MNat.le(U32.to_nat(pos), U32.to_nat(State.scanner_length(a))),
  qo: MNat.le(U32.to_nat(next_pos), U32.to_nat(State.scanner_length(b))),
  same: {Buffer.observed(U32.to_nat((State.scanner_length(a) - pos : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(a)), pos), pos) ++ future ==
    Buffer.observed(U32.to_nat((State.scanner_length(b) - next_pos : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(b)), next_pos), next_pos) : String},
  left_state: Field.state_snapshot(name, text, id, retry, st, limit),
  right_state: Field.state_snapshot(name, text, id, retry, next, limit)) ->
  prefix_line_relation(future, State.scanner_length(a), State.scanner_length(b),
    State.scanner_body(a, e, pos, cr, st), State.scanner_body(b, f, next_pos, cr, next), limit):
  (+data_len, +src, ea, left_data_shape, +length, data_bound, left_reads) = left_state
  (+other_len, +dst, eb, right_data_shape, other_length, other_bound, right_reads) = right_state
  +same_len = Lemmas.u32_to_nat_inj(other_len, data_len,
    Equal.trans(Nat, U32.to_nat(other_len), String.length(text), U32.to_nat(data_len), other_length,
      Equal.sym(Nat, U32.to_nat(data_len), String.length(text), length)))
  prefix_line_transport(future, State.scanner_length(a), State.scanner_length(b),
    State.scanner_body(a, e, pos, cr, st), State.scanner_body(b, f, next_pos, cr, next),
    State.scanner_body(a, e, pos, cr, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, src)}, id, retry}),
    State.scanner_body(b, f, next_pos, cr, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, dst)}, id, retry}), limit,
    Equal.cong(Sse.St, Sse.Line, state => State.scanner_body(a, e, pos, cr, state),
      st, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, src)}, id, retry}, ea),
    Equal.cong(Sse.St, Sse.Line, state => State.scanner_body(b, f, next_pos, cr, state),
      next, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, dst)}, id, retry},
      Equal.trans(Sse.St, next, Sse.St{name, Bytes.Bytes{other_len, Tree.reify(U32, dst)}, id, retry},
        Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, dst)}, id, retry}, eb,
        Equal.cong(U32, Sse.St, size => Sse.St{name, Bytes.Bytes{size, Tree.reify(U32, dst)}, id, retry},
          other_len, data_len, same_len))),
    blank_prefix_cases(data_len, State.data_length_case(text, data_len, length),
      future, text, a, b, e, f, pos, next_pos, cr, name, id, retry, src, dst, limit,
      left_shape, right_shape, hl, hr, hu, bound, pl, qo, length, left_data_shape,
      (%same_len : Bound.shape(Local.depth(Local.words(_)), Model.as_bits(dst)); right_data_shape),
      data_bound, left_reads, right_reads, same))

def head_lf_scan(+len: U32, +src: Tree.Tree<U32>, +s: U32,
  +before: MNat.lt(U32.to_nat(s), U32.to_nat(len)), lf: {Model.peek(src, s) == 10 : U32}) ->
  {Refinement.eol_index(U32.to_nat((len - s : U32)), src, s) == s : U32}:
  Equal.cong(Array<U32> & U32, U32, Buffer.index,
    Sse.eol(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s), (Tree.reify(U32, src), s),
    scanner_lf(U32.to_nat((len - s : U32)), src, s,
      (%Equal.sym(Nat, U32.to_nat((len - s : U32)), Nat.sub(U32.to_nat(len), U32.to_nat(s)),
        Lemmas.u32_sub_nat(len, s, MNat.le_of_lt(U32.to_nat(s), U32.to_nat(len), before))) : MNat.lt(0n, _)
       MNat.sub_pos_of_lt(U32.to_nat(s), U32.to_nat(len), before)), lf))

def line_lf_blank_prefix(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  +cr: Bool, -st: Sse.St, -next: Sse.St, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +sl: MNat.lt(U32.to_nat(s), U32.to_nat(len)), +to: MNat.lt(U32.to_nat(t), U32.to_nat(other)),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  +left_lf: {Model.peek(a, s) == 10 : U32}, +right_lf: {Model.peek(b, t) == 10 : U32},
  suffix: {Buffer.observed(U32.to_nat((len - (s + 1 : U32) : U32)), Bytes.peek(Tree.reify(U32, a), (s + 1 : U32)), (s + 1 : U32)) ++ future ==
    Buffer.observed(U32.to_nat((other - (t + 1 : U32) : U32)), Bytes.peek(Tree.reify(U32, b), (t + 1 : U32)), (t + 1 : U32)) : String}) ->
  prefix_line_relation(future, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  +left_bound = MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl)
  +right_bound = MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit, MNat.le_add_right(U32.to_nat(other), 3n), hr)
  prefix_line_transport(future, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next),
    State.scanner_body(State.Scanner{a, len, s, cr}, s, (s + 1 : U32), False{}, st),
    State.scanner_body(State.Scanner{b, other, t, cr}, t, (t + 1 : U32), False{}, next), limit,
    State.scanner_lf_blank(State.Scanner{a, len, s, cr}, s, st,
      head_lf_scan(len, a, s, sl, left_lf), sl, left_lf, Drain.endpoint_is_eq(s, s, {==})),
    State.scanner_lf_blank(State.Scanner{b, other, t, cr}, t, next,
      head_lf_scan(other, b, t, to, right_lf), to, right_lf, Drain.endpoint_is_eq(t, t, {==})),
    blank_body_prefix(future, State.Scanner{a, len, s, cr}, State.Scanner{b, other, t, cr},
      s, t, (s + 1 : U32), (t + 1 : U32), False{}, old, name, id, retry, st, next, limit,
      left_shape, right_shape, hl, hr, hu,
      MNat.lt_of_le_of_lt(3n, Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_left(3n, U32.to_nat(len)), hl),
      Pair.snd(MNat.le(U32.to_nat(s), U32.to_nat((s + 1 : U32))), MNat.le(U32.to_nat((s + 1 : U32)), U32.to_nat(len)),
        Drain.cursor_step(s, len, limit, sl, left_bound, hu)),
      Pair.snd(MNat.le(U32.to_nat(t), U32.to_nat((t + 1 : U32))), MNat.le(U32.to_nat((t + 1 : U32)), U32.to_nat(other)),
        Drain.cursor_step(t, other, limit, to, right_bound, hu)),
      suffix, left_state, right_state))

def prefix_observed_take(f: Nat, +g: Nat, +h: Nat, r: Array<U32> & U32, s: Array<U32> & U32,
  +i: U32, +j: U32, +future: String,
  +same: {Buffer.observed(Nat.add(f, g), r, i) ++ future ==
    Buffer.observed(Nat.add(f, Nat.add(g, h)), s, j) : String}) ->
  {Buffer.observed(f, r, i) == Buffer.observed(f, s, j) : String}:
  match f:
    case 0n: {==}
    case 1n+ +p:
      (a, +c) = r
      (b, +d) = s
      -left = Buffer.observed(1n+Nat.add(p, g), (a, c), i) ++ future
      -right = Buffer.observed(1n+Nat.add(p, Nat.add(g, h)), (b, d), j)
      %Equal.sym(U32, c, d, Equal.cong(String, U32, Buffer.observed.head, left, right, same)) :
        {SCon{Chr{_}, Buffer.observed(p, Bytes.peek(a, (i + 1 : U32)), (i + 1 : U32))} == Buffer.observed(1n+p, (b, d), j) : String}
      Equal.cong(String, String, t => SCon{Chr{d}, t},
        Buffer.observed(p, Bytes.peek(a, (i + 1 : U32)), (i + 1 : U32)),
        Buffer.observed(p, Bytes.peek(b, (j + 1 : U32)), (j + 1 : U32)),
        prefix_observed_take(p, g, h, Bytes.peek(a, (i + 1 : U32)), Bytes.peek(b, (j + 1 : U32)),
          (i + 1 : U32), (j + 1 : U32), future,
          Equal.cong(String, String, Buffer.observed.tail, left, right, same)))

def prefix_observed_drop(f: Nat, +g: Nat, +h: Nat, r: Array<U32> & U32, s: Array<U32> & U32,
  +i: U32, +j: U32, +future: String,
  same: {Buffer.observed(Nat.add(f, g), r, i) ++ future ==
    Buffer.observed(Nat.add(f, Nat.add(g, h)), s, j) : String}) ->
  {Reader.advanced_observation(g, Scan.advance(f, r, i)) ++ future ==
    Reader.advanced_observation(Nat.add(g, h), Scan.advance(f, s, j)) : String}:
  match f:
    case 0n: same
    case 1n+p:
      (a, c) = r
      (b, d) = s
      prefix_observed_drop(p, g, h, Bytes.peek(a, (i + 1 : U32)), Bytes.peek(b, (j + 1 : U32)),
        (i + 1 : U32), (j + 1 : U32), future,
        Equal.cong(String, String, Buffer.observed.tail,
          Buffer.observed(1n+Nat.add(p, g), (a, c), i) ++ future,
          Buffer.observed(1n+Nat.add(p, Nat.add(g, h)), (b, d), j), same))

def prefix_suffix_at(+f: Nat, +g: Nat, +h: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +i: U32, +j: U32, +u: U32, +v: U32, +future: String, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  ha: MNat.lt(Nat.add(f, U32.to_nat(i)), limit), hb: MNat.lt(Nat.add(f, U32.to_nat(j)), limit),
  ea: {Nat.add(f, U32.to_nat(i)) == U32.to_nat(u) : Nat}, eb: {Nat.add(f, U32.to_nat(j)) == U32.to_nat(v) : Nat},
  same: {Buffer.observed(Nat.add(f, g), Bytes.peek(Tree.reify(U32, a), i), i) ++ future ==
    Buffer.observed(Nat.add(f, Nat.add(g, h)), Bytes.peek(Tree.reify(U32, b), j), j) : String}) ->
  {Buffer.observed(g, Bytes.peek(Tree.reify(U32, a), u), u) ++ future ==
    Buffer.observed(Nat.add(g, h), Bytes.peek(Tree.reify(U32, b), v), v) : String}:
  Equal.trans(String, Buffer.observed(g, Bytes.peek(Tree.reify(U32, a), u), u) ++ future,
    Reader.advanced_observation(g, Scan.advance(f, Bytes.peek(Tree.reify(U32, a), i), i)) ++ future,
    Buffer.observed(Nat.add(g, h), Bytes.peek(Tree.reify(U32, b), v), v),
    Equal.sym(String, Reader.advanced_observation(g, Scan.advance(f, Bytes.peek(Tree.reify(U32, a), i), i)) ++ future,
      Buffer.observed(g, Bytes.peek(Tree.reify(U32, a), u), u) ++ future,
      Equal.cong((Array<U32> & U32) & U32, String, advanced => Reader.advanced_observation(g, advanced) ++ future,
        Scan.advance(f, Bytes.peek(Tree.reify(U32, a), i), i), (Bytes.peek(Tree.reify(U32, a), u), u),
        Reader.advance_to(f, a, i, u, limit, hu, ha, ea))),
    Equal.trans(String,
      Reader.advanced_observation(g, Scan.advance(f, Bytes.peek(Tree.reify(U32, a), i), i)) ++ future,
      Reader.advanced_observation(Nat.add(g, h), Scan.advance(f, Bytes.peek(Tree.reify(U32, b), j), j)),
      Buffer.observed(Nat.add(g, h), Bytes.peek(Tree.reify(U32, b), v), v),
      prefix_observed_drop(f, g, h, Bytes.peek(Tree.reify(U32, a), i), Bytes.peek(Tree.reify(U32, b), j), i, j, future, same),
      Equal.cong((Array<U32> & U32) & U32, String, Reader.advanced_observation(Nat.add(g, h)),
        Scan.advance(f, Bytes.peek(Tree.reify(U32, b), j), j), (Bytes.peek(Tree.reify(U32, b), v), v),
        Reader.advance_to(f, b, j, v, limit, hu, hb, eb))))

def span_bound(+width: Nat, +end: Nat, +limit: Nat,
  eq: {width == end : Nat}, after: MNat.lt(end, limit)) ->
  MNat.lt(width, limit):
  %Equal.sym(Nat, width, end, eq) : MNat.lt(_, limit)
  after

def cursor_span(+s: U32, +e: U32, +limit: Nat,
  before: MNat.le(U32.to_nat(s), U32.to_nat(e)), after: MNat.lt(U32.to_nat(e), limit)) ->
  {Nat.add(U32.to_nat((e - s : U32)), U32.to_nat(s)) == U32.to_nat(e) : Nat} &
    MNat.lt(Nat.add(U32.to_nat((e - s : U32)), U32.to_nat(s)), limit):
  +width = Next.width_sum(s, e, U32.to_nat((e - s : U32)), before, {==})
  (width, span_bound(Nat.add(U32.to_nat((e - s : U32)), U32.to_nat(s)), U32.to_nat(e), limit, width, after))

def suffix_span(+e: U32, +len: U32, +limit: Nat,
  after: MNat.le(U32.to_nat(e), U32.to_nat(len)), hl: MNat.lt(U32.to_nat(len), limit)) ->
  {Nat.add(U32.to_nat((len - e : U32)), U32.to_nat(e)) == U32.to_nat(len) : Nat} &
    MNat.lt(Nat.add(U32.to_nat((len - e : U32)), U32.to_nat(e)), limit):
  +width = Next.width_sum(e, len, U32.to_nat((len - e : U32)), after, {==})
  (width, span_bound(Nat.add(U32.to_nat((len - e : U32)), U32.to_nat(e)), U32.to_nat(len), limit, width, hl))


def body_prefix(+future: String, +body: String, +suffix: String, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +e: U32, +f: U32, +len: U32, +other: U32, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  left_span: {Nat.add(String.length(body), U32.to_nat(s)) == U32.to_nat(e) : Nat} &
    MNat.lt(Nat.add(String.length(body), U32.to_nat(s)), limit),
  right_span: {Nat.add(String.length(body), U32.to_nat(t)) == U32.to_nat(f) : Nat} &
    MNat.lt(Nat.add(String.length(body), U32.to_nat(t)), limit),
  same: {Buffer.observed(Nat.add(String.length(body), String.length(suffix)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(Nat.add(String.length(body), Nat.add(String.length(suffix), String.length(future))),
      Bytes.peek(Tree.reify(U32, b), t), t) : String}) ->
  {Buffer.observed(String.length(body), Bytes.peek(Tree.reify(U32, a), s), s) ==
    Buffer.observed(String.length(body), Bytes.peek(Tree.reify(U32, b), t), t) : String}:
  (left_eq, left_bound) = left_span
  (right_eq, right_bound) = right_span
  prefix_observed_take(String.length(body), String.length(suffix), String.length(future),
    Bytes.peek(Tree.reify(U32, a), s), Bytes.peek(Tree.reify(U32, b), t), s, t, future, same)

def future_suffix(+future: String, +body: String, +suffix: String, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +e: U32, +f: U32, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  left_span: {Nat.add(String.length(body), U32.to_nat(s)) == U32.to_nat(e) : Nat} &
    MNat.lt(Nat.add(String.length(body), U32.to_nat(s)), limit),
  right_span: {Nat.add(String.length(body), U32.to_nat(t)) == U32.to_nat(f) : Nat} &
    MNat.lt(Nat.add(String.length(body), U32.to_nat(t)), limit),
  same: {Buffer.observed(Nat.add(String.length(body), String.length(suffix)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(Nat.add(String.length(body), Nat.add(String.length(suffix), String.length(future))),
      Bytes.peek(Tree.reify(U32, b), t), t) : String}) ->
  {Buffer.observed(String.length(suffix), Bytes.peek(Tree.reify(U32, a), e), e) ++ future ==
    Buffer.observed(Nat.add(String.length(suffix), String.length(future)), Bytes.peek(Tree.reify(U32, b), f), f) : String}:
  (left_eq, left_bound) = left_span
  (right_eq, right_bound) = right_span
  prefix_suffix_at(String.length(body), String.length(suffix), String.length(future), a, b, s, t, e, f, future, limit,
    hu, left_bound, right_bound, left_eq, right_eq, same)

def prefix_width(+n: Nat, +m: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +future: String,
  same: {Buffer.observed(n, Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(m, Bytes.peek(Tree.reify(U32, b), t), t) : String}) ->
  {Nat.add(n, String.length(future)) == m : Nat}:
  +left = Buffer.observed(n, Bytes.peek(Tree.reify(U32, a), s), s)
  +right = Buffer.observed(m, Bytes.peek(Tree.reify(U32, b), t), t)
  Equal.trans(Nat, Nat.add(n, String.length(future)), String.length(left ++ future), m,
    Equal.sym(Nat, String.length(left ++ future), Nat.add(n, String.length(future)),
      Equal.trans(Nat, String.length(left ++ future),
        Nat.add(String.length(left), String.length(future)), Nat.add(n, String.length(future)),
        Model.length_append(left, future),
        Equal.cong(Nat, Nat, x => Nat.add(x, String.length(future)),
          String.length(left), n, Reader.observed_length(n, Bytes.peek(Tree.reify(U32, a), s), s)))),
    Equal.trans(Nat, String.length(left ++ future), String.length(right), m,
      Equal.cong(String, Nat, String.length, left ++ future, right, same),
      Reader.observed_length(m, Bytes.peek(Tree.reify(U32, b), t), t)))

def prefix_fuels(+p: Nat, +q: Nat, +n: Nat, +m: Nat, -a: Array<U32> & U32, -b: Array<U32> & U32,
  +s: U32, +t: U32, +future: String, left: {Nat.add(p, q) == n : Nat},
  right: {Nat.add(p, Nat.add(q, String.length(future))) == m : Nat},
  same: {Buffer.observed(n, a, s) ++ future == Buffer.observed(m, b, t) : String}) ->
  {Buffer.observed(Nat.add(p, q), a, s) ++ future ==
    Buffer.observed(Nat.add(p, Nat.add(q, String.length(future))), b, t) : String}:
  %Equal.sym(Nat, Nat.add(p, q), n, left) :
    {Buffer.observed(_, a, s) ++ future == Buffer.observed(Nat.add(p, Nat.add(q, String.length(future))), b, t) : String}
  %Equal.sym(Nat, Nat.add(p, Nat.add(q, String.length(future))), m, right) :
    {Buffer.observed(n, a, s) ++ future == Buffer.observed(_, b, t) : String}
  same

def prefix_split_width(+p: Nat, +q: Nat, +n: Nat, +m: Nat, +extra: Nat,
  left: {Nat.add(p, q) == n : Nat}, right: {Nat.add(n, extra) == m : Nat}) ->
  {Nat.add(p, Nat.add(q, extra)) == m : Nat}:
  Equal.trans(Nat, Nat.add(p, Nat.add(q, extra)), Nat.add(Nat.add(p, q), extra), m,
    Equal.sym(Nat, Nat.add(Nat.add(p, q), extra), Nat.add(p, Nat.add(q, extra)), MNat.add_assoc(p, q, extra)),
    Equal.trans(Nat, Nat.add(Nat.add(p, q), extra), Nat.add(n, extra), m,
      Equal.cong(Nat, Nat, x => Nat.add(x, extra), Nat.add(p, q), n, left), right))

def prefix_body_at(+future: String, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +e: U32, +f: U32, +len: U32, +other: U32, +delta: Nat,
  +se: MNat.le(U32.to_nat(s), U32.to_nat(e)), +tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  +el: MNat.le(U32.to_nat(e), U32.to_nat(len)),
  starts: Offset.offset(delta, s, t), ends: Offset.offset(delta, e, f),
  +same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String}) ->
  {Buffer.observed(U32.to_nat((e - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ==
    Buffer.observed(U32.to_nat((f - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String}:
  +p = U32.to_nat((e - s : U32))
  +q = U32.to_nat((len - e : U32))
  +n = U32.to_nat((len - s : U32))
  +m = U32.to_nat((other - t : U32))
  Refinement.observed_other_length(p, U32.to_nat((f - t : U32)),
    Bytes.peek(Tree.reify(U32, a), s), Bytes.peek(Tree.reify(U32, b), t), s, t,
    Equal.cong(U32, Nat, U32.to_nat, (e - s : U32), (f - t : U32), Field.relocated_width(delta, s, t, e, f, se, tf, starts, ends)),
    prefix_observed_take(p, q, String.length(future), Bytes.peek(Tree.reify(U32, a), s), Bytes.peek(Tree.reify(U32, b), t),
      s, t, future,
      prefix_fuels(p, q, n, m, Bytes.peek(Tree.reify(U32, a), s), Bytes.peek(Tree.reify(U32, b), t), s, t, future,
        Refinement.split_span(s, e, len, se, el),
        prefix_split_width(p, q, n, m, String.length(future), Refinement.split_span(s, e, len, se, el),
          prefix_width(n, m, a, b, s, t, future, same)), same)))

def prefix_suffix_width(+p: Nat, +q: Nat, +r: Nat, +n: Nat, +m: Nat, +extra: Nat,
  left: {Nat.add(p, q) == n : Nat}, right: {Nat.add(p, r) == m : Nat},
  total: {Nat.add(n, extra) == m : Nat}) ->
  {Nat.add(q, extra) == r : Nat}:
  MNat.add_left_cancel(p, Nat.add(q, extra), r,
    Equal.trans(Nat, Nat.add(p, Nat.add(q, extra)), m, Nat.add(p, r),
      prefix_split_width(p, q, n, m, extra, left, total),
      Equal.sym(Nat, Nat.add(p, r), m, right)))

def prefix_suffix_cursor(+future: String, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +e: U32, +f: U32, +len: U32, +other: U32, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +se: MNat.le(U32.to_nat(s), U32.to_nat(e)), +tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  +el: MNat.le(U32.to_nat(e), U32.to_nat(len)), +fo: MNat.le(U32.to_nat(f), U32.to_nat(other)),
  hl: MNat.lt(U32.to_nat(len), limit), hr: MNat.lt(U32.to_nat(other), limit),
  +starts: Offset.offset(delta, s, t), +ends: Offset.offset(delta, e, f),
  +same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String}) ->
  {Buffer.observed(U32.to_nat((len - e : U32)), Bytes.peek(Tree.reify(U32, a), e), e) ++ future ==
    Buffer.observed(U32.to_nat((other - f : U32)), Bytes.peek(Tree.reify(U32, b), f), f) : String}:
  +p = U32.to_nat((e - s : U32))
  +q = U32.to_nat((len - e : U32))
  +r = U32.to_nat((other - f : U32))
  +n = U32.to_nat((len - s : U32))
  +m = U32.to_nat((other - t : U32))
  +width = Equal.cong(U32, Nat, U32.to_nat, (e - s : U32), (f - t : U32),
    Field.relocated_width(delta, s, t, e, f, se, tf, starts, ends))
  +left = Refinement.split_span(s, e, len, se, el)
  +right = Equal.trans(Nat, Nat.add(p, r), Nat.add(U32.to_nat((f - t : U32)), r), m,
    Equal.cong(Nat, Nat, x => Nat.add(x, r), p, U32.to_nat((f - t : U32)), width),
    Refinement.split_span(t, f, other, tf, fo))
  +total = prefix_width(n, m, a, b, s, t, future, same)
  +ea = Field.span_end(s, e, se)
  +eb = Equal.trans(Nat, Nat.add(p, U32.to_nat(t)),
    Nat.add(U32.to_nat((f - t : U32)), U32.to_nat(t)), U32.to_nat(f),
    Equal.cong(Nat, Nat, x => Nat.add(x, U32.to_nat(t)), p, U32.to_nat((f - t : U32)), width),
    Field.span_end(t, f, tf))
  Equal.trans(String, Buffer.observed(q, Bytes.peek(Tree.reify(U32, a), e), e) ++ future,
    Buffer.observed(Nat.add(q, String.length(future)), Bytes.peek(Tree.reify(U32, b), f), f),
    Buffer.observed(r, Bytes.peek(Tree.reify(U32, b), f), f),
    prefix_suffix_at(p, q, String.length(future), a, b, s, t, e, f, future, limit, hu,
      Refinement.endpoint_bound(p, s, e, len, limit, ea, el, hl),
      Refinement.endpoint_bound(p, t, f, other, limit, eb, fo, hr), ea, eb,
      prefix_fuels(p, q, n, m, Bytes.peek(Tree.reify(U32, a), s), Bytes.peek(Tree.reify(U32, b), t), s, t, future,
        left, prefix_split_width(p, q, n, m, String.length(future), left, total), same)),
    Equal.cong(Nat, String, x => Buffer.observed(x, Bytes.peek(Tree.reify(U32, b), f), f),
      Nat.add(q, String.length(future)), r, prefix_suffix_width(p, q, r, n, m, String.length(future), left, right, total)))

def prefix_increment(+delta: Nat, +e: U32, +f: U32, +len: U32, +other: U32, +limit: Nat,
  el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  hl: MNat.lt(U32.to_nat(len), limit), hr: MNat.lt(U32.to_nat(other), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, e, f)) ->
  Offset.offset(delta, (e + 1 : U32), (f + 1 : U32)):
  Offset.increment(delta, e, f, limit,
    MNat.lt_of_le_of_lt(1n+U32.to_nat(e), U32.to_nat(len), limit,
      MNat.succ_le_of_lt(U32.to_nat(e), U32.to_nat(len), el), hl),
    MNat.lt_of_le_of_lt(1n+U32.to_nat(f), U32.to_nat(other), limit,
      MNat.succ_le_of_lt(U32.to_nat(f), U32.to_nat(other), fo), hr), hu, ends)

def line_lf_field_inputs(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +se: MNat.le(U32.to_nat(s), U32.to_nat(e)), +tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), +fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  +starts: Offset.offset(delta, s, t), +ends: Offset.offset(delta, e, f),
  hn: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((e - s : U32))), 1n), 3n), limit),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  left_clean: Scan.clean_prefix(U32.to_nat((e - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s),
  right_clean: Scan.clean_prefix(U32.to_nat((f - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t),
  left_lf: {Model.peek(a, e) == 10 : U32}, right_lf: {Model.peek(b, f) == 10 : U32},
  left_nonblank: {U32.is_eq(s, e) == False{} : Bool}, right_nonblank: {U32.is_eq(t, f) == False{} : Bool},
  +same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String}) ->
  prefix_line_relation(future, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  +left_bound = MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl)
  +right_bound = MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit, MNat.le_add_right(U32.to_nat(other), 3n), hr)
  +ep = Pair.fst(MNat.le(U32.to_nat(e), U32.to_nat((e + 1 : U32))), MNat.le(U32.to_nat((e + 1 : U32)), U32.to_nat(len)),
    Drain.cursor_step(e, len, limit, el, left_bound, hu))
  +pl = Pair.snd(MNat.le(U32.to_nat(e), U32.to_nat((e + 1 : U32))), MNat.le(U32.to_nat((e + 1 : U32)), U32.to_nat(len)),
    Drain.cursor_step(e, len, limit, el, left_bound, hu))
  +fq = Pair.fst(MNat.le(U32.to_nat(f), U32.to_nat((f + 1 : U32))), MNat.le(U32.to_nat((f + 1 : U32)), U32.to_nat(other)),
    Drain.cursor_step(f, other, limit, fo, right_bound, hu))
  +qo = Pair.snd(MNat.le(U32.to_nat(f), U32.to_nat((f + 1 : U32))), MNat.le(U32.to_nat((f + 1 : U32)), U32.to_nat(other)),
    Drain.cursor_step(f, other, limit, fo, right_bound, hu))
  line_lf_prefix_refines(future, old, name, id, retry, a, b, len, other, s, t, e, f, cr, st, next, delta, limit,
    left_shape, right_shape, hl, hr, hu, se, tf, el, fo, starts, ends, hn, left_state, right_state,
    left_clean, right_clean, left_lf, right_lf, left_nonblank, right_nonblank,
    prefix_body_at(future, a, b, s, t, e, f, len, other, delta, se, tf,
      MNat.le_of_lt(U32.to_nat(e), U32.to_nat(len), el), starts, ends, same),
    prefix_suffix_cursor(future, a, b, s, t, (e + 1 : U32), (f + 1 : U32), len, other, delta, limit, hu,
      MNat.le_trans(U32.to_nat(s), U32.to_nat(e), U32.to_nat((e + 1 : U32)), se, ep),
      MNat.le_trans(U32.to_nat(t), U32.to_nat(f), U32.to_nat((f + 1 : U32)), tf, fq),
      pl, qo, left_bound, right_bound, starts,
      prefix_increment(delta, e, f, len, other, limit, el, fo, left_bound, right_bound, hu, ends), same))

def blank_prefix_relocated(+future: String, +a: State.Scanner, +b: State.Scanner,
  +e: U32, +f: U32, +pos: U32, +next_pos: U32, +cr: Bool,
  +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(a))), Model.as_bits(State.scanner_source(a))),
  right_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(b))), Model.as_bits(State.scanner_source(b))),
  +hl: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(a)), 3n), limit),
  +hr: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(b)), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  sp: MNat.le(U32.to_nat(State.scanner_start(a)), U32.to_nat(pos)),
  tq: MNat.le(U32.to_nat(State.scanner_start(b)), U32.to_nat(next_pos)),
  +pl: MNat.le(U32.to_nat(pos), U32.to_nat(State.scanner_length(a))),
  +qo: MNat.le(U32.to_nat(next_pos), U32.to_nat(State.scanner_length(b))),
  starts: Offset.offset(delta, State.scanner_start(a), State.scanner_start(b)),
  positions: Offset.offset(delta, pos, next_pos),
  same: {Buffer.observed(U32.to_nat((State.scanner_length(a) - State.scanner_start(a) : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(a)), State.scanner_start(a)), State.scanner_start(a)) ++ future ==
    Buffer.observed(U32.to_nat((State.scanner_length(b) - State.scanner_start(b) : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(b)), State.scanner_start(b)), State.scanner_start(b)) : String},
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit)) ->
  prefix_line_relation(future, State.scanner_length(a), State.scanner_length(b),
    State.scanner_body(a, e, pos, cr, st), State.scanner_body(b, f, next_pos, cr, next), limit):
  match a b:
    case State.Scanner{+src, +len, +s, +pending} State.Scanner{+dst, +other, +t, +other_pending}:
      blank_body_prefix(future, State.Scanner{src, len, s, pending}, State.Scanner{dst, other, t, other_pending},
        e, f, pos, next_pos, cr, old, name, id, retry, st, next, limit,
        left_shape, right_shape, hl, hr, hu,
        MNat.lt_of_le_of_lt(3n, Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_left(3n, U32.to_nat(len)), hl), pl, qo,
        prefix_suffix_cursor(future, src, dst, s, t, pos, next_pos, len, other, delta, limit, hu, sp, tq, pl, qo,
          MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl),
          MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit, MNat.le_add_right(U32.to_nat(other), 3n), hr),
          starts, positions, same), left_state, right_state)

def blank_prefix_add(+future: String, +a: State.Scanner, +b: State.Scanner,
  +e: U32, +f: U32, +step: U32, +cr: Bool,
  +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(a))), Model.as_bits(State.scanner_source(a))),
  right_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(b))), Model.as_bits(State.scanner_source(b))),
  +hl: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(a)), 3n), limit),
  +hr: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(b)), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  se: MNat.le(U32.to_nat(State.scanner_start(a)), U32.to_nat(e)),
  tf: MNat.le(U32.to_nat(State.scanner_start(b)), U32.to_nat(f)),
  +left_after: MNat.le(Nat.add(U32.to_nat(e), U32.to_nat(step)), U32.to_nat(State.scanner_length(a))),
  +right_after: MNat.le(Nat.add(U32.to_nat(f), U32.to_nat(step)), U32.to_nat(State.scanner_length(b))),
  starts: Offset.offset(delta, State.scanner_start(a), State.scanner_start(b)),
  scanned: Offset.offset(delta, e, f),
  same: {Buffer.observed(U32.to_nat((State.scanner_length(a) - State.scanner_start(a) : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(a)), State.scanner_start(a)), State.scanner_start(a)) ++ future ==
    Buffer.observed(U32.to_nat((State.scanner_length(b) - State.scanner_start(b) : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(b)), State.scanner_start(b)), State.scanner_start(b)) : String},
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  left_step: {State.scanner_line(a, st) == State.scanner_body(a, e, (e + step : U32), cr, st) : Sse.Line},
  right_step: {State.scanner_line(b, next) == State.scanner_body(b, f, (f + step : U32), cr, next) : Sse.Line}) ->
  prefix_line_relation(future, State.scanner_length(a), State.scanner_length(b),
    State.scanner_line(a, st), State.scanner_line(b, next), limit):
  +len = State.scanner_length(a)
  +other = State.scanner_length(b)
  +hl0 = MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl)
  +hr0 = MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit, MNat.le_add_right(U32.to_nat(other), 3n), hr)
  ep = Pair.fst(MNat.le(U32.to_nat(e), U32.to_nat((e + step : U32))), MNat.le(U32.to_nat((e + step : U32)), U32.to_nat(len)),
    State.cursor_add(e, step, len, limit, left_after, hl0, hu))
  pl = Pair.snd(MNat.le(U32.to_nat(e), U32.to_nat((e + step : U32))), MNat.le(U32.to_nat((e + step : U32)), U32.to_nat(len)),
    State.cursor_add(e, step, len, limit, left_after, hl0, hu))
  fq = Pair.fst(MNat.le(U32.to_nat(f), U32.to_nat((f + step : U32))), MNat.le(U32.to_nat((f + step : U32)), U32.to_nat(other)),
    State.cursor_add(f, step, other, limit, right_after, hr0, hu))
  qo = Pair.snd(MNat.le(U32.to_nat(f), U32.to_nat((f + step : U32))), MNat.le(U32.to_nat((f + step : U32)), U32.to_nat(other)),
    State.cursor_add(f, step, other, limit, right_after, hr0, hu))
  prefix_line_transport(future, len, other, State.scanner_line(a, st), State.scanner_line(b, next),
    State.scanner_body(a, e, (e + step : U32), cr, st), State.scanner_body(b, f, (f + step : U32), cr, next), limit,
    left_step, right_step,
    blank_prefix_relocated(future, a, b, e, f, (e + step : U32), (f + step : U32), cr,
      old, name, id, retry, st, next, delta, limit, left_shape, right_shape, hl, hr, hu,
      MNat.le_trans(U32.to_nat(State.scanner_start(a)), U32.to_nat(e), U32.to_nat((e + step : U32)), se, ep),
      MNat.le_trans(U32.to_nat(State.scanner_start(b)), U32.to_nat(f), U32.to_nat((f + step : U32)), tf, fq), pl, qo,
      starts, Field.add_offset(delta, e, f, step, limit,
        MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(e), U32.to_nat(step)), U32.to_nat(len), limit, left_after, hl0),
        MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(f), U32.to_nat(step)), U32.to_nat(other), limit, right_after, hr0),
        hu, scanned), same, left_state, right_state))

def line_crlf_blank_prefix(+future: String, +a: State.Scanner, +b: State.Scanner,
  +e: U32, +f: U32, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(a))), Model.as_bits(State.scanner_source(a))),
  right_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(b))), Model.as_bits(State.scanner_source(b))),
  +hl: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(a)), 3n), limit),
  +hr: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(b)), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  se: MNat.le(U32.to_nat(State.scanner_start(a)), U32.to_nat(e)),
  tf: MNat.le(U32.to_nat(State.scanner_start(b)), U32.to_nat(f)),
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(State.scanner_length(a))),
  +fo: MNat.lt(U32.to_nat(f), U32.to_nat(State.scanner_length(b))),
  starts: Offset.offset(delta, State.scanner_start(a), State.scanner_start(b)),
  scanned: Offset.offset(delta, e, f),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  left_scan: {Refinement.eol_index(U32.to_nat((State.scanner_length(a) - State.scanner_start(a) : U32)),
    State.scanner_source(a), State.scanner_start(a)) == e : U32},
  right_scan: {Refinement.eol_index(U32.to_nat((State.scanner_length(b) - State.scanner_start(b) : U32)),
    State.scanner_source(b), State.scanner_start(b)) == f : U32},
  left_cr: {Model.peek(State.scanner_source(a), e) == 13 : U32},
  right_cr: {Model.peek(State.scanner_source(b), f) == 13 : U32},
  +left_more: {U32.is_lt((e + 1 : U32), State.scanner_length(a)) == True{} : Bool},
  +right_more: {U32.is_lt((f + 1 : U32), State.scanner_length(b)) == True{} : Bool},
  left_lf: {Model.peek(State.scanner_source(a), (e + 1 : U32)) == 10 : U32},
  right_lf: {Model.peek(State.scanner_source(b), (f + 1 : U32)) == 10 : U32},
  left_blank: {U32.is_eq(State.scanner_start(a), e) == True{} : Bool},
  right_blank: {U32.is_eq(State.scanner_start(b), f) == True{} : Bool},
  same: {Buffer.observed(U32.to_nat((State.scanner_length(a) - State.scanner_start(a) : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(a)), State.scanner_start(a)), State.scanner_start(a)) ++ future ==
    Buffer.observed(U32.to_nat((State.scanner_length(b) - State.scanner_start(b) : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(b)), State.scanner_start(b)), State.scanner_start(b)) : String}) ->
  prefix_line_relation(future, State.scanner_length(a), State.scanner_length(b),
    State.scanner_line(a, st), State.scanner_line(b, next), limit):
  blank_prefix_add(future, a, b, e, f, 2, False{}, old, name, id, retry, st, next, delta, limit,
    left_shape, right_shape, hl, hr, hu, se, tf,
    State.crlf_upper(e, State.scanner_length(a), limit, el,
      MNat.lt_of_le_of_lt(U32.to_nat(State.scanner_length(a)), Nat.add(U32.to_nat(State.scanner_length(a)), 3n),
        limit, MNat.le_add_right(U32.to_nat(State.scanner_length(a)), 3n), hl), hu, left_more),
    State.crlf_upper(f, State.scanner_length(b), limit, fo,
      MNat.lt_of_le_of_lt(U32.to_nat(State.scanner_length(b)), Nat.add(U32.to_nat(State.scanner_length(b)), 3n),
        limit, MNat.le_add_right(U32.to_nat(State.scanner_length(b)), 3n), hr), hu, right_more),
    starts, scanned, same, left_state, right_state,
    State.scanner_cr_followed_blank(a, e, st, left_scan, el, left_cr, left_more, left_lf, left_blank),
    State.scanner_cr_followed_blank(b, f, next, right_scan, fo, right_cr, right_more, right_lf, right_blank))

def line_cr_non_lf_blank_prefix(+future: String, +a: State.Scanner, +b: State.Scanner,
  +e: U32, +f: U32, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(a))), Model.as_bits(State.scanner_source(a))),
  right_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(b))), Model.as_bits(State.scanner_source(b))),
  +hl: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(a)), 3n), limit),
  +hr: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(b)), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  se: MNat.le(U32.to_nat(State.scanner_start(a)), U32.to_nat(e)),
  tf: MNat.le(U32.to_nat(State.scanner_start(b)), U32.to_nat(f)),
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(State.scanner_length(a))),
  +fo: MNat.lt(U32.to_nat(f), U32.to_nat(State.scanner_length(b))),
  starts: Offset.offset(delta, State.scanner_start(a), State.scanner_start(b)),
  scanned: Offset.offset(delta, e, f),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  left_scan: {Refinement.eol_index(U32.to_nat((State.scanner_length(a) - State.scanner_start(a) : U32)),
    State.scanner_source(a), State.scanner_start(a)) == e : U32},
  right_scan: {Refinement.eol_index(U32.to_nat((State.scanner_length(b) - State.scanner_start(b) : U32)),
    State.scanner_source(b), State.scanner_start(b)) == f : U32},
  left_cr: {Model.peek(State.scanner_source(a), e) == 13 : U32},
  right_cr: {Model.peek(State.scanner_source(b), f) == 13 : U32},
  left_more: {U32.is_lt((e + 1 : U32), State.scanner_length(a)) == True{} : Bool},
  right_more: {U32.is_lt((f + 1 : U32), State.scanner_length(b)) == True{} : Bool},
  left_not_lf: {U32.is_eq(Model.peek(State.scanner_source(a), (e + 1 : U32)), 10) == False{} : Bool},
  right_not_lf: {U32.is_eq(Model.peek(State.scanner_source(b), (f + 1 : U32)), 10) == False{} : Bool},
  left_blank: {U32.is_eq(State.scanner_start(a), e) == True{} : Bool},
  right_blank: {U32.is_eq(State.scanner_start(b), f) == True{} : Bool},
  same: {Buffer.observed(U32.to_nat((State.scanner_length(a) - State.scanner_start(a) : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(a)), State.scanner_start(a)), State.scanner_start(a)) ++ future ==
    Buffer.observed(U32.to_nat((State.scanner_length(b) - State.scanner_start(b) : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(b)), State.scanner_start(b)), State.scanner_start(b)) : String}) ->
  prefix_line_relation(future, State.scanner_length(a), State.scanner_length(b),
    State.scanner_line(a, st), State.scanner_line(b, next), limit):
  blank_prefix_add(future, a, b, e, f, 1, False{}, old, name, id, retry, st, next, delta, limit,
    left_shape, right_shape, hl, hr, hu, se, tf,
    State.cursor_one_upper(U32.to_nat(e), U32.to_nat(State.scanner_length(a)), el),
    State.cursor_one_upper(U32.to_nat(f), U32.to_nat(State.scanner_length(b)), fo),
    starts, scanned, same, left_state, right_state,
    State.scanner_cr_non_lf_blank(a, e, st, left_scan, el, left_cr, left_more, left_not_lf, left_blank),
    State.scanner_cr_non_lf_blank(b, f, next, right_scan, fo, right_cr, right_more, right_not_lf, right_blank))

def field_prefix_relocated(+future: String, +a: State.Scanner, +b: State.Scanner,
  +e: U32, +f: U32, +pos: U32, +next_pos: U32, +cr: Bool,
  +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(a))), Model.as_bits(State.scanner_source(a))),
  right_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(b))), Model.as_bits(State.scanner_source(b))),
  +hl: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(a)), 3n), limit),
  +hr: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(b)), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +se: MNat.le(U32.to_nat(State.scanner_start(a)), U32.to_nat(e)),
  +tf: MNat.le(U32.to_nat(State.scanner_start(b)), U32.to_nat(f)),
  +el: MNat.le(U32.to_nat(e), U32.to_nat(State.scanner_length(a))),
  fo: MNat.le(U32.to_nat(f), U32.to_nat(State.scanner_length(b))),
  sp: MNat.le(U32.to_nat(State.scanner_start(a)), U32.to_nat(pos)),
  tq: MNat.le(U32.to_nat(State.scanner_start(b)), U32.to_nat(next_pos)),
  +pl: MNat.le(U32.to_nat(pos), U32.to_nat(State.scanner_length(a))),
  +qo: MNat.le(U32.to_nat(next_pos), U32.to_nat(State.scanner_length(b))),
  +starts: Offset.offset(delta, State.scanner_start(a), State.scanner_start(b)),
  +scanned: Offset.offset(delta, e, f), positions: Offset.offset(delta, pos, next_pos),
  hn: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old),
    U32.to_nat((State.scanner_length(a) - State.scanner_start(a) : U32))), 1n), 3n), limit),
  +same: {Buffer.observed(U32.to_nat((State.scanner_length(a) - State.scanner_start(a) : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(a)), State.scanner_start(a)), State.scanner_start(a)) ++ future ==
    Buffer.observed(U32.to_nat((State.scanner_length(b) - State.scanner_start(b) : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(b)), State.scanner_start(b)), State.scanner_start(b)) : String},
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit)) ->
  prefix_line_relation(future, State.scanner_length(a), State.scanner_length(b),
    State.scanner_field(a, e, pos, cr, st), State.scanner_field(b, f, next_pos, cr, next), limit):
  match a b:
    case State.Scanner{+src, +len, +s, +pending} State.Scanner{+dst, +other, +t, +other_pending}:
      field_prefix_refines(future, old, name, id, retry, src, dst, len, other, s, t, e, f,
        pos, next_pos, cr, st, next, delta, limit, left_shape, right_shape, hl, hr, hu, se, tf, el, fo, pl, qo, starts, scanned,
        Refinement.accumulation_bound(String.length(old), U32.to_nat((e - s : U32)),
          U32.to_nat((len - s : U32)), limit, Refinement.prefix_length_le(s, e, len, se, el), hn),
        left_state, right_state,
        prefix_body_at(future, src, dst, s, t, e, f, len, other, delta, se, tf, el, starts, scanned, same),
        prefix_suffix_cursor(future, src, dst, s, t, pos, next_pos, len, other, delta, limit, hu, sp, tq, pl, qo,
          MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl),
          MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit, MNat.le_add_right(U32.to_nat(other), 3n), hr),
          starts, positions, same))

def field_prefix_add(+future: String, +a: State.Scanner, +b: State.Scanner,
  +e: U32, +f: U32, +step: U32, +cr: Bool,
  +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(a))), Model.as_bits(State.scanner_source(a))),
  right_shape: Bound.shape(Local.depth(Local.words(State.scanner_length(b))), Model.as_bits(State.scanner_source(b))),
  +hl: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(a)), 3n), limit),
  +hr: MNat.lt(Nat.add(U32.to_nat(State.scanner_length(b)), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +se: MNat.le(U32.to_nat(State.scanner_start(a)), U32.to_nat(e)),
  +tf: MNat.le(U32.to_nat(State.scanner_start(b)), U32.to_nat(f)),
  el: MNat.le(U32.to_nat(e), U32.to_nat(State.scanner_length(a))),
  fo: MNat.le(U32.to_nat(f), U32.to_nat(State.scanner_length(b))),
  +left_after: MNat.le(Nat.add(U32.to_nat(e), U32.to_nat(step)), U32.to_nat(State.scanner_length(a))),
  +right_after: MNat.le(Nat.add(U32.to_nat(f), U32.to_nat(step)), U32.to_nat(State.scanner_length(b))),
  starts: Offset.offset(delta, State.scanner_start(a), State.scanner_start(b)),
  +scanned: Offset.offset(delta, e, f),
  hn: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old),
    U32.to_nat((State.scanner_length(a) - State.scanner_start(a) : U32))), 1n), 3n), limit),
  same: {Buffer.observed(U32.to_nat((State.scanner_length(a) - State.scanner_start(a) : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(a)), State.scanner_start(a)), State.scanner_start(a)) ++ future ==
    Buffer.observed(U32.to_nat((State.scanner_length(b) - State.scanner_start(b) : U32)),
      Bytes.peek(Tree.reify(U32, State.scanner_source(b)), State.scanner_start(b)), State.scanner_start(b)) : String},
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  left_step: {State.scanner_line(a, st) == State.scanner_field(a, e, (e + step : U32), cr, st) : Sse.Line},
  right_step: {State.scanner_line(b, next) == State.scanner_field(b, f, (f + step : U32), cr, next) : Sse.Line}) ->
  prefix_line_relation(future, State.scanner_length(a), State.scanner_length(b),
    State.scanner_line(a, st), State.scanner_line(b, next), limit):
  +len = State.scanner_length(a)
  +other = State.scanner_length(b)
  +hl0 = MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl)
  +hr0 = MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit, MNat.le_add_right(U32.to_nat(other), 3n), hr)
  ep = Pair.fst(MNat.le(U32.to_nat(e), U32.to_nat((e + step : U32))), MNat.le(U32.to_nat((e + step : U32)), U32.to_nat(len)),
    State.cursor_add(e, step, len, limit, left_after, hl0, hu))
  pl = Pair.snd(MNat.le(U32.to_nat(e), U32.to_nat((e + step : U32))), MNat.le(U32.to_nat((e + step : U32)), U32.to_nat(len)),
    State.cursor_add(e, step, len, limit, left_after, hl0, hu))
  fq = Pair.fst(MNat.le(U32.to_nat(f), U32.to_nat((f + step : U32))), MNat.le(U32.to_nat((f + step : U32)), U32.to_nat(other)),
    State.cursor_add(f, step, other, limit, right_after, hr0, hu))
  qo = Pair.snd(MNat.le(U32.to_nat(f), U32.to_nat((f + step : U32))), MNat.le(U32.to_nat((f + step : U32)), U32.to_nat(other)),
    State.cursor_add(f, step, other, limit, right_after, hr0, hu))
  prefix_line_transport(future, len, other, State.scanner_line(a, st), State.scanner_line(b, next),
    State.scanner_field(a, e, (e + step : U32), cr, st), State.scanner_field(b, f, (f + step : U32), cr, next), limit,
    left_step, right_step,
    field_prefix_relocated(future, a, b, e, f, (e + step : U32), (f + step : U32), cr,
      old, name, id, retry, st, next, delta, limit, left_shape, right_shape, hl, hr, hu, se, tf, el, fo,
      MNat.le_trans(U32.to_nat(State.scanner_start(a)), U32.to_nat(e), U32.to_nat((e + step : U32)), se, ep),
      MNat.le_trans(U32.to_nat(State.scanner_start(b)), U32.to_nat(f), U32.to_nat((f + step : U32)), tf, fq), pl, qo,
      starts, scanned, Field.add_offset(delta, e, f, step, limit,
        MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(e), U32.to_nat(step)), U32.to_nat(len), limit, left_after, hl0),
        MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(f), U32.to_nat(step)), U32.to_nat(other), limit, right_after, hr0),
        hu, scanned), hn, same, left_state, right_state))

def prefix_common(+n: Nat, +m: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +future: String,
  +same: {Buffer.observed(n, Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(m, Bytes.peek(Tree.reify(U32, b), t), t) : String}) ->
  {Buffer.observed(n, Bytes.peek(Tree.reify(U32, a), s), s) ==
    Buffer.observed(n, Bytes.peek(Tree.reify(U32, b), t), t) : String}:
  prefix_observed_take(n, 0n, String.length(future),
    Bytes.peek(Tree.reify(U32, a), s), Bytes.peek(Tree.reify(U32, b), t), s, t, future,
    prefix_fuels(n, 0n, n, m, Bytes.peek(Tree.reify(U32, a), s), Bytes.peek(Tree.reify(U32, b), t), s, t, future,
      MNat.add_zero(n), prefix_width(n, m, a, b, s, t, future, same), same))

def stopped_right(+n: Nat, +s: U32, +t: U32, +e: U32, +f: U32, +delta: Nat,
  starts: Offset.offset(delta, s, t), scanned: Offset.offset(delta, e, f),
  stopped: {U32.to_nat(e) != Nat.add(n, U32.to_nat(s)) : Nat}) ->
  {U32.to_nat(f) != Nat.add(n, U32.to_nat(t)) : Nat}:
  eq => stopped(
    Equal.trans(Nat, U32.to_nat(e), Nat.add(delta, U32.to_nat(f)), Nat.add(n, U32.to_nat(s)), scanned,
      Equal.trans(Nat, Nat.add(delta, U32.to_nat(f)), Nat.add(delta, Nat.add(n, U32.to_nat(t))), Nat.add(n, U32.to_nat(s)),
        Equal.cong(Nat, Nat, x => Nat.add(delta, x), U32.to_nat(f), Nat.add(n, U32.to_nat(t)), eq),
        Equal.trans(Nat, Nat.add(delta, Nat.add(n, U32.to_nat(t))), Nat.add(n, Nat.add(delta, U32.to_nat(t))),
          Nat.add(n, U32.to_nat(s)), MNat.add_left_comm(delta, n, U32.to_nat(t)),
          Equal.cong(Nat, Nat, x => Nat.add(n, x), Nat.add(delta, U32.to_nat(t)), U32.to_nat(s),
            Equal.sym(Nat, U32.to_nat(s), Nat.add(delta, U32.to_nat(t)), starts))))))

def prefix_scan_relocated(+n: Nat, +m: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +future: String, +delta: Nat, +limit: Nat,
  ha: MNat.lt(Nat.add(n, U32.to_nat(s)), limit), +hb: MNat.lt(Nat.add(n, U32.to_nat(t)), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +starts: Offset.offset(delta, s, t),
  +same: {Buffer.observed(n, Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(m, Bytes.peek(Tree.reify(U32, b), t), t) : String},
  stopped: {U32.to_nat(Refinement.eol_index(n, a, s)) != Nat.add(n, U32.to_nat(s)) : Nat}) ->
  Offset.offset(delta, Refinement.eol_index(n, a, s), Refinement.eol_index(m, b, t)):
  +scanned = Offset.scan_observed(n, a, b, delta, s, t, limit, ha, hb, hu, starts,
    prefix_common(n, m, a, b, s, t, future, same))
  %prefix_width(n, m, a, b, s, t, future, same) :
    Offset.offset(delta, Refinement.eol_index(n, a, s), Refinement.eol_index(_, b, t))
  Refinement.offset_right(delta, Refinement.eol_index(n, a, s), Refinement.eol_index(n, b, t),
    Refinement.eol_index(Nat.add(n, String.length(future)), b, t), scanned,
    Equal.sym(U32, Refinement.eol_index(Nat.add(n, String.length(future)), b, t), Refinement.eol_index(n, b, t),
      Equal.cong(Array<U32> & U32, U32, Buffer.index,
        Sse.eol(Nat.add(n, String.length(future)), Bytes.peek(Tree.reify(U32, b), t), t),
        Sse.eol(n, Bytes.peek(Tree.reify(U32, b), t), t),
        scanner_stopped_extend(n, String.length(future), Bytes.peek(Tree.reify(U32, b), t), t, limit, hb, hu,
          stopped_right(n, s, t, Refinement.eol_index(n, a, s), Refinement.eol_index(n, b, t), delta, starts, scanned, stopped)))))

def scan_not_end_nat(+n: Nat, +s: U32, +len: U32, +e: U32,
  span: {Nat.add(n, U32.to_nat(s)) == U32.to_nat(len) : Nat},
  different: {U32.is_eq(e, len) == False{} : Bool}) ->
  {U32.to_nat(e) != Nat.add(n, U32.to_nat(s)) : Nat}:
  eq => MBool.false_ne_true()(
    Equal.trans(Bool, False{}, U32.is_eq(e, len), True{},
      Equal.sym(Bool, U32.is_eq(e, len), False{}, different),
      Drain.endpoint_is_eq(e, len, Lemmas.u32_to_nat_inj(e, len,
        Equal.trans(Nat, U32.to_nat(e), Nat.add(n, U32.to_nat(s)), U32.to_nat(len), eq, span)))))

def prefix_scan_case(+a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +len: U32, +other: U32, +future: String, +delta: Nat, +limit: Nat,
  +sl: MNat.le(U32.to_nat(s), U32.to_nat(len)),
  +hl: MNat.lt(U32.to_nat(len), limit),
  +hb: MNat.lt(Nat.add(U32.to_nat((len - s : U32)), U32.to_nat(t)), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +starts: Offset.offset(delta, s, t),
  +same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String}) ->
  Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) |
    Offset.offset(delta, Refinement.eol_index(U32.to_nat((len - s : U32)), a, s),
      Refinement.eol_index(U32.to_nat((other - t : U32)), b, t)):
  +n = U32.to_nat((len - s : U32))
  +m = U32.to_nat((other - t : U32))
  +e = Refinement.eol_index(n, a, s)
  State.choose(Scan.clean_prefix(n, Bytes.peek(Tree.reify(U32, a), s), s) |
    Offset.offset(delta, e, Refinement.eol_index(m, b, t)), U32.is_eq(e, len),
    yes => Inl{Drain.line_exhausted_clean(a, s, len, limit, sl, hl, hu, State.unsigned_eq(e, len, yes))},
    no => Inr{prefix_scan_relocated(n, m, a, b, s, t, future, delta, limit,
      Refinement.endpoint_bound(n, s, len, len, limit, Field.span_end(s, len, sl), MNat.le_refl(U32.to_nat(len)), hl),
      hb, hu, starts, same, scan_not_end_nat(n, s, len, e, Field.span_end(s, len, sl), no))})

def prefix_length_le(+n: Nat, +m: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +future: String,
  same: {Buffer.observed(n, Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(m, Bytes.peek(Tree.reify(U32, b), t), t) : String}) ->
  MNat.le(n, m):
  %prefix_width(n, m, a, b, s, t, future, same) : MNat.le(n, _)
  MNat.le_add_right(n, String.length(future))

def prefix_scan_ready(+a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +len: U32, +other: U32, +future: String, +delta: Nat, +limit: Nat,
  +sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), +to: MNat.le(U32.to_nat(t), U32.to_nat(other)),
  hl: MNat.lt(U32.to_nat(len), limit), hr: MNat.lt(U32.to_nat(other), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)), starts: Offset.offset(delta, s, t),
  +same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String}) ->
  Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) |
    Offset.offset(delta, Refinement.eol_index(U32.to_nat((len - s : U32)), a, s),
      Refinement.eol_index(U32.to_nat((other - t : U32)), b, t)):
  +n = U32.to_nat((len - s : U32))
  +m = U32.to_nat((other - t : U32))
  prefix_scan_case(a, b, s, t, len, other, future, delta, limit, sl, hl,
    MNat.lt_of_le_of_lt(Nat.add(n, U32.to_nat(t)), Nat.add(m, U32.to_nat(t)), limit,
      MNat.add_le_add_right(n, m, U32.to_nat(t), prefix_length_le(n, m, a, b, s, t, future, same)),
      Refinement.endpoint_bound(m, t, other, other, limit, Field.span_end(t, other, to), MNat.le_refl(U32.to_nat(other)), hr)),
    hu, starts, same)

def pending_text(cr: Bool, text: String) -> String:
  match cr:
    case False{}: text
    case True{}:
      match text:
        case SNil{}: ""
        case SCon{Chr{c}, tail}:
          match c:
            case 10: tail
            case _: SCon{Chr{c}, tail}

def logical_view(view: Budget.view_type()) -> Budget.view_type():
  (tag, tail, cr, state, message) = view
  (tag, pending_text(cr, tail), False{}, state, message)

def logical_prefix_views(+future: String, -left: Budget.view_type(), -right: Budget.view_type(),
  same: {extend_view(future, left) == right : Budget.view_type()}) ->
  {logical_view(extend_view(future, left)) == logical_view(right) : Budget.view_type()}:
  Equal.cong(Budget.view_type(), Budget.view_type(), logical_view, extend_view(future, left), right, same)

def view_pending(view: Budget.view_type()) -> Bool:
  (tag, tail, cr, state, message) = view
  cr

def pending_prefix_distinct(+tag: U32, +tail: String, -state: String & String & String & Maybe<&2, U32>,
  -message: Maybe<&1, String & String & String>) ->
  {extend_view("\n" ++ tail, (tag, "", True{}, state, message)) != (tag, tail, False{}, state, message) : Budget.view_type()}:
  eq => MBool.true_ne_false()(Equal.cong(Budget.view_type(), Bool, view_pending,
    extend_view("\n" ++ tail, (tag, "", True{}, state, message)), (tag, tail, False{}, state, message), eq))

def pending_prefix_logical(+tag: U32, +tail: String, -state: String & String & String & Maybe<&2, U32>,
  -message: Maybe<&1, String & String & String>) ->
  {logical_view(extend_view("\n" ++ tail, (tag, "", True{}, state, message))) ==
    logical_view((tag, tail, False{}, state, message)) : Budget.view_type()}:
  {==}

def first_line_bytes(bytes: Bytes.Bytes) -> Sse.Line:
  Bytes.Bytes{+len, a} = bytes
  Sse.line(a, len, 0, 0, False{}, Sse.St{"", Bytes.new(0), "", None{}})

def first_line(text: String) -> Sse.Line:
  first_line_bytes(Bytes.from_string(text))

def crlf_cut_raw_distinct() ->
  {extend_view("\n", Drain.line_view(1, first_line("\r"))) != Drain.line_view(2, first_line("\r\n")) : Budget.view_type()}:
  eq => MBool.true_ne_false()(Equal.cong(Budget.view_type(), Bool, view_pending,
    extend_view("\n", Drain.line_view(1, first_line("\r"))), Drain.line_view(2, first_line("\r\n")), eq))

def crlf_cut_logical() ->
  {logical_view(extend_view("\n", Drain.line_view(1, first_line("\r")))) ==
    logical_view(Drain.line_view(2, first_line("\r\n"))) : Budget.view_type()}:
  {==}

def skipped_view(+len: U32, st: Sse.St, skipped: Array<U32> & U32 & Bool) -> Budget.view_type():
  (a, pos, cr) = skipped
  Drain.line_view(len, Sse.LMore{a, pos, cr, st})

def logical_reader_observed(+len: U32, +src: Tree.Tree<U32>, +s: U32, +cr: Bool, -st: Sse.St, +text: String,
  same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s) == text : String}) ->
  {logical_view(Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, cr, st})) ==
    (0, pending_text(cr, text), False{}, Drain.state_view(st), None{}) : Budget.view_type()}:
  Equal.cong(String, Budget.view_type(), x => (0, pending_text(cr, x), False{}, Drain.state_view(st), None{}),
    Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s), text, same)

def skip_pending_lf_logical_parts(+len: U32, +src: Tree.Tree<U32>, +s: U32, -st: Sse.St, +tail: String,
  +before: MNat.lt(U32.to_nat(s), U32.to_nat(len)),
  original: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s) == SCon{Chr{10}, tail} : String},
  parts: {Model.peek(src, s) == 10 : U32} &
    {Buffer.observed(U32.to_nat((len - (s + 1 : U32) : U32)),
      Bytes.peek(Tree.reify(U32, src), (s + 1 : U32)), (s + 1 : U32)) == tail : String}) ->
  {logical_view(skipped_view(len, st, Sse.skip(True{}, Tree.reify(U32, src), len, s))) ==
    logical_view(Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st})) : Budget.view_type()}:
  (lf, remaining) = parts
  Equal.trans(Budget.view_type(),
    logical_view(skipped_view(len, st, Sse.skip(True{}, Tree.reify(U32, src), len, s))),
    logical_view(Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), (s + 1 : U32), False{}, st})),
    logical_view(Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st})),
    Equal.cong(Array<U32> & U32 & Bool, Budget.view_type(), skipped => logical_view(skipped_view(len, st, skipped)),
      Sse.skip(True{}, Tree.reify(U32, src), len, s), (Tree.reify(U32, src), (s + 1 : U32), False{}),
      Drain.skip_pending(len, s, src,
        Equal.trans(Bool, U32.is_lt(s, len), Nat.is_lt(U32.to_nat(s), U32.to_nat(len)), True{},
          Lemmas.u32_is_lt_nat(s, len), before), lf)),
    Equal.trans(Budget.view_type(),
      logical_view(Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), (s + 1 : U32), False{}, st})),
      (0, tail, False{}, Drain.state_view(st), None{}),
      logical_view(Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st})),
      logical_reader_observed(len, src, (s + 1 : U32), False{}, st, tail, remaining),
      Equal.sym(Budget.view_type(), logical_view(Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st})),
        (0, tail, False{}, Drain.state_view(st), None{}),
        logical_reader_observed(len, src, s, True{}, st, SCon{Chr{10}, tail}, original))))

def skip_pending_lf_logical(+len: U32, +src: Tree.Tree<U32>, +s: U32, -st: Sse.St, +tail: String, +limit: Nat,
  +before: MNat.lt(U32.to_nat(s), U32.to_nat(len)), hl: MNat.lt(U32.to_nat(len), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  +original: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s) == SCon{Chr{10}, tail} : String}) ->
  {logical_view(skipped_view(len, st, Sse.skip(True{}, Tree.reify(U32, src), len, s))) ==
    logical_view(Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st})) : Budget.view_type()}:
  skip_pending_lf_logical_parts(len, src, s, st, tail, before, original,
    Drain.pending_observation(len, s, src, tail, limit, before, hl, hu, original))

def pending_empty_reader(cr: Bool) -> Sse.Reader:
  Sse.Reader{Bytes.new(0), 0, 0, cr, Sse.St{"", Bytes.from_string("x\n"), "", None{}}}

def pending_empty_logical_equal() ->
  {logical_view(reader_view(pending_empty_reader(True{}))) ==
    logical_view(reader_view(pending_empty_reader(False{}))) : Budget.view_type()}:
  {==}

def pending_empty_future(cr: Bool) -> List<&2, String>:
  Laws.show(Laws.got(Laws.feed(["\n"], (pending_empty_reader(cr), Nil{}))))

def pending_empty_future_distinct() ->
  {pending_empty_future(True{}) != pending_empty_future(False{}) : List<&2, String>}:
  eq => MNat.zero_ne_succ(0n)(Equal.cong(List<&2, String>, Nat, xs => List.length(&2, String, xs),
    pending_empty_future(True{}), pending_empty_future(False{}), eq))

def logical_line_relation(+future: String, +len: U32, +other: U32,
  -left: Sse.Line, -right: Sse.Line, +limit: Nat) -> Type:
  {logical_view(extend_view(future, Drain.line_view(len, left))) ==
    logical_view(Drain.line_view(other, right)) : Budget.view_type()} &
    Drain.line_valid(len, left, limit) & Drain.line_valid(other, right, limit)

def logical_line_lift(+future: String, +len: U32, +other: U32,
  -left: Sse.Line, -right: Sse.Line, +limit: Nat,
  relation: prefix_line_relation(future, len, other, left, right, limit)) ->
  logical_line_relation(future, len, other, left, right, limit):
  (views, left_valid, right_valid) = relation
  (logical_prefix_views(future, Drain.line_view(len, left), Drain.line_view(other, right), views),
    left_valid, right_valid)

def pending_head(lf: Bool, c: Char, tail: String) -> Bool & String:
  match lf:
    case True{}: (False{}, tail)
    case False{}: (False{}, SCon{c, tail})

def pending_normal(cr: Bool, text: String) -> Bool & String:
  match cr:
    case False{}: (False{}, text)
    case True{}:
      match text:
        case SNil{}: (True{}, "")
        case SCon{Chr{+c}, tail}: pending_head(U32.is_eq(c, 10), Chr{c}, tail)

def pending_append(chunk: String, normalized: Bool & String) -> Bool & String:
  (cr, text) = normalized
  pending_normal(cr, text ++ chunk)

def pending_head_append(lf: Bool, +c: Char, +tail: String, +chunk: String) ->
  {pending_head(lf, c, tail ++ chunk) == pending_append(chunk, pending_head(lf, c, tail)) : Bool & String}:
  match lf:
    case True{}: {==}
    case False{}: {==}

def pending_normal_append(cr: Bool, text: String, +chunk: String) ->
  {pending_normal(cr, text ++ chunk) == pending_append(chunk, pending_normal(cr, text)) : Bool & String}:
  match cr:
    case False{}: {==}
    case True{}:
      match text:
        case SNil{}: {==}
        case SCon{Chr{+c}, tail}: pending_head_append(U32.is_eq(c, 10), Chr{c}, tail, chunk)

def pending_append_related(+left_cr: Bool, +right_cr: Bool, +left: String, +right: String, +chunk: String,
  same: {pending_normal(left_cr, left) == pending_normal(right_cr, right) : Bool & String}) ->
  {pending_normal(left_cr, left ++ chunk) == pending_normal(right_cr, right ++ chunk) : Bool & String}:
  Equal.trans(Bool & String, pending_normal(left_cr, left ++ chunk),
    pending_append(chunk, pending_normal(left_cr, left)), pending_normal(right_cr, right ++ chunk),
    pending_normal_append(left_cr, left, chunk),
    Equal.trans(Bool & String, pending_append(chunk, pending_normal(left_cr, left)),
      pending_append(chunk, pending_normal(right_cr, right)), pending_normal(right_cr, right ++ chunk),
      Equal.cong(Bool & String, Bool & String, pending_append(chunk),
        pending_normal(left_cr, left), pending_normal(right_cr, right), same),
      Equal.sym(Bool & String, pending_normal(right_cr, right ++ chunk),
        pending_append(chunk, pending_normal(right_cr, right)), pending_normal_append(right_cr, right, chunk))))

def pending_view(tag: U32, state: String & String & String & Maybe<&2, U32>,
  message: Maybe<&1, String & String & String>, normalized: Bool & String) -> Budget.view_type():
  (pending, unread) = normalized
  (tag, unread, pending, state, message)

def continuation_view(+future: String, view: Budget.view_type()) -> Budget.view_type():
  (tag, tail, cr, state, message) = view
  pending_view(tag, state, message, pending_normal(cr, tail ++ future))

def continuation_pending_view(+chunk: String, +tag: U32,
  -state: String & String & String & Maybe<&2, U32>, -message: Maybe<&1, String & String & String>,
  normalized: Bool & String) ->
  {continuation_view(chunk, pending_view(tag, state, message, normalized)) ==
    pending_view(tag, state, message, pending_append(chunk, normalized)) : Budget.view_type()}:
  (cr, text) = normalized
  {==}

def continuation_append(+future: String, +chunk: String, +tag: U32, +tail: String, +cr: Bool,
  -state: String & String & String & Maybe<&2, U32>, -message: Maybe<&1, String & String & String>) ->
  {continuation_view(chunk, continuation_view(future, (tag, tail, cr, state, message))) ==
    continuation_view(future ++ chunk, (tag, tail, cr, state, message)) : Budget.view_type()}:
  Equal.trans(Budget.view_type(),
    continuation_view(chunk, continuation_view(future, (tag, tail, cr, state, message))),
    pending_view(tag, state, message, pending_append(chunk, pending_normal(cr, tail ++ future))),
    continuation_view(future ++ chunk, (tag, tail, cr, state, message)),
    continuation_pending_view(chunk, tag, state, message, pending_normal(cr, tail ++ future)),
    Equal.cong(Bool & String, Budget.view_type(), pending_view(tag, state, message),
      pending_append(chunk, pending_normal(cr, tail ++ future)), pending_normal(cr, tail ++ (future ++ chunk)),
      Equal.trans(Bool & String, pending_append(chunk, pending_normal(cr, tail ++ future)),
        pending_normal(cr, (tail ++ future) ++ chunk), pending_normal(cr, tail ++ (future ++ chunk)),
        Equal.sym(Bool & String, pending_normal(cr, (tail ++ future) ++ chunk),
          pending_append(chunk, pending_normal(cr, tail ++ future)), pending_normal_append(cr, tail ++ future, chunk)),
        Equal.cong(String, Bool & String, pending_normal(cr), (tail ++ future) ++ chunk, tail ++ (future ++ chunk),
          Model.append_assoc(tail, future, chunk)))))

def continuation_related(+future: String, +chunk: String, -left: Budget.view_type(), -right: Budget.view_type(),
  same: {continuation_view(future, left) == continuation_view("", right) : Budget.view_type()}) ->
  {continuation_view(chunk, continuation_view(future, left)) ==
    continuation_view(chunk, continuation_view("", right)) : Budget.view_type()}:
  Equal.cong(Budget.view_type(), Budget.view_type(), continuation_view(chunk),
    continuation_view(future, left), continuation_view("", right), same)

def pending_empty_normal_distinct() ->
  {pending_normal(True{}, "") != pending_normal(False{}, "") : Bool & String}:
  eq => MBool.true_ne_false()(Equal.cong(Bool & String, Bool,
    value => Pair.fst(Bool, String, value), pending_normal(True{}, ""), pending_normal(False{}, ""), eq))

def continuation_reader_observed(+future: String, +len: U32, +src: Tree.Tree<U32>, +s: U32, +cr: Bool,
  -st: Sse.St, +text: String,
  same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s) == text : String}) ->
  {continuation_view(future, Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, cr, st})) ==
    pending_view(0, Drain.state_view(st), None{}, pending_normal(cr, text ++ future)) : Budget.view_type()}:
  Equal.cong(String, Budget.view_type(),
    value => pending_view(0, Drain.state_view(st), None{}, pending_normal(cr, value ++ future)),
    Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s), text, same)

def skip_pending_lf_continuation_parts(+future: String, +len: U32, +src: Tree.Tree<U32>, +s: U32,
  -st: Sse.St, +tail: String, +before: MNat.lt(U32.to_nat(s), U32.to_nat(len)),
  original: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s) == SCon{Chr{10}, tail} : String},
  parts: {Model.peek(src, s) == 10 : U32} &
    {Buffer.observed(U32.to_nat((len - (s + 1 : U32) : U32)),
      Bytes.peek(Tree.reify(U32, src), (s + 1 : U32)), (s + 1 : U32)) == tail : String}) ->
  {continuation_view(future, skipped_view(len, st, Sse.skip(True{}, Tree.reify(U32, src), len, s))) ==
    continuation_view(future, Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st})) : Budget.view_type()}:
  (lf, remaining) = parts
  Equal.trans(Budget.view_type(),
    continuation_view(future, skipped_view(len, st, Sse.skip(True{}, Tree.reify(U32, src), len, s))),
    continuation_view(future, Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), (s + 1 : U32), False{}, st})),
    continuation_view(future, Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st})),
    Equal.cong(Array<U32> & U32 & Bool, Budget.view_type(), result => continuation_view(future, skipped_view(len, st, result)),
      Sse.skip(True{}, Tree.reify(U32, src), len, s), (Tree.reify(U32, src), (s + 1 : U32), False{}),
      Drain.skip_pending(len, s, src,
        Equal.trans(Bool, U32.is_lt(s, len), Nat.is_lt(U32.to_nat(s), U32.to_nat(len)), True{},
          Lemmas.u32_is_lt_nat(s, len), before), lf)),
    Equal.trans(Budget.view_type(),
      continuation_view(future, Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), (s + 1 : U32), False{}, st})),
      (0, tail ++ future, False{}, Drain.state_view(st), None{}),
      continuation_view(future, Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st})),
      continuation_reader_observed(future, len, src, (s + 1 : U32), False{}, st, tail, remaining),
      Equal.sym(Budget.view_type(),
        continuation_view(future, Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st})),
        (0, tail ++ future, False{}, Drain.state_view(st), None{}),
        continuation_reader_observed(future, len, src, s, True{}, st, SCon{Chr{10}, tail}, original))))

def skip_pending_empty(+len: U32, +src: Tree.Tree<U32>, +s: U32,
  eq: {s == len : U32}) ->
  {Sse.skip(True{}, Tree.reify(U32, src), len, s) == (Tree.reify(U32, src), s, True{}) : Array<U32> & U32 & Bool}:
  %Equal.sym(U32, s, len, eq) :
    {Sse.skip(True{}, Tree.reify(U32, src), len, _) == (Tree.reify(U32, src), _, True{}) : Array<U32> & U32 & Bool}
  %Equal.sym(Bool, U32.is_lt(len, len), False{},
    Equal.trans(Bool, U32.is_lt(len, len), Nat.is_lt(U32.to_nat(len), U32.to_nat(len)), False{},
      Lemmas.u32_is_lt_nat(len, len), MNat.not_lt_of_le(U32.to_nat(len), U32.to_nat(len), MNat.le_refl(U32.to_nat(len))))) :
    {Sse.skip.at(_, Tree.reify(U32, src), len) == (Tree.reify(U32, src), len, True{}) : Array<U32> & U32 & Bool}
  {==}

def skip_pending_non_lf_continuation(+future: String, +len: U32, +src: Tree.Tree<U32>, +s: U32,
  -st: Sse.St, +c: U32, +tail: String,
  available: {U32.is_lt(s, len) == True{} : Bool},
  head: {Model.peek(src, s) == c : U32}, +not_lf: {U32.is_eq(c, 10) == False{} : Bool},
  +original: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s) == SCon{Chr{c}, tail} : String}) ->
  {continuation_view(future, skipped_view(len, st, Sse.skip(True{}, Tree.reify(U32, src), len, s))) ==
    continuation_view(future, Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st})) : Budget.view_type()}:
  Equal.trans(Budget.view_type(),
    continuation_view(future, skipped_view(len, st, Sse.skip(True{}, Tree.reify(U32, src), len, s))),
    continuation_view(future, Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, False{}, st})),
    continuation_view(future, Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st})),
    Equal.cong(Array<U32> & U32 & Bool, Budget.view_type(), result => continuation_view(future, skipped_view(len, st, result)),
      Sse.skip(True{}, Tree.reify(U32, src), len, s), (Tree.reify(U32, src), s, False{}),
      Drain.skip_non_lf(len, s, src, available,
        Equal.trans(Bool, U32.is_eq(Model.peek(src, s), 10), U32.is_eq(c, 10), False{},
          Equal.cong(U32, Bool, value => U32.is_eq(value, 10), Model.peek(src, s), c, head), not_lf))),
    Equal.trans(Budget.view_type(),
      continuation_view(future, Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, False{}, st})),
      (0, SCon{Chr{c}, tail ++ future}, False{}, Drain.state_view(st), None{}),
      continuation_view(future, Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st})),
      continuation_reader_observed(future, len, src, s, False{}, st, SCon{Chr{c}, tail}, original),
      Equal.sym(Budget.view_type(),
        continuation_view(future, Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st})),
        (0, SCon{Chr{c}, tail ++ future}, False{}, Drain.state_view(st), None{}),
        (%not_lf :
          {continuation_view(future, Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st})) ==
            pending_view(0, Drain.state_view(st), None{}, pending_head(_, Chr{c}, tail ++ future)) : Budget.view_type()}
         continuation_reader_observed(future, len, src, s, True{}, st, SCon{Chr{c}, tail}, original)))))

def skip_pending_cons_continuation(lf: Bool, +future: String, +len: U32, +src: Tree.Tree<U32>, +s: U32,
  -st: Sse.St, +c: U32, +tail: String, +limit: Nat,
  +before: MNat.lt(U32.to_nat(s), U32.to_nat(len)),
  hl: MNat.lt(U32.to_nat(len), limit), hu: MNat.le(limit, Lemmas.pow2(32n)),
  selected: {U32.is_eq(c, 10) == lf : Bool},
  +original: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s) == SCon{Chr{c}, tail} : String}) ->
  {continuation_view(future, skipped_view(len, st, Sse.skip(True{}, Tree.reify(U32, src), len, s))) ==
    continuation_view(future, Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, True{}, st})) : Budget.view_type()}:
  match lf:
    case True{}:
      +input = Equal.trans(String,
        Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s),
        SCon{Chr{c}, tail}, SCon{Chr{10}, tail}, original,
        Equal.cong(U32, String, value => SCon{Chr{value}, tail}, c, 10, Next.byte_eq(c, 10, selected)))
      skip_pending_lf_continuation_parts(future, len, src, s, st, tail, before, input,
        Drain.pending_observation(len, s, src, tail, limit, before, hl, hu, input))
    case False{}:
      skip_pending_non_lf_continuation(future, len, src, s, st, c, tail,
        Equal.trans(Bool, U32.is_lt(s, len), Nat.is_lt(U32.to_nat(s), U32.to_nat(len)), True{},
          Lemmas.u32_is_lt_nat(s, len), before),
        Pair.fst({Model.peek(src, s) == c : U32},
          {Buffer.observed(String.length(tail), Bytes.peek(Tree.reify(U32, src), (s + 1 : U32)), (s + 1 : U32)) == tail : String},
          Next.observed_cons_parts(tail, c, src, s, len, Next.observed_width(SCon{Chr{c}, tail}, src, s, len, original), original)),
        selected, original)

def skip_continuation(cr: Bool, text: String, +future: String, +len: U32, +src: Tree.Tree<U32>, +s: U32,
  -st: Sse.St, +limit: Nat,
  sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), hl: MNat.lt(U32.to_nat(len), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  +original: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s) == text : String}) ->
  {continuation_view(future, skipped_view(len, st, Sse.skip(cr, Tree.reify(U32, src), len, s))) ==
    continuation_view(future, Drain.line_view(len, Sse.LMore{Tree.reify(U32, src), s, cr, st})) : Budget.view_type()}:
  match cr:
    case False{}: {==}
    case True{}:
      match text:
        case SNil{}:
          Equal.cong(Array<U32> & U32 & Bool, Budget.view_type(),
            result => continuation_view(future, skipped_view(len, st, result)),
            Sse.skip(True{}, Tree.reify(U32, src), len, s), (Tree.reify(U32, src), s, True{}),
            skip_pending_empty(len, src, s, Next.empty_position(s, len, sl, Next.observed_width("", src, s, len, original))))
        case SCon{Chr{+c}, +tail}:
          skip_pending_cons_continuation(U32.is_eq(c, 10), future, len, src, s, st, c, tail, limit,
            Next.nonempty_available(s, len, String.length(tail), sl, Next.observed_width(SCon{Chr{c}, tail}, src, s, len, original)),
            hl, hu, {==}, original)

def continuation_line_relation(+future: String, +len: U32, +other: U32,
  -left: Sse.Line, -right: Sse.Line, +limit: Nat) -> Type:
  {continuation_view(future, Drain.line_view(len, left)) ==
    continuation_view("", Drain.line_view(other, right)) : Budget.view_type()} &
    Drain.line_valid(len, left, limit) & Drain.line_valid(other, right, limit)

def continuation_line_transport(+future: String, +len: U32, +other: U32,
  -left: Sse.Line, -right: Sse.Line, -normalized_left: Sse.Line, -normalized_right: Sse.Line, +limit: Nat,
  ea: {left == normalized_left : Sse.Line}, eb: {right == normalized_right : Sse.Line},
  relation: continuation_line_relation(future, len, other, normalized_left, normalized_right, limit)) ->
  continuation_line_relation(future, len, other, left, right, limit):
  %Equal.sym(Sse.Line, left, normalized_left, ea) : continuation_line_relation(future, len, other, _, right, limit)
  %Equal.sym(Sse.Line, right, normalized_right, eb) : continuation_line_relation(future, len, other, normalized_left, _, limit)
  relation

def continuation_more_parts(+future: String, +len: U32, +other: U32, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  -view: String & String & String & Maybe<&2, U32>, +limit: Nat,
  same: {pending_normal(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)) : Bool & String},
  left_buffer: Drain.buffer_valid(len, Tree.reify(U32, a), s, s, limit),
  right_buffer: Drain.buffer_valid(other, Tree.reify(U32, b), t, t, limit),
  left_state: {Drain.state_view(st) == view : String & String & String & Maybe<&2, U32>} & Drain.state_valid(st, limit),
  right_state: {Drain.state_view(next) == view : String & String & String & Maybe<&2, U32>} & Drain.state_valid(next, limit)) ->
  continuation_line_relation(future, len, other,
    Sse.LMore{Tree.reify(U32, a), s, cr, st}, Sse.LMore{Tree.reify(U32, b), t, other_cr, next}, limit):
  (left_eq, left_valid) = left_state
  (right_eq, right_valid) = right_state
  -left = pending_normal(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future)
  -right = pending_normal(other_cr, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t))
  (Equal.trans(Budget.view_type(), pending_view(0, Drain.state_view(st), None{}, left),
    pending_view(0, view, None{}, left), continuation_view("", Drain.line_view(other, Sse.LMore{Tree.reify(U32, b), t, other_cr, next})),
    Equal.cong(String & String & String & Maybe<&2, U32>, Budget.view_type(), value => pending_view(0, value, None{}, left),
      Drain.state_view(st), view, left_eq),
    Equal.trans(Budget.view_type(), pending_view(0, view, None{}, left), pending_view(0, view, None{}, right),
      continuation_view("", Drain.line_view(other, Sse.LMore{Tree.reify(U32, b), t, other_cr, next})),
      Equal.cong(Bool & String, Budget.view_type(), pending_view(0, view, None{}), left, right, same),
      Equal.trans(Budget.view_type(), pending_view(0, view, None{}, right), pending_view(0, Drain.state_view(next), None{}, right),
        continuation_view("", Drain.line_view(other, Sse.LMore{Tree.reify(U32, b), t, other_cr, next})),
        Equal.sym(Budget.view_type(), pending_view(0, Drain.state_view(next), None{}, right), pending_view(0, view, None{}, right),
          Equal.cong(String & String & String & Maybe<&2, U32>, Budget.view_type(), value => pending_view(0, value, None{}, right),
            Drain.state_view(next), view, right_eq)),
        Equal.cong(String, Budget.view_type(), value => pending_view(0, Drain.state_view(next), None{}, pending_normal(other_cr, value)),
          Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t),
          Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) ++ "",
          Equal.sym(String, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) ++ "",
            Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t),
            Model.append_nil(Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t))))))),
    (left_buffer, left_valid), (right_buffer, right_valid))

def field_continuation_finish(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32,
  +s: U32, +t: U32, +e: U32, +f: U32, +pos: U32, +next_pos: U32, +cr: Bool, +other_cr: Bool,
  -st: Sse.St, -next: Sse.St, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  pl: MNat.le(U32.to_nat(pos), U32.to_nat(len)), qo: MNat.le(U32.to_nat(next_pos), U32.to_nat(other)),
  same: {pending_normal(cr, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos) ++ future) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos)) : Bool & String},
  cert: Drain.line_field_refines_type(old, name, id, retry, a, b, len, other, s, t, e, f, pos, next_pos, cr, other_cr, st, next, limit)) ->
  continuation_line_relation(future, len, other,
    Sse.line.body(False{}, Tree.reify(U32, a), len, s, e, pos, cr, st),
    Sse.line.body(False{}, Tree.reify(U32, b), other, t, f, next_pos, other_cr, next), limit):
  (+value, left, right) = cert
  continuation_line_transport(future, len, other,
    Sse.line.body(False{}, Tree.reify(U32, a), len, s, e, pos, cr, st),
    Sse.line.body(False{}, Tree.reify(U32, b), other, t, f, next_pos, other_cr, next),
    Sse.LMore{Tree.reify(U32, a), pos, cr, Field.field_state_result(len, a, s, e, st)},
    Sse.LMore{Tree.reify(U32, b), next_pos, other_cr, Field.field_state_result(other, b, t, f, next)}, limit,
    Drain.line_field_pair(a, len, s, e, pos, cr, st), Drain.line_field_pair(b, other, t, f, next_pos, other_cr, next),
    continuation_more_parts(future, len, other, a, b, pos, next_pos, cr, other_cr,
      Field.field_state_result(len, a, s, e, st), Field.field_state_result(other, b, t, f, next),
      Field.text_set(Field.field_kind(a, s, e), value, old, name, id, retry), limit, same,
      (a, "", Drain.restarted_tail(len, a, pos), {==}, Drain.restarted_buffer(len, a, pos, limit, left_shape, hl, pl)),
      (b, "", Drain.restarted_tail(other, b, next_pos), {==}, Drain.restarted_buffer(other, b, next_pos, limit, right_shape, hr, qo)),
      Drain.set_snapshot_observe(Field.field_kind(a, s, e), old, value, name, id, retry,
        Field.field_state_result(len, a, s, e, st), limit, hu,
        Drain.field_result_snapshot(Field.field_kind(a, s, e), old, value, name, id, retry, a, len, s, e, pos, cr, st, limit, left)),
      Drain.set_snapshot_observe(Field.field_kind(a, s, e), old, value, name, id, retry,
        Field.field_state_result(other, b, t, f, next), limit, hu,
        Drain.field_result_snapshot(Field.field_kind(a, s, e), old, value, name, id, retry, b, other, t, f, next_pos, other_cr, next, limit, right))))

def pending_head_false(+c: U32, +tail: String) ->
  {pending_head(False{}, Chr{c}, tail) == (False{}, SCon{Chr{c}, tail}) : Bool & String}:
  {==}

def pending_non_lf_head(+c: U32, +tail: String,
  not_lf: {U32.is_eq(c, 10) == False{} : Bool}) ->
  {pending_head(U32.is_eq(c, 10), Chr{c}, tail) == (False{}, SCon{Chr{c}, tail}) : Bool & String}:
  Equal.trans(Bool & String, pending_head(U32.is_eq(c, 10), Chr{c}, tail), pending_head(False{}, Chr{c}, tail),
    (False{}, SCon{Chr{c}, tail}),
    Equal.cong(Bool, Bool & String, flag => pending_head(flag, Chr{c}, tail), U32.is_eq(c, 10), False{}, not_lf),
    pending_head_false(c, tail))

def pending_non_lf_normal(+c: U32, +tail: String,
  not_lf: {U32.is_eq(c, 10) == False{} : Bool}) ->
  {pending_normal(True{}, SCon{Chr{c}, tail}) == (False{}, SCon{Chr{c}, tail}) : Bool & String}:
  pending_non_lf_head(c, tail, not_lf)

def pending_non_lf_suffix(+c: U32, +tail: String, +future: String,
  not_lf: {U32.is_eq(c, 10) == False{} : Bool}) ->
  {pending_normal(True{}, SCon{Chr{c}, tail ++ future}) == (False{}, SCon{Chr{c}, tail ++ future}) : Bool & String}:
  pending_non_lf_head(c, tail ++ future, not_lf)

def non_lf_pending_observation(+future: String, +src: Tree.Tree<U32>, +pos: U32, +len: U32,
  +c: U32, +tail: String, not_lf: {U32.is_eq(c, 10) == False{} : Bool},
  original: {Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, src), pos), pos) == SCon{Chr{c}, tail} : String}) ->
  {pending_normal(True{}, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, src), pos), pos) ++ future) ==
    pending_normal(False{}, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, src), pos), pos) ++ future) : Bool & String}:
  %Equal.sym(String, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, src), pos), pos) ++ future,
    SCon{Chr{c}, tail ++ future},
    Equal.cong(String, String, value => value ++ future,
      Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, src), pos), pos), SCon{Chr{c}, tail}, original)) :
    {pending_normal(True{}, _) == pending_normal(False{}, _) : Bool & String}
  pending_non_lf_suffix(c, tail, future, not_lf)

def field_continuation_refines(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +pos: U32, +next_pos: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  se: MNat.le(U32.to_nat(s), U32.to_nat(e)), tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  el: MNat.le(U32.to_nat(e), U32.to_nat(len)), fo: MNat.le(U32.to_nat(f), U32.to_nat(other)),
  pl: MNat.le(U32.to_nat(pos), U32.to_nat(len)), qo: MNat.le(U32.to_nat(next_pos), U32.to_nat(other)),
  starts: Offset.offset(delta, s, t), ends: Offset.offset(delta, e, f),
  hn: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((e - s : U32))), 1n), 3n), limit),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  body: {Buffer.observed(U32.to_nat((e - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ==
    Buffer.observed(U32.to_nat((f - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  suffix: {pending_normal(cr, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos) ++ future) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos)) : Bool & String}) ->
  continuation_line_relation(future, len, other,
    Sse.line.body(False{}, Tree.reify(U32, a), len, s, e, pos, cr, st),
    Sse.line.body(False{}, Tree.reify(U32, b), other, t, f, next_pos, other_cr, next), limit):
  field_continuation_finish(future, old, name, id, retry, a, b, len, other, s, t, e, f, pos, next_pos, cr, other_cr,
    st, next, limit, left_shape, right_shape, hl, hr, hu, pl, qo, suffix,
    Drain.line_field_refines(old, name, id, retry, a, b, len, other, s, t, e, f, pos, next_pos, cr, other_cr,
      st, next, delta, limit, hl, hr, hu, se, tf, el, fo, starts, ends, hn, left_state, right_state, body))

def pending_text_second(normalized: Bool & String) -> String:
  (cr, text) = normalized
  text

def cr_non_lf_pending_distinct() ->
  {pending_normal(True{}, "\r") != pending_normal(False{}, "\r\n") : Bool & String}:
  eq => MNat.zero_ne_succ(0n)(
    Equal.cong(Nat, Nat, n => Nat.sub(n, 1n),
      String.length(pending_text_second(pending_normal(True{}, "\r"))),
      String.length(pending_text_second(pending_normal(False{}, "\r\n"))),
      Equal.cong(String, Nat, String.length,
        pending_text_second(pending_normal(True{}, "\r")), pending_text_second(pending_normal(False{}, "\r\n")),
        Equal.cong(Bool & String, String, pending_text_second,
          pending_normal(True{}, "\r"), pending_normal(False{}, "\r\n"), eq))))

def frame_view(normalized: Bool & String, view: Budget.view_type()) -> Budget.view_type():
  (tag, tail, cr, state, message) = view
  pending_view(tag, state, message, normalized)

def got_reframe_facts(result: Sse.St & Maybe<&1, Sse.Message>,
  +future: String, +len: U32, -a: Array<U32>, +pos: U32, +cr: Bool, +limit: Nat,
  original: Drain.line_valid(len, Sse.line.got(a, len, False{}, result), limit),
  buffer: Drain.buffer_valid(len, a, pos, pos, limit)) ->
  {continuation_view(future, Drain.line_view(len, Sse.line.got(a, pos, cr, result))) ==
    frame_view(pending_normal(cr, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(a, pos), pos) ++ future),
      Drain.line_view(len, Sse.line.got(a, len, False{}, result))) : Budget.view_type()} &
    Drain.line_valid(len, Sse.line.got(a, pos, cr, result), limit):
  (st, message) = result
  match message:
    case None{}:
      (old_buffer, state) = original
      ({==}, buffer, state)
    case Some{event}:
      (old_buffer, state, valid_event) = original
      ({==}, buffer, state, valid_event)

def frame_views_related(-left_normal: Bool & String, -right_normal: Bool & String,
  -left: Budget.view_type(), -right: Budget.view_type(),
  normals: {left_normal == right_normal : Bool & String},
  views: {left == right : Budget.view_type()}) ->
  {frame_view(left_normal, left) == frame_view(right_normal, right) : Budget.view_type()}:
  Equal.trans(Budget.view_type(), frame_view(left_normal, left), frame_view(left_normal, right),
    frame_view(right_normal, right),
    Equal.cong(Budget.view_type(), Budget.view_type(), frame_view(left_normal), left, right, views),
    Equal.cong(Bool & String, Budget.view_type(), value => frame_view(value, right), left_normal, right_normal, normals))

def terminal_unread(+len: U32, +src: Tree.Tree<U32>) ->
  {Buffer.observed(U32.to_nat((len - len : U32)), Bytes.peek(Tree.reify(U32, src), len), len) == "" : String}:
  %Equal.sym(Nat, U32.to_nat((len - len : U32)), 0n,
    Equal.trans(Nat, U32.to_nat((len - len : U32)), Nat.sub(U32.to_nat(len), U32.to_nat(len)), 0n,
      Lemmas.u32_sub_nat(len, len, MNat.le_refl(U32.to_nat(len))), MNat.sub_self(U32.to_nat(len)))) :
    {Buffer.observed(_, Bytes.peek(Tree.reify(U32, src), len), len) == "" : String}
  {==}

def got_relation_reframe_finish(+future: String, +len: U32, +other: U32, -a: Array<U32>, -b: Array<U32>,
  +pos: U32, +next_pos: U32, +cr: Bool, +other_cr: Bool,
  -left: Sse.St & Maybe<&1, Sse.Message>, -right: Sse.St & Maybe<&1, Sse.Message>, +limit: Nat,
  same: {pending_normal(cr, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(a, pos), pos) ++ future) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(b, next_pos), next_pos) ++ "") : Bool & String},
  views: {Drain.line_view(len, Sse.line.got(a, len, False{}, left)) ==
    Drain.line_view(other, Sse.line.got(b, other, False{}, right)) : Budget.view_type()},
  left_facts: {continuation_view(future, Drain.line_view(len, Sse.line.got(a, pos, cr, left))) ==
    frame_view(pending_normal(cr, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(a, pos), pos) ++ future),
      Drain.line_view(len, Sse.line.got(a, len, False{}, left))) : Budget.view_type()} &
    Drain.line_valid(len, Sse.line.got(a, pos, cr, left), limit),
  right_facts: {continuation_view("", Drain.line_view(other, Sse.line.got(b, next_pos, other_cr, right))) ==
    frame_view(pending_normal(other_cr, Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(b, next_pos), next_pos) ++ ""),
      Drain.line_view(other, Sse.line.got(b, other, False{}, right))) : Budget.view_type()} &
    Drain.line_valid(other, Sse.line.got(b, next_pos, other_cr, right), limit)) ->
  continuation_line_relation(future, len, other,
    Sse.line.got(a, pos, cr, left), Sse.line.got(b, next_pos, other_cr, right), limit):
  (left_frame, new_left_valid) = left_facts
  (right_frame, new_right_valid) = right_facts
  (Equal.trans(Budget.view_type(),
    continuation_view(future, Drain.line_view(len, Sse.line.got(a, pos, cr, left))),
    frame_view(pending_normal(cr, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(a, pos), pos) ++ future),
      Drain.line_view(len, Sse.line.got(a, len, False{}, left))),
    continuation_view("", Drain.line_view(other, Sse.line.got(b, next_pos, other_cr, right))),
    left_frame,
    Equal.trans(Budget.view_type(),
      frame_view(pending_normal(cr, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(a, pos), pos) ++ future),
        Drain.line_view(len, Sse.line.got(a, len, False{}, left))),
      frame_view(pending_normal(other_cr, Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(b, next_pos), next_pos) ++ ""),
        Drain.line_view(other, Sse.line.got(b, other, False{}, right))),
      continuation_view("", Drain.line_view(other, Sse.line.got(b, next_pos, other_cr, right))),
      frame_views_related(
        pending_normal(cr, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(a, pos), pos) ++ future),
        pending_normal(other_cr, Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(b, next_pos), next_pos) ++ ""),
        Drain.line_view(len, Sse.line.got(a, len, False{}, left)),
        Drain.line_view(other, Sse.line.got(b, other, False{}, right)), same, views),
      Equal.sym(Budget.view_type(),
        continuation_view("", Drain.line_view(other, Sse.line.got(b, next_pos, other_cr, right))),
        frame_view(pending_normal(other_cr, Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(b, next_pos), next_pos) ++ ""),
          Drain.line_view(other, Sse.line.got(b, other, False{}, right))),
        right_frame))),
    new_left_valid, new_right_valid)

def got_relation_reframe(+future: String, +len: U32, +other: U32, -a: Array<U32>, -b: Array<U32>,
  +pos: U32, +next_pos: U32, +cr: Bool, +other_cr: Bool,
  left: Sse.St & Maybe<&1, Sse.Message>, right: Sse.St & Maybe<&1, Sse.Message>, +limit: Nat,
  same: {pending_normal(cr, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(a, pos), pos) ++ future) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(b, next_pos), next_pos) ++ "") : Bool & String},
  left_buffer: Drain.buffer_valid(len, a, pos, pos, limit),
  right_buffer: Drain.buffer_valid(other, b, next_pos, next_pos, limit),
  original: Drain.line_relation(len, other,
    Sse.line.got(a, len, False{}, left), Sse.line.got(b, other, False{}, right), limit)) ->
  continuation_line_relation(future, len, other,
    Sse.line.got(a, pos, cr, left), Sse.line.got(b, next_pos, other_cr, right), limit):
  (views, left_valid, right_valid) = original
  got_relation_reframe_finish(future, len, other, a, b, pos, next_pos, cr, other_cr, left, right, limit, same, views,
    got_reframe_facts(left, future, len, a, pos, cr, limit, left_valid, left_buffer),
    got_reframe_facts(right, "", other, b, next_pos, other_cr, limit, right_valid, right_buffer))

def blank_body_continuation(+future: String, +text: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32,
  +s: U32, +t: U32, +e: U32, +f: U32, +pos: U32, +next_pos: U32, +cr: Bool, +other_cr: Bool,
  st: Sse.St, next: Sse.St, +limit: Nat,
  left_shapes: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)) &
    Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shapes: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)) &
    Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(3n, limit),
  pl: MNat.le(U32.to_nat(pos), U32.to_nat(len)), qo: MNat.le(U32.to_nat(next_pos), U32.to_nat(other)),
  same: {pending_normal(cr, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos) ++ future) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos)) : Bool & String},
  left_state: Field.state_snapshot(name, text, id, retry, st, limit),
  right_state: Field.state_snapshot(name, text, id, retry, next, limit)) ->
  continuation_line_relation(future, len, other,
    Sse.line.body(True{}, Tree.reify(U32, a), len, s, e, pos, cr, st),
    Sse.line.body(True{}, Tree.reify(U32, b), other, t, f, next_pos, other_cr, next), limit):
  (left_buffer_shape, left_dispatch_shape) = left_shapes
  (right_buffer_shape, right_dispatch_shape) = right_shapes
  got_relation_reframe(future, len, other, Tree.reify(U32, a), Tree.reify(U32, b), pos, next_pos, cr, other_cr,
    Sse.dispatch(st), Sse.dispatch(next), limit,
    Equal.trans(Bool & String,
      pending_normal(cr, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos) ++ future),
      pending_normal(other_cr, Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos)),
      pending_normal(other_cr, Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos) ++ ""),
      same, Equal.cong(String, Bool & String, pending_normal(other_cr),
        Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos),
        Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos) ++ "",
        Equal.sym(String, Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos) ++ "",
          Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos),
          Model.append_nil(Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos))))),
    (a, "", Drain.restarted_tail(len, a, pos), {==}, Drain.restarted_buffer(len, a, pos, limit, left_buffer_shape, hl, pl)),
    (b, "", Drain.restarted_tail(other, b, next_pos), {==}, Drain.restarted_buffer(other, b, next_pos, limit, right_buffer_shape, hr, qo)),
    State.blank_body_refines(State.Scanner{a, len, s, False{}}, State.Scanner{b, other, t, False{}},
      e, f, len, other, False{}, text, name, id, retry, st, next, limit,
      left_dispatch_shape, right_dispatch_shape, hl, hr, hu, bound, MNat.le_refl(U32.to_nat(len)), MNat.le_refl(U32.to_nat(other)),
      Equal.trans(String,
        Buffer.observed(U32.to_nat((len - len : U32)), Bytes.peek(Tree.reify(U32, a), len), len), "",
        Buffer.observed(U32.to_nat((other - other : U32)), Bytes.peek(Tree.reify(U32, b), other), other),
        terminal_unread(len, a), Equal.sym(String,
          Buffer.observed(U32.to_nat((other - other : U32)), Bytes.peek(Tree.reify(U32, b), other), other), "",
          terminal_unread(other, b))), left_state, right_state))

def blank_continuation_snapshot(+future: String, +text: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32,
  +pos: U32, +next_pos: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St, +limit: Nat,
  left_shapes: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)) &
    Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shapes: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)) &
    Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(3n, limit),
  pl: MNat.le(U32.to_nat(pos), U32.to_nat(len)), qo: MNat.le(U32.to_nat(next_pos), U32.to_nat(other)),
  same: {pending_normal(cr, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos) ++ future) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos)) : Bool & String},
  left_state: Field.state_snapshot(name, text, id, retry, st, limit),
  right_state: Field.state_snapshot(name, text, id, retry, next, limit)) ->
  continuation_line_relation(future, len, other,
    Sse.line.got(Tree.reify(U32, a), pos, cr, Sse.dispatch(st)),
    Sse.line.got(Tree.reify(U32, b), next_pos, other_cr, Sse.dispatch(next)), limit):
  (+data_len, +src, left_eq, left_data_shape, left_length, left_bound, left_reads) = left_state
  (+other_len, +dst, right_eq, right_data_shape, right_length, right_bound, right_reads) = right_state
  continuation_line_transport(future, len, other,
    Sse.line.got(Tree.reify(U32, a), pos, cr, Sse.dispatch(st)),
    Sse.line.got(Tree.reify(U32, b), next_pos, other_cr, Sse.dispatch(next)),
    Sse.line.got(Tree.reify(U32, a), pos, cr, Sse.dispatch(Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, src)}, id, retry})),
    Sse.line.got(Tree.reify(U32, b), next_pos, other_cr, Sse.dispatch(Sse.St{name, Bytes.Bytes{other_len, Tree.reify(U32, dst)}, id, retry})), limit,
    Equal.cong(Sse.St, Sse.Line, state => Sse.line.got(Tree.reify(U32, a), pos, cr, Sse.dispatch(state)),
      st, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, src)}, id, retry}, left_eq),
    Equal.cong(Sse.St, Sse.Line, state => Sse.line.got(Tree.reify(U32, b), next_pos, other_cr, Sse.dispatch(state)),
      next, Sse.St{name, Bytes.Bytes{other_len, Tree.reify(U32, dst)}, id, retry}, right_eq),
    blank_body_continuation(future, text, name, id, retry, a, b, len, other, 0, 0, 0, 0, pos, next_pos, cr, other_cr,
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, src)}, id, retry},
      Sse.St{name, Bytes.Bytes{other_len, Tree.reify(U32, dst)}, id, retry}, limit,
      left_shapes, right_shapes, hl, hr, hu, bound, pl, qo, same,
      (data_len, src, {==}, left_data_shape, left_length, left_bound, left_reads),
      (other_len, dst, {==}, right_data_shape, right_length, right_bound, right_reads)))

def line_cr_cut_lf_blank(+future: String, +text: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +cr: Bool, -st: Sse.St, -next: Sse.St, +limit: Nat,
  left_shapes: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)) &
    Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shapes: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)) &
    Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(3n, limit),
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), +fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  left_scan: {Refinement.eol_index(U32.to_nat((len - s : U32)), a, s) == e : U32},
  right_scan: {Refinement.eol_index(U32.to_nat((other - t : U32)), b, t) == f : U32},
  left_cr: {Model.peek(a, e) == 13 : U32}, right_cr: {Model.peek(b, f) == 13 : U32},
  pending: {U32.is_lt((e + 1 : U32), len) == False{} : Bool},
  +more: {U32.is_lt((f + 1 : U32), other) == True{} : Bool},
  right_lf: {Model.peek(b, (f + 1 : U32)) == 10 : U32},
  left_blank: {U32.is_eq(s, e) == True{} : Bool}, right_blank: {U32.is_eq(t, f) == True{} : Bool},
  same: {pending_normal(True{}, Buffer.observed(U32.to_nat((len - (e + 1 : U32) : U32)),
      Bytes.peek(Tree.reify(U32, a), (e + 1 : U32)), (e + 1 : U32)) ++ future) ==
    pending_normal(False{}, Buffer.observed(U32.to_nat((other - (f + 2 : U32) : U32)),
      Bytes.peek(Tree.reify(U32, b), (f + 2 : U32)), (f + 2 : U32))) : Bool & String},
  left_state: Field.state_snapshot(name, text, id, retry, st, limit),
  right_state: Field.state_snapshot(name, text, id, retry, next, limit)) ->
  continuation_line_relation(future, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  +left_bound = MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit,
    MNat.le_add_right(U32.to_nat(len), 3n), hl)
  +right_bound = MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit,
    MNat.le_add_right(U32.to_nat(other), 3n), hr)
  continuation_line_transport(future, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next),
    Sse.line.got(Tree.reify(U32, a), (e + 1 : U32), True{}, Sse.dispatch(st)),
    Sse.line.got(Tree.reify(U32, b), (f + 2 : U32), False{}, Sse.dispatch(next)), limit,
    State.scanner_cr_pending_blank(State.Scanner{a, len, s, cr}, e, st, left_scan, el, left_cr, pending, left_blank),
    State.scanner_cr_followed_blank(State.Scanner{b, other, t, cr}, f, next, right_scan, fo, right_cr, more, right_lf, right_blank),
    blank_continuation_snapshot(future, text, name, id, retry, a, b, len, other, (e + 1 : U32), (f + 2 : U32),
      True{}, False{}, st, next, limit, left_shapes, right_shapes, hl, hr, hu, bound,
      Pair.snd(MNat.le(U32.to_nat(e), U32.to_nat((e + 1 : U32))), MNat.le(U32.to_nat((e + 1 : U32)), U32.to_nat(len)),
        Drain.cursor_step(e, len, limit, el, left_bound, hu)),
      Pair.snd(MNat.le(U32.to_nat((f + 1 : U32)), U32.to_nat((f + 2 : U32))), MNat.le(U32.to_nat((f + 2 : U32)), U32.to_nat(other)),
        Budget.cursor_one_two(f, other, limit, fo, right_bound, hu, more)), same, left_state, right_state))

def terminal_unread_at(+len: U32, +src: Tree.Tree<U32>, +pos: U32, end: {pos == len : U32}) ->
  {Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, src), pos), pos) == "" : String}:
  %Equal.sym(U32, pos, len, end) :
    {Buffer.observed(U32.to_nat((len - _ : U32)), Bytes.peek(Tree.reify(U32, src), _), _) == "" : String}
  terminal_unread(len, src)

def cut_lf_normal(+len: U32, +a: Tree.Tree<U32>, +pos: U32,
  +other: U32, +b: Tree.Tree<U32>, +next_pos: U32, +tail: String, +limit: Nat,
  end: {pos == len : U32}, before: MNat.lt(U32.to_nat(next_pos), U32.to_nat(other)),
  hr: MNat.lt(U32.to_nat(other), limit), hu: MNat.le(limit, Lemmas.pow2(32n)),
  original: {Buffer.observed(U32.to_nat((other - next_pos : U32)),
    Bytes.peek(Tree.reify(U32, b), next_pos), next_pos) == SCon{Chr{10}, tail} : String}) ->
  {pending_normal(True{}, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos) ++ SCon{Chr{10}, tail}) ==
    pending_normal(False{}, Buffer.observed(U32.to_nat((other - (next_pos + 1 : U32) : U32)),
      Bytes.peek(Tree.reify(U32, b), (next_pos + 1 : U32)), (next_pos + 1 : U32))) : Bool & String}:
  Equal.trans(Bool & String,
    pending_normal(True{}, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos) ++ SCon{Chr{10}, tail}),
    (False{}, tail),
    pending_normal(False{}, Buffer.observed(U32.to_nat((other - (next_pos + 1 : U32) : U32)),
      Bytes.peek(Tree.reify(U32, b), (next_pos + 1 : U32)), (next_pos + 1 : U32))),
    Equal.cong(String, Bool & String, text => pending_normal(True{}, text ++ SCon{Chr{10}, tail}),
      Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos), "",
      terminal_unread_at(len, a, pos, end)),
    Equal.sym(Bool & String,
      pending_normal(False{}, Buffer.observed(U32.to_nat((other - (next_pos + 1 : U32) : U32)),
        Bytes.peek(Tree.reify(U32, b), (next_pos + 1 : U32)), (next_pos + 1 : U32))), (False{}, tail),
      Equal.cong(String, Bool & String, pending_normal(False{}),
        Buffer.observed(U32.to_nat((other - (next_pos + 1 : U32) : U32)),
          Bytes.peek(Tree.reify(U32, b), (next_pos + 1 : U32)), (next_pos + 1 : U32)), tail,
        Pair.snd({Model.peek(b, next_pos) == 10 : U32},
          {Buffer.observed(U32.to_nat((other - (next_pos + 1 : U32) : U32)),
            Bytes.peek(Tree.reify(U32, b), (next_pos + 1 : U32)), (next_pos + 1 : U32)) == tail : String},
          Drain.pending_observation(other, next_pos, b, tail, limit, before, hr, hu, original)))))

def cut_non_lf_normal(+len: U32, +a: Tree.Tree<U32>, +pos: U32,
  +other: U32, +b: Tree.Tree<U32>, +next_pos: U32, +c: U32, +tail: String,
  end: {pos == len : U32}, not_lf: {U32.is_eq(c, 10) == False{} : Bool},
  original: {Buffer.observed(U32.to_nat((other - next_pos : U32)),
    Bytes.peek(Tree.reify(U32, b), next_pos), next_pos) == SCon{Chr{c}, tail} : String}) ->
  {pending_normal(True{}, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos) ++ SCon{Chr{c}, tail}) ==
    pending_normal(False{}, Buffer.observed(U32.to_nat((other - next_pos : U32)),
      Bytes.peek(Tree.reify(U32, b), next_pos), next_pos)) : Bool & String}:
  Equal.trans(Bool & String,
    pending_normal(True{}, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos) ++ SCon{Chr{c}, tail}),
    pending_normal(True{}, SCon{Chr{c}, tail}),
    pending_normal(False{}, Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos)),
    Equal.cong(String, Bool & String, text => pending_normal(True{}, text ++ SCon{Chr{c}, tail}),
      Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos), "",
      terminal_unread_at(len, a, pos, end)),
    Equal.trans(Bool & String, pending_normal(True{}, SCon{Chr{c}, tail}), (False{}, SCon{Chr{c}, tail}),
      pending_normal(False{}, Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos)),
      pending_non_lf_normal(c, tail, not_lf),
      Equal.sym(Bool & String,
        pending_normal(False{}, Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos)),
        (False{}, SCon{Chr{c}, tail}),
        Equal.cong(String, Bool & String, pending_normal(False{}),
          Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos),
          SCon{Chr{c}, tail}, original))))

def end_not_before(+pos: U32, +len: U32, end: {pos == len : U32}) ->
  {U32.is_lt(pos, len) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(pos, len), U32.is_lt(len, len), False{},
    Equal.cong(U32, Bool, value => U32.is_lt(value, len), pos, len, end),
    Equal.trans(Bool, U32.is_lt(len, len), Nat.is_lt(U32.to_nat(len), U32.to_nat(len)), False{},
      Lemmas.u32_is_lt_nat(len, len), MNat.not_lt_of_le(U32.to_nat(len), U32.to_nat(len), MNat.le_refl(U32.to_nat(len)))))

def line_cr_cut_non_lf_blank(+text: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +c: U32, +tail: String, +cr: Bool, -st: Sse.St, -next: Sse.St, +limit: Nat,
  left_shapes: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)) &
    Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shapes: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)) &
    Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(3n, limit),
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), +fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  left_scan: {Refinement.eol_index(U32.to_nat((len - s : U32)), a, s) == e : U32},
  right_scan: {Refinement.eol_index(U32.to_nat((other - t : U32)), b, t) == f : U32},
  left_cr: {Model.peek(a, e) == 13 : U32}, right_cr: {Model.peek(b, f) == 13 : U32},
  +end: {(e + 1 : U32) == len : U32},
  +more: {U32.is_lt((f + 1 : U32), other) == True{} : Bool},
  +not_lf: {U32.is_eq(c, 10) == False{} : Bool},
  left_blank: {U32.is_eq(s, e) == True{} : Bool}, right_blank: {U32.is_eq(t, f) == True{} : Bool},
  +original: {Buffer.observed(U32.to_nat((other - (f + 1 : U32) : U32)),
    Bytes.peek(Tree.reify(U32, b), (f + 1 : U32)), (f + 1 : U32)) == SCon{Chr{c}, tail} : String},
  left_state: Field.state_snapshot(name, text, id, retry, st, limit),
  right_state: Field.state_snapshot(name, text, id, retry, next, limit)) ->
  continuation_line_relation(SCon{Chr{c}, tail}, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  +left_bound = MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit,
    MNat.le_add_right(U32.to_nat(len), 3n), hl)
  +right_bound = MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit,
    MNat.le_add_right(U32.to_nat(other), 3n), hr)
  +head = Pair.fst({Model.peek(b, (f + 1 : U32)) == c : U32},
    {Buffer.observed(String.length(tail), Bytes.peek(Tree.reify(U32, b), ((f + 1 : U32) + 1 : U32)), ((f + 1 : U32) + 1 : U32)) == tail : String},
    Next.observed_cons_parts(tail, c, b, (f + 1 : U32), other,
      Next.observed_width(SCon{Chr{c}, tail}, b, (f + 1 : U32), other, original), original))
  continuation_line_transport(SCon{Chr{c}, tail}, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next),
    Sse.line.got(Tree.reify(U32, a), (e + 1 : U32), True{}, Sse.dispatch(st)),
    Sse.line.got(Tree.reify(U32, b), (f + 1 : U32), False{}, Sse.dispatch(next)), limit,
    State.scanner_cr_pending_blank(State.Scanner{a, len, s, cr}, e, st, left_scan, el, left_cr, end_not_before((e + 1 : U32), len, end), left_blank),
    State.scanner_cr_non_lf_blank(State.Scanner{b, other, t, cr}, f, next, right_scan, fo, right_cr, more,
      Equal.trans(Bool, U32.is_eq(Model.peek(b, (f + 1 : U32)), 10), U32.is_eq(c, 10), False{},
        Equal.cong(U32, Bool, value => U32.is_eq(value, 10), Model.peek(b, (f + 1 : U32)), c, head), not_lf), right_blank),
    blank_continuation_snapshot(SCon{Chr{c}, tail}, text, name, id, retry, a, b, len, other, (e + 1 : U32), (f + 1 : U32),
      True{}, False{}, st, next, limit, left_shapes, right_shapes, hl, hr, hu, bound,
      Pair.snd(MNat.le(U32.to_nat(e), U32.to_nat((e + 1 : U32))), MNat.le(U32.to_nat((e + 1 : U32)), U32.to_nat(len)),
        Drain.cursor_step(e, len, limit, el, left_bound, hu)),
      Pair.snd(MNat.le(U32.to_nat(f), U32.to_nat((f + 1 : U32))), MNat.le(U32.to_nat((f + 1 : U32)), U32.to_nat(other)),
        Drain.cursor_step(f, other, limit, fo, right_bound, hu)),
      cut_non_lf_normal(len, a, (e + 1 : U32), other, b, (f + 1 : U32), c, tail, end, not_lf, original), left_state, right_state))

def cursor_chain(+pos: U32, +first: U32, +second: U32, +total: U32,
  +sum: {Nat.add(U32.to_nat(first), U32.to_nat(second)) == U32.to_nat(total) : Nat},
  +bound: MNat.lt(Nat.add(U32.to_nat(pos), U32.to_nat(total)), Lemmas.pow2(32n))) ->
  {((pos + first : U32) + second : U32) == (pos + total : U32) : U32}:
  +before = Lemmas.u32_add_nat(pos, first,
    MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(pos), U32.to_nat(first)),
      Nat.add(U32.to_nat(pos), U32.to_nat(total)), Lemmas.pow2(32n),
      MNat.add_le_add_left(U32.to_nat(first), U32.to_nat(total), U32.to_nat(pos),
        (%sum : MNat.le(U32.to_nat(first), _); MNat.le_add_right(U32.to_nat(first), U32.to_nat(second)))), bound))
  +combined = Equal.trans(Nat, Nat.add(U32.to_nat((pos + first : U32)), U32.to_nat(second)),
    Nat.add(Nat.add(U32.to_nat(pos), U32.to_nat(first)), U32.to_nat(second)),
    Nat.add(U32.to_nat(pos), U32.to_nat(total)),
    Equal.cong(Nat, Nat, value => Nat.add(value, U32.to_nat(second)),
      U32.to_nat((pos + first : U32)), Nat.add(U32.to_nat(pos), U32.to_nat(first)), before),
    Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(pos), U32.to_nat(first)), U32.to_nat(second)),
      Nat.add(U32.to_nat(pos), Nat.add(U32.to_nat(first), U32.to_nat(second))),
      Nat.add(U32.to_nat(pos), U32.to_nat(total)),
      MNat.add_assoc(U32.to_nat(pos), U32.to_nat(first), U32.to_nat(second)),
      Equal.cong(Nat, Nat, Nat.add(U32.to_nat(pos)),
        Nat.add(U32.to_nat(first), U32.to_nat(second)), U32.to_nat(total), sum)))
  Lemmas.u32_to_nat_inj(((pos + first : U32) + second : U32), (pos + total : U32),
    Equal.trans(Nat, U32.to_nat(((pos + first : U32) + second : U32)),
      Nat.add(U32.to_nat((pos + first : U32)), U32.to_nat(second)), U32.to_nat((pos + total : U32)),
      Lemmas.u32_add_nat((pos + first : U32), second,
        (%Equal.sym(Nat, Nat.add(U32.to_nat((pos + first : U32)), U32.to_nat(second)),
          Nat.add(U32.to_nat(pos), U32.to_nat(total)), combined) : MNat.lt(_, Lemmas.pow2(32n)); bound)),
      Equal.trans(Nat, Nat.add(U32.to_nat((pos + first : U32)), U32.to_nat(second)),
        Nat.add(U32.to_nat(pos), U32.to_nat(total)), U32.to_nat((pos + total : U32)), combined,
        Equal.sym(Nat, U32.to_nat((pos + total : U32)), Nat.add(U32.to_nat(pos), U32.to_nat(total)),
          Lemmas.u32_add_nat(pos, total, bound)))))



# Keep the bound abstract: https://github.com/bendlang/bend/issues/1071.
def cursor_chain_limited(+pos: U32, +first: U32, +second: U32, +total: U32, +limit: Nat,
  upper: MNat.le(limit, Lemmas.pow2(32n)),
  sum: {Nat.add(U32.to_nat(first), U32.to_nat(second)) == U32.to_nat(total) : Nat},
  bound: MNat.lt(Nat.add(U32.to_nat(pos), U32.to_nat(total)), limit)) ->
  {((pos + first : U32) + second : U32) == (pos + total : U32) : U32}:
  cursor_chain(pos, first, second, total, sum,
    MNat.lt_of_lt_of_le(Nat.add(U32.to_nat(pos), U32.to_nat(total)), limit, Lemmas.pow2(32n), bound, upper))

def cursor_two_steps(+pos: U32, +limit: Nat, upper: MNat.le(limit, Lemmas.pow2(32n)),
  bound: MNat.lt(Nat.add(U32.to_nat(pos), 2n), limit)) ->
  {((pos + 1 : U32) + 1 : U32) == (pos + 2 : U32) : U32}:
  cursor_chain_limited(pos, 1, 1, 2, limit, upper, {==}, bound)

def cursor_crlf_next(+pos: U32, +len: U32, +limit: Nat,
  before: MNat.lt(U32.to_nat(pos), U32.to_nat(len)),
  +hl: MNat.lt(U32.to_nat(len), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  more: {U32.is_lt((pos + 1 : U32), len) == True{} : Bool}) ->
  {((pos + 1 : U32) + 1 : U32) == (pos + 2 : U32) : U32}:
  cursor_two_steps(pos, limit, hu,
    MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(pos), 2n), U32.to_nat(len), limit,
      State.crlf_upper(pos, len, limit, before, hl, hu, more), hl))

def cut_lf_normal_two(+len: U32, +a: Tree.Tree<U32>, +pos: U32,
  +other: U32, +b: Tree.Tree<U32>, +f: U32, +tail: String, +limit: Nat,
  end: {pos == len : U32}, +before: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  +hr: MNat.lt(U32.to_nat(other), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +more: {U32.is_lt((f + 1 : U32), other) == True{} : Bool},
  original: {Buffer.observed(U32.to_nat((other - (f + 1 : U32) : U32)),
    Bytes.peek(Tree.reify(U32, b), (f + 1 : U32)), (f + 1 : U32)) == SCon{Chr{10}, tail} : String}) ->
  {pending_normal(True{}, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos) ++ SCon{Chr{10}, tail}) ==
    pending_normal(False{}, Buffer.observed(U32.to_nat((other - (f + 2 : U32) : U32)),
      Bytes.peek(Tree.reify(U32, b), (f + 2 : U32)), (f + 2 : U32))) : Bool & String}:
  Equal.trans(Bool & String,
    pending_normal(True{}, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos) ++ SCon{Chr{10}, tail}),
    pending_normal(False{}, Buffer.observed(U32.to_nat((other - ((f + 1 : U32) + 1 : U32) : U32)),
      Bytes.peek(Tree.reify(U32, b), ((f + 1 : U32) + 1 : U32)), ((f + 1 : U32) + 1 : U32))),
    pending_normal(False{}, Buffer.observed(U32.to_nat((other - (f + 2 : U32) : U32)),
      Bytes.peek(Tree.reify(U32, b), (f + 2 : U32)), (f + 2 : U32))),
    cut_lf_normal(len, a, pos, other, b, (f + 1 : U32), tail, limit, end,
      Equal.trans(Bool, Nat.is_lt(U32.to_nat((f + 1 : U32)), U32.to_nat(other)), U32.is_lt((f + 1 : U32), other), True{},
        Equal.sym(Bool, U32.is_lt((f + 1 : U32), other), Nat.is_lt(U32.to_nat((f + 1 : U32)), U32.to_nat(other)),
          Lemmas.u32_is_lt_nat((f + 1 : U32), other)), more),
      hr, hu, original),
    Equal.cong(U32, Bool & String,
      next_pos => pending_normal(False{}, Buffer.observed(U32.to_nat((other - next_pos : U32)),
        Bytes.peek(Tree.reify(U32, b), next_pos), next_pos)),
      ((f + 1 : U32) + 1 : U32), (f + 2 : U32), cursor_crlf_next(f, other, limit, before, hr, hu, more)))

def line_cr_cut_lf_blank_inputs(+text: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +tail: String, +cr: Bool, -st: Sse.St, -next: Sse.St, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), +fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  left_scan: {Refinement.eol_index(U32.to_nat((len - s : U32)), a, s) == e : U32},
  right_scan: {Refinement.eol_index(U32.to_nat((other - t : U32)), b, t) == f : U32},
  left_cr: {Model.peek(a, e) == 13 : U32}, right_cr: {Model.peek(b, f) == 13 : U32},
  +end: {(e + 1 : U32) == len : U32},
  +more: {U32.is_lt((f + 1 : U32), other) == True{} : Bool},
  left_blank: {U32.is_eq(s, e) == True{} : Bool}, right_blank: {U32.is_eq(t, f) == True{} : Bool},
  +original: {Buffer.observed(U32.to_nat((other - (f + 1 : U32) : U32)),
    Bytes.peek(Tree.reify(U32, b), (f + 1 : U32)), (f + 1 : U32)) == SCon{Chr{10}, tail} : String},
  left_state: Field.state_snapshot(name, text, id, retry, st, limit),
  right_state: Field.state_snapshot(name, text, id, retry, next, limit)) ->
  continuation_line_relation(SCon{Chr{10}, tail}, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  +right_bound = MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit,
    MNat.le_add_right(U32.to_nat(other), 3n), hr)
  line_cr_cut_lf_blank(SCon{Chr{10}, tail}, text, name, id, retry, a, b, len, other, s, t, e, f, cr, st, next, limit,
    Bound.shape_copy(Local.depth(Local.words(len)), Model.as_bits(a), left_shape),
    Bound.shape_copy(Local.depth(Local.words(other)), Model.as_bits(b), right_shape),
    hl, hr, hu,
    MNat.lt_of_le_of_lt(3n, Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_left(3n, U32.to_nat(len)), hl),
    el, fo, left_scan, right_scan, left_cr, right_cr, end_not_before((e + 1 : U32), len, end), more,
    Pair.fst({Model.peek(b, (f + 1 : U32)) == 10 : U32},
      {Buffer.observed(String.length(tail), Bytes.peek(Tree.reify(U32, b), ((f + 1 : U32) + 1 : U32)), ((f + 1 : U32) + 1 : U32)) == tail : String},
      Next.observed_cons_parts(tail, 10, b, (f + 1 : U32), other,
        Next.observed_width(SCon{Chr{10}, tail}, b, (f + 1 : U32), other, original), original)),
    left_blank, right_blank,
    cut_lf_normal_two(len, a, (e + 1 : U32), other, b, f, tail, limit, end, fo, right_bound, hu, more, original),
    left_state, right_state)

def line_mass_snapshot(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +src: Tree.Tree<U32>, +len: U32, +pos: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: MNat.le(limit, Lemmas.pow2(32n)),
  lower: MNat.le(U32.to_nat(pos), U32.to_nat(len)),
  reserved: Budget.line_reserved(len, Sse.LMore{Tree.reify(U32, src), pos, cr, st}, limit),
  snapshots: Field.state_snapshot(name, old, id, retry, st, limit) &
    Field.state_snapshot(name, old, id, retry, st, limit)) ->
  MNat.le(Budget.line_mass(len, Sse.line(Tree.reify(U32, src), len, pos, pos, cr, st)),
    Budget.line_mass(len, Sse.LMore{Tree.reify(U32, src), pos, cr, st})):
  (size_snapshot, step_snapshot) = snapshots
  +size = Budget.snapshot_size(name, old, id, retry, st, limit, size_snapshot)
  %Equal.sym(Nat, Budget.state_size(st), String.length(old), size) :
    MNat.le(Budget.line_mass(len, Sse.line(Tree.reify(U32, src), len, pos, pos, cr, st)),
      Nat.add(_, U32.to_nat((len - pos : U32))))
  Budget.line_mass_bounded(old, name, id, retry, src, len, pos, cr, st, limit, hl, hu, lower,
    (%size : MNat.lt(Nat.add(Nat.add(Nat.add(_, U32.to_nat((len - pos : U32))), 1n), 3n), limit); reserved),
    step_snapshot)

def line_mass_nonincreasing(+len: U32, -a: Array<U32>, +pos: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserved: Budget.line_reserved(len, Sse.LMore{a, pos, cr, st}, limit),
  valid: Drain.line_valid(len, Sse.LMore{a, pos, cr, st}, limit)) ->
  MNat.le(Budget.line_mass(len, Sse.line(a, len, pos, pos, cr, st)), Budget.line_mass(len, Sse.LMore{a, pos, cr, st})):
  ((+src, prefix, tail, eq, shape, hl, lower, upper, prefix_length, tail_length, reads, clean),
    +name, +old, +id, +retry, state) = valid
  %Equal.sym(Array<U32>, a, Tree.reify(U32, src), eq) :
    MNat.le(Budget.line_mass(len, Sse.line(_, len, pos, pos, cr, st)), Budget.line_mass(len, Sse.LMore{_, pos, cr, st}))
  line_mass_snapshot(old, name, id, retry, src, len, pos, cr, st, limit, hl, hu, upper, reserved,
    Budget.snapshot_copy(old, name, id, retry, st, limit, state))

def seed_line_step(seed: ReaderSeed) -> Sse.Line:
  ReaderSeed{+len, src, +pos, seen, cr, name, data_len, data, id, retry} = seed
  Sse.line(Tree.reify(U32, src), len, pos, pos, cr,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry})

def loop_mass_seed_step(+fuel: Nat, +seed: ReaderSeed, +limit: Nat,
  ih: @line: Sse.Line -> Drain.line_valid(seed_length(seed), line, limit) ->
    Budget.line_reserved(seed_length(seed), line, limit) ->
    MNat.le(Budget.line_mass(seed_length(seed), Budget.result_line(Sse.loop(fuel, line, seed_length(seed)))),
      Budget.line_mass(seed_length(seed), line)),
  mass: MNat.le(Budget.line_mass(seed_length(seed), seed_line_step(seed)),
    Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed)))),
  certificate: Drain.line_valid(seed_length(seed), seed_line_step(seed), limit) &
    Budget.line_reserved(seed_length(seed), seed_line_step(seed), limit) &
    Budget.line_progress(Budget.line_position(reader_line(seed_reader(seed))), seed_length(seed), seed_line_step(seed))) ->
  MNat.le(Budget.line_mass(seed_length(seed), Budget.result_line(Sse.loop(fuel, seed_line_step(seed), seed_length(seed)))),
    Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed)))):
  (valid, reserved, progress) = certificate
  MNat.le_trans(Budget.line_mass(seed_length(seed), Budget.result_line(Sse.loop(fuel, seed_line_step(seed), seed_length(seed)))),
    Budget.line_mass(seed_length(seed), seed_line_step(seed)), Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed))),
    ih(seed_line_step(seed), valid, reserved), mass)


def seed_line_mass(+seed: ReaderSeed, +limit: Nat, hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserved: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  valid: Drain.line_valid(seed_length(seed), reader_line(seed_reader(seed)), limit)) ->
  MNat.le(Budget.line_mass(seed_length(seed), seed_line_step(seed)),
    Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed)))):
  match seed:
    case ReaderSeed{+len, +src, +pos, +seen, +cr, +name, +data_len, +data, +id, +retry}:
      line_mass_nonincreasing(len, Tree.reify(U32, src), pos, cr,
        Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit, hu, reserved, valid)

def seed_line_certificate(+seed: ReaderSeed, +limit: Nat, hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserved: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  valid: Drain.line_valid(seed_length(seed), reader_line(seed_reader(seed)), limit)) ->
  Drain.line_valid(seed_length(seed), seed_line_step(seed), limit) &
    Budget.line_reserved(seed_length(seed), seed_line_step(seed), limit) &
    Budget.line_progress(Budget.line_position(reader_line(seed_reader(seed))), seed_length(seed), seed_line_step(seed)):
  match seed:
    case ReaderSeed{+len, +src, +pos, +seen, +cr, +name, +data_len, +data, +id, +retry}:
      Budget.step_preserves(len, Tree.reify(U32, src), pos, cr,
        Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit, hu, reserved, valid)

def loop_mass_seed_copies(+fuel: Nat, +seed: ReaderSeed, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserves: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit) &
    Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  ih: @line: Sse.Line -> Drain.line_valid(seed_length(seed), line, limit) ->
    Budget.line_reserved(seed_length(seed), line, limit) ->
    MNat.le(Budget.line_mass(seed_length(seed), Budget.result_line(Sse.loop(fuel, line, seed_length(seed)))),
      Budget.line_mass(seed_length(seed), line)),
  copies: Drain.line_valid(seed_length(seed), reader_line(seed_reader(seed)), limit) &
    Drain.line_valid(seed_length(seed), reader_line(seed_reader(seed)), limit)) ->
  MNat.le(Budget.line_mass(seed_length(seed), Budget.result_line(Sse.loop(fuel, seed_line_step(seed), seed_length(seed)))),
    Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed)))):
  (mass_reserve, step_reserve) = reserves
  (mass_valid, step_valid) = copies
  loop_mass_seed_step(fuel, seed, limit, ih,
    seed_line_mass(seed, limit, hu, mass_reserve, mass_valid),
    seed_line_certificate(seed, limit, hu, step_reserve, step_valid))
def loop_mass_from_valid(+fuel: Nat, +len: U32, +pos: U32, +cr: Bool, -st: Sse.St, -a: Array<U32>, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), reserved: Budget.line_reserved(len, Sse.LMore{a, pos, cr, st}, limit),
  ih: @line: Sse.Line -> Drain.line_valid(len, line, limit) -> Budget.line_reserved(len, line, limit) ->
    MNat.le(Budget.line_mass(len, Budget.result_line(Sse.loop(fuel, line, len))), Budget.line_mass(len, line)),
  valid: Drain.line_valid(len, Sse.LMore{a, pos, cr, st}, limit)) ->
  MNat.le(Budget.line_mass(len, Budget.result_line(Sse.loop(fuel, Sse.line(a, len, pos, pos, cr, st), len))),
    Budget.line_mass(len, Sse.LMore{a, pos, cr, st})):
  ((+src, prefix, tail, +ea, buffer), +name, +old, +id, +retry, +data_len, +data, +eq, shape, length, bound, reads) = valid
  %Equal.sym(Array<U32>, a, Tree.reify(U32, src), ea) :
    MNat.le(Budget.line_mass(len, Budget.result_line(Sse.loop(fuel, Sse.line(_, len, pos, pos, cr, st), len))),
      Budget.line_mass(len, Sse.LMore{_, pos, cr, st}))
  %Equal.sym(Sse.St, st, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, eq) :
    MNat.le(Budget.line_mass(len, Budget.result_line(Sse.loop(fuel, Sse.line(Tree.reify(U32, src), len, pos, pos, cr, _), len))),
      Budget.line_mass(len, Sse.LMore{Tree.reify(U32, src), pos, cr, _}))
  loop_mass_seed_copies(fuel, ReaderSeed{len, src, pos, pos, cr, name, data_len, data, id, retry}, limit, hu,
    reserve_copies(Nat.add(U32.to_nat(data_len), U32.to_nat((len - pos : U32))), limit,
      (%eq : Budget.line_reserved(len, Sse.LMore{Tree.reify(U32, src), pos, cr, _}, limit);
       %ea : Budget.line_reserved(len, Sse.LMore{_, pos, cr, st}, limit); reserved)), ih,
    reader_valid_copy(len, Tree.reify(U32, src), pos, pos, cr,
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit,
      ((src, prefix, tail, {==}, buffer), name, old, id, retry, data_len, data, {==}, shape, length, bound, reads)))


def loop_mass_succ(+fuel: Nat, +len: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)),
  ih: @line: Sse.Line -> Drain.line_valid(len, line, limit) -> Budget.line_reserved(len, line, limit) ->
    MNat.le(Budget.line_mass(len, Budget.result_line(Sse.loop(fuel, line, len))), Budget.line_mass(len, line)),
  line: Sse.Line) ->
  Drain.line_valid(len, line, limit) -> Budget.line_reserved(len, line, limit) ->
    MNat.le(Budget.line_mass(len, Budget.result_line(Sse.loop(1n+fuel, line, len))), Budget.line_mass(len, line)):
  match line:
    case Sse.LMore{a, +pos, +cr, st}:
      valid => reserved => loop_mass_from_valid(fuel, len, pos, cr, st, a, limit, hu, reserved, ih, valid)
    case Sse.LWant{a, pos, cr, st}: valid => reserved => MNat.le_refl(Budget.line_mass(len, Sse.LWant{a, pos, cr, st}))
    case Sse.LGot{a, pos, cr, st, event}: valid => reserved => MNat.le_refl(Budget.line_mass(len, Sse.LGot{a, pos, cr, st, event}))

def loop_mass_zero(+len: U32, line: Sse.Line) ->
  MNat.le(Budget.line_mass(len, Budget.result_line(Sse.stop(line, len))), Budget.line_mass(len, line)):
  match line:
    case Sse.LMore{a, pos, cr, st}: MNat.le_refl(Budget.line_mass(len, Sse.LMore{a, pos, cr, st}))
    case Sse.LWant{a, pos, cr, st}: MNat.le_refl(Budget.line_mass(len, Sse.LWant{a, pos, cr, st}))
    case Sse.LGot{a, pos, cr, st, event}: MNat.le_refl(Budget.line_mass(len, Sse.LGot{a, pos, cr, st, event}))

def loop_mass(fuel: Nat, +len: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n))) ->
  @line: Sse.Line -> Drain.line_valid(len, line, limit) -> Budget.line_reserved(len, line, limit) ->
    MNat.le(Budget.line_mass(len, Budget.result_line(Sse.loop(fuel, line, len))), Budget.line_mass(len, line)):
  match fuel:
    case 0n:
      line => valid => reserved => loop_mass_zero(len, line)
    case 1n+ +p:
      line => loop_mass_succ(p, len, limit, hu, loop_mass(p, len, limit, hu), line)

def next_at_mass(+len: U32, -a: Array<U32>, +pos: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserved: Budget.line_reserved(len, Sse.LMore{a, pos, cr, st}, limit),
  valid: Drain.line_valid(len, Sse.LMore{a, pos, cr, st}, limit)) ->
  MNat.le(Budget.line_mass(len, Budget.result_line(Sse.next.at(len, pos, st, (a, pos, cr)))),
    Budget.line_mass(len, Sse.LMore{a, pos, cr, st})):
  loop_mass_from_valid(Nat.add(U32.to_nat((len - pos : U32)), 2n), len, pos, cr, st, a, limit, hu, reserved,
    loop_mass(Nat.add(U32.to_nat((len - pos : U32)), 2n), len, limit, hu), valid)

def future_reserve(+after: Nat, +before: Nat, +future: Nat, +limit: Nat,
  mass: MNat.le(after, before),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(before, future), 1n), 3n), limit)) ->
  MNat.lt(Nat.add(Nat.add(Nat.add(after, future), 1n), 3n), limit):
  MNat.lt_of_le_of_lt(Nat.add(Nat.add(Nat.add(after, future), 1n), 3n),
    Nat.add(Nat.add(Nat.add(before, future), 1n), 3n), limit,
    MNat.add_le_add_right(Nat.add(Nat.add(after, future), 1n), Nat.add(Nat.add(before, future), 1n), 3n,
      MNat.add_le_add_right(Nat.add(after, future), Nat.add(before, future), 1n,
        MNat.add_le_add_right(after, before, future, mass))), reserve)

def cut_suffix_input(+future: String, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +len: U32, +other: U32, +s: U32, +t: U32, +pos: U32, +next_pos: U32, +delta: Nat, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  sp: MNat.le(U32.to_nat(s), U32.to_nat(pos)), tq: MNat.le(U32.to_nat(t), U32.to_nat(next_pos)),
  pl: MNat.le(U32.to_nat(pos), U32.to_nat(len)), qo: MNat.le(U32.to_nat(next_pos), U32.to_nat(other)),
  hl: MNat.lt(U32.to_nat(len), limit), hr: MNat.lt(U32.to_nat(other), limit),
  starts: Offset.offset(delta, s, t), positions: Offset.offset(delta, pos, next_pos),
  end: {pos == len : U32},
  same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String}) ->
  {Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos) == future : String}:
  Equal.trans(String,
    Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos),
    Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos) ++ future, future,
    Equal.sym(String,
      Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos) ++ future,
      Buffer.observed(U32.to_nat((other - next_pos : U32)), Bytes.peek(Tree.reify(U32, b), next_pos), next_pos),
      prefix_suffix_cursor(future, a, b, s, t, pos, next_pos, len, other, delta, limit,
        hu, sp, tq, pl, qo, hl, hr, starts, positions, same)),
    Equal.cong(String, String, value => value ++ future,
      Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos), "",
      terminal_unread_at(len, a, pos, end)))

def line_cr_cut_lf_field_inputs(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +tail: String, +cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +se: MNat.le(U32.to_nat(s), U32.to_nat(e)), +tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), +fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  +starts: Offset.offset(delta, s, t), +ends: Offset.offset(delta, e, f),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  left_scan: {Refinement.eol_index(U32.to_nat((len - s : U32)), a, s) == e : U32},
  right_scan: {Refinement.eol_index(U32.to_nat((other - t : U32)), b, t) == f : U32},
  left_cr: {Model.peek(a, e) == 13 : U32}, right_cr: {Model.peek(b, f) == 13 : U32},
  +end: {(e + 1 : U32) == len : U32},
  +more: {U32.is_lt((f + 1 : U32), other) == True{} : Bool},
  left_field: {U32.is_eq(s, e) == False{} : Bool}, right_field: {U32.is_eq(t, f) == False{} : Bool},
  +original: {Buffer.observed(U32.to_nat((other - (f + 1 : U32) : U32)),
    Bytes.peek(Tree.reify(U32, b), (f + 1 : U32)), (f + 1 : U32)) == SCon{Chr{10}, tail} : String},
  input: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ SCon{Chr{10}, tail} ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit)) ->
  continuation_line_relation(SCon{Chr{10}, tail}, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  +left_bound = MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit,
    MNat.le_add_right(U32.to_nat(len), 3n), hl)
  +right_bound = MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit,
    MNat.le_add_right(U32.to_nat(other), 3n), hr)
  continuation_line_transport(SCon{Chr{10}, tail}, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next),
    Sse.line.body(False{}, Tree.reify(U32, a), len, s, e, (e + 1 : U32), True{}, st),
    Sse.line.body(False{}, Tree.reify(U32, b), other, t, f, (f + 2 : U32), False{}, next), limit,
    Drain.line_scanned_cr_pending(a, len, s, e, cr, st, left_scan, el, left_cr,
      end_not_before((e + 1 : U32), len, end), left_field),
    State.scanner_cr_followed_field(State.Scanner{b, other, t, cr}, f, next, right_scan, fo, right_cr, more,
      Pair.fst({Model.peek(b, (f + 1 : U32)) == 10 : U32},
        {Buffer.observed(String.length(tail), Bytes.peek(Tree.reify(U32, b), ((f + 1 : U32) + 1 : U32)), ((f + 1 : U32) + 1 : U32)) == tail : String},
        Next.observed_cons_parts(tail, 10, b, (f + 1 : U32), other,
          Next.observed_width(SCon{Chr{10}, tail}, b, (f + 1 : U32), other, original), original)), right_field),
    field_continuation_refines(SCon{Chr{10}, tail}, old, name, id, retry, a, b, len, other, s, t, e, f,
      (e + 1 : U32), (f + 2 : U32), True{}, False{}, st, next, delta, limit, left_shape, right_shape, hl, hr, hu,
      se, tf, MNat.le_of_lt(U32.to_nat(e), U32.to_nat(len), el), MNat.le_of_lt(U32.to_nat(f), U32.to_nat(other), fo),
      Pair.snd(MNat.le(U32.to_nat(e), U32.to_nat((e + 1 : U32))), MNat.le(U32.to_nat((e + 1 : U32)), U32.to_nat(len)),
        Drain.cursor_step(e, len, limit, el, left_bound, hu)),
      Pair.snd(MNat.le(U32.to_nat((f + 1 : U32)), U32.to_nat((f + 2 : U32))), MNat.le(U32.to_nat((f + 2 : U32)), U32.to_nat(other)),
        Budget.cursor_one_two(f, other, limit, fo, right_bound, hu, more)),
      starts, ends,
      Refinement.accumulation_bound(String.length(old), U32.to_nat((e - s : U32)), U32.to_nat((len - s : U32)), limit,
        Refinement.prefix_length_le(s, e, len, se, MNat.le_of_lt(U32.to_nat(e), U32.to_nat(len), el)), reserve),
      left_state, right_state,
      prefix_body_at(SCon{Chr{10}, tail}, a, b, s, t, e, f, len, other, delta,
        se, tf, MNat.le_of_lt(U32.to_nat(e), U32.to_nat(len), el), starts, ends, input),
      cut_lf_normal_two(len, a, (e + 1 : U32), other, b, f, tail, limit, end, fo, right_bound, hu, more, original)))

def cut_next_input(+future: String, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  se: MNat.le(U32.to_nat(s), U32.to_nat(e)), tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), +fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  +hl: MNat.lt(U32.to_nat(len), limit), +hr: MNat.lt(U32.to_nat(other), limit),
  starts: Offset.offset(delta, s, t), ends: Offset.offset(delta, e, f),
  end: {(e + 1 : U32) == len : U32},
  same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String}) ->
  {Buffer.observed(U32.to_nat((other - (f + 1 : U32) : U32)),
    Bytes.peek(Tree.reify(U32, b), (f + 1 : U32)), (f + 1 : U32)) == future : String}:
  cut_suffix_input(future, a, b, len, other, s, t, (e + 1 : U32), (f + 1 : U32), delta, limit, hu,
    MNat.le_trans(U32.to_nat(s), U32.to_nat(e), U32.to_nat((e + 1 : U32)), se,
      Pair.fst(MNat.le(U32.to_nat(e), U32.to_nat((e + 1 : U32))), MNat.le(U32.to_nat((e + 1 : U32)), U32.to_nat(len)),
        Drain.cursor_step(e, len, limit, el, hl, hu))),
    MNat.le_trans(U32.to_nat(t), U32.to_nat(f), U32.to_nat((f + 1 : U32)), tf,
      Pair.fst(MNat.le(U32.to_nat(f), U32.to_nat((f + 1 : U32))), MNat.le(U32.to_nat((f + 1 : U32)), U32.to_nat(other)),
        Drain.cursor_step(f, other, limit, fo, hr, hu))),
    Pair.snd(MNat.le(U32.to_nat(e), U32.to_nat((e + 1 : U32))), MNat.le(U32.to_nat((e + 1 : U32)), U32.to_nat(len)),
      Drain.cursor_step(e, len, limit, el, hl, hu)),
    Pair.snd(MNat.le(U32.to_nat(f), U32.to_nat((f + 1 : U32))), MNat.le(U32.to_nat((f + 1 : U32)), U32.to_nat(other)),
      Drain.cursor_step(f, other, limit, fo, hr, hu)),
    hl, hr, starts, prefix_increment(delta, e, f, len, other, limit, el, fo, hl, hr, hu, ends), end, same)

def line_cr_cut_lf(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +tail: String, +cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +se: MNat.le(U32.to_nat(s), U32.to_nat(e)), +tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), +fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  +starts: Offset.offset(delta, s, t), +ends: Offset.offset(delta, e, f),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  +left_scan: {Refinement.eol_index(U32.to_nat((len - s : U32)), a, s) == e : U32},
  +right_scan: {Refinement.eol_index(U32.to_nat((other - t : U32)), b, t) == f : U32},
  +left_cr: {Model.peek(a, e) == 13 : U32}, +right_cr: {Model.peek(b, f) == 13 : U32},
  +end: {(e + 1 : U32) == len : U32},
  +more: {U32.is_lt((f + 1 : U32), other) == True{} : Bool},
  +input: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ SCon{Chr{10}, tail} ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit)) ->
  continuation_line_relation(SCon{Chr{10}, tail}, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  +original = cut_next_input(SCon{Chr{10}, tail}, a, b, len, other, s, t, e, f, delta, limit, hu, se, tf, el, fo,
    MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl),
    MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit, MNat.le_add_right(U32.to_nat(other), 3n), hr),
    starts, ends, end, input)
  +blanks = Field.equal_offsets(delta, s, t, e, f, starts, ends)
  -P = Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)) ->
    Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)) ->
    Field.state_snapshot(name, old, id, retry, st, limit) ->
    Field.state_snapshot(name, old, id, retry, next, limit) ->
    continuation_line_relation(SCon{Chr{10}, tail}, len, other,
      Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit)
  State.choose(P, U32.is_eq(s, e),
    +blank => shape_left => shape_right => state_left => state_right =>
      line_cr_cut_lf_blank_inputs(old, name, id, retry, a, b, len, other, s, t, e, f, tail, cr, st, next, limit,
        shape_left, shape_right, hl, hr, hu, el, fo, left_scan, right_scan, left_cr, right_cr, end, more,
        blank, State.mirror_bool(U32.is_eq(s, e), U32.is_eq(t, f), True{}, blanks, blank), original, state_left, state_right),
    +nonblank => shape_left => shape_right => state_left => state_right =>
      line_cr_cut_lf_field_inputs(old, name, id, retry, a, b, len, other, s, t, e, f, tail, cr, st, next, delta, limit,
        shape_left, shape_right, hl, hr, hu, se, tf, el, fo, starts, ends, reserve,
        left_scan, right_scan, left_cr, right_cr, end, more,
        nonblank, State.mirror_bool(U32.is_eq(s, e), U32.is_eq(t, f), False{}, blanks, nonblank),
        original, input, state_left, state_right))(left_shape, right_shape, left_state, right_state)

def line_cr_cut_non_lf_field_inputs(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +c: U32, +tail: String, +cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +se: MNat.le(U32.to_nat(s), U32.to_nat(e)), +tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), +fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  +starts: Offset.offset(delta, s, t), +ends: Offset.offset(delta, e, f),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  left_scan: {Refinement.eol_index(U32.to_nat((len - s : U32)), a, s) == e : U32},
  right_scan: {Refinement.eol_index(U32.to_nat((other - t : U32)), b, t) == f : U32},
  left_cr: {Model.peek(a, e) == 13 : U32}, right_cr: {Model.peek(b, f) == 13 : U32},
  +end: {(e + 1 : U32) == len : U32},
  +more: {U32.is_lt((f + 1 : U32), other) == True{} : Bool},
  +not_lf: {U32.is_eq(c, 10) == False{} : Bool},
  left_field: {U32.is_eq(s, e) == False{} : Bool}, right_field: {U32.is_eq(t, f) == False{} : Bool},
  +original: {Buffer.observed(U32.to_nat((other - (f + 1 : U32) : U32)),
    Bytes.peek(Tree.reify(U32, b), (f + 1 : U32)), (f + 1 : U32)) == SCon{Chr{c}, tail} : String},
  input: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ SCon{Chr{c}, tail} ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit)) ->
  continuation_line_relation(SCon{Chr{c}, tail}, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  +left_bound = MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit,
    MNat.le_add_right(U32.to_nat(len), 3n), hl)
  +right_bound = MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit,
    MNat.le_add_right(U32.to_nat(other), 3n), hr)
  +head = Pair.fst({Model.peek(b, (f + 1 : U32)) == c : U32},
    {Buffer.observed(String.length(tail), Bytes.peek(Tree.reify(U32, b), ((f + 1 : U32) + 1 : U32)), ((f + 1 : U32) + 1 : U32)) == tail : String},
    Next.observed_cons_parts(tail, c, b, (f + 1 : U32), other,
      Next.observed_width(SCon{Chr{c}, tail}, b, (f + 1 : U32), other, original), original))
  continuation_line_transport(SCon{Chr{c}, tail}, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next),
    Sse.line.body(False{}, Tree.reify(U32, a), len, s, e, (e + 1 : U32), True{}, st),
    Sse.line.body(False{}, Tree.reify(U32, b), other, t, f, (f + 1 : U32), False{}, next), limit,
    Drain.line_scanned_cr_pending(a, len, s, e, cr, st, left_scan, el, left_cr,
      end_not_before((e + 1 : U32), len, end), left_field),
    State.scanner_cr_non_lf_field(State.Scanner{b, other, t, cr}, f, next, right_scan, fo, right_cr, more,
      Equal.trans(Bool, U32.is_eq(Model.peek(b, (f + 1 : U32)), 10), U32.is_eq(c, 10), False{},
        Equal.cong(U32, Bool, value => U32.is_eq(value, 10), Model.peek(b, (f + 1 : U32)), c, head), not_lf), right_field),
    field_continuation_refines(SCon{Chr{c}, tail}, old, name, id, retry, a, b, len, other, s, t, e, f,
      (e + 1 : U32), (f + 1 : U32), True{}, False{}, st, next, delta, limit, left_shape, right_shape, hl, hr, hu,
      se, tf, MNat.le_of_lt(U32.to_nat(e), U32.to_nat(len), el), MNat.le_of_lt(U32.to_nat(f), U32.to_nat(other), fo),
      Pair.snd(MNat.le(U32.to_nat(e), U32.to_nat((e + 1 : U32))), MNat.le(U32.to_nat((e + 1 : U32)), U32.to_nat(len)),
        Drain.cursor_step(e, len, limit, el, left_bound, hu)),
      Pair.snd(MNat.le(U32.to_nat(f), U32.to_nat((f + 1 : U32))), MNat.le(U32.to_nat((f + 1 : U32)), U32.to_nat(other)),
        Drain.cursor_step(f, other, limit, fo, right_bound, hu)),
      starts, ends,
      Refinement.accumulation_bound(String.length(old), U32.to_nat((e - s : U32)), U32.to_nat((len - s : U32)), limit,
        Refinement.prefix_length_le(s, e, len, se, MNat.le_of_lt(U32.to_nat(e), U32.to_nat(len), el)), reserve),
      left_state, right_state,
      prefix_body_at(SCon{Chr{c}, tail}, a, b, s, t, e, f, len, other, delta,
        se, tf, MNat.le_of_lt(U32.to_nat(e), U32.to_nat(len), el), starts, ends, input),
      cut_non_lf_normal(len, a, (e + 1 : U32), other, b, (f + 1 : U32), c, tail, end, not_lf, original)))

def line_cr_cut_non_lf(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +c: U32, +tail: String, +cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +se: MNat.le(U32.to_nat(s), U32.to_nat(e)), +tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), +fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  +starts: Offset.offset(delta, s, t), +ends: Offset.offset(delta, e, f),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  +left_scan: {Refinement.eol_index(U32.to_nat((len - s : U32)), a, s) == e : U32},
  +right_scan: {Refinement.eol_index(U32.to_nat((other - t : U32)), b, t) == f : U32},
  +left_cr: {Model.peek(a, e) == 13 : U32}, +right_cr: {Model.peek(b, f) == 13 : U32},
  +end: {(e + 1 : U32) == len : U32},
  +more: {U32.is_lt((f + 1 : U32), other) == True{} : Bool},
  +not_lf: {U32.is_eq(c, 10) == False{} : Bool},
  +input: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ SCon{Chr{c}, tail} ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit)) ->
  continuation_line_relation(SCon{Chr{c}, tail}, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  +original = cut_next_input(SCon{Chr{c}, tail}, a, b, len, other, s, t, e, f, delta, limit, hu, se, tf, el, fo,
    MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl),
    MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit, MNat.le_add_right(U32.to_nat(other), 3n), hr),
    starts, ends, end, input)
  +blanks = Field.equal_offsets(delta, s, t, e, f, starts, ends)
  -P = Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)) ->
    Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)) ->
    Field.state_snapshot(name, old, id, retry, st, limit) ->
    Field.state_snapshot(name, old, id, retry, next, limit) ->
    continuation_line_relation(SCon{Chr{c}, tail}, len, other,
      Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit)
  State.choose(P, U32.is_eq(s, e),
    +blank => shape_left => shape_right => state_left => state_right =>
      line_cr_cut_non_lf_blank(old, name, id, retry, a, b, len, other, s, t, e, f, c, tail, cr, st, next, limit,
        Bound.shape_copy(Local.depth(Local.words(len)), Model.as_bits(a), shape_left),
        Bound.shape_copy(Local.depth(Local.words(other)), Model.as_bits(b), shape_right),
        hl, hr, hu,
        MNat.lt_of_le_of_lt(3n, Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_left(3n, U32.to_nat(len)), hl),
        el, fo, left_scan, right_scan, left_cr, right_cr, end, more, not_lf,
        blank, State.mirror_bool(U32.is_eq(s, e), U32.is_eq(t, f), True{}, blanks, blank), original, state_left, state_right),
    +nonblank => shape_left => shape_right => state_left => state_right =>
      line_cr_cut_non_lf_field_inputs(old, name, id, retry, a, b, len, other, s, t, e, f, c, tail, cr, st, next, delta, limit,
        shape_left, shape_right, hl, hr, hu, se, tf, el, fo, starts, ends, reserve,
        left_scan, right_scan, left_cr, right_cr, end, more, not_lf,
        nonblank, State.mirror_bool(U32.is_eq(s, e), U32.is_eq(t, f), False{}, blanks, nonblank),
        original, input, state_left, state_right))(left_shape, right_shape, left_state, right_state)

def line_cr_cut_cons(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +c: U32, +tail: String, +cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +se: MNat.le(U32.to_nat(s), U32.to_nat(e)), +tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), +fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  +starts: Offset.offset(delta, s, t), +ends: Offset.offset(delta, e, f),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  +left_scan: {Refinement.eol_index(U32.to_nat((len - s : U32)), a, s) == e : U32},
  +right_scan: {Refinement.eol_index(U32.to_nat((other - t : U32)), b, t) == f : U32},
  +left_cr: {Model.peek(a, e) == 13 : U32}, +right_cr: {Model.peek(b, f) == 13 : U32},
  +end: {(e + 1 : U32) == len : U32},
  +input: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ SCon{Chr{c}, tail} ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit)) ->
  continuation_line_relation(SCon{Chr{c}, tail}, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  +left_bound = MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit,
    MNat.le_add_right(U32.to_nat(len), 3n), hl)
  +right_bound = MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit,
    MNat.le_add_right(U32.to_nat(other), 3n), hr)
  +original = cut_next_input(SCon{Chr{c}, tail}, a, b, len, other, s, t, e, f, delta, limit,
    hu, se, tf, el, fo, left_bound, right_bound, starts, ends, end, input)
  +more = Equal.trans(Bool, U32.is_lt((f + 1 : U32), other),
    Nat.is_lt(U32.to_nat((f + 1 : U32)), U32.to_nat(other)), True{},
    Lemmas.u32_is_lt_nat((f + 1 : U32), other),
    Next.nonempty_available((f + 1 : U32), other, String.length(tail),
      Pair.snd(MNat.le(U32.to_nat(f), U32.to_nat((f + 1 : U32))), MNat.le(U32.to_nat((f + 1 : U32)), U32.to_nat(other)),
        Drain.cursor_step(f, other, limit, fo, right_bound, hu)),
      Next.observed_width(SCon{Chr{c}, tail}, b, (f + 1 : U32), other, original)))
  -P = Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)) ->
    Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)) ->
    Field.state_snapshot(name, old, id, retry, st, limit) ->
    Field.state_snapshot(name, old, id, retry, next, limit) ->
    MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit) ->
    continuation_line_relation(SCon{Chr{c}, tail}, len, other,
      Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit)
  State.choose(P, U32.is_eq(c, 10),
    is_lf => shape_left => shape_right => state_left => state_right => bound => (
      +eq = State.unsigned_eq(c, 10, is_lf)
      %Equal.sym(U32, c, 10, eq) :
        continuation_line_relation(SCon{Chr{_}, tail}, len, other,
          Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit)
      line_cr_cut_lf(old, name, id, retry, a, b, len, other, s, t, e, f, tail, cr, st, next, delta, limit,
        shape_left, shape_right, hl, hr, hu, se, tf, el, fo, starts, ends, bound,
        left_scan, right_scan, left_cr, right_cr, end, more,
        (%eq :
          {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ SCon{Chr{_}, tail} ==
            Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String}; input),
        state_left, state_right)),
    not_lf => shape_left => shape_right => state_left => state_right => bound =>
      line_cr_cut_non_lf(old, name, id, retry, a, b, len, other, s, t, e, f, c, tail, cr, st, next, delta, limit,
        shape_left, shape_right, hl, hr, hu, se, tf, el, fo, starts, ends, bound,
        left_scan, right_scan, left_cr, right_cr, end, more, not_lf, input, state_left, state_right))(
    left_shape, right_shape, left_state, right_state, reserve)

def skip_certificate(+len: U32, +src: Tree.Tree<U32>, +pos: U32, +cr: Bool,
  +limit: Nat, +hl: MNat.lt(U32.to_nat(len), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +upper: MNat.le(U32.to_nat(pos), U32.to_nat(len))) -> Type:
  &next_pos: U32 -> &pending: Bool ->
    {Sse.skip(cr, Tree.reify(U32, src), len, pos) == (Tree.reify(U32, src), next_pos, pending) : Array<U32> & U32 & Bool} &
    MNat.le(U32.to_nat(pos), U32.to_nat(next_pos)) & MNat.le(U32.to_nat(next_pos), U32.to_nat(len))

def skip_certificate_byte(lf: Bool, +len: U32, +src: Tree.Tree<U32>, +pos: U32,
  +limit: Nat, +hl: MNat.lt(U32.to_nat(len), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +upper: MNat.le(U32.to_nat(pos), U32.to_nat(len)),
  +available: {U32.is_lt(pos, len) == True{} : Bool},
  selected: {U32.is_eq(Model.peek(src, pos), 10) == lf : Bool}) ->
  skip_certificate(len, src, pos, True{}, limit, hl, hu, upper):
  match lf:
    case True{}:
      ((pos + 1 : U32), False{},
        (%Equal.sym(Bool, U32.is_lt(pos, len), True{}, available) :
          {Sse.skip.at(_, Tree.reify(U32, src), pos) == (Tree.reify(U32, src), (pos + 1 : U32), False{}) : Array<U32> & U32 & Bool};
         %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, src), pos), (Tree.reify(U32, src), Model.peek(src, pos)),
           Buffer.tree_peek(src, pos)) :
          {Sse.skip.byte(pos, _) == (Tree.reify(U32, src), (pos + 1 : U32), False{}) : Array<U32> & U32 & Bool};
         %Equal.sym(Bool, U32.is_eq(Model.peek(src, pos), 10), True{}, selected) :
          {(Tree.reify(U32, src), Bool.pick(U32, _, (pos + 1 : U32), pos), False{}) ==
            (Tree.reify(U32, src), (pos + 1 : U32), False{}) : Array<U32> & U32 & Bool};
         {==}),
        Drain.cursor_step(pos, len, limit,
          Equal.trans(Bool, Nat.is_lt(U32.to_nat(pos), U32.to_nat(len)), U32.is_lt(pos, len), True{},
            Equal.sym(Bool, U32.is_lt(pos, len), Nat.is_lt(U32.to_nat(pos), U32.to_nat(len)), Lemmas.u32_is_lt_nat(pos, len)), available),
          hl, hu))
    case False{}:
      (pos, False{},
        (%Equal.sym(Bool, U32.is_lt(pos, len), True{}, available) :
          {Sse.skip.at(_, Tree.reify(U32, src), pos) == (Tree.reify(U32, src), pos, False{}) : Array<U32> & U32 & Bool};
         %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, src), pos), (Tree.reify(U32, src), Model.peek(src, pos)),
           Buffer.tree_peek(src, pos)) :
          {Sse.skip.byte(pos, _) == (Tree.reify(U32, src), pos, False{}) : Array<U32> & U32 & Bool};
         %Equal.sym(Bool, U32.is_eq(Model.peek(src, pos), 10), False{}, selected) :
          {(Tree.reify(U32, src), Bool.pick(U32, _, (pos + 1 : U32), pos), False{}) ==
            (Tree.reify(U32, src), pos, False{}) : Array<U32> & U32 & Bool};
         {==}),
        MNat.le_refl(U32.to_nat(pos)), upper)

def skip_certificate_available(available: Bool, +len: U32, +src: Tree.Tree<U32>, +pos: U32,
  +limit: Nat, +hl: MNat.lt(U32.to_nat(len), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +upper: MNat.le(U32.to_nat(pos), U32.to_nat(len)),
  selected: {U32.is_lt(pos, len) == available : Bool}) ->
  skip_certificate(len, src, pos, True{}, limit, hl, hu, upper):
  match available:
    case True{}:
      skip_certificate_byte(U32.is_eq(Model.peek(src, pos), 10), len, src, pos, limit, hl, hu, upper, selected, {==})
    case False{}:
      (pos, True{}, (%Equal.sym(Bool, U32.is_lt(pos, len), False{}, selected) :
        {Sse.skip.at(_, Tree.reify(U32, src), pos) == (Tree.reify(U32, src), pos, True{}) : Array<U32> & U32 & Bool}; {==}),
        MNat.le_refl(U32.to_nat(pos)), upper)

def skip_bounded(cr: Bool, +len: U32, +src: Tree.Tree<U32>, +pos: U32,
  +limit: Nat, +hl: MNat.lt(U32.to_nat(len), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +upper: MNat.le(U32.to_nat(pos), U32.to_nat(len))) ->
  skip_certificate(len, src, pos, cr, limit, hl, hu, upper):
  match cr:
    case False{}:
      (pos, False{}, {==}, MNat.le_refl(U32.to_nat(pos)), upper)
    case True{}:
      skip_certificate_available(U32.is_lt(pos, len), len, src, pos, limit, hl, hu, upper, {==})

def next_mass_at_cursor(+len: U32, +src: Tree.Tree<U32>, +pos: U32, +next_pos: U32, +pending: Bool,
  +name: String, +data_len: U32, +data: Tree.Tree<U32>, +id: String, +retry: Maybe<&2, U32>, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(src)),
  hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit),
  +lower: MNat.le(U32.to_nat(pos), U32.to_nat(next_pos)),
  +upper: MNat.le(U32.to_nat(next_pos), U32.to_nat(len)),
  reserved: MNat.lt(Nat.add(Nat.add(Nat.add(U32.to_nat(data_len), U32.to_nat((len - pos : U32))), 1n), 3n), limit),
  state: Drain.state_valid(Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit)) ->
  MNat.le(Budget.line_mass(len, Budget.result_line(Sse.next.at(len, pos,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry},
    (Tree.reify(U32, src), next_pos, pending)))),
    Nat.add(U32.to_nat(data_len), U32.to_nat((len - pos : U32)))):
  %Equal.sym(Sse.Reader & Sse.Next,
    Sse.next.at(len, pos, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, (Tree.reify(U32, src), next_pos, pending)),
    Sse.next.at(len, next_pos, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, (Tree.reify(U32, src), next_pos, pending)),
    Drain.next_at_restart(len, pos, next_pos, Tree.reify(U32, src), pending,
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, lower)) :
    MNat.le(Budget.line_mass(len, Budget.result_line(_)),
      Nat.add(U32.to_nat(data_len), U32.to_nat((len - pos : U32))))
  MNat.le_trans(Budget.line_mass(len, Budget.result_line(Sse.next.at(len, next_pos,
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, (Tree.reify(U32, src), next_pos, pending)))),
    Nat.add(U32.to_nat(data_len), U32.to_nat((len - next_pos : U32))),
    Nat.add(U32.to_nat(data_len), U32.to_nat((len - pos : U32))),
    next_at_mass(len, Tree.reify(U32, src), next_pos, pending,
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit, hu,
      reserve_cursor(U32.to_nat(data_len), len, pos, next_pos, limit, lower, upper, reserved),
      ((src, "", Drain.restarted_tail(len, src, next_pos), {==},
        Drain.restarted_buffer(len, src, next_pos, limit, shape, hl, upper)), state)),
    MNat.add_le_add_left(U32.to_nat((len - next_pos : U32)), U32.to_nat((len - pos : U32)), U32.to_nat(data_len),
      Refinement.suffix_length_le(pos, next_pos, len, lower, upper)))

def next_mass_skipped(+len: U32, +src: Tree.Tree<U32>, +pos: U32, +cr: Bool,
  +name: String, +data_len: U32, +data: Tree.Tree<U32>, +id: String, +retry: Maybe<&2, U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(src)),
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit),
  reserved: MNat.lt(Nat.add(Nat.add(Nat.add(U32.to_nat(data_len), U32.to_nat((len - pos : U32))), 1n), 3n), limit),
  state: Drain.state_valid(Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit),
  +upper: MNat.le(U32.to_nat(pos), U32.to_nat(len)),
  skipped: skip_certificate(len, src, pos, cr, limit,
    MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl), hu, upper)) ->
  MNat.le(Budget.line_mass(len, Budget.result_line(Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, pos, cr,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}))),
    Nat.add(U32.to_nat(data_len), U32.to_nat((len - pos : U32)))):
  (+next_pos, +pending, eq, lower, end) = skipped
  %Equal.sym(Array<U32> & U32 & Bool, Sse.skip(cr, Tree.reify(U32, src), len, pos),
    (Tree.reify(U32, src), next_pos, pending), eq) :
    MNat.le(Budget.line_mass(len, Budget.result_line(Sse.next.at(len, pos,
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, _))),
      Nat.add(U32.to_nat(data_len), U32.to_nat((len - pos : U32))))
  next_mass_at_cursor(len, src, pos, next_pos, pending, name, data_len, data, id, retry, limit,
    hu, shape, hl, lower, end, reserved, state)

def next_mass_restarted(+len: U32, -a: Array<U32>, +pos: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserved: Budget.line_reserved(len, Sse.LMore{a, pos, cr, st}, limit),
  valid: Drain.line_valid(len, Sse.LMore{a, pos, cr, st}, limit)) ->
  MNat.le(Budget.line_mass(len, Budget.result_line(Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, pos, cr, st}))),
    Budget.line_mass(len, Sse.LMore{a, pos, cr, st})):
  ((+src, prefix, tail, +ea, (shape, +hl, lower, +upper, width, length, reads, clean)),
    +name, +old, +id, +retry, +data_len, +data, +eq, data_shape, data_length, data_bound, data_reads) = valid
  %Equal.sym(Array<U32>, a, Tree.reify(U32, src), ea) :
    MNat.le(Budget.line_mass(len, Budget.result_line(Sse.next(Sse.Reader{Bytes.Bytes{len, _}, pos, pos, cr, st}))),
      Budget.line_mass(len, Sse.LMore{_, pos, cr, st}))
  %Equal.sym(Sse.St, st, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, eq) :
    MNat.le(Budget.line_mass(len, Budget.result_line(Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, pos, cr, _}))),
      Budget.line_mass(len, Sse.LMore{Tree.reify(U32, src), pos, cr, _}))
  next_mass_skipped(len, src, pos, cr, name, data_len, data, id, retry, limit, hu, shape, hl,
    (%eq : Budget.line_reserved(len, Sse.LMore{Tree.reify(U32, src), pos, cr, _}, limit);
     %ea : Budget.line_reserved(len, Sse.LMore{_, pos, cr, st}, limit); reserved),
    (name, old, id, retry, data_len, data, {==}, data_shape, data_length, data_bound, data_reads),
    upper,
    skip_bounded(cr, len, src, pos, limit,
      MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl), hu,
      upper))

def next_mass_normalized(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserved: Budget.line_reserved(len, Sse.LMore{a, pos, cr, st}, limit),
  normalized: {Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}) ==
    Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, pos, cr, st}) : Sse.Reader & Sse.Next} &
    Drain.line_valid(len, Sse.LMore{a, pos, cr, st}, limit)) ->
  MNat.le(Budget.line_mass(len, Budget.result_line(Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}))),
    Budget.line_mass(len, Sse.LMore{a, pos, cr, st})):
  (eq, valid) = normalized
  %Equal.sym(Sse.Reader & Sse.Next,
    Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}),
    Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, pos, cr, st}), eq) :
    MNat.le(Budget.line_mass(len, Budget.result_line(_)), Budget.line_mass(len, Sse.LMore{a, pos, cr, st}))
  next_mass_restarted(len, a, pos, cr, st, limit, hu, reserved, valid)

def next_mass(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserved: Budget.line_reserved(len, Sse.LMore{a, pos, cr, st}, limit),
  valid: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit)) ->
  MNat.le(Budget.line_mass(len, Budget.result_line(Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}))),
    Budget.line_mass(len, Sse.LMore{a, pos, cr, st})):
  next_mass_normalized(len, a, pos, seen, cr, st, limit, hu, reserved,
    normalize_reader(len, a, pos, seen, cr, st, limit, hu, valid))

def result_reader_mass(+len: U32, result: Sse.Reader & Sse.Next) ->
  {Budget.line_mass(len, Budget.result_line(result)) == Budget.line_mass(len, reader_line(result_reader(result))) : Nat}:
  (Sse.Reader{Bytes.Bytes{size, a}, pos, seen, cr, st}, next) = result
  match next:
    case Sse.Want{}: {==}
    case Sse.Got{message}: {==}

def seed_next_result_mass(+seed: ReaderSeed, +limit: Nat, hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  valid: reader_valid(seed_reader(seed), limit)) ->
  MNat.le(Budget.line_mass(seed_length(seed), Budget.result_line(Sse.next(seed_reader(seed)))),
    Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed)))):
  ReaderSeed{+len, +src, +pos, +seen, +cr, +name, +data_len, +data, +id, +retry} = seed
  next_mass(len, Tree.reify(U32, src), pos, seen, cr,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit, hu, reserve, valid)

def seed_next_mass(+seed: ReaderSeed, +limit: Nat, hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  valid: reader_valid(seed_reader(seed), limit)) ->
  MNat.le(Budget.line_mass(seed_length(seed), reader_line(result_reader(Sse.next(seed_reader(seed))))),
    Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed)))):
  %result_reader_mass(seed_length(seed), Sse.next(seed_reader(seed))) :
    MNat.le(_, Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed))))
  seed_next_result_mass(seed, limit, hu, reserve, valid)

def event_mass_goal(+fuel: Nat, +len: U32, -result: Sse.Reader & Sse.Next, +limit: Nat) -> Type:
  event_valid(len, result, limit) ->
    MNat.le(Budget.line_mass(len, reader_line(result_reader(event_advance(fuel, result)))),
      Budget.line_mass(len, reader_line(result_reader(result))))

def seed_event_mass_parts(+fuel: Nat, +seed: ReaderSeed, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)),
  ih: @result: Sse.Reader & Sse.Next -> event_mass_goal(fuel, seed_length(seed), result, limit),
  reserves: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit) &
    Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  copies: reader_valid(seed_reader(seed), limit) & reader_valid(seed_reader(seed), limit)) ->
  MNat.le(Budget.line_mass(seed_length(seed), reader_line(result_reader(event_advance(fuel, Sse.next(seed_reader(seed)))))),
    Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed)))):
  (next_reserve, mass_reserve) = reserves
  (next_valid, mass_valid) = copies
  MNat.le_trans(Budget.line_mass(seed_length(seed), reader_line(result_reader(event_advance(fuel, Sse.next(seed_reader(seed)))))),
    Budget.line_mass(seed_length(seed), reader_line(result_reader(Sse.next(seed_reader(seed))))),
    Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed))),
    ih(Sse.next(seed_reader(seed)), seed_event_valid(seed, limit, hu, next_reserve, next_valid)),
    seed_next_mass(seed, limit, hu, mass_reserve, mass_valid))

def seed_event_mass(+fuel: Nat, +seed: ReaderSeed, +limit: Nat, hu: MNat.le(limit, Lemmas.pow2(32n)),
  ih: @result: Sse.Reader & Sse.Next -> event_mass_goal(fuel, seed_length(seed), result, limit),
  reserve: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  valid: reader_valid(seed_reader(seed), limit)) ->
  MNat.le(Budget.line_mass(seed_length(seed), reader_line(result_reader(event_advance(fuel, Sse.next(seed_reader(seed)))))),
    Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed)))):
  seed_event_mass_parts(fuel, seed, limit, hu, ih,
    reserve_copies(Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed))), limit, reserve),
    seed_valid_copy(seed, limit, valid))

def event_mass_from_seed(+fuel: Nat, +len: U32, -rd: Sse.Reader, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  ih: @result: Sse.Reader & Sse.Next -> event_mass_goal(fuel, len, result, limit),
  inputs: seed_inputs(len, rd, limit)) ->
  MNat.le(Budget.line_mass(len, reader_line(result_reader(event_advance(fuel, Sse.next(rd))))),
    Budget.line_mass(len, reader_line(rd))):
  (+seed, +length, +eq, valid, reserve) = inputs
  %Equal.sym(U32, len, seed_length(seed), length) :
    MNat.le(Budget.line_mass(_, reader_line(result_reader(event_advance(fuel, Sse.next(rd))))),
      Budget.line_mass(_, reader_line(rd)))
  %Equal.sym(Sse.Reader, rd, seed_reader(seed), eq) :
    MNat.le(Budget.line_mass(seed_length(seed), reader_line(result_reader(event_advance(fuel, Sse.next(_))))),
      Budget.line_mass(seed_length(seed), reader_line(_)))
  seed_event_mass(fuel, seed, limit, hu,
    (%length :
      @result: Sse.Reader & Sse.Next -> event_mass_goal(fuel, _, result, limit); ih),
    reserve, valid)

def event_mass_reader(+fuel: Nat, +len: U32, rd: Sse.Reader, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  ih: @result: Sse.Reader & Sse.Next -> event_mass_goal(fuel, len, result, limit),
  facts: {reader_length(rd) == len : U32} & reader_valid(rd, limit) &
    Budget.line_reserved(len, reader_line(rd), limit)) ->
  MNat.le(Budget.line_mass(len, reader_line(result_reader(event_advance(fuel, Sse.next(rd))))),
    Budget.line_mass(len, reader_line(rd))):
  (length, valid, reserve) = facts
  event_mass_from_seed(fuel, len, rd, limit, hu, ih, reader_seed_any(len, rd, limit, length, reserve, valid))

def event_mass_succ(+fuel: Nat, +len: U32, result: Sse.Reader & Sse.Next, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  ih: @next: Sse.Reader & Sse.Next -> event_mass_goal(fuel, len, next, limit)) ->
  event_mass_goal(1n+fuel, len, result, limit):
  (rd, next) = result
  match next:
    case Sse.Want{}:
      valid => MNat.le_refl(Budget.line_mass(len, reader_line(rd)))
    case Sse.Got{message}:
      valid => event_mass_reader(fuel, len, rd, limit, hu, ih, valid)

def event_mass(fuel: Nat, +len: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n))) ->
  @result: Sse.Reader & Sse.Next -> event_mass_goal(fuel, len, result, limit):
  match fuel:
    case 0n:
      result => valid => MNat.le_refl(Budget.line_mass(len, reader_line(result_reader(result))))
    case 1n+ +p:
      result => event_mass_succ(p, len, result, limit, hu, event_mass(p, len, limit, hu))

def drained_reader(result: Sse.Reader & List<&1, Sse.Message>) -> Sse.Reader:
  (rd, acc) = result
  rd

def drain_reader(fuel: Nat, result: Sse.Reader & Sse.Next, -acc: List<&1, Sse.Message>) ->
  {drained_reader(Laws.drain(fuel, result, acc)) == result_reader(event_advance(fuel, result)) : Sse.Reader}:
  match fuel:
    case 0n:
      (rd, next) = result
      {==}
    case 1n+ +p:
      (rd, next) = result
      match next:
        case Sse.Want{}: {==}
        case Sse.Got{message}: drain_reader(p, Sse.next(rd), Con{message, acc})

def seed_drain_mass(+fuel: Nat, +seed: ReaderSeed, -acc: List<&1, Sse.Message>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  valid: reader_valid(seed_reader(seed), limit)) ->
  MNat.le(Budget.line_mass(seed_length(seed), reader_line(drained_reader(Laws.drain(fuel, Sse.next(seed_reader(seed)), acc)))),
    Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed)))):
  %Equal.sym(Sse.Reader,
    drained_reader(Laws.drain(fuel, Sse.next(seed_reader(seed)), acc)),
    result_reader(event_advance(fuel, Sse.next(seed_reader(seed)))),
    drain_reader(fuel, Sse.next(seed_reader(seed)), acc)) :
    MNat.le(Budget.line_mass(seed_length(seed), reader_line(_)), Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed))))
  seed_event_mass(fuel, seed, limit, hu, event_mass(fuel, seed_length(seed), limit, hu), reserve, valid)

def seed_feed_drain_mass(+seed: ReaderSeed, -acc: List<&1, Sse.Message>, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  valid: reader_valid(seed_reader(seed), limit)) ->
  MNat.le(Budget.line_mass(seed_length(seed), reader_line(drained_reader(Laws.feed_drain(seed_reader(seed), acc)))),
    Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed)))):
  %Equal.sym(Sse.Reader & List<&1, Sse.Message>, Laws.feed_drain(seed_reader(seed), acc),
    Laws.drain(Nat.add(U32.to_nat(seed_length(seed)), 1n), Sse.next(seed_reader(seed)), acc), seed_feed_drain(seed, acc)) :
    MNat.le(Budget.line_mass(seed_length(seed), reader_line(drained_reader(_))),
      Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed))))
  seed_drain_mass(Nat.add(U32.to_nat(seed_length(seed)), 1n), seed, acc, limit, hu, reserve, valid)

def feed_drain_mass_from_seed(+len: U32, -rd: Sse.Reader, -acc: List<&1, Sse.Message>, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), inputs: seed_inputs(len, rd, limit)) ->
  MNat.le(Budget.line_mass(len, reader_line(drained_reader(Laws.feed_drain(rd, acc)))),
    Budget.line_mass(len, reader_line(rd))):
  (+seed, +length, +eq, valid, reserve) = inputs
  %Equal.sym(U32, len, seed_length(seed), length) :
    MNat.le(Budget.line_mass(_, reader_line(drained_reader(Laws.feed_drain(rd, acc)))), Budget.line_mass(_, reader_line(rd)))
  %Equal.sym(Sse.Reader, rd, seed_reader(seed), eq) :
    MNat.le(Budget.line_mass(seed_length(seed), reader_line(drained_reader(Laws.feed_drain(_, acc)))),
      Budget.line_mass(seed_length(seed), reader_line(_)))
  seed_feed_drain_mass(seed, acc, limit, hu, reserve, valid)

def feed_drain_mass(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St,
  -acc: List<&1, Sse.Message>, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(len, Sse.LMore{a, pos, cr, st}, limit),
  valid: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit)) ->
  MNat.le(Budget.line_mass(len, reader_line(drained_reader(Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, acc)))),
    Budget.line_mass(len, Sse.LMore{a, pos, cr, st})):
  feed_drain_mass_from_seed(len, Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, acc, limit, hu,
    reader_seed(len, a, pos, seen, cr, st, limit, reserve, valid))

def prefix_cursor_strict(+e: U32, +f: U32, +len: U32, +other: U32,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +future: String,
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), fo: MNat.le(U32.to_nat(f), U32.to_nat(other)),
  same: {Buffer.observed(U32.to_nat((len - e : U32)), Bytes.peek(Tree.reify(U32, a), e), e) ++ future ==
    Buffer.observed(U32.to_nat((other - f : U32)), Bytes.peek(Tree.reify(U32, b), f), f) : String}) ->
  MNat.lt(U32.to_nat(f), U32.to_nat(other)):
  %MNat.add_zero(U32.to_nat(f)) : MNat.lt(_, U32.to_nat(other))
  %MNat.lt_sub_iff_add_lt(0n, U32.to_nat(f), U32.to_nat(other)) : {_ == True{} : Bool}
  %Lemmas.u32_sub_nat(other, f, fo) : MNat.lt(0n, _)
  MNat.lt_of_lt_of_le(0n, U32.to_nat((len - e : U32)), U32.to_nat((other - f : U32)),
    (%Equal.sym(Nat, U32.to_nat((len - e : U32)), Nat.sub(U32.to_nat(len), U32.to_nat(e)),
      Lemmas.u32_sub_nat(len, e, MNat.le_of_lt(U32.to_nat(e), U32.to_nat(len), el))) : MNat.lt(0n, _);
     MNat.sub_pos_of_lt(U32.to_nat(e), U32.to_nat(len), el)),
    prefix_length_le(U32.to_nat((len - e : U32)), U32.to_nat((other - f : U32)), a, b, e, f, future, same))

def observed_tree_head(n: Nat, +a: Tree.Tree<U32>, +s: U32, positive: MNat.lt(0n, n)) ->
  {Buffer.observed.head(Buffer.observed(n, Bytes.peek(Tree.reify(U32, a), s), s)) == Model.peek(a, s) : U32}:
  match n:
    case 0n:
      Empty.absurd({Buffer.observed.head(Buffer.observed(0n, Bytes.peek(Tree.reify(U32, a), s), s)) == Model.peek(a, s) : U32},
        MNat.lt_irrefl(0n)(positive))
    case 1n+p:
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, a), s),
        (Tree.reify(U32, a), Model.peek(a, s)), Buffer.tree_peek(a, s)) :
        {Buffer.observed.head(Buffer.observed(1n+p, _, s)) == Model.peek(a, s) : U32}
      {==}

def prefix_peek(+n: Nat, +m: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +s: U32, +t: U32, +future: String,
  +positive: MNat.lt(0n, n),
  same: {Buffer.observed(n, Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(m, Bytes.peek(Tree.reify(U32, b), t), t) : String}) ->
  {Model.peek(a, s) == Model.peek(b, t) : U32}:
  Equal.trans(U32, Model.peek(a, s), Buffer.observed.head(Buffer.observed(n, Bytes.peek(Tree.reify(U32, a), s), s)), Model.peek(b, t),
    Equal.sym(U32, Buffer.observed.head(Buffer.observed(n, Bytes.peek(Tree.reify(U32, a), s), s)), Model.peek(a, s),
      observed_tree_head(n, a, s, positive)),
    Equal.trans(U32, Buffer.observed.head(Buffer.observed(n, Bytes.peek(Tree.reify(U32, a), s), s)),
      Buffer.observed.head(Buffer.observed(n, Bytes.peek(Tree.reify(U32, b), t), t)), Model.peek(b, t),
      Equal.cong(String, U32, Buffer.observed.head,
        Buffer.observed(n, Bytes.peek(Tree.reify(U32, a), s), s), Buffer.observed(n, Bytes.peek(Tree.reify(U32, b), t), t),
        prefix_common(n, m, a, b, s, t, future, same)),
      observed_tree_head(n, b, t, positive)))

def prefix_terminal_type(+a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +s: U32, +t: U32, +len: U32, +other: U32,
  +delta: Nat, -actual_left: U32, -actual_right: U32) -> Type:
  &e: U32 -> &f: U32 ->
    {actual_left == e : U32} & {actual_right == f : U32} &
    MNat.le(U32.to_nat(s), U32.to_nat(e)) & MNat.lt(U32.to_nat(e), U32.to_nat(len)) &
    MNat.le(U32.to_nat(t), U32.to_nat(f)) & MNat.lt(U32.to_nat(f), U32.to_nat(other)) &
    Offset.offset(delta, e, f) & Drain.scan_terminal(a, e) &
    {Model.peek(a, e) == Model.peek(b, f) : U32} & {U32.is_eq(s, e) == U32.is_eq(t, f) : Bool}

def prefix_terminal_at(+a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +s: U32, +t: U32, +len: U32, +other: U32,
  +e: U32, +f: U32, +future: String, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +hl: MNat.lt(U32.to_nat(len), limit), +hr: MNat.lt(U32.to_nat(other), limit),
  +se: MNat.le(U32.to_nat(s), U32.to_nat(e)), +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)),
  +tf: MNat.le(U32.to_nat(t), U32.to_nat(f)), +fo: MNat.le(U32.to_nat(f), U32.to_nat(other)),
  +starts: Offset.offset(delta, s, t), +scanned: Offset.offset(delta, e, f),
  terminal: Drain.scan_terminal(a, e),
  same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String}) ->
  prefix_terminal_type(a, b, s, t, len, other, delta, e, f):
  +suffix = prefix_suffix_cursor(future, a, b, s, t, e, f, len, other, delta, limit, hu,
    se, tf, MNat.le_of_lt(U32.to_nat(e), U32.to_nat(len), el), fo, hl, hr, starts, scanned, same)
  (e, f, {==}, {==}, se, el, tf, prefix_cursor_strict(e, f, len, other, a, b, future, el, fo, suffix),
    scanned, terminal,
    prefix_peek(U32.to_nat((len - e : U32)), U32.to_nat((other - f : U32)), a, b, e, f, future,
      (%Equal.sym(Nat, U32.to_nat((len - e : U32)), Nat.sub(U32.to_nat(len), U32.to_nat(e)),
        Lemmas.u32_sub_nat(len, e, MNat.le_of_lt(U32.to_nat(e), U32.to_nat(len), el))) : MNat.lt(0n, _);
       MNat.sub_pos_of_lt(U32.to_nat(e), U32.to_nat(len), el)), suffix),
    Field.equal_offsets(delta, s, t, e, f, starts, scanned))

def prefix_scan_offsets(+a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +s: U32, +t: U32, +len: U32, +other: U32,
  +future: String, +delta: Nat, +limit: Nat,
  +sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), +to: MNat.le(U32.to_nat(t), U32.to_nat(other)),
  +hl: MNat.lt(U32.to_nat(len), limit), +hr: MNat.lt(U32.to_nat(other), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)), starts: Offset.offset(delta, s, t),
  +same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  not_end: {U32.is_eq(Refinement.eol_index(U32.to_nat((len - s : U32)), a, s), len) == False{} : Bool}) ->
  Offset.offset(delta, Refinement.eol_index(U32.to_nat((len - s : U32)), a, s),
    Refinement.eol_index(U32.to_nat((other - t : U32)), b, t)):
  +n = U32.to_nat((len - s : U32))
  +m = U32.to_nat((other - t : U32))
  prefix_scan_relocated(n, m, a, b, s, t, future, delta, limit,
    Refinement.endpoint_bound(n, s, len, len, limit, Field.span_end(s, len, sl), MNat.le_refl(U32.to_nat(len)), hl),
    MNat.lt_of_le_of_lt(Nat.add(n, U32.to_nat(t)), Nat.add(m, U32.to_nat(t)), limit,
      MNat.add_le_add_right(n, m, U32.to_nat(t), prefix_length_le(n, m, a, b, s, t, future, same)),
      Refinement.endpoint_bound(m, t, other, other, limit, Field.span_end(t, other, to), MNat.le_refl(U32.to_nat(other)), hr)),
    hu, starts, same, scan_not_end_nat(n, s, len, Refinement.eol_index(n, a, s), Field.span_end(s, len, sl), not_end))

def prefix_terminal_transport(+a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +s: U32, +t: U32, +len: U32, +other: U32,
  +delta: Nat, -actual_left: U32, -actual_right: U32, +e: U32, +f: U32,
  ea: {actual_left == e : U32}, eb: {actual_right == f : U32},
  proof: prefix_terminal_type(a, b, s, t, len, other, delta, e, f)) ->
  prefix_terminal_type(a, b, s, t, len, other, delta, actual_left, actual_right):
  %Equal.sym(U32, actual_left, e, ea) : prefix_terminal_type(a, b, s, t, len, other, delta, _, actual_right)
  %Equal.sym(U32, actual_right, f, eb) : prefix_terminal_type(a, b, s, t, len, other, delta, e, _)
  proof

def prefix_scan_finished(+a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +s: U32, +t: U32, +len: U32, +other: U32,
  +future: String, +delta: Nat, +limit: Nat,
  +sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), +to: MNat.le(U32.to_nat(t), U32.to_nat(other)),
  +hl: MNat.lt(U32.to_nat(len), limit), +hr: MNat.lt(U32.to_nat(other), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +starts: Offset.offset(delta, s, t),
  +same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left: Drain.line_scan_bounded_type(a, s, len, Refinement.eol_index(U32.to_nat((len - s : U32)), a, s)),
  right: Drain.line_scan_bounded_type(b, t, other, Refinement.eol_index(U32.to_nat((other - t : U32)), b, t))) ->
  Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) |
    prefix_terminal_type(a, b, s, t, len, other, delta,
      Refinement.eol_index(U32.to_nat((len - s : U32)), a, s), Refinement.eol_index(U32.to_nat((other - t : U32)), b, t)):
  (+e, +ea, +se, +el, terminal) = left
  (+f, +eb, +tf, +fo, right_terminal) = right
  -P = Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) |
    prefix_terminal_type(a, b, s, t, len, other, delta,
      Refinement.eol_index(U32.to_nat((len - s : U32)), a, s), Refinement.eol_index(U32.to_nat((other - t : U32)), b, t))
  State.choose(P, U32.is_eq(e, len),
    yes => Inl{Drain.line_exhausted_clean(a, s, len, limit, sl, hl, hu,
      Equal.trans(U32, Refinement.eol_index(U32.to_nat((len - s : U32)), a, s), e, len, ea, State.unsigned_eq(e, len, yes)))},
    +no => Inr{prefix_terminal_transport(a, b, s, t, len, other, delta,
      Refinement.eol_index(U32.to_nat((len - s : U32)), a, s), Refinement.eol_index(U32.to_nat((other - t : U32)), b, t), e, f, ea, eb,
      prefix_terminal_at(a, b, s, t, len, other, e, f, future, delta, limit, hu, hl, hr, se,
        Field.strict_of_le_ne(e, len, el, no), tf, fo, starts,
        (%ea : Offset.offset(delta, _, f);
         %eb : Offset.offset(delta, Refinement.eol_index(U32.to_nat((len - s : U32)), a, s), _);
         prefix_scan_offsets(a, b, s, t, len, other, future, delta, limit, sl, to, hl, hr, hu, starts, same,
           (%Equal.sym(U32, Refinement.eol_index(U32.to_nat((len - s : U32)), a, s), e, ea) : {U32.is_eq(_, len) == False{} : Bool}; no))),
        State.terminal_inside(a, e, len, no, terminal), same))})

def prefix_scan_complete(+a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +s: U32, +t: U32, +len: U32, +other: U32,
  +future: String, +delta: Nat, +limit: Nat,
  +sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), +to: MNat.le(U32.to_nat(t), U32.to_nat(other)),
  +hl: MNat.lt(U32.to_nat(len), limit), +hr: MNat.lt(U32.to_nat(other), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)), starts: Offset.offset(delta, s, t),
  same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String}) ->
  Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) |
    prefix_terminal_type(a, b, s, t, len, other, delta,
      Refinement.eol_index(U32.to_nat((len - s : U32)), a, s), Refinement.eol_index(U32.to_nat((other - t : U32)), b, t)):
  prefix_scan_finished(a, b, s, t, len, other, future, delta, limit, sl, to, hl, hr, hu, starts, same,
    Drain.line_scan_bounded(a, s, len, limit, sl, hl, hu), Drain.line_scan_bounded(b, t, other, limit, to, hr, hu))

def line_lf_complete(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +se: MNat.le(U32.to_nat(s), U32.to_nat(e)), +tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), +fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  +starts: Offset.offset(delta, s, t), +scanned: Offset.offset(delta, e, f),
  +reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  +left_scan: {Refinement.eol_index(U32.to_nat((len - s : U32)), a, s) == e : U32},
  +right_scan: {Refinement.eol_index(U32.to_nat((other - t : U32)), b, t) == f : U32},
  +left_lf: {Model.peek(a, e) == 10 : U32}, +right_lf: {Model.peek(b, f) == 10 : U32},
  +same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit)) ->
  prefix_line_relation(future, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  +blanks = Field.equal_offsets(delta, s, t, e, f, starts, scanned)
  -P = Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)) ->
    Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)) ->
    Field.state_snapshot(name, old, id, retry, st, limit) ->
    Field.state_snapshot(name, old, id, retry, next, limit) ->
    prefix_line_relation(future, len, other,
      Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit)
  State.choose(P, U32.is_eq(s, e),
    +blank => shape_left => shape_right => state_left => state_right =>
      blank_prefix_add(future, State.Scanner{a, len, s, cr}, State.Scanner{b, other, t, cr},
        e, f, 1, False{}, old, name, id, retry, st, next, delta, limit,
        shape_left, shape_right, hl, hr, hu, se, tf,
        State.cursor_one_upper(U32.to_nat(e), U32.to_nat(len), el),
        State.cursor_one_upper(U32.to_nat(f), U32.to_nat(other), fo),
        starts, scanned, same, state_left, state_right,
        State.scanner_lf_blank(State.Scanner{a, len, s, cr}, e, st, left_scan, el, left_lf, blank),
        State.scanner_lf_blank(State.Scanner{b, other, t, cr}, f, next, right_scan, fo, right_lf,
          State.mirror_bool(U32.is_eq(s, e), U32.is_eq(t, f), True{}, blanks, blank))),
    +nonblank => shape_left => shape_right => state_left => state_right =>
      field_prefix_add(future, State.Scanner{a, len, s, cr}, State.Scanner{b, other, t, cr},
        e, f, 1, False{}, old, name, id, retry, st, next, delta, limit,
        shape_left, shape_right, hl, hr, hu, se, tf,
        MNat.le_of_lt(U32.to_nat(e), U32.to_nat(len), el), MNat.le_of_lt(U32.to_nat(f), U32.to_nat(other), fo),
        State.cursor_one_upper(U32.to_nat(e), U32.to_nat(len), el),
        State.cursor_one_upper(U32.to_nat(f), U32.to_nat(other), fo),
        starts, scanned, reserve, same, state_left, state_right,
        Drain.line_scanned_lf(a, len, s, e, cr, st, left_scan, el, left_lf, nonblank),
        Drain.line_scanned_lf(b, other, t, f, cr, next, right_scan, fo, right_lf,
          State.mirror_bool(U32.is_eq(s, e), U32.is_eq(t, f), False{}, blanks, nonblank))))(
    left_shape, right_shape, left_state, right_state)

def continuation_raw_view(+future: String, view: Budget.view_type()) ->
  {continuation_view(future, view) == continuation_view("", extend_view(future, view)) : Budget.view_type()}:
  (+tag, +tail, +cr, state, message) = view
  Equal.cong(String, Budget.view_type(), text => pending_view(tag, state, message, pending_normal(cr, text)),
    tail ++ future, (tail ++ future) ++ "",
    Equal.sym(String, (tail ++ future) ++ "", tail ++ future, Model.append_nil(tail ++ future)))

def continuation_prefix_lift(+future: String, +len: U32, +other: U32,
  left: Sse.Line, right: Sse.Line, +limit: Nat,
  relation: prefix_line_relation(future, len, other, left, right, limit)) ->
  continuation_line_relation(future, len, other, left, right, limit):
  (views, left_valid, right_valid) = relation
  (Equal.trans(Budget.view_type(), continuation_view(future, Drain.line_view(len, left)),
    continuation_view("", extend_view(future, Drain.line_view(len, left))), continuation_view("", Drain.line_view(other, right)),
    continuation_raw_view(future, Drain.line_view(len, left)),
    Equal.cong(Budget.view_type(), Budget.view_type(), continuation_view(""),
      extend_view(future, Drain.line_view(len, left)), Drain.line_view(other, right), views)),
    left_valid, right_valid)

def future_reserve_base(+mass: Nat, +future: Nat, +limit: Nat,
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(mass, future), 1n), 3n), limit)) ->
  MNat.lt(Nat.add(Nat.add(mass, 1n), 3n), limit):
  MNat.lt_of_le_of_lt(Nat.add(Nat.add(mass, 1n), 3n), Nat.add(Nat.add(Nat.add(mass, future), 1n), 3n), limit,
    MNat.add_le_add_right(Nat.add(mass, 1n), Nat.add(Nat.add(mass, future), 1n), 3n,
      MNat.add_le_add_right(mass, Nat.add(mass, future), 1n, MNat.le_add_right(mass, future))), reserve)

def seed_feed_drain_future_reserve(+seed: ReaderSeed, acc: List<&1, Sse.Message>, +future: Nat, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  +reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed))), future), 1n), 3n), limit),
  valid: reader_valid(seed_reader(seed), limit)) ->
  MNat.lt(Nat.add(Nat.add(Nat.add(
    Budget.line_mass(seed_length(seed), reader_line(drained_reader(Laws.feed_drain(seed_reader(seed), acc)))), future), 1n), 3n), limit):
  future_reserve(Budget.line_mass(seed_length(seed), reader_line(drained_reader(Laws.feed_drain(seed_reader(seed), acc)))),
    Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed))), future, limit,
    seed_feed_drain_mass(seed, acc, limit, hu,
      future_reserve_base(Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed))), future, limit, reserve), valid),
    reserve)

def line_lf_continuation(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +cr: Bool, st: Sse.St, next: Sse.St, +delta: Nat, +limit: Nat,
  hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  se: MNat.le(U32.to_nat(s), U32.to_nat(e)), tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  starts: Offset.offset(delta, s, t), scanned: Offset.offset(delta, e, f),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  left_scan: {Refinement.eol_index(U32.to_nat((len - s : U32)), a, s) == e : U32},
  right_scan: {Refinement.eol_index(U32.to_nat((other - t : U32)), b, t) == f : U32},
  left_lf: {Model.peek(a, e) == 10 : U32}, right_lf: {Model.peek(b, f) == 10 : U32},
  same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit)) ->
  continuation_line_relation(future, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  continuation_prefix_lift(future, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit,
    line_lf_complete(future, old, name, id, retry, a, b, len, other, s, t, e, f, cr, st, next, delta, limit,
      hl, hr, hu, se, tf, el, fo, starts, scanned, reserve, left_scan, right_scan, left_lf, right_lf, same,
      left_shape, right_shape, left_state, right_state))

def prefix_following(+future: String, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +s: U32, +t: U32,
  +e: U32, +f: U32, +len: U32, +other: U32, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +hl: MNat.lt(U32.to_nat(len), limit), +hr: MNat.lt(U32.to_nat(other), limit),
  +se: MNat.le(U32.to_nat(s), U32.to_nat(e)), +tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), +fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  +starts: Offset.offset(delta, s, t), +scanned: Offset.offset(delta, e, f),
  more: {U32.is_lt((e + 1 : U32), len) == True{} : Bool},
  same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String}) ->
  {U32.is_lt((f + 1 : U32), other) == True{} : Bool} &
    {Model.peek(a, (e + 1 : U32)) == Model.peek(b, (f + 1 : U32)) : U32}:
  +ep = Pair.fst(MNat.le(U32.to_nat(e), U32.to_nat((e + 1 : U32))), MNat.le(U32.to_nat((e + 1 : U32)), U32.to_nat(len)),
    Drain.cursor_step(e, len, limit, el, hl, hu))
  +pl = Pair.snd(MNat.le(U32.to_nat(e), U32.to_nat((e + 1 : U32))), MNat.le(U32.to_nat((e + 1 : U32)), U32.to_nat(len)),
    Drain.cursor_step(e, len, limit, el, hl, hu))
  +fq = Pair.fst(MNat.le(U32.to_nat(f), U32.to_nat((f + 1 : U32))), MNat.le(U32.to_nat((f + 1 : U32)), U32.to_nat(other)),
    Drain.cursor_step(f, other, limit, fo, hr, hu))
  +qo = Pair.snd(MNat.le(U32.to_nat(f), U32.to_nat((f + 1 : U32))), MNat.le(U32.to_nat((f + 1 : U32)), U32.to_nat(other)),
    Drain.cursor_step(f, other, limit, fo, hr, hu))
  +inside = Equal.trans(Bool, Nat.is_lt(U32.to_nat((e + 1 : U32)), U32.to_nat(len)), U32.is_lt((e + 1 : U32), len), True{},
    Equal.sym(Bool, U32.is_lt((e + 1 : U32), len), Nat.is_lt(U32.to_nat((e + 1 : U32)), U32.to_nat(len)),
      Lemmas.u32_is_lt_nat((e + 1 : U32), len)), more)
  +suffix = prefix_suffix_cursor(future, a, b, s, t, (e + 1 : U32), (f + 1 : U32), len, other, delta, limit, hu,
    MNat.le_trans(U32.to_nat(s), U32.to_nat(e), U32.to_nat((e + 1 : U32)), se, ep),
    MNat.le_trans(U32.to_nat(t), U32.to_nat(f), U32.to_nat((f + 1 : U32)), tf, fq), pl, qo, hl, hr,
    starts, prefix_increment(delta, e, f, len, other, limit, el, fo, hl, hr, hu, scanned), same)
  (Equal.trans(Bool, U32.is_lt((f + 1 : U32), other), Nat.is_lt(U32.to_nat((f + 1 : U32)), U32.to_nat(other)), True{},
    Lemmas.u32_is_lt_nat((f + 1 : U32), other),
    prefix_cursor_strict((e + 1 : U32), (f + 1 : U32), len, other, a, b, future, inside, qo, suffix)),
    prefix_peek(U32.to_nat((len - (e + 1 : U32) : U32)), U32.to_nat((other - (f + 1 : U32) : U32)),
      a, b, (e + 1 : U32), (f + 1 : U32), future,
      (%Equal.sym(Nat, U32.to_nat((len - (e + 1 : U32) : U32)), Nat.sub(U32.to_nat(len), U32.to_nat((e + 1 : U32))),
        Lemmas.u32_sub_nat(len, (e + 1 : U32), pl)) : MNat.lt(0n, _);
       MNat.sub_pos_of_lt(U32.to_nat((e + 1 : U32)), U32.to_nat(len), inside)), suffix))

def line_cr_common_observed(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +se: MNat.le(U32.to_nat(s), U32.to_nat(e)), +tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), +fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  +starts: Offset.offset(delta, s, t), +scanned: Offset.offset(delta, e, f),
  +reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  +left_scan: {Refinement.eol_index(U32.to_nat((len - s : U32)), a, s) == e : U32},
  +right_scan: {Refinement.eol_index(U32.to_nat((other - t : U32)), b, t) == f : U32},
  +left_cr: {Model.peek(a, e) == 13 : U32}, +right_cr: {Model.peek(b, f) == 13 : U32},
  +more: {U32.is_lt((e + 1 : U32), len) == True{} : Bool},
  +same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  lookahead: {U32.is_lt((f + 1 : U32), other) == True{} : Bool} &
    {Model.peek(a, (e + 1 : U32)) == Model.peek(b, (f + 1 : U32)) : U32}) ->
  prefix_line_relation(future, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  (+right_more, +following) = lookahead
  +selections = Equal.cong(U32, Bool, c => U32.is_eq(c, 10), Model.peek(a, (e + 1 : U32)), Model.peek(b, (f + 1 : U32)), following)
  +blanks = Field.equal_offsets(delta, s, t, e, f, starts, scanned)
  -P = Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)) ->
    Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)) ->
    Field.state_snapshot(name, old, id, retry, st, limit) ->
    Field.state_snapshot(name, old, id, retry, next, limit) ->
    prefix_line_relation(future, len, other,
      Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit)
  State.choose(P, U32.is_eq(Model.peek(a, (e + 1 : U32)), 10),
    +lf => (
      +right_lf = State.mirror_bool(U32.is_eq(Model.peek(a, (e + 1 : U32)), 10), U32.is_eq(Model.peek(b, (f + 1 : U32)), 10), True{}, selections, lf)
      State.choose(P, U32.is_eq(s, e),
        +blank => shape_left => shape_right => state_left => state_right =>
          line_crlf_blank_prefix(future, State.Scanner{a, len, s, cr}, State.Scanner{b, other, t, cr},
            e, f, old, name, id, retry, st, next, delta, limit, shape_left, shape_right, hl, hr, hu,
            se, tf, el, fo, starts, scanned, state_left, state_right, left_scan, right_scan, left_cr, right_cr,
            more, right_more, Next.byte_eq(Model.peek(a, (e + 1 : U32)), 10, lf),
            Next.byte_eq(Model.peek(b, (f + 1 : U32)), 10, right_lf),
            blank, State.mirror_bool(U32.is_eq(s, e), U32.is_eq(t, f), True{}, blanks, blank), same),
        +nonblank => shape_left => shape_right => state_left => state_right =>
          field_prefix_add(future, State.Scanner{a, len, s, cr}, State.Scanner{b, other, t, cr},
            e, f, 2, False{}, old, name, id, retry, st, next, delta, limit, shape_left, shape_right, hl, hr, hu,
            se, tf, MNat.le_of_lt(U32.to_nat(e), U32.to_nat(len), el), MNat.le_of_lt(U32.to_nat(f), U32.to_nat(other), fo),
            State.crlf_upper(e, len, limit, el,
              MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl), hu, more),
            State.crlf_upper(f, other, limit, fo,
              MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit, MNat.le_add_right(U32.to_nat(other), 3n), hr), hu, right_more),
            starts, scanned, reserve, same, state_left, state_right,
            State.scanner_cr_followed_field(State.Scanner{a, len, s, cr}, e, st, left_scan, el, left_cr, more,
              Next.byte_eq(Model.peek(a, (e + 1 : U32)), 10, lf), nonblank),
            State.scanner_cr_followed_field(State.Scanner{b, other, t, cr}, f, next, right_scan, fo, right_cr, right_more,
              Next.byte_eq(Model.peek(b, (f + 1 : U32)), 10, right_lf),
              State.mirror_bool(U32.is_eq(s, e), U32.is_eq(t, f), False{}, blanks, nonblank))))),
    +not_lf => (
      +right_not_lf = State.mirror_bool(U32.is_eq(Model.peek(a, (e + 1 : U32)), 10), U32.is_eq(Model.peek(b, (f + 1 : U32)), 10), False{}, selections, not_lf)
      State.choose(P, U32.is_eq(s, e),
        +blank => shape_left => shape_right => state_left => state_right =>
          line_cr_non_lf_blank_prefix(future, State.Scanner{a, len, s, cr}, State.Scanner{b, other, t, cr},
            e, f, old, name, id, retry, st, next, delta, limit, shape_left, shape_right, hl, hr, hu,
            se, tf, el, fo, starts, scanned, state_left, state_right, left_scan, right_scan, left_cr, right_cr,
            more, right_more, not_lf, right_not_lf,
            blank, State.mirror_bool(U32.is_eq(s, e), U32.is_eq(t, f), True{}, blanks, blank), same),
        +nonblank => shape_left => shape_right => state_left => state_right =>
          field_prefix_add(future, State.Scanner{a, len, s, cr}, State.Scanner{b, other, t, cr},
            e, f, 1, False{}, old, name, id, retry, st, next, delta, limit, shape_left, shape_right, hl, hr, hu,
            se, tf, MNat.le_of_lt(U32.to_nat(e), U32.to_nat(len), el), MNat.le_of_lt(U32.to_nat(f), U32.to_nat(other), fo),
            State.cursor_one_upper(U32.to_nat(e), U32.to_nat(len), el),
            State.cursor_one_upper(U32.to_nat(f), U32.to_nat(other), fo),
            starts, scanned, reserve, same, state_left, state_right,
            State.scanner_cr_non_lf_field(State.Scanner{a, len, s, cr}, e, st, left_scan, el, left_cr, more, not_lf, nonblank),
            State.scanner_cr_non_lf_field(State.Scanner{b, other, t, cr}, f, next, right_scan, fo, right_cr, right_more, right_not_lf,
              State.mirror_bool(U32.is_eq(s, e), U32.is_eq(t, f), False{}, blanks, nonblank))))))(
    left_shape, right_shape, left_state, right_state)

def line_cr_common(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +se: MNat.le(U32.to_nat(s), U32.to_nat(e)), +tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), +fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  +starts: Offset.offset(delta, s, t), +scanned: Offset.offset(delta, e, f),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  left_scan: {Refinement.eol_index(U32.to_nat((len - s : U32)), a, s) == e : U32},
  right_scan: {Refinement.eol_index(U32.to_nat((other - t : U32)), b, t) == f : U32},
  left_cr: {Model.peek(a, e) == 13 : U32}, right_cr: {Model.peek(b, f) == 13 : U32},
  +more: {U32.is_lt((e + 1 : U32), len) == True{} : Bool},
  +same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit)) ->
  prefix_line_relation(future, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  line_cr_common_observed(future, old, name, id, retry, a, b, len, other, s, t, e, f, cr, st, next, delta, limit,
    hl, hr, hu, se, tf, el, fo, starts, scanned, reserve, left_scan, right_scan, left_cr, right_cr, more, same,
    left_shape, right_shape, left_state, right_state,
    prefix_following(future, a, b, s, t, e, f, len, other, delta, limit, hu,
      MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl),
      MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit, MNat.le_add_right(U32.to_nat(other), 3n), hr),
      se, tf, el, fo, starts, scanned, more, same))

def cr_boundary_end(+e: U32, +len: U32, +limit: Nat,
  before: MNat.lt(U32.to_nat(e), U32.to_nat(len)),
  hl: MNat.lt(U32.to_nat(len), limit), hu: MNat.le(limit, Lemmas.pow2(32n)),
  no_more: {U32.is_lt((e + 1 : U32), len) == False{} : Bool}) -> {(e + 1 : U32) == len : U32}:
  Lemmas.u32_to_nat_inj((e + 1 : U32), len,
    MNat.le_antisymm(U32.to_nat((e + 1 : U32)), U32.to_nat(len),
      Pair.snd(MNat.le(U32.to_nat(e), U32.to_nat((e + 1 : U32))), MNat.le(U32.to_nat((e + 1 : U32)), U32.to_nat(len)),
        Drain.cursor_step(e, len, limit, before, hl, hu)),
      MNat.le_of_not_lt(U32.to_nat((e + 1 : U32)), U32.to_nat(len),
        Equal.trans(Bool, Nat.is_lt(U32.to_nat((e + 1 : U32)), U32.to_nat(len)), U32.is_lt((e + 1 : U32), len), False{},
          Equal.sym(Bool, U32.is_lt((e + 1 : U32), len), Nat.is_lt(U32.to_nat((e + 1 : U32)), U32.to_nat(len)),
            Lemmas.u32_is_lt_nat((e + 1 : U32), len)), no_more))))

def ends_from_equal_widths(+s: U32, +t: U32, +len: U32, +other: U32, +delta: Nat,
  sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), to: MNat.le(U32.to_nat(t), U32.to_nat(other)),
  starts: Offset.offset(delta, s, t),
  width: {U32.to_nat((len - s : U32)) == U32.to_nat((other - t : U32)) : Nat}) ->
  Offset.offset(delta, len, other):
  Equal.trans(Nat, U32.to_nat(len), Nat.add(U32.to_nat(s), U32.to_nat((len - s : U32))), Nat.add(delta, U32.to_nat(other)),
    Equal.sym(Nat, Nat.add(U32.to_nat(s), U32.to_nat((len - s : U32))), U32.to_nat(len), Budget.span_complete(s, len, sl)),
    Equal.trans(Nat, Nat.add(U32.to_nat(s), U32.to_nat((len - s : U32))),
      Nat.add(U32.to_nat(s), U32.to_nat((other - t : U32))), Nat.add(delta, U32.to_nat(other)),
      Equal.cong(Nat, Nat, x => Nat.add(U32.to_nat(s), x), U32.to_nat((len - s : U32)), U32.to_nat((other - t : U32)), width),
      Equal.trans(Nat, Nat.add(U32.to_nat(s), U32.to_nat((other - t : U32))),
        Nat.add(Nat.add(delta, U32.to_nat(t)), U32.to_nat((other - t : U32))), Nat.add(delta, U32.to_nat(other)),
        Equal.cong(Nat, Nat, x => Nat.add(x, U32.to_nat((other - t : U32))), U32.to_nat(s), Nat.add(delta, U32.to_nat(t)), starts),
        Equal.trans(Nat, Nat.add(Nat.add(delta, U32.to_nat(t)), U32.to_nat((other - t : U32))),
          Nat.add(delta, Nat.add(U32.to_nat(t), U32.to_nat((other - t : U32)))), Nat.add(delta, U32.to_nat(other)),
          MNat.add_assoc(delta, U32.to_nat(t), U32.to_nat((other - t : U32))),
          Equal.cong(Nat, Nat, x => Nat.add(delta, x), Nat.add(U32.to_nat(t), U32.to_nat((other - t : U32))), U32.to_nat(other),
            Budget.span_complete(t, other, to))))))

def equal_continuation_lift(+len: U32, +other: U32, -left: Sse.Line, -right: Sse.Line, +limit: Nat,
  relation: Drain.line_relation(len, other, left, right, limit)) ->
  continuation_line_relation("", len, other, left, right, limit):
  (views, left_valid, right_valid) = relation
  (Equal.cong(Budget.view_type(), Budget.view_type(), continuation_view(""),
    Drain.line_view(len, left), Drain.line_view(other, right), views), left_valid, right_valid)

def line_cr_boundary(future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +se: MNat.le(U32.to_nat(s), U32.to_nat(e)), +tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), +fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  +starts: Offset.offset(delta, s, t), scanned: Offset.offset(delta, e, f),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  left_scan: {Refinement.eol_index(U32.to_nat((len - s : U32)), a, s) == e : U32},
  right_scan: {Refinement.eol_index(U32.to_nat((other - t : U32)), b, t) == f : U32},
  left_cr: {Model.peek(a, e) == 13 : U32}, right_cr: {Model.peek(b, f) == 13 : U32},
  end: {(e + 1 : U32) == len : U32},
  same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit)) ->
  continuation_line_relation(future, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  match future:
    case SNil{}:
      +original = Equal.trans(String,
        Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s),
        Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ "",
        Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t),
        Equal.sym(String, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ "",
          Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s),
          Model.append_nil(Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s))), same)
      +sl = MNat.le_trans(U32.to_nat(s), U32.to_nat(e), U32.to_nat(len), se, MNat.le_of_lt(U32.to_nat(e), U32.to_nat(len), el))
      +to = MNat.le_trans(U32.to_nat(t), U32.to_nat(f), U32.to_nat(other), tf, MNat.le_of_lt(U32.to_nat(f), U32.to_nat(other), fo))
      equal_continuation_lift(len, other,
        Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit,
        State.line_refines(old, name, id, retry, a, b, len, other, s, t, cr, st, next, delta, limit,
          hl, hr, hu, sl, to, starts,
          ends_from_equal_widths(s, t, len, other, delta, sl, to, starts, Budget.observed_widths(a, b, len, other, s, t, original)),
          reserve, left_shape, right_shape, left_state, right_state, original))
    case SCon{Chr{+c}, +tail}:
      line_cr_cut_cons(old, name, id, retry, a, b, len, other, s, t, e, f, c, tail, cr, st, next, delta, limit,
        left_shape, right_shape, hl, hr, hu, se, tf, el, fo, starts, scanned, reserve,
        left_scan, right_scan, left_cr, right_cr, end, same, left_state, right_state)

def line_cr_continuation(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +cr: Bool, st: Sse.St, next: Sse.St, +delta: Nat, +limit: Nat,
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +se: MNat.le(U32.to_nat(s), U32.to_nat(e)), +tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  +el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), +fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  +starts: Offset.offset(delta, s, t), +scanned: Offset.offset(delta, e, f),
  +reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  +left_scan: {Refinement.eol_index(U32.to_nat((len - s : U32)), a, s) == e : U32},
  +right_scan: {Refinement.eol_index(U32.to_nat((other - t : U32)), b, t) == f : U32},
  +left_cr: {Model.peek(a, e) == 13 : U32}, +right_cr: {Model.peek(b, f) == 13 : U32},
  +same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit)) ->
  continuation_line_relation(future, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  -P = @left: Sse.St -> @right: Sse.St ->
    Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)) ->
    Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)) ->
    Field.state_snapshot(name, old, id, retry, left, limit) ->
    Field.state_snapshot(name, old, id, retry, right, limit) ->
    continuation_line_relation(future, len, other,
      Sse.line(Tree.reify(U32, a), len, s, s, cr, left), Sse.line(Tree.reify(U32, b), other, t, t, cr, right), limit)
  State.choose(P, U32.is_lt((e + 1 : U32), len),
    more => left => right => shape_left => shape_right => state_left => state_right =>
      continuation_prefix_lift(future, len, other,
        Sse.line(Tree.reify(U32, a), len, s, s, cr, left), Sse.line(Tree.reify(U32, b), other, t, t, cr, right), limit,
        line_cr_common(future, old, name, id, retry, a, b, len, other, s, t, e, f, cr, left, right, delta, limit,
          hl, hr, hu, se, tf, el, fo, starts, scanned, reserve, left_scan, right_scan, left_cr, right_cr, more, same,
          shape_left, shape_right, state_left, state_right)),
    no_more => left => right => shape_left => shape_right => state_left => state_right =>
      line_cr_boundary(future, old, name, id, retry, a, b, len, other, s, t, e, f, cr, left, right, delta, limit,
        hl, hr, hu, se, tf, el, fo, starts, scanned, reserve, left_scan, right_scan, left_cr, right_cr,
        cr_boundary_end(e, len, limit, el,
          MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl), hu, no_more),
        same, shape_left, shape_right, state_left, state_right))(
    st, next, left_shape, right_shape, left_state, right_state)

def line_prefix_terminal(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32, +e: U32, +f: U32,
  +cr: Bool, st: Sse.St, next: Sse.St, +delta: Nat, +limit: Nat,
  hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  se: MNat.le(U32.to_nat(s), U32.to_nat(e)), tf: MNat.le(U32.to_nat(t), U32.to_nat(f)),
  el: MNat.lt(U32.to_nat(e), U32.to_nat(len)), fo: MNat.lt(U32.to_nat(f), U32.to_nat(other)),
  starts: Offset.offset(delta, s, t), scanned: Offset.offset(delta, e, f),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  left_scan: {Refinement.eol_index(U32.to_nat((len - s : U32)), a, s) == e : U32},
  right_scan: {Refinement.eol_index(U32.to_nat((other - t : U32)), b, t) == f : U32},
  peek: {Model.peek(a, e) == Model.peek(b, f) : U32},
  same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  terminal: Drain.scan_terminal(a, e)) ->
  continuation_line_relation(future, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  match terminal:
    case Inl{+lf}:
      line_lf_continuation(future, old, name, id, retry, a, b, len, other, s, t, e, f, cr, st, next, delta, limit,
        hl, hr, hu, se, tf, el, fo, starts, scanned, reserve, left_scan, right_scan, lf,
        Equal.trans(U32, Model.peek(b, f), Model.peek(a, e), 10, Equal.sym(U32, Model.peek(a, e), Model.peek(b, f), peek), lf),
        same, left_shape, right_shape, left_state, right_state)
    case Inr{+term_cr}:
      line_cr_continuation(future, old, name, id, retry, a, b, len, other, s, t, e, f, cr, st, next, delta, limit,
        hl, hr, hu, se, tf, el, fo, starts, scanned, reserve, left_scan, right_scan, term_cr,
        Equal.trans(U32, Model.peek(b, f), Model.peek(a, e), 13, Equal.sym(U32, Model.peek(a, e), Model.peek(b, f), peek), term_cr),
        same, left_shape, right_shape, left_state, right_state)

def line_prefix_scanned(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  +cr: Bool, st: Sse.St, next: Sse.St, +delta: Nat, +limit: Nat,
  hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)), starts: Offset.offset(delta, s, t),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  scan: Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) |
    prefix_terminal_type(a, b, s, t, len, other, delta,
      Refinement.eol_index(U32.to_nat((len - s : U32)), a, s), Refinement.eol_index(U32.to_nat((other - t : U32)), b, t))) ->
  Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) |
    continuation_line_relation(future, len, other,
      Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  match scan:
    case Inl{clean}: Inl{clean}
    case Inr{(+e, +f, left_scan, right_scan, se, el, tf, fo, scanned, terminal, peek, blanks)}:
      Inr{line_prefix_terminal(future, old, name, id, retry, a, b, len, other, s, t, e, f, cr, st, next, delta, limit,
        hl, hr, hu, se, tf, el, fo, starts, scanned, reserve, left_scan, right_scan, peek, same,
        left_shape, right_shape, left_state, right_state, terminal)}

def line_prefix_refines(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  +cr: Bool, st: Sse.St, next: Sse.St, +delta: Nat, +limit: Nat,
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +starts: Offset.offset(delta, s, t),
  sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), to: MNat.le(U32.to_nat(t), U32.to_nat(other)),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  +same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit)) ->
  Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) |
    continuation_line_relation(future, len, other,
      Sse.line(Tree.reify(U32, a), len, s, s, cr, st), Sse.line(Tree.reify(U32, b), other, t, t, cr, next), limit):
  line_prefix_scanned(future, old, name, id, retry, a, b, len, other, s, t, cr, st, next, delta, limit,
    hl, hr, hu, starts, reserve, same, left_shape, right_shape, left_state, right_state,
    prefix_scan_complete(a, b, s, t, len, other, future, delta, limit, sl, to,
      MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl),
      MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit, MNat.le_add_right(U32.to_nat(other), 3n), hr),
      hu, starts, same))


def normalized_skip_type(+len: U32, +src: Tree.Tree<U32>, +s: U32, +cr: Bool, +text: String) -> Type:
  &pos: U32 -> &pending: Bool ->
    {Sse.skip(cr, Tree.reify(U32, src), len, s) == (Tree.reify(U32, src), pos, pending) : Array<U32> & U32 & Bool} &
    MNat.le(U32.to_nat(s), U32.to_nat(pos)) & MNat.le(U32.to_nat(pos), U32.to_nat(len)) &
    {pending_normal(cr, text) ==
      (pending, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, src), pos), pos)) : Bool & String}

def normalized_skip_lf(+len: U32, +src: Tree.Tree<U32>, +s: U32, +c: U32, +tail: String,
  +limit: Nat, +before: MNat.lt(U32.to_nat(s), U32.to_nat(len)),
  +hl: MNat.lt(U32.to_nat(len), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  selected: {U32.is_eq(c, 10) == True{} : Bool},
  parts: {Model.peek(src, s) == 10 : U32} &
    {Buffer.observed(U32.to_nat((len - (s + 1 : U32) : U32)),
      Bytes.peek(Tree.reify(U32, src), (s + 1 : U32)), (s + 1 : U32)) == tail : String}) ->
  normalized_skip_type(len, src, s, True{}, SCon{Chr{c}, tail}):
  (head, remaining) = parts
  ((s + 1 : U32), False{},
    Drain.skip_pending(len, s, src,
      Equal.trans(Bool, U32.is_lt(s, len), Nat.is_lt(U32.to_nat(s), U32.to_nat(len)), True{},
        Lemmas.u32_is_lt_nat(s, len), before), head),
    Pair.fst(MNat.le(U32.to_nat(s), U32.to_nat((s + 1 : U32))), MNat.le(U32.to_nat((s + 1 : U32)), U32.to_nat(len)),
      Drain.cursor_step(s, len, limit, before, hl, hu)),
    Pair.snd(MNat.le(U32.to_nat(s), U32.to_nat((s + 1 : U32))), MNat.le(U32.to_nat((s + 1 : U32)), U32.to_nat(len)),
      Drain.cursor_step(s, len, limit, before, hl, hu)),
    (%Equal.sym(Bool, U32.is_eq(c, 10), True{}, selected) :
      {pending_head(_, Chr{c}, tail) ==
        (False{}, Buffer.observed(U32.to_nat((len - (s + 1 : U32) : U32)),
          Bytes.peek(Tree.reify(U32, src), (s + 1 : U32)), (s + 1 : U32))) : Bool & String};
     Equal.cong(String, Bool & String, value => (False{}, value), tail,
       Buffer.observed(U32.to_nat((len - (s + 1 : U32) : U32)),
         Bytes.peek(Tree.reify(U32, src), (s + 1 : U32)), (s + 1 : U32)),
       Equal.sym(String, Buffer.observed(U32.to_nat((len - (s + 1 : U32) : U32)),
         Bytes.peek(Tree.reify(U32, src), (s + 1 : U32)), (s + 1 : U32)), tail, remaining))))

def normalized_skip_cons(lf: Bool, +len: U32, +src: Tree.Tree<U32>, +s: U32, +c: U32, +tail: String,
  +limit: Nat, +before: MNat.lt(U32.to_nat(s), U32.to_nat(len)),
  +hl: MNat.lt(U32.to_nat(len), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +selected: {U32.is_eq(c, 10) == lf : Bool},
  +original: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s) == SCon{Chr{c}, tail} : String}) ->
  normalized_skip_type(len, src, s, True{}, SCon{Chr{c}, tail}):
  match lf:
    case True{}:
      +input = Equal.trans(String,
        Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s),
        SCon{Chr{c}, tail}, SCon{Chr{10}, tail}, original,
        Equal.cong(U32, String, value => SCon{Chr{value}, tail}, c, 10, Next.byte_eq(c, 10, selected)))
      normalized_skip_lf(len, src, s, c, tail, limit, before, hl, hu, selected,
        Drain.pending_observation(len, s, src, tail, limit, before, hl, hu, input))
    case False{}:
      +head = Pair.fst({Model.peek(src, s) == c : U32},
        {Buffer.observed(String.length(tail), Bytes.peek(Tree.reify(U32, src), (s + 1 : U32)), (s + 1 : U32)) == tail : String},
        Next.observed_cons_parts(tail, c, src, s, len, Next.observed_width(SCon{Chr{c}, tail}, src, s, len, original), original))
      (s, False{},
        Drain.skip_non_lf(len, s, src,
          Equal.trans(Bool, U32.is_lt(s, len), Nat.is_lt(U32.to_nat(s), U32.to_nat(len)), True{},
            Lemmas.u32_is_lt_nat(s, len), before),
          Equal.trans(Bool, U32.is_eq(Model.peek(src, s), 10), U32.is_eq(c, 10), False{},
            Equal.cong(U32, Bool, value => U32.is_eq(value, 10), Model.peek(src, s), c, head), selected)),
        MNat.le_refl(U32.to_nat(s)), MNat.le_of_lt(U32.to_nat(s), U32.to_nat(len), before),
        (%Equal.sym(Bool, U32.is_eq(c, 10), False{}, selected) :
          {pending_head(_, Chr{c}, tail) ==
            (False{}, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s)) : Bool & String};
         Equal.cong(String, Bool & String, value => (False{}, value), SCon{Chr{c}, tail},
           Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s),
           Equal.sym(String, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s),
             SCon{Chr{c}, tail}, original))))

def normalized_skip(cr: Bool, text: String, +len: U32, +src: Tree.Tree<U32>, +s: U32, +limit: Nat,
  +sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), hl: MNat.lt(U32.to_nat(len), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  +original: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s) == text : String}) ->
  normalized_skip_type(len, src, s, cr, text):
  match cr:
    case False{}:
      (s, False{}, {==}, MNat.le_refl(U32.to_nat(s)), sl,
        Equal.cong(String, Bool & String, value => (False{}, value), text,
          Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s),
          Equal.sym(String, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s), text, original)))
    case True{}:
      match text:
        case SNil{}:
          (s, True{}, skip_pending_empty(len, src, s, Next.empty_position(s, len, sl, Next.observed_width("", src, s, len, original))),
            MNat.le_refl(U32.to_nat(s)), sl,
            Equal.cong(String, Bool & String, value => (True{}, value), "",
              Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s),
              Equal.sym(String, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s), "", original)))
        case SCon{Chr{+c}, +tail}:
          normalized_skip_cons(U32.is_eq(c, 10), len, src, s, c, tail, limit,
            Next.nonempty_available(s, len, String.length(tail), sl, Next.observed_width(SCon{Chr{c}, tail}, src, s, len, original)),
            hl, hu, {==}, original)

def skip_next_restarted(+len: U32, +src: Tree.Tree<U32>, +s: U32, +pos: U32, +cr: Bool, +pending: Bool,
  -st: Sse.St,
  eq: {Sse.skip(cr, Tree.reify(U32, src), len, s) == (Tree.reify(U32, src), pos, pending) : Array<U32> & U32 & Bool},
  lower: MNat.le(U32.to_nat(s), U32.to_nat(pos))) ->
  {Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, cr, st}) ==
    Sse.next.at(len, pos, st, (Tree.reify(U32, src), pos, pending)) : Sse.Reader & Sse.Next}:
  Equal.trans(Sse.Reader & Sse.Next,
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, cr, st}),
    Sse.next.at(len, s, st, (Tree.reify(U32, src), pos, pending)),
    Sse.next.at(len, pos, st, (Tree.reify(U32, src), pos, pending)),
    Equal.cong(Array<U32> & U32 & Bool, Sse.Reader & Sse.Next, result => Sse.next.at(len, s, st, result),
      Sse.skip(cr, Tree.reify(U32, src), len, s), (Tree.reify(U32, src), pos, pending), eq),
    Drain.next_at_restart(len, s, pos, Tree.reify(U32, src), pending, st, lower))

def normalized_next_cursors(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +ends: Offset.offset(delta, len, other),
  hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), +to: MNat.le(U32.to_nat(t), U32.to_nat(other)),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  +same: {(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)) ==
    (other_cr, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)) : Bool & String}) ->
  Budget.next_certificate(len, other,
    Sse.next.at(len, s, st, (Tree.reify(U32, a), s, cr)),
    Sse.next.at(other, t, next, (Tree.reify(U32, b), t, other_cr)), limit):
  +text_eq = Equal.cong(Bool & String, String, value => Pair.snd(Bool, String, value),
    (cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)),
    (other_cr, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)), same)
  %Equal.cong(Bool & String, Bool, value => Pair.fst(Bool, String, value),
    (cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)),
    (other_cr, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)), same) :
    Budget.next_certificate(len, other,
      Sse.next.at(len, s, st, (Tree.reify(U32, a), s, cr)),
      Sse.next.at(other, t, next, (Tree.reify(U32, b), t, _)), limit)
  Budget.next_at_seen_refines(old, name, id, retry, a, b, len, other, s, t, s, t, cr, st, next, delta, limit,
    "", Drain.restarted_tail(len, a, s), "", Drain.restarted_tail(other, b, t), hu,
    Budget.offsets_from_widths(s, t, len, other, delta, sl, to, ends, Budget.observed_widths(a, b, len, other, s, t, text_eq)),
    ends, reserve, left_state, right_state,
    Drain.restarted_buffer(len, a, s, limit, left_shape, hl, sl),
    Drain.restarted_buffer(other, b, t, limit, right_shape, hr, to), text_eq)

def normalized_next_skips(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  same: {pending_normal(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)) : Bool & String},
  left: normalized_skip_type(len, a, s, cr,
    Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)),
  right: normalized_skip_type(other, b, t, other_cr,
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t))) ->
  Budget.next_certificate(len, other,
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, s, cr, st}),
    Sse.next(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, t, other_cr, next}), limit):
  (+pos, +pending, left_eq, +left_lower, +left_upper, left_normal) = left
  (+at, +other_pending, right_eq, right_lower, right_upper, right_normal) = right
  Budget.next_transport(len, other,
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, s, cr, st}),
    Sse.next(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, t, other_cr, next}),
    Sse.next.at(len, pos, st, (Tree.reify(U32, a), pos, pending)),
    Sse.next.at(other, at, next, (Tree.reify(U32, b), at, other_pending)), limit,
    skip_next_restarted(len, a, s, pos, cr, pending, st, left_eq, left_lower),
    skip_next_restarted(other, b, t, at, other_cr, other_pending, next, right_eq, right_lower),
    normalized_next_cursors(old, name, id, retry, a, b, len, other, pos, at, pending, other_pending, st, next, delta, limit,
      hu, ends, hl, hr, left_upper, right_upper,
      reserve_cursor(String.length(old), len, s, pos, limit, left_lower, left_upper, reserve),
      left_shape, right_shape, left_state, right_state,
      Equal.trans(Bool & String,
        (pending, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos)),
        pending_normal(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)),
        (other_pending, Buffer.observed(U32.to_nat((other - at : U32)), Bytes.peek(Tree.reify(U32, b), at), at)),
        Equal.sym(Bool & String,
          pending_normal(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)),
          (pending, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, a), pos), pos)), left_normal),
        Equal.trans(Bool & String,
          pending_normal(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)),
          pending_normal(other_cr, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)),
          (other_pending, Buffer.observed(U32.to_nat((other - at : U32)), Bytes.peek(Tree.reify(U32, b), at), at)),
          same, right_normal))))

def normalized_next_restarted(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), to: MNat.le(U32.to_nat(t), U32.to_nat(other)),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  same: {pending_normal(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)) : Bool & String}) ->
  Budget.next_certificate(len, other,
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, s, cr, st}),
    Sse.next(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, t, other_cr, next}), limit):
  normalized_next_skips(old, name, id, retry, a, b, len, other, s, t, cr, other_cr, st, next, delta, limit,
    hu, ends, hl, hr, reserve, left_shape, right_shape, left_state, right_state, same,
    normalized_skip(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s), len, a, s, limit, sl,
      MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl), hu, {==}),
    normalized_skip(other_cr, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t), other, b, t, limit, to,
      MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit, MNat.le_add_right(U32.to_nat(other), 3n), hr), hu, {==}))

def normalized_next_seen_parts(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  +delta: Nat, +limit: Nat, +left_prefix: String, +left_tail: String, +right_prefix: String, +right_tail: String,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  same: {pending_normal(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)) : Bool & String},
  left: Reader.valid_buffer(left_prefix, left_tail, len, a, s, seen, limit) &
    Reader.valid_buffer(left_prefix, left_tail, len, a, s, seen, limit),
  right: Reader.valid_buffer(right_prefix, right_tail, other, b, t, other_seen, limit) &
    Reader.valid_buffer(right_prefix, right_tail, other, b, t, other_seen, limit)) ->
  Budget.next_certificate(len, other,
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}),
    Sse.next(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next}), limit):
  (restart_left, (shape_left, hl, lower_left, upper_left, width_left, length_left, reads_left, clean_left)) = left
  (restart_right, (shape_right, hr, lower_right, upper_right, width_right, length_right, reads_right, clean_right)) = right
  Budget.next_transport(len, other,
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}),
    Sse.next(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next}),
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, s, cr, st}),
    Sse.next(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, t, other_cr, next}), limit,
    Next.next_restart(cr, left_prefix, left_tail, len, a, s, seen, st, limit, hu, restart_left),
    Next.next_restart(other_cr, right_prefix, right_tail, other, b, t, other_seen, next, limit, hu, restart_right),
    normalized_next_restarted(old, name, id, retry, a, b, len, other, s, t, cr, other_cr, st, next, delta, limit,
      hu, ends, hl, hr,
      MNat.le_trans(U32.to_nat(s), U32.to_nat(seen), U32.to_nat(len), lower_left, upper_left),
      MNat.le_trans(U32.to_nat(t), U32.to_nat(other_seen), U32.to_nat(other), lower_right, upper_right),
      reserve, shape_left, shape_right, left_state, right_state, same))

def normalized_next_seen(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  +delta: Nat, +limit: Nat, +left_prefix: String, +left_tail: String, +right_prefix: String, +right_tail: String,
  hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  same: {pending_normal(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)) : Bool & String},
  left: Reader.valid_buffer(left_prefix, left_tail, len, a, s, seen, limit),
  right: Reader.valid_buffer(right_prefix, right_tail, other, b, t, other_seen, limit)) ->
  Budget.next_certificate(len, other,
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}),
    Sse.next(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next}), limit):
  normalized_next_seen_parts(old, name, id, retry, a, b, len, other, s, t, seen, other_seen, cr, other_cr, st, next,
    delta, limit, left_prefix, left_tail, right_prefix, right_tail, hu, ends, reserve, left_state, right_state, same,
    Boundary.duplicate_valid(left_prefix, left_tail, len, a, s, seen, limit, left),
    Boundary.duplicate_valid(right_prefix, right_tail, other, b, t, other_seen, limit, right))

def normalized_after_next_parts(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  +delta: Nat, +limit: Nat, +left_prefix: String, +left_tail: String, +right_prefix: String, +right_tail: String,
  hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  left_states: Field.state_snapshot(name, old, id, retry, st, limit) & Field.state_snapshot(name, old, id, retry, st, limit),
  right_states: Field.state_snapshot(name, old, id, retry, next, limit) & Field.state_snapshot(name, old, id, retry, next, limit),
  observed: {pending_normal(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)) : Bool & String},
  left_buffers: Reader.valid_buffer(left_prefix, left_tail, len, a, s, seen, limit) &
    Reader.valid_buffer(left_prefix, left_tail, len, a, s, seen, limit),
  right_buffers: Reader.valid_buffer(right_prefix, right_tail, other, b, t, other_seen, limit) &
    Reader.valid_buffer(right_prefix, right_tail, other, b, t, other_seen, limit)) ->
  after_next(len, other, Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st},
    Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next}, limit):
  (left_length_state, left_state) = left_states
  (right_length_state, right_state) = right_states
  (left_length_buffer, left_buffer) = left_buffers
  (right_length_buffer, right_buffer) = right_buffers
  (Pair.fst({result_length(Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st})) == len : U32},
      reader_valid(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}, limit),
      next_length_keep(len, Tree.reify(U32, a), s, seen, cr, st, limit,
        ((a, left_prefix, left_tail, {==}, left_length_buffer), name, old, id, retry, left_length_state))),
    Pair.fst({result_length(Sse.next(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next})) == other : U32},
      reader_valid(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next}, limit),
      next_length_keep(other, Tree.reify(U32, b), t, other_seen, other_cr, next, limit,
        ((b, right_prefix, right_tail, {==}, right_length_buffer), name, old, id, retry, right_length_state))),
    normalized_next_seen(old, name, id, retry, a, b, len, other, s, t, seen, other_seen, cr, other_cr, st, next,
      delta, limit, left_prefix, left_tail, right_prefix, right_tail, hu, ends, reserve,
      left_state, right_state, observed, left_buffer, right_buffer))

def normalized_after_next(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  +delta: Nat, +limit: Nat, +left_prefix: String, +left_tail: String, +right_prefix: String, +right_tail: String,
  hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  observed: {pending_normal(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)) : Bool & String},
  left: Reader.valid_buffer(left_prefix, left_tail, len, a, s, seen, limit),
  right: Reader.valid_buffer(right_prefix, right_tail, other, b, t, other_seen, limit)) ->
  after_next(len, other, Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st},
    Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next}, limit):
  normalized_after_next_parts(old, name, id, retry, a, b, len, other, s, t, seen, other_seen, cr, other_cr, st, next,
    delta, limit, left_prefix, left_tail, right_prefix, right_tail, hu, ends, reserve,
    Budget.snapshot_copy(old, name, id, retry, st, limit, left_state),
    Budget.snapshot_copy(old, name, id, retry, next, limit, right_state), observed,
    Boundary.duplicate_valid(left_prefix, left_tail, len, a, s, seen, limit, left),
    Boundary.duplicate_valid(right_prefix, right_tail, other, b, t, other_seen, limit, right))

def normalized_drain_refines(+fuel: Nat, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, st: Sse.St, next: Sse.St,
  +delta: Nat, +limit: Nat, +left_prefix: String, +left_tail: String, +right_prefix: String, +right_tail: String,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +ends: Offset.offset(delta, len, other),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  observed: {pending_normal(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)) : Bool & String},
  left: Reader.valid_buffer(left_prefix, left_tail, len, a, s, seen, limit),
  right: Reader.valid_buffer(right_prefix, right_tail, other, b, t, other_seen, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(len, other,
    Laws.drain(fuel, Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}), acc),
    Laws.drain(fuel, Sse.next(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next}), other_acc), limit):
  drain_continue(fuel, len, other,
    Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st},
    Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next}, limit,
    drain_refines(fuel, len, other, delta, limit, hu, ends)(
      Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}),
      Sse.next(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next})),
    acc, other_acc,
    normalized_after_next(old, name, id, retry, a, b, len, other, s, t, seen, other_seen, cr, other_cr, st, next,
      delta, limit, left_prefix, left_tail, right_prefix, right_tail, hu, ends, reserve,
      left_state, right_state, observed, left, right), same)

def top_cmp_fin(b: Bool, t: Cmp, not_lt: {Cmp.is_lt(t) == False{} : Bool}) ->
  {Cmp.is_lt(Word.cmp.fin(True{}, b, t)) == False{} : Bool}:
  match b t:
    case False{} LT{}:
      Empty.absurd({Cmp.is_lt(Word.cmp.fin(True{}, False{}, LT{})) == False{} : Bool}, MBool.true_ne_false()(not_lt))
    case False{} EQ{}: {==}
    case False{} GT{}: {==}
    case True{} LT{}:
      Empty.absurd({Cmp.is_lt(Word.cmp.fin(True{}, True{}, LT{})) == False{} : Bool}, MBool.true_ne_false()(not_lt))
    case True{} EQ{}: {==}
    case True{} GT{}: {==}

def top_word_not_lt(n: Nat, w: Word(n)) ->
  {Cmp.is_lt(Word.cmp(n, Word.not(n, Word.zero(n)), w)) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      match w:
        case WCon{+b, +tail}:
          top_cmp_fin(b, Word.cmp(p, Word.not(p, Word.zero(p)), tail), top_word_not_lt(p, tail))

def compact_maximum(x: U32) -> {U32.min(4294967295, x) == x : U32}:
  U32{+w} = x
  %Equal.sym(Bool, U32.is_lt(4294967295, U32{w}), False{}, top_word_not_lt(32n, w)) :
    {Bool.pick(U32, _, 4294967295, U32{w}) == U32{w} : U32}
  {==}

def input_width_selected(zero: Bool, +len: U32, +pos: U32,
  upper: MNat.le(U32.to_nat(pos), U32.to_nat(len)), selected: {U32.is_zero(pos) == zero : Bool}) ->
  {U32.to_nat(Feed.input_length(zero, len, pos)) == U32.to_nat((len - pos : U32)) : Nat}:
  match zero:
    case True{}:
      %Equal.sym(U32, pos, 0, State.unsigned_eq(pos, 0, selected)) :
        {U32.to_nat(len) == U32.to_nat((len - _ : U32)) : Nat}
      Equal.sym(Nat, U32.to_nat((len - 0 : U32)), U32.to_nat(len), zero_width(len))
    case False{}:
      %Equal.sym(U32, U32.min(pos, len), pos, Reader.min_left(pos, len, upper)) :
        {U32.to_nat(U32.min(4294967295, (len - _ : U32))) == U32.to_nat((len - pos : U32)) : Nat}
      Equal.cong(U32, Nat, U32.to_nat, U32.min(4294967295, (len - pos : U32)), (len - pos : U32),
        compact_maximum((len - pos : U32)))

def valid_buffer_observed(+prefix: String, +tail: String, +len: U32, +src: Tree.Tree<U32>,
  +pos: U32, +seen: U32, +limit: Nat,
  valid: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit)) ->
  {Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, src), pos), pos) == prefix ++ tail : String}:
  (shape, hl, lower, upper, width, length, reads, clean) = valid
  %input_width_selected(U32.is_zero(pos), len, pos,
    MNat.le_trans(U32.to_nat(pos), U32.to_nat(seen), U32.to_nat(len), lower, upper), {==}) :
    {Buffer.observed(_, Bytes.peek(Tree.reify(U32, src), pos), pos) == prefix ++ tail : String}
  %Equal.sym(Nat, U32.to_nat(Feed.input_length(U32.is_zero(pos), len, pos)), String.length(prefix ++ tail), length) :
    {Buffer.observed(_, Bytes.peek(Tree.reify(U32, src), pos), pos) == prefix ++ tail : String}
  Packed.reads_observed(prefix ++ tail, src, pos, reads)

def normalized_feed_drain_refines(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, st: Sse.St, next: Sse.St,
  +limit: Nat, +left_prefix: String, +left_tail: String, +right_prefix: String, +right_tail: String,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  observed: {pending_normal(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((len - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)) : Bool & String},
  left: Reader.valid_buffer(left_prefix, left_tail, len, a, s, seen, limit),
  right: Reader.valid_buffer(right_prefix, right_tail, len, b, t, other_seen, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(len, len,
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}, acc),
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, b)}, t, other_seen, other_cr, next}, other_acc), limit):
  normalized_drain_refines(Nat.add(U32.to_nat(len), 1n), old, name, id, retry, a, b, len, len, s, t,
    seen, other_seen, cr, other_cr, st, next, 0n, limit, left_prefix, left_tail, right_prefix, right_tail,
    hu, {==}, reserve, left_state, right_state, observed, left, right, acc, other_acc, same)

def normalized_common_budget(+left: ReaderSeed, +right: ReaderSeed, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +ends: Offset.offset(delta, seed_length(left), seed_length(right)),
  left_reserve: Budget.line_reserved(seed_length(left), reader_line(seed_reader(left)), limit),
  right_reserve: Budget.line_reserved(seed_length(right), reader_line(seed_reader(right)), limit),
  left_valid: reader_valid(seed_reader(left), limit), right_valid: reader_valid(seed_reader(right), limit),
  certificate: after_next(seed_length(left), seed_length(right), seed_reader(left), seed_reader(right), limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(seed_length(left), seed_length(right),
    Laws.feed_drain(seed_reader(left), acc), Laws.feed_drain(seed_reader(right), other_acc), limit):
  +a = Nat.add(U32.to_nat(seed_length(left)), 1n)
  +b = Nat.add(U32.to_nat(seed_length(right)), 1n)
  drain_relation_transport(seed_length(left), seed_length(right), limit,
    Laws.feed_drain(seed_reader(left), acc), Laws.feed_drain(seed_reader(right), other_acc),
    Laws.drain(Nat.add(a, b), Sse.next(seed_reader(left)), acc),
    Laws.drain(Nat.add(a, b), Sse.next(seed_reader(right)), other_acc),
    Equal.sym(Sse.Reader & List<&1, Sse.Message>,
      Laws.drain(Nat.add(a, b), Sse.next(seed_reader(left)), acc), Laws.feed_drain(seed_reader(left), acc),
      seed_feed_drain_sufficient(left, b, acc, limit, hu, left_reserve, left_valid)),
    Equal.sym(Sse.Reader & List<&1, Sse.Message>,
      Laws.drain(Nat.add(a, b), Sse.next(seed_reader(right)), other_acc), Laws.feed_drain(seed_reader(right), other_acc),
      (%Equal.sym(Nat, Nat.add(a, b), Nat.add(b, a), MNat.add_comm(a, b)) :
        {Laws.drain(_, Sse.next(seed_reader(right)), other_acc) == Laws.feed_drain(seed_reader(right), other_acc) :
          Sse.Reader & List<&1, Sse.Message>}
       seed_feed_drain_sufficient(right, a, other_acc, limit, hu, right_reserve, right_valid))),
    drain_continue(Nat.add(a, b), seed_length(left), seed_length(right), seed_reader(left), seed_reader(right), limit,
      drain_refines(Nat.add(a, b), seed_length(left), seed_length(right), delta, limit, hu, ends)(
        Sse.next(seed_reader(left)), Sse.next(seed_reader(right))), acc, other_acc, certificate, same))

def normalized_budget_inputs(+len: U32, +other: U32, -left: Sse.Reader, -right: Sse.Reader,
  +delta: Nat, +limit: Nat, hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  left_input: seed_inputs(len, left, limit), right_input: seed_inputs(other, right, limit),
  certificate: after_next(len, other, left, right, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(len, other, Laws.feed_drain(left, acc), Laws.feed_drain(right, other_acc), limit):
  (+a, +la, +ea, left_valid, left_reserve) = left_input
  (+b, +lb, +eb, right_valid, right_reserve) = right_input
  %Equal.sym(U32, len, seed_length(a), la) :
    drain_relation(_, other, Laws.feed_drain(left, acc), Laws.feed_drain(right, other_acc), limit)
  %Equal.sym(U32, other, seed_length(b), lb) :
    drain_relation(seed_length(a), _, Laws.feed_drain(left, acc), Laws.feed_drain(right, other_acc), limit)
  %Equal.sym(Sse.Reader, left, seed_reader(a), ea) :
    drain_relation(seed_length(a), seed_length(b), Laws.feed_drain(_, acc), Laws.feed_drain(right, other_acc), limit)
  %Equal.sym(Sse.Reader, right, seed_reader(b), eb) :
    drain_relation(seed_length(a), seed_length(b), Laws.feed_drain(seed_reader(a), acc), Laws.feed_drain(_, other_acc), limit)
  normalized_common_budget(a, b, delta, limit, hu,
    (%la : Offset.offset(delta, _, seed_length(b)); %lb : Offset.offset(delta, len, _); ends),
    left_reserve, right_reserve, left_valid, right_valid,
    (%la : after_next(_, seed_length(b), seed_reader(a), seed_reader(b), limit);
     %lb : after_next(len, _, seed_reader(a), seed_reader(b), limit);
     %ea : after_next(len, other, _, seed_reader(b), limit);
     %eb : after_next(len, other, left, _, limit); certificate),
    acc, other_acc, same)

def normalized_seed_snapshot_parts(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +src: Tree.Tree<U32>, +len: U32, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St,
  +limit: Nat, +prefix: String, +tail: String,
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - pos : U32))), 1n), 3n), limit),
  states: Field.state_snapshot(name, old, id, retry, st, limit) & Field.state_snapshot(name, old, id, retry, st, limit),
  buffer: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit)) ->
  seed_inputs(len, Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}, limit):
  (size, keep) = states
  reader_seed(len, Tree.reify(U32, src), pos, seen, cr, st, limit,
    (%Equal.sym(Nat, Budget.state_size(st), String.length(old),
      Budget.snapshot_size(name, old, id, retry, st, limit, size)) :
      MNat.lt(Nat.add(Nat.add(Nat.add(_, U32.to_nat((len - pos : U32))), 1n), 3n), limit); reserve),
    ((src, prefix, tail, {==}, buffer), name, old, id, retry, keep))

def normalized_seed_snapshot(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +src: Tree.Tree<U32>, +len: U32, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St,
  +limit: Nat, +prefix: String, +tail: String,
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - pos : U32))), 1n), 3n), limit),
  state: Field.state_snapshot(name, old, id, retry, st, limit),
  buffer: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit)) ->
  seed_inputs(len, Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}, limit):
  normalized_seed_snapshot_parts(old, name, id, retry, src, len, pos, seen, cr, st, limit, prefix, tail, reserve,
    Budget.snapshot_copy(old, name, id, retry, st, limit, state), buffer)

def normalized_feed_drain_lengths_copies(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  +delta: Nat, +limit: Nat, +left_prefix: String, +left_tail: String, +right_prefix: String, +right_tail: String,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +ends: Offset.offset(delta, len, other),
  +left_reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  right_reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((other - t : U32))), 1n), 3n), limit),
  observed: {pending_normal(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)) : Bool & String},
  left_states: Field.state_snapshot(name, old, id, retry, st, limit) & Field.state_snapshot(name, old, id, retry, st, limit),
  right_states: Field.state_snapshot(name, old, id, retry, next, limit) & Field.state_snapshot(name, old, id, retry, next, limit),
  left_buffers: Reader.valid_buffer(left_prefix, left_tail, len, a, s, seen, limit) &
    Reader.valid_buffer(left_prefix, left_tail, len, a, s, seen, limit),
  right_buffers: Reader.valid_buffer(right_prefix, right_tail, other, b, t, other_seen, limit) &
    Reader.valid_buffer(right_prefix, right_tail, other, b, t, other_seen, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(len, other,
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}, acc),
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next}, other_acc), limit):
  (left_seed, left_next) = left_states
  (right_seed, right_next) = right_states
  (left_seed_buffer, left_next_buffer) = left_buffers
  (right_seed_buffer, right_next_buffer) = right_buffers
  normalized_budget_inputs(len, other,
    Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st},
    Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next}, delta, limit, hu, ends,
    normalized_seed_snapshot(old, name, id, retry, a, len, s, seen, cr, st, limit, left_prefix, left_tail,
      left_reserve, left_seed, left_seed_buffer),
    normalized_seed_snapshot(old, name, id, retry, b, other, t, other_seen, other_cr, next, limit, right_prefix, right_tail,
      right_reserve, right_seed, right_seed_buffer),
    normalized_after_next(old, name, id, retry, a, b, len, other, s, t, seen, other_seen, cr, other_cr, st, next,
      delta, limit, left_prefix, left_tail, right_prefix, right_tail, hu, ends, left_reserve,
      left_next, right_next, observed, left_next_buffer, right_next_buffer),
    acc, other_acc, same)

def normalized_feed_drain_lengths(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  +delta: Nat, +limit: Nat, +left_prefix: String, +left_tail: String, +right_prefix: String, +right_tail: String,
  hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  left_reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  right_reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((other - t : U32))), 1n), 3n), limit),
  observed: {pending_normal(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)) : Bool & String},
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit),
  left_buffer: Reader.valid_buffer(left_prefix, left_tail, len, a, s, seen, limit),
  right_buffer: Reader.valid_buffer(right_prefix, right_tail, other, b, t, other_seen, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(len, other,
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}, acc),
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next}, other_acc), limit):
  normalized_feed_drain_lengths_copies(old, name, id, retry, a, b, len, other, s, t, seen, other_seen, cr, other_cr, st, next,
    delta, limit, left_prefix, left_tail, right_prefix, right_tail, hu, ends, left_reserve, right_reserve, observed,
    Budget.snapshot_copy(old, name, id, retry, st, limit, left_state),
    Budget.snapshot_copy(old, name, id, retry, next, limit, right_state),
    Boundary.duplicate_valid(left_prefix, left_tail, len, a, s, seen, limit, left_buffer),
    Boundary.duplicate_valid(right_prefix, right_tail, other, b, t, other_seen, limit, right_buffer), acc, other_acc, same)


def snapshot_reserved_parts(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  -st: Sse.St, +width: Nat, +limit: Nat,
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), width), 1n), 3n), limit),
  states: Field.state_snapshot(name, old, id, retry, st, limit) & Field.state_snapshot(name, old, id, retry, st, limit)) ->
  MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), width), 1n), 3n), limit) &
    Field.state_snapshot(name, old, id, retry, st, limit):
  (observe, keep) = states
  ((%Budget.snapshot_size(name, old, id, retry, st, limit, observe) :
      MNat.lt(Nat.add(Nat.add(Nat.add(_, width), 1n), 3n), limit); reserve), keep)

def snapshot_reserved(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  -st: Sse.St, +width: Nat, +limit: Nat,
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), width), 1n), 3n), limit),
  state: Field.state_snapshot(name, old, id, retry, st, limit)) ->
  MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), width), 1n), 3n), limit) &
    Field.state_snapshot(name, old, id, retry, st, limit):
  snapshot_reserved_parts(old, name, id, retry, st, width, limit, reserve,
    Budget.snapshot_copy(old, name, id, retry, st, limit, state))

def normalized_drain_state_bounds(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  +delta: Nat, +limit: Nat, +left_prefix: String, +left_tail: String, +right_prefix: String, +right_tail: String,
  hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  observed: {pending_normal(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)) : Bool & String},
  left_buffer: Reader.valid_buffer(left_prefix, left_tail, len, a, s, seen, limit),
  right_buffer: Reader.valid_buffer(right_prefix, right_tail, other, b, t, other_seen, limit),
  left: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit) &
    Field.state_snapshot(name, old, id, retry, st, limit),
  right: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((other - t : U32))), 1n), 3n), limit) &
    Field.state_snapshot(name, old, id, retry, next, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(len, other,
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}, acc),
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next}, other_acc), limit):
  (left_reserve, left_state) = left
  (right_reserve, right_state) = right
  normalized_feed_drain_lengths(old, name, id, retry, a, b, len, other, s, t, seen, other_seen, cr, other_cr, st, next,
    delta, limit, left_prefix, left_tail, right_prefix, right_tail, hu, ends, left_reserve, right_reserve, observed,
    left_state, right_state, left_buffer, right_buffer, acc, other_acc, same)

def normalized_drain_states(+a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  +delta: Nat, +limit: Nat, +left_prefix: String, +left_tail: String, +right_prefix: String, +right_tail: String,
  hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  left_reserve: Budget.line_reserved(len, Sse.LMore{Tree.reify(U32, a), s, cr, st}, limit),
  right_reserve: Budget.line_reserved(other, Sse.LMore{Tree.reify(U32, b), t, other_cr, next}, limit),
  observed: {pending_normal(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s)) ==
    pending_normal(other_cr, Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t)) : Bool & String},
  left_buffer: Reader.valid_buffer(left_prefix, left_tail, len, a, s, seen, limit),
  right_buffer: Reader.valid_buffer(right_prefix, right_tail, other, b, t, other_seen, limit),
  states: Budget.common_states(st, next, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(len, other,
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}, acc),
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next}, other_acc), limit):
  (+name, +old, +id, +retry, left_state, right_state) = states
  normalized_drain_state_bounds(old, name, id, retry, a, b, len, other, s, t, seen, other_seen, cr, other_cr, st, next,
    delta, limit, left_prefix, left_tail, right_prefix, right_tail, hu, ends, observed, left_buffer, right_buffer,
    snapshot_reserved(old, name, id, retry, st, U32.to_nat((len - s : U32)), limit, left_reserve, left_state),
    snapshot_reserved(old, name, id, retry, next, U32.to_nat((other - t : U32)), limit, right_reserve, right_state),
    acc, other_acc, same)

def normalized_pending(view: Budget.view_type()) -> Bool & String:
  (tag, tail, cr, state, message) = view
  pending_normal(cr, tail)

def normalized_reader_drain(+len: U32, +other: U32, -a: Array<U32>, -b: Array<U32>,
  +s: U32, +t: U32, +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  +delta: Nat, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  left_reserve: Budget.line_reserved(len, Sse.LMore{a, s, cr, st}, limit),
  right_reserve: Budget.line_reserved(other, Sse.LMore{b, t, other_cr, next}, limit),
  normal: {normalized_pending(Drain.line_view(len, Sse.LMore{a, s, cr, st})) ==
    normalized_pending(Drain.line_view(other, Sse.LMore{b, t, other_cr, next})) : Bool & String},
  states: {Drain.state_view(st) == Drain.state_view(next) : String & String & String & Maybe<&2, U32>},
  left_valid: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, limit),
  right_valid: reader_valid(Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(len, other,
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, acc),
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, other_acc), limit):
  ((+src, +prefix, +tail, +ea, left_buffer), left_state) = left_valid
  ((+dst, +other_prefix, +other_tail, +eb, right_buffer), right_state) = right_valid
  %Equal.sym(Array<U32>, a, Tree.reify(U32, src), ea) :
    drain_relation(len, other,
      Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, _}, s, seen, cr, st}, acc),
      Laws.feed_drain(Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, other_acc), limit)
  %Equal.sym(Array<U32>, b, Tree.reify(U32, dst), eb) :
    drain_relation(len, other,
      Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, cr, st}, acc),
      Laws.feed_drain(Sse.Reader{Bytes.Bytes{other, _}, t, other_seen, other_cr, next}, other_acc), limit)
  normalized_drain_states(src, dst, len, other, s, t, seen, other_seen, cr, other_cr, st, next,
    delta, limit, prefix, tail, other_prefix, other_tail, hu, ends,
    (%ea : Budget.line_reserved(len, Sse.LMore{_, s, cr, st}, limit); left_reserve),
    (%eb : Budget.line_reserved(other, Sse.LMore{_, t, other_cr, next}, limit); right_reserve),
    (%ea : {normalized_pending(Drain.line_view(len, Sse.LMore{_, s, cr, st})) ==
       normalized_pending(Drain.line_view(other, Sse.LMore{Tree.reify(U32, dst), t, other_cr, next})) : Bool & String};
     %eb : {normalized_pending(Drain.line_view(len, Sse.LMore{a, s, cr, st})) ==
       normalized_pending(Drain.line_view(other, Sse.LMore{_, t, other_cr, next})) : Bool & String}; normal),
    left_buffer, right_buffer, Budget.common_states_valid(st, next, limit, hu, states, left_state, right_state),
    acc, other_acc, same)

def normalized_reader_relation(+len: U32, +other: U32, -left: Sse.Reader, -right: Sse.Reader, +limit: Nat) -> Type:
  {reader_length(left) == len : U32} & {reader_length(right) == other : U32} &
    {normalized_pending(reader_view(left)) == normalized_pending(reader_view(right)) : Bool & String} &
    {Budget.view_state(reader_view(left)) == Budget.view_state(reader_view(right)) : String & String & String & Maybe<&2, U32>} &
    reader_valid(left, limit) & reader_valid(right, limit) &
    Budget.line_reserved(len, reader_line(left), limit) & Budget.line_reserved(other, reader_line(right), limit)

def normalized_readers_drain(+len: U32, +other: U32, left: Sse.Reader, right: Sse.Reader,
  +delta: Nat, +limit: Nat, hu: MNat.le(limit, Lemmas.pow2(32n)), ends: Offset.offset(delta, len, other),
  relation: normalized_reader_relation(len, other, left, right, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(len, other, Laws.feed_drain(left, acc), Laws.feed_drain(right, other_acc), limit):
  Sse.Reader{Bytes.Bytes{+la, a}, +s, +seen, +cr, st} = left
  Sse.Reader{Bytes.Bytes{+lb, b}, +t, +other_seen, +other_cr, next} = right
  (+ea, +eb, normal, states, left_valid, right_valid, left_reserve, right_reserve) = relation
  %ea : drain_relation(_, other,
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}, acc),
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, other_acc), limit)
  %eb : drain_relation(la, _,
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}, acc),
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next}, other_acc), limit)
  normalized_reader_drain(la, lb, a, b, s, t, seen, other_seen, cr, other_cr, st, next, delta, limit, hu,
    (%Equal.sym(U32, la, len, ea) : Offset.offset(delta, _, lb);
     %Equal.sym(U32, lb, other, eb) : Offset.offset(delta, len, _); ends),
    (%Equal.sym(U32, la, len, ea) : Budget.line_reserved(_, Sse.LMore{a, s, cr, st}, limit); left_reserve),
    (%Equal.sym(U32, lb, other, eb) : Budget.line_reserved(_, Sse.LMore{b, t, other_cr, next}, limit); right_reserve),
    normal, states, left_valid, right_valid, acc, other_acc, same)

def normalized_feed_certificates(+len: U32, +other: U32, +left_text: String, +right_text: String,
  +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St, -left: Sse.Reader, -right: Sse.Reader, +limit: Nat,
  normal: {pending_normal(cr, left_text) == pending_normal(other_cr, right_text) : Bool & String},
  states: {Drain.state_view(st) == Drain.state_view(next) : String & String & String & Maybe<&2, U32>},
  a: feed_certificate(len, left_text, cr, st, left, limit),
  b: feed_certificate(other, right_text, other_cr, next, right, limit)) ->
  normalized_reader_relation(len, other, left, right, limit):
  (left_length, left_width, +left_view, left_valid, left_reserve) = a
  (right_length, right_width, +right_view, right_valid, right_reserve) = b
  (left_length, right_length,
    Equal.trans(Bool & String, normalized_pending(reader_view(left)), pending_normal(cr, left_text),
      normalized_pending(reader_view(right)),
      Equal.cong(Budget.view_type(), Bool & String, normalized_pending, reader_view(left),
        (0, left_text, cr, Drain.state_view(st), None{}), left_view),
      Equal.trans(Bool & String, pending_normal(cr, left_text), pending_normal(other_cr, right_text),
        normalized_pending(reader_view(right)), normal,
        Equal.sym(Bool & String, normalized_pending(reader_view(right)), pending_normal(other_cr, right_text),
          Equal.cong(Budget.view_type(), Bool & String, normalized_pending, reader_view(right),
            (0, right_text, other_cr, Drain.state_view(next), None{}), right_view)))),
    Equal.trans(String & String & String & Maybe<&2, U32>, Budget.view_state(reader_view(left)), Drain.state_view(st),
      Budget.view_state(reader_view(right)),
      Equal.cong(Budget.view_type(), String & String & String & Maybe<&2, U32>, Budget.view_state, reader_view(left),
        (0, left_text, cr, Drain.state_view(st), None{}), left_view),
      Equal.trans(String & String & String & Maybe<&2, U32>, Drain.state_view(st), Drain.state_view(next),
        Budget.view_state(reader_view(right)), states,
        Equal.sym(String & String & String & Maybe<&2, U32>, Budget.view_state(reader_view(right)), Drain.state_view(next),
          Equal.cong(Budget.view_type(), String & String & String & Maybe<&2, U32>, Budget.view_state, reader_view(right),
            (0, right_text, other_cr, Drain.state_view(next), None{}), right_view)))),
    left_valid, right_valid, left_reserve, right_reserve)

def normalized_feed_pair_reads(+prefix: String, +tail: String, +other_prefix: String, +other_tail: String,
  +chunk: String, +len: U32, +other: U32, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  +lb: U32, +right: Tree.Tree<U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +eb: {U32.to_nat(lb) == String.length(chunk) : Nat},
  normal: {pending_normal(cr, prefix ++ tail) == pending_normal(other_cr, other_prefix ++ other_tail) : Bool & String},
  states: {Drain.state_view(st) == Drain.state_view(next) : String & String & String & Maybe<&2, U32>},
  left_reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), String.length((prefix ++ tail) ++ chunk)), 1n), 3n), limit),
  right_reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(next), String.length((other_prefix ++ other_tail) ++ chunk)), 1n), 3n), limit),
  left_state: Drain.state_valid(st, limit), right_state: Drain.state_valid(next, limit),
  left_buffer: Reader.valid_buffer(prefix, tail, len, a, s, seen, limit),
  right_buffer: Reader.valid_buffer(other_prefix, other_tail, other, b, t, other_seen, limit),
  reads: Model.Reads(chunk, right, 0) & Model.Reads(chunk, right, 0)) ->
  normalized_reader_relation((Feed.input_length(U32.is_zero(s), len, s) + lb : U32),
    (Feed.input_length(U32.is_zero(t), other, t) + lb : U32),
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, right)}),
    Sse.feed(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next}, Bytes.Bytes{lb, Tree.reify(U32, right)}), limit):
  (left_reads, right_reads) = reads
  normalized_feed_certificates((Feed.input_length(U32.is_zero(s), len, s) + lb : U32),
    (Feed.input_length(U32.is_zero(t), other, t) + lb : U32), (prefix ++ tail) ++ chunk, (other_prefix ++ other_tail) ++ chunk,
    cr, other_cr, st, next,
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, right)}),
    Sse.feed(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next}, Bytes.Bytes{lb, Tree.reify(U32, right)}), limit,
    pending_append_related(cr, other_cr, prefix ++ tail, other_prefix ++ other_tail, chunk, normal), states,
    feed_observed_certificate(prefix, tail, prefix ++ tail, chunk, len, a, s, seen, cr, st, lb, right, limit, hu, eb, {==},
      left_reserve, left_state, left_reads, left_buffer),
    feed_observed_certificate(other_prefix, other_tail, other_prefix ++ other_tail, chunk, other, b, t, other_seen, other_cr,
      next, lb, right, limit, hu, eb, {==}, right_reserve, right_state, right_reads, right_buffer))

def normalized_feed_pair(+prefix: String, +tail: String, +other_prefix: String, +other_tail: String,
  +chunk: String, +len: U32, +other: U32, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, -st: Sse.St, -next: Sse.St,
  +lb: U32, +right: Tree.Tree<U32>, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), eb: {U32.to_nat(lb) == String.length(chunk) : Nat},
  normal: {pending_normal(cr, prefix ++ tail) == pending_normal(other_cr, other_prefix ++ other_tail) : Bool & String},
  states: {Drain.state_view(st) == Drain.state_view(next) : String & String & String & Maybe<&2, U32>},
  left_reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), String.length((prefix ++ tail) ++ chunk)), 1n), 3n), limit),
  right_reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(next), String.length((other_prefix ++ other_tail) ++ chunk)), 1n), 3n), limit),
  left_state: Drain.state_valid(st, limit), right_state: Drain.state_valid(next, limit),
  left_buffer: Reader.valid_buffer(prefix, tail, len, a, s, seen, limit),
  right_buffer: Reader.valid_buffer(other_prefix, other_tail, other, b, t, other_seen, limit),
  reads: Model.Reads(chunk, right, 0)) ->
  normalized_reader_relation((Feed.input_length(U32.is_zero(s), len, s) + lb : U32),
    (Feed.input_length(U32.is_zero(t), other, t) + lb : U32),
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, right)}),
    Sse.feed(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next}, Bytes.Bytes{lb, Tree.reify(U32, right)}), limit):
  normalized_feed_pair_reads(prefix, tail, other_prefix, other_tail, chunk, len, other, a, b, s, t, seen, other_seen,
    cr, other_cr, st, next, lb, right, limit, hu, eb, normal, states, left_reserve, right_reserve,
    left_state, right_state, left_buffer, right_buffer, Offset.reads_duplicate(chunk, right, 0, reads))

def normalized_feed_pair_drain(+prefix: String, +tail: String, +other_prefix: String, +other_tail: String,
  +chunk: String, +len: U32, +other: U32, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +s: U32, +t: U32, +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool, st: Sse.St, next: Sse.St,
  +lb: U32, +right: Tree.Tree<U32>, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), eb: {U32.to_nat(lb) == String.length(chunk) : Nat},
  ends: Offset.offset(delta, (Feed.input_length(U32.is_zero(s), len, s) + lb : U32), (Feed.input_length(U32.is_zero(t), other, t) + lb : U32)),
  normal: {pending_normal(cr, prefix ++ tail) == pending_normal(other_cr, other_prefix ++ other_tail) : Bool & String},
  states: {Drain.state_view(st) == Drain.state_view(next) : String & String & String & Maybe<&2, U32>},
  left_reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), String.length((prefix ++ tail) ++ chunk)), 1n), 3n), limit),
  right_reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(next), String.length((other_prefix ++ other_tail) ++ chunk)), 1n), 3n), limit),
  left_state: Drain.state_valid(st, limit), right_state: Drain.state_valid(next, limit),
  left_buffer: Reader.valid_buffer(prefix, tail, len, a, s, seen, limit),
  right_buffer: Reader.valid_buffer(other_prefix, other_tail, other, b, t, other_seen, limit),
  reads: Model.Reads(chunk, right, 0),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation((Feed.input_length(U32.is_zero(s), len, s) + lb : U32),
    (Feed.input_length(U32.is_zero(t), other, t) + lb : U32),
    Laws.feed_drain(Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, right)}), acc),
    Laws.feed_drain(Sse.feed(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next}, Bytes.Bytes{lb, Tree.reify(U32, right)}), other_acc), limit):
  normalized_readers_drain((Feed.input_length(U32.is_zero(s), len, s) + lb : U32),
    (Feed.input_length(U32.is_zero(t), other, t) + lb : U32),
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, a)}, s, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, right)}),
    Sse.feed(Sse.Reader{Bytes.Bytes{other, Tree.reify(U32, b)}, t, other_seen, other_cr, next}, Bytes.Bytes{lb, Tree.reify(U32, right)}),
    delta, limit, hu, ends,
    normalized_feed_pair(prefix, tail, other_prefix, other_tail, chunk, len, other, a, b, s, t, seen, other_seen,
      cr, other_cr, st, next, lb, right, limit, hu, eb, normal, states, left_reserve, right_reserve,
      left_state, right_state, left_buffer, right_buffer, reads), acc, other_acc, same)

def pending_at(cr: Bool, pos: U32, len: U32) -> Data:
  match cr:
    case False{}: Unit
    case True{}: {pos == len : U32}

def pending_line(+len: U32, line: Sse.Line) -> Type:
  match line:
    case Sse.LMore{a, pos, cr, st}: pending_at(cr, pos, len)
    case Sse.LWant{a, pos, cr, st}: pending_at(cr, pos, len)
    case Sse.LGot{a, pos, cr, st, event}: pending_at(cr, pos, len)

def pending_dispatch(result: Sse.St & Maybe<&1, Sse.Message>, -a: Array<U32>, +len: U32, +pos: U32, +cr: Bool,
  pending: pending_at(cr, pos, len)) -> pending_line(len, Sse.line.got(a, pos, cr, result)):
  (st, message) = result
  match message:
    case None{}: pending
    case Some{event}: pending

def pending_field(result: Array<U32> & Sse.St, +len: U32, +pos: U32, +cr: Bool,
  pending: pending_at(cr, pos, len)) -> pending_line(len, Sse.line.set(pos, cr, result)):
  (a, st) = result
  pending

def pending_body(blank: Bool, a: Array<U32>, +len: U32, +s: U32, +e: U32, +pos: U32, +cr: Bool, st: Sse.St,
  pending: pending_at(cr, pos, len)) -> pending_line(len, Sse.line.body(blank, a, len, s, e, pos, cr, st)):
  match blank:
    case True{}: pending_dispatch(Sse.dispatch(st), a, len, pos, cr, pending)
    case False{}: pending_field(Sse.field(a, len, s, e, st), len, pos, cr, pending)

def pending_crlf(+len: U32, +s: U32, +e: U32, st: Sse.St, result: Array<U32> & U32) ->
  pending_line(len, Sse.line.crlf(len, s, e, st, result)):
  (a, +c) = result
  pending_body(U32.is_eq(s, e), a, len, s, e, Bool.pick(U32, U32.is_eq(c, 10), (e + 2 : U32), (e + 1 : U32)),
    False{}, st, Unit{})

def pending_cr(more: Bool, a: Array<U32>, +len: U32, +s: U32, +e: U32, st: Sse.St, +limit: Nat,
  before: MNat.lt(U32.to_nat(e), U32.to_nat(len)), hl: MNat.lt(U32.to_nat(len), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)), selected: {U32.is_lt((e + 1 : U32), len) == more : Bool}) ->
  pending_line(len, Sse.line.cr(more, a, len, s, e, st)):
  match more:
    case True{}: pending_crlf(len, s, e, st, Bytes.peek(a, (e + 1 : U32)))
    case False{}:
      pending_body(U32.is_eq(s, e), a, len, s, e, (e + 1 : U32), True{}, st,
        cr_boundary_end(e, len, limit, before, hl, hu, selected))



def pending_terminal_tree(+src: Tree.Tree<U32>, +len: U32, +s: U32, +e: U32, st: Sse.St, +limit: Nat,
  before: MNat.lt(U32.to_nat(e), U32.to_nat(len)), hl: MNat.lt(U32.to_nat(len), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)), terminal: Drain.scan_terminal(src, e)) ->
  pending_line(len, Sse.line.term(len, s, e, st, Bytes.peek(Tree.reify(U32, src), e))):
  match terminal:
    case Inl{lf}:
      %Equal.sym(Sse.Line,
        Sse.line.term(len, s, e, st, Bytes.peek(Tree.reify(U32, src), e)),
        Sse.line.body(U32.is_eq(s, e), Tree.reify(U32, src), len, s, e, (e + 1 : U32), False{}, st),
        Drain.line_term_lf(src, len, s, e, st, lf)) : pending_line(len, _)
      pending_body(U32.is_eq(s, e), Tree.reify(U32, src), len, s, e, (e + 1 : U32), False{}, st, Unit{})
    case Inr{cr}:
      %Equal.sym(Sse.Line,
        Sse.line.term(len, s, e, st, Bytes.peek(Tree.reify(U32, src), e)),
        Sse.line.cr(U32.is_lt((e + 1 : U32), len), Tree.reify(U32, src), len, s, e, st),
        Drain.line_term_cr(src, len, s, e, st, cr)) : pending_line(len, _)
      pending_cr(U32.is_lt((e + 1 : U32), len), Tree.reify(U32, src), len, s, e, st, limit, before, hl, hu, {==})

def pending_line_end(want: Bool, +src: Tree.Tree<U32>, +len: U32, +s: U32, +e: U32, st: Sse.St, +limit: Nat,
  upper: MNat.le(U32.to_nat(e), U32.to_nat(len)), hl: MNat.lt(U32.to_nat(len), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)), +selected: {U32.is_eq(e, len) == want : Bool},
  outcome: {e == len : U32} | Drain.scan_terminal(src, e)) ->
  pending_line(len, Sse.line.end(want, Tree.reify(U32, src), len, s, e, False{}, st)):
  match want:
    case True{}: Unit{}
    case False{}:
      pending_terminal_tree(src, len, s, e, st, limit, Field.strict_of_le_ne(e, len, upper, selected), hl, hu,
        State.terminal_inside(src, e, len, selected, outcome))

def pending_line_scanned(+src: Tree.Tree<U32>, +len: U32, +s: U32, st: Sse.St, +limit: Nat,
  hl: MNat.lt(U32.to_nat(len), limit), hu: MNat.le(limit, Lemmas.pow2(32n)),
  scan: Drain.line_scan_bounded_type(src, s, len, Refinement.eol_index(U32.to_nat((len - s : U32)), src, s))) ->
  pending_line(len, Sse.line(Tree.reify(U32, src), len, s, s, False{}, st)):
  (+e, +eq, lower, upper, terminal) = scan
  %Equal.sym(Sse.Line,
    Sse.line(Tree.reify(U32, src), len, s, s, False{}, st),
    Sse.line.end(U32.is_eq(e, len), Tree.reify(U32, src), len, s, e, False{}, st),
    Drain.line_scanned_at(src, len, s, e, False{}, st, eq)) : pending_line(len, _)
  pending_line_end(U32.is_eq(e, len), src, len, s, e, st, limit, upper, hl, hu, {==}, terminal)

def line_pending_exhausted(+src: Tree.Tree<U32>, +len: U32, +s: U32, st: Sse.St, +limit: Nat,
  sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), +hl: MNat.lt(U32.to_nat(len), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n))) ->
  pending_line(len, Sse.line(Tree.reify(U32, src), len, s, s, False{}, st)):
  pending_line_scanned(src, len, s, st, limit, hl, hu, Drain.line_scan_bounded(src, s, len, limit, sl, hl, hu))

def line_pending_snapshot(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +src: Tree.Tree<U32>, +len: U32, +s: U32, -st: Sse.St, +limit: Nat,
  sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), hl: MNat.lt(U32.to_nat(len), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)), state: Field.state_snapshot(name, old, id, retry, st, limit)) ->
  pending_line(len, Sse.line(Tree.reify(U32, src), len, s, s, False{}, st)):
  (+data_len, +data, eq, shape, width, bound, reads) = state
  %Equal.sym(Sse.St, st, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, eq) :
    pending_line(len, Sse.line(Tree.reify(U32, src), len, s, s, False{}, _))
  line_pending_exhausted(src, len, s, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry},
    limit, sl, hl, hu)

def pending_tail(cr: Bool, text: String) -> Type:
  match cr:
    case False{}: Unit
    case True{}: {text == "" : String}

def pending_at_tail(cr: Bool, +src: Tree.Tree<U32>, +len: U32, +pos: U32,
  at: pending_at(cr, pos, len)) ->
  pending_tail(cr, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, src), pos), pos)):
  match cr:
    case False{}: Unit{}
    case True{}: terminal_unread_at(len, src, pos, at)

def continuation_ready_type(+cr: Bool, +other_cr: Bool, +left: String, +right: String, +future: String) -> Type:
  ({cr == True{} : Bool} & {left == "" : String}) |
    ({cr == False{} : Bool} & {other_cr == False{} : Bool} & {left ++ future == right : String})

def continuation_ready(cr: Bool, other_cr: Bool, +left: String, +right: String, +future: String,
  left_pending: pending_tail(cr, left), right_pending: pending_tail(other_cr, right),
  same: {pending_normal(cr, left ++ future) == pending_normal(other_cr, right) : Bool & String}) ->
  continuation_ready_type(cr, other_cr, left, right, future):
  match cr:
    case True{}: Inl{({==}, left_pending)}
    case False{}:
      match other_cr:
        case False{}:
          Inr{({==}, {==},
            Equal.cong(Bool & String, String, value => Pair.snd(Bool, String, value),
              (False{}, left ++ future), (False{}, right), same))}
        case True{}:
          Empty.absurd(continuation_ready_type(False{}, True{}, left, right, future),
            MBool.false_ne_true()(
              Equal.trans(Bool, False{}, Pair.fst(Bool, String, pending_normal(True{}, right)), True{},
                Equal.cong(Bool & String, Bool, value => Pair.fst(Bool, String, value),
                  (False{}, left ++ future), pending_normal(True{}, right), same),
                Equal.cong(String, Bool, value => Pair.fst(Bool, String, pending_normal(True{}, value)),
                  right, "", right_pending))))

def self_width(+len: U32) -> {U32.to_nat((len - len : U32)) == 0n : Nat}:
  Equal.trans(Nat, U32.to_nat((len - len : U32)), Nat.sub(U32.to_nat(len), U32.to_nat(len)), 0n,
    Lemmas.u32_sub_nat(len, len, MNat.le_refl(U32.to_nat(len))), MNat.sub_self(U32.to_nat(len)))

def scan_at_end(+src: Tree.Tree<U32>, +len: U32) ->
  {Refinement.eol_index(U32.to_nat((len - len : U32)), src, len) == len : U32}:
  %Equal.sym(Nat, U32.to_nat((len - len : U32)), 0n, self_width(len)) :
    {Refinement.eol_index(_, src, len) == len : U32}
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, src), len),
    (Tree.reify(U32, src), Model.peek(src, len)), Buffer.tree_peek(src, len)) :
    {Buffer.index(Sse.eol(0n, _, len)) == len : U32}
  {==}

def line_at_end(+src: Tree.Tree<U32>, +len: U32, +cr: Bool, -st: Sse.St) ->
  {Sse.line(Tree.reify(U32, src), len, len, len, cr, st) == Sse.LWant{Tree.reify(U32, src), len, cr, st} : Sse.Line}:
  Equal.trans(Sse.Line, Sse.line(Tree.reify(U32, src), len, len, len, cr, st),
    Sse.line.end(U32.is_eq(len, len), Tree.reify(U32, src), len, len, len, cr, st),
    Sse.LWant{Tree.reify(U32, src), len, cr, st},
    Drain.line_scanned_at(src, len, len, len, cr, st, scan_at_end(src, len)),
    (%Equal.sym(Bool, U32.is_eq(len, len), True{}, Drain.endpoint_is_eq(len, len, {==})) :
      {Sse.line.end(_, Tree.reify(U32, src), len, len, len, cr, st) == Sse.LWant{Tree.reify(U32, src), len, cr, st} : Sse.Line};
     {==}))

def pending_step(cr: Bool, +len: U32, -a: Array<U32>, +pos: U32, -st: Sse.St, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), pending: pending_at(cr, pos, len),
  valid: Drain.line_valid(len, Sse.LMore{a, pos, cr, st}, limit)) ->
  pending_line(len, Sse.line(a, len, pos, pos, cr, st)):
  match cr:
    case False{}:
      ((+src, prefix, tail, eq, shape, hl, lower, upper, width, length, reads, clean),
        +name, +old, +id, +retry, state) = valid
      %Equal.sym(Array<U32>, a, Tree.reify(U32, src), eq) :
        pending_line(len, Sse.line(_, len, pos, pos, False{}, st))
      line_pending_snapshot(old, name, id, retry, src, len, pos, st, limit, upper,
        MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl),
        hu, state)
    case True{}:
      ((+src, prefix, tail, eq, buffer), state) = valid
      %Equal.sym(Array<U32>, a, Tree.reify(U32, src), eq) :
        pending_line(len, Sse.line(_, len, pos, pos, True{}, st))
      %Equal.sym(U32, pos, len, pending) :
        pending_line(len, Sse.line(Tree.reify(U32, src), len, _, _, True{}, st))
      %Equal.sym(Sse.Line,
        Sse.line(Tree.reify(U32, src), len, len, len, True{}, st),
        Sse.LWant{Tree.reify(U32, src), len, True{}, st}, line_at_end(src, len, True{}, st)) : pending_line(len, _)
      {==}

def pending_result(+len: U32, result: Sse.Reader & Sse.Next) -> Type:
  (Sse.Reader{buf, pos, seen, cr, st}, next) = result
  pending_at(cr, pos, len)

def pending_stop(+len: U32, line: Sse.Line, pending: pending_line(len, line)) ->
  pending_result(len, Sse.stop(line, len)):
  match line:
    case Sse.LMore{a, pos, cr, st}: pending
    case Sse.LWant{a, pos, cr, st}: pending
    case Sse.LGot{a, pos, cr, st, event}: pending

def pending_loop_goal(+fuel: Nat, +len: U32, -line: Sse.Line, +limit: Nat) -> Type:
  pending_line(len, line) -> Budget.line_reserved(len, line, limit) -> Drain.line_valid(len, line, limit) ->
    pending_result(len, Sse.loop(fuel, line, len))

def pending_loop_certificate(+fuel: Nat, +len: U32, +start: U32, -line: Sse.Line, +limit: Nat,
  ih: pending_loop_goal(fuel, len, line, limit), pending: pending_line(len, line),
  cert: Drain.line_valid(len, line, limit) & Budget.line_reserved(len, line, limit) & Budget.line_progress(start, len, line)) ->
  pending_result(len, Sse.loop(fuel, line, len)):
  (valid, reserve, progress) = cert
  ih(pending, reserve, valid)

def pending_loop_more(+fuel: Nat, +len: U32, a: Array<U32>, +pos: U32, +cr: Bool, st: Sse.St, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), ih: @line: Sse.Line -> pending_loop_goal(fuel, len, line, limit),
  pending: pending_at(cr, pos, len), reserve: Budget.line_reserved(len, Sse.LMore{a, pos, cr, st}, limit),
  copies: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, pos, cr, st}, limit) &
    reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, pos, cr, st}, limit)) ->
  pending_result(len, Sse.loop(fuel, Sse.line(a, len, pos, pos, cr, st), len)):
  (geometry, preservation) = copies
  pending_loop_certificate(fuel, len, pos, Sse.line(a, len, pos, pos, cr, st), limit,
    ih(Sse.line(a, len, pos, pos, cr, st)), pending_step(cr, len, a, pos, st, limit, hu, pending, geometry),
    Budget.step_preserves(len, a, pos, cr, st, limit, hu, reserve, preservation))

def pending_loop_zero(+len: U32, line: Sse.Line, +limit: Nat) -> pending_loop_goal(0n, len, line, limit):
  pending => reserve => valid => pending_stop(len, line, pending)

def pending_loop_succ(+fuel: Nat, +len: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)),
  ih: @line: Sse.Line -> pending_loop_goal(fuel, len, line, limit), line: Sse.Line) ->
  pending_loop_goal(1n+fuel, len, line, limit):
  match line:
    case Sse.LMore{a, +pos, +cr, st}:
      pending => reserve => valid =>
        pending_loop_more(fuel, len, a, pos, cr, st, limit, hu, ih, pending, reserve,
          reader_valid_copy(len, a, pos, pos, cr, st, limit, valid))
    case Sse.LWant{a, pos, cr, st}: pending => reserve => valid => pending
    case Sse.LGot{a, pos, cr, st, event}: pending => reserve => valid => pending

def loop_pending(fuel: Nat, +len: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n))) ->
  @line: Sse.Line -> pending_loop_goal(fuel, len, line, limit):
  match fuel:
    case 0n: line => pending_loop_zero(len, line, limit)
    case 1n+ +p: line => pending_loop_succ(p, len, limit, hu, loop_pending(p, len, limit, hu), line)

def skip_at_end(cr: Bool, +src: Tree.Tree<U32>, +len: U32) ->
  {Sse.skip(cr, Tree.reify(U32, src), len, len) == (Tree.reify(U32, src), len, cr) : Array<U32> & U32 & Bool}:
  match cr:
    case False{}: {==}
    case True{}: skip_pending_empty(len, src, len, {==})

def next_at_end(+src: Tree.Tree<U32>, +len: U32, +cr: Bool, -st: Sse.St) ->
  {Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}) ==
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, Sse.Want{}) : Sse.Reader & Sse.Next}:
  Equal.trans(Sse.Reader & Sse.Next,
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}),
    Sse.next.at(len, len, st, (Tree.reify(U32, src), len, cr)),
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, Sse.Want{}),
    Equal.cong(Array<U32> & U32 & Bool, Sse.Reader & Sse.Next, result => Sse.next.at(len, len, st, result),
      Sse.skip(cr, Tree.reify(U32, src), len, len), (Tree.reify(U32, src), len, cr), skip_at_end(cr, src, len)),
    Equal.trans(Sse.Reader & Sse.Next,
      Sse.next.at(len, len, st, (Tree.reify(U32, src), len, cr)),
      Sse.loop(Nat.add(U32.to_nat((len - len : U32)), 2n), Sse.LWant{Tree.reify(U32, src), len, cr, st}, len),
      (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, Sse.Want{}),
      Equal.cong(Sse.Line, Sse.Reader & Sse.Next, line => Sse.loop(Nat.add(U32.to_nat((len - len : U32)), 2n), line, len),
        Sse.line(Tree.reify(U32, src), len, len, len, cr, st),
        Sse.LWant{Tree.reify(U32, src), len, cr, st}, line_at_end(src, len, cr, st)),
      Drain.loop_want(Nat.add(U32.to_nat((len - len : U32)), 2n), Tree.reify(U32, src), len, len, cr, st)))

def feed_drain_at_end(+src: Tree.Tree<U32>, +len: U32, +cr: Bool, -st: Sse.St, -acc: List<&1, Sse.Message>) ->
  {Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, acc) ==
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, acc) : Sse.Reader & List<&1, Sse.Message>}:
  Equal.trans(Sse.Reader & List<&1, Sse.Message>,
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, acc),
    Laws.drain(Nat.add(U32.to_nat(len), 1n),
      (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, Sse.Want{}), acc),
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, acc),
    Equal.cong(Sse.Reader & Sse.Next, Sse.Reader & List<&1, Sse.Message>,
      result => Laws.drain(Nat.add(U32.to_nat(len), 1n), result, acc),
      Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}),
      (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, Sse.Want{}), next_at_end(src, len, cr, st)),
    drain_want(Nat.add(U32.to_nat(len), 1n), Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, acc))

def exhausted_feed_commutes(+src: Tree.Tree<U32>, +len: U32, +cr: Bool, -st: Sse.St,
  +lb: U32, +right: Tree.Tree<U32>, -acc: List<&1, Sse.Message>) ->
  {feed_after(lb, right, Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, acc)) ==
    feed_after(lb, right, (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, acc)) : Sse.Reader & List<&1, Sse.Message>}:
  Equal.cong(Sse.Reader & List<&1, Sse.Message>, Sse.Reader & List<&1, Sse.Message>, feed_after(lb, right),
    Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, acc),
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, acc),
    feed_drain_at_end(src, len, cr, st, acc))

def skipped_pending(+len: U32, skipped: Array<U32> & U32 & Bool) -> Type:
  (a, pos, cr) = skipped
  pending_at(cr, pos, len)

def skipped_byte_pending(+len: U32, +pos: U32, input: Array<U32> & U32) ->
  skipped_pending(len, Sse.skip.byte(pos, input)):
  (a, c) = input
  Unit{}

def skip_geometry_selected(some: Bool, +len: U32, a: Array<U32>, +pos: U32,
  upper: MNat.le(U32.to_nat(pos), U32.to_nat(len)), selected: {U32.is_lt(pos, len) == some : Bool}) ->
  skipped_pending(len, Sse.skip.at(some, a, pos)):
  match some:
    case True{}: skipped_byte_pending(len, pos, Bytes.peek(a, pos))
    case False{}:
      Lemmas.u32_to_nat_inj(pos, len,
        MNat.le_antisymm(U32.to_nat(pos), U32.to_nat(len), upper,
          MNat.le_of_not_lt(U32.to_nat(pos), U32.to_nat(len),
            Equal.trans(Bool, Nat.is_lt(U32.to_nat(pos), U32.to_nat(len)), U32.is_lt(pos, len), False{},
              Equal.sym(Bool, U32.is_lt(pos, len), Nat.is_lt(U32.to_nat(pos), U32.to_nat(len)), Lemmas.u32_is_lt_nat(pos, len)),
              selected))))

def skip_geometry(cr: Bool, +len: U32, a: Array<U32>, +pos: U32,
  upper: MNat.le(U32.to_nat(pos), U32.to_nat(len))) ->
  skipped_pending(len, Sse.skip(cr, a, len, pos)):
  match cr:
    case False{}: Unit{}
    case True{}: skip_geometry_selected(U32.is_lt(pos, len), len, a, pos, upper, {==})

def next_at_pending(+len: U32, a: Array<U32>, +pos: U32, +cr: Bool, st: Sse.St, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), pending: pending_at(cr, pos, len),
  reserve: Budget.line_reserved(len, Sse.LMore{a, pos, cr, st}, limit),
  valid: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, pos, cr, st}, limit)) ->
  pending_result(len, Sse.next.at(len, pos, st, (a, pos, cr))):
  pending_loop_more(Nat.add(U32.to_nat((len - pos : U32)), 2n), len, a, pos, cr, st, limit, hu,
    loop_pending(Nat.add(U32.to_nat((len - pos : U32)), 2n), len, limit, hu), pending, reserve,
    reader_valid_copy(len, a, pos, pos, cr, st, limit, valid))

def next_at_pending_snapshot(+src: Tree.Tree<U32>, +len: U32, +pos: U32, +cr: Bool, -st: Sse.St,
  +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit),
  upper: MNat.le(U32.to_nat(pos), U32.to_nat(len)), pending: pending_at(cr, pos, len),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - pos : U32))), 1n), 3n), limit),
  shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(src)),
  state: Field.state_snapshot(name, old, id, retry, st, limit)) ->
  pending_result(len, Sse.next.at(len, pos, st, (Tree.reify(U32, src), pos, cr))):
  (+data_len, +data, +eq, data_shape, +width, bound, reads) = state
  %Equal.sym(Sse.St, st, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, eq) :
    pending_result(len, Sse.next.at(len, pos, _, (Tree.reify(U32, src), pos, cr)))
  next_at_pending(len, Tree.reify(U32, src), pos, cr,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit, hu, pending,
    (%Equal.sym(Nat, U32.to_nat(data_len), String.length(old), width) :
      MNat.lt(Nat.add(Nat.add(Nat.add(_, U32.to_nat((len - pos : U32))), 1n), 3n), limit); reserve),
    ((src, "", Drain.restarted_tail(len, src, pos), {==}, Drain.restarted_buffer(len, src, pos, limit, shape, hl, upper)),
      name, old, id, retry, data_len, data, {==}, data_shape, width, bound, reads))

def next_pending_skipped(+src: Tree.Tree<U32>, +len: U32, +s: U32, +cr: Bool, -st: Sse.St,
  +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit),
  sl: MNat.le(U32.to_nat(s), U32.to_nat(len)),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(src)),
  state: Field.state_snapshot(name, old, id, retry, st, limit),
  skipped: normalized_skip_type(len, src, s, cr,
    Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s))) ->
  pending_result(len, Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, cr, st})):
  (+pos, +pending, +eq, +lower, +upper, normal) = skipped
  %Equal.sym(Sse.Reader & Sse.Next,
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, cr, st}),
    Sse.next.at(len, pos, st, (Tree.reify(U32, src), pos, pending)),
    skip_next_restarted(len, src, s, pos, cr, pending, st, eq, lower)) : pending_result(len, _)
  next_at_pending_snapshot(src, len, pos, pending, st, old, name, id, retry, limit, hu, hl, upper,
    (%eq : skipped_pending(len, _); skip_geometry(cr, len, Tree.reify(U32, src), s, sl)),
    reserve_cursor(String.length(old), len, s, pos, limit, lower, upper, reserve), shape, state)

def next_pending_restarted(+src: Tree.Tree<U32>, +len: U32, +s: U32, +cr: Bool, -st: Sse.St,
  +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit),
  +sl: MNat.le(U32.to_nat(s), U32.to_nat(len)),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(src)),
  state: Field.state_snapshot(name, old, id, retry, st, limit)) ->
  pending_result(len, Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, cr, st})):
  next_pending_skipped(src, len, s, cr, st, old, name, id, retry, limit, hu, hl, sl, reserve, shape, state,
    normalized_skip(cr, Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, src), s), s),
      len, src, s, limit, sl,
      MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl),
      hu, {==}))

def next_pending_seen_copies(+prefix: String, +tail: String, +src: Tree.Tree<U32>, +len: U32,
  +s: U32, +seen: U32, +cr: Bool, -st: Sse.St,
  +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  state: Field.state_snapshot(name, old, id, retry, st, limit),
  buffers: Reader.valid_buffer(prefix, tail, len, src, s, seen, limit) &
    Reader.valid_buffer(prefix, tail, len, src, s, seen, limit)) ->
  pending_result(len, Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, cr, st})):
  (restart, (shape, hl, lower, upper, width, length, reads, clean)) = buffers
  %Equal.sym(Sse.Reader & Sse.Next,
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, cr, st}),
    Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, s, cr, st}),
    Next.next_restart(cr, prefix, tail, len, src, s, seen, st, limit, hu, restart)) : pending_result(len, _)
  next_pending_restarted(src, len, s, cr, st, old, name, id, retry, limit, hu, hl,
    MNat.le_trans(U32.to_nat(s), U32.to_nat(seen), U32.to_nat(len), lower, upper), reserve, shape, state)

def next_pending_seen(+prefix: String, +tail: String, +src: Tree.Tree<U32>, +len: U32,
  +s: U32, +seen: U32, +cr: Bool, -st: Sse.St,
  +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  state: Field.state_snapshot(name, old, id, retry, st, limit),
  buffer: Reader.valid_buffer(prefix, tail, len, src, s, seen, limit)) ->
  pending_result(len, Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, s, seen, cr, st})):
  next_pending_seen_copies(prefix, tail, src, len, s, seen, cr, st, old, name, id, retry, limit, hu, reserve, state,
    Boundary.duplicate_valid(prefix, tail, len, src, s, seen, limit, buffer))

def false_view_continuation(+future: String, +tag: U32, +tail: String, +cr: Bool,
  -state: String & String & String & Maybe<&2, U32>, -message: Maybe<&1, String & String & String>,
  ready: {cr == False{} : Bool}) ->
  {continuation_view(future, (tag, tail, cr, state, message)) ==
    extend_view(future, (tag, tail, cr, state, message)) : Budget.view_type()}:
  %Equal.sym(Bool, cr, False{}, ready) :
    {continuation_view(future, (tag, tail, _, state, message)) ==
      extend_view(future, (tag, tail, _, state, message)) : Budget.view_type()}
  {==}

def false_view_empty(+tag: U32, +tail: String, +cr: Bool,
  -state: String & String & String & Maybe<&2, U32>, -message: Maybe<&1, String & String & String>,
  ready: {cr == False{} : Bool}) ->
  {continuation_view("", (tag, tail, cr, state, message)) == (tag, tail, cr, state, message) : Budget.view_type()}:
  %Equal.sym(Bool, cr, False{}, ready) :
    {continuation_view("", (tag, tail, _, state, message)) == (tag, tail, _, state, message) : Budget.view_type()}
  Equal.cong(String, Budget.view_type(), text => (tag, text, False{}, state, message), tail ++ "", tail, Model.append_nil(tail))

def false_line_continuation(+future: String, +len: U32, line: Sse.Line,
  ready: {Budget.view_cr(Drain.line_view(len, line)) == False{} : Bool}) ->
  {continuation_view(future, Drain.line_view(len, line)) == extend_view(future, Drain.line_view(len, line)) : Budget.view_type()}:
  match line:
    case Sse.LMore{a, +pos, +cr, st}:
      false_view_continuation(future, 0, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(a, pos), pos), cr,
        Drain.state_view(st), None{}, ready)
    case Sse.LWant{a, +pos, +cr, st}:
      false_view_continuation(future, 1, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(a, pos), pos), cr,
        Drain.state_view(st), None{}, ready)
    case Sse.LGot{a, +pos, +cr, st, event}:
      false_view_continuation(future, 2, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(a, pos), pos), cr,
        Drain.state_view(st), Line.message_text(Some{event}), ready)

def false_line_empty(+len: U32, line: Sse.Line,
  ready: {Budget.view_cr(Drain.line_view(len, line)) == False{} : Bool}) ->
  {continuation_view("", Drain.line_view(len, line)) == Drain.line_view(len, line) : Budget.view_type()}:
  match line:
    case Sse.LMore{a, +pos, +cr, st}:
      false_view_empty(0, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(a, pos), pos), cr,
        Drain.state_view(st), None{}, ready)
    case Sse.LWant{a, +pos, +cr, st}:
      false_view_empty(1, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(a, pos), pos), cr,
        Drain.state_view(st), None{}, ready)
    case Sse.LGot{a, +pos, +cr, st, event}:
      false_view_empty(2, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(a, pos), pos), cr,
        Drain.state_view(st), Line.message_text(Some{event}), ready)

def continuation_false_refines(+future: String, +len: U32, +other: U32, left: Sse.Line, right: Sse.Line, +limit: Nat,
  left_ready: {Budget.view_cr(Drain.line_view(len, left)) == False{} : Bool},
  right_ready: {Budget.view_cr(Drain.line_view(other, right)) == False{} : Bool},
  relation: continuation_line_relation(future, len, other, left, right, limit)) ->
  prefix_line_relation(future, len, other, left, right, limit):
  (views, left_valid, right_valid) = relation
  (Equal.trans(Budget.view_type(), extend_view(future, Drain.line_view(len, left)),
    continuation_view(future, Drain.line_view(len, left)), Drain.line_view(other, right),
    Equal.sym(Budget.view_type(), continuation_view(future, Drain.line_view(len, left)),
      extend_view(future, Drain.line_view(len, left)), false_line_continuation(future, len, left, left_ready)),
    Equal.trans(Budget.view_type(), continuation_view(future, Drain.line_view(len, left)),
      continuation_view("", Drain.line_view(other, right)), Drain.line_view(other, right), views,
      false_line_empty(other, right, right_ready))),
    left_valid, right_valid)

def raw_pending(view: Budget.view_type()) -> Bool & String:
  (tag, tail, cr, state, message) = view
  (cr, tail)

def raw_pending_view(+tag: U32, -state: String & String & String & Maybe<&2, U32>,
  -message: Maybe<&1, String & String & String>, normalized: Bool & String) ->
  {raw_pending(pending_view(tag, state, message, normalized)) == normalized : Bool & String}:
  (cr, text) = normalized
  {==}

def continuation_pending(+future: String, view: Budget.view_type()) ->
  {raw_pending(continuation_view(future, view)) ==
    pending_normal(Budget.view_cr(view), Budget.view_tail(view) ++ future) : Bool & String}:
  (tag, tail, cr, state, message) = view
  raw_pending_view(tag, state, message, pending_normal(cr, tail ++ future))

def continuation_empty_pending(view: Budget.view_type()) ->
  {raw_pending(continuation_view("", view)) ==
    pending_normal(Budget.view_cr(view), Budget.view_tail(view)) : Bool & String}:
  (+tag, +tail, +cr, state, message) = view
  Equal.trans(Bool & String, raw_pending(pending_view(tag, state, message, pending_normal(cr, tail ++ ""))),
    pending_normal(cr, tail ++ ""), pending_normal(cr, tail),
    raw_pending_view(tag, state, message, pending_normal(cr, tail ++ "")),
    Equal.cong(String, Bool & String, pending_normal(cr), tail ++ "", tail, Model.append_nil(tail)))

def continuation_pending_equal(+future: String, left: Budget.view_type(), right: Budget.view_type(),
  same: {continuation_view(future, left) == continuation_view("", right) : Budget.view_type()}) ->
  {pending_normal(Budget.view_cr(left), Budget.view_tail(left) ++ future) ==
    pending_normal(Budget.view_cr(right), Budget.view_tail(right)) : Bool & String}:
  Equal.trans(Bool & String,
    pending_normal(Budget.view_cr(left), Budget.view_tail(left) ++ future),
    raw_pending(continuation_view(future, left)),
    pending_normal(Budget.view_cr(right), Budget.view_tail(right)),
    Equal.sym(Bool & String, raw_pending(continuation_view(future, left)),
      pending_normal(Budget.view_cr(left), Budget.view_tail(left) ++ future), continuation_pending(future, left)),
    Equal.trans(Bool & String, raw_pending(continuation_view(future, left)),
      raw_pending(continuation_view("", right)), pending_normal(Budget.view_cr(right), Budget.view_tail(right)),
      Equal.cong(Budget.view_type(), Bool & String, raw_pending,
        continuation_view(future, left), continuation_view("", right), same),
      continuation_empty_pending(right)))

def observed_zero(-input: Array<U32> & U32, +pos: U32) ->
  {Buffer.observed(0n, input, pos) == "" : String}:
  {==}

def buffer_pending_tail(cr: Bool, +len: U32, -a: Array<U32>, +pos: U32,
  pending: pending_at(cr, pos, len)) ->
  pending_tail(cr, Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(a, pos), pos)):
  match cr:
    case False{}: Unit{}
    case True{}:
      %Equal.sym(U32, pos, len, pending) :
        {Buffer.observed(U32.to_nat((len - _ : U32)), Bytes.peek(a, _), _) == "" : String}
      %Equal.sym(Nat, U32.to_nat((len - len : U32)), 0n, self_width(len)) :
        {Buffer.observed(_, Bytes.peek(a, len), len) == "" : String}
      observed_zero(Bytes.peek(a, len), len)

def continuation_views_ready(+future: String, left: Budget.view_type(), right: Budget.view_type(),
  left_pending: pending_tail(Budget.view_cr(left), Budget.view_tail(left)),
  right_pending: pending_tail(Budget.view_cr(right), Budget.view_tail(right)),
  same: {continuation_view(future, left) == continuation_view("", right) : Budget.view_type()}) ->
  continuation_ready_type(Budget.view_cr(left), Budget.view_cr(right),
    Budget.view_tail(left), Budget.view_tail(right), future):
  (+tag, +tail, +cr, state, message) = left
  (+other_tag, +other_tail, +other_cr, other_state, other_message) = right
  continuation_ready(cr, other_cr, tail, other_tail, future, left_pending, right_pending,
    continuation_pending_equal(future, (tag, tail, cr, state, message),
      (other_tag, other_tail, other_cr, other_state, other_message), same))

def continuation_split_type(+future: String, +len: U32, +other: U32,
  -left: Sse.Line, -right: Sse.Line, +limit: Nat) -> Type:
  (({Budget.view_cr(Drain.line_view(len, left)) == True{} : Bool} &
    {Budget.view_tail(Drain.line_view(len, left)) == "" : String}) &
    continuation_line_relation(future, len, other, left, right, limit)) |
    ({Budget.view_cr(Drain.line_view(len, left)) == False{} : Bool} &
      {Budget.view_cr(Drain.line_view(other, right)) == False{} : Bool} &
      prefix_line_relation(future, len, other, left, right, limit))

def continuation_views_split_type(+future: String, -left: Budget.view_type(), -right: Budget.view_type()) -> Type:
  (({Budget.view_cr(left) == True{} : Bool} & {Budget.view_tail(left) == "" : String}) &
    {continuation_view(future, left) == continuation_view("", right) : Budget.view_type()}) |
    ({Budget.view_cr(left) == False{} : Bool} & {Budget.view_cr(right) == False{} : Bool} &
      {extend_view(future, left) == right : Budget.view_type()})

def continuation_views_split_ready(+future: String,
  +tag: U32, +tail: String, +cr: Bool, -state: String & String & String & Maybe<&2, U32>,
  -message: Maybe<&1, String & String & String>,
  +other_tag: U32, +other_tail: String, +other_cr: Bool, -other_state: String & String & String & Maybe<&2, U32>,
  -other_message: Maybe<&1, String & String & String>,
  ready: continuation_ready_type(cr, other_cr, tail, other_tail, future),
  same: {continuation_view(future, (tag, tail, cr, state, message)) ==
    continuation_view("", (other_tag, other_tail, other_cr, other_state, other_message)) : Budget.view_type()}) ->
  continuation_views_split_type(future, (tag, tail, cr, state, message),
    (other_tag, other_tail, other_cr, other_state, other_message)):
  match ready:
    case Inl{boundary}: Inl{(boundary, same)}
    case Inr{(+left_clear, +right_clear, suffix)}:
      Inr{(left_clear, right_clear, Equal.trans(Budget.view_type(), extend_view(future, (tag, tail, cr, state, message)),
        continuation_view(future, (tag, tail, cr, state, message)),
        (other_tag, other_tail, other_cr, other_state, other_message),
        Equal.sym(Budget.view_type(), continuation_view(future, (tag, tail, cr, state, message)),
          extend_view(future, (tag, tail, cr, state, message)),
          false_view_continuation(future, tag, tail, cr, state, message, left_clear)),
        Equal.trans(Budget.view_type(), continuation_view(future, (tag, tail, cr, state, message)),
          continuation_view("", (other_tag, other_tail, other_cr, other_state, other_message)),
          (other_tag, other_tail, other_cr, other_state, other_message), same,
          false_view_empty(other_tag, other_tail, other_cr, other_state, other_message, right_clear))))}

def continuation_views_split(+future: String, left: Budget.view_type(), right: Budget.view_type(),
  left_pending: pending_tail(Budget.view_cr(left), Budget.view_tail(left)),
  right_pending: pending_tail(Budget.view_cr(right), Budget.view_tail(right)),
  +same: {continuation_view(future, left) == continuation_view("", right) : Budget.view_type()}) ->
  continuation_views_split_type(future, left, right):
  (+tag, +tail, +cr, state, message) = left
  (+other_tag, +other_tail, +other_cr, other_state, other_message) = right
  continuation_views_split_ready(future, tag, tail, cr, state, message,
    other_tag, other_tail, other_cr, other_state, other_message,
    continuation_views_ready(future, (tag, tail, cr, state, message),
      (other_tag, other_tail, other_cr, other_state, other_message), left_pending, right_pending, same), same)

def pending_line_view(+len: U32, line: Sse.Line, pending: pending_line(len, line)) ->
  &view: Budget.view_type() ->
    {view == Drain.line_view(len, line) : Budget.view_type()} &
    pending_tail(Budget.view_cr(view), Budget.view_tail(view)):
  match line:
    case Sse.LMore{a, +pos, +cr, st}:
      (Drain.line_view(len, Sse.LMore{a, pos, cr, st}), {==}, buffer_pending_tail(cr, len, a, pos, pending))
    case Sse.LWant{a, +pos, +cr, st}:
      (Drain.line_view(len, Sse.LWant{a, pos, cr, st}), {==}, buffer_pending_tail(cr, len, a, pos, pending))
    case Sse.LGot{a, +pos, +cr, st, message}:
      (Drain.line_view(len, Sse.LGot{a, pos, cr, st, message}), {==}, buffer_pending_tail(cr, len, a, pos, pending))

def continuation_split_result(+future: String, +len: U32, +other: U32,
  -left: Sse.Line, -right: Sse.Line, +limit: Nat,
  left_valid: Drain.line_valid(len, left, limit), right_valid: Drain.line_valid(other, right, limit),
  split: continuation_views_split_type(future, Drain.line_view(len, left), Drain.line_view(other, right))) ->
  continuation_split_type(future, len, other, left, right, limit):
  match split:
    case Inl{(boundary, same)}: Inl{(boundary, same, left_valid, right_valid)}
    case Inr{(left_clear, right_clear, same)}: Inr{(left_clear, right_clear, same, left_valid, right_valid)}

def continuation_split_observed(+future: String, +len: U32, +other: U32,
  -left: Sse.Line, -right: Sse.Line, +limit: Nat,
  relation: continuation_line_relation(future, len, other, left, right, limit),
  inputs: (&view: Budget.view_type() -> {view == Drain.line_view(len, left) : Budget.view_type()} &
    pending_tail(Budget.view_cr(view), Budget.view_tail(view))) &
    (&view: Budget.view_type() -> {view == Drain.line_view(other, right) : Budget.view_type()} &
    pending_tail(Budget.view_cr(view), Budget.view_tail(view)))) ->
  continuation_split_type(future, len, other, left, right, limit):
  (same, left_valid, right_valid) = relation
  ((view, +ea, left_pending), (other_view, +eb, right_pending)) = inputs
  continuation_split_result(future, len, other, left, right, limit, left_valid, right_valid,
    (%ea : continuation_views_split_type(future, _, Drain.line_view(other, right));
     %eb : continuation_views_split_type(future, view, _);
     continuation_views_split(future, view, other_view, left_pending, right_pending,
       (%Equal.sym(Budget.view_type(), view, Drain.line_view(len, left), ea) :
         {continuation_view(future, _) == continuation_view("", other_view) : Budget.view_type()};
        %Equal.sym(Budget.view_type(), other_view, Drain.line_view(other, right), eb) :
         {continuation_view(future, Drain.line_view(len, left)) == continuation_view("", _) : Budget.view_type()};
        same))))

def continuation_split(+future: String, +len: U32, +other: U32,
  left: Sse.Line, right: Sse.Line, +limit: Nat,
  left_pending: pending_line(len, left), right_pending: pending_line(other, right),
  relation: continuation_line_relation(future, len, other, left, right, limit)) ->
  continuation_split_type(future, len, other, left, right, limit):
  continuation_split_observed(future, len, other, left, right, limit, relation,
    (pending_line_view(len, left, left_pending), pending_line_view(other, right, right_pending)))

def continuation_or_split(-P: Type, +future: String, +len: U32, +other: U32,
  left: Sse.Line, right: Sse.Line, +limit: Nat,
  left_pending: pending_line(len, left), right_pending: pending_line(other, right),
  result: P | continuation_line_relation(future, len, other, left, right, limit)) ->
  P | continuation_split_type(future, len, other, left, right, limit):
  match result:
    case Inl{clean}: Inl{clean}
    case Inr{relation}: Inr{continuation_split(future, len, other, left, right, limit, left_pending, right_pending, relation)}

def line_prefix_ready_canonical(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  +left_len: U32, +left_data: Tree.Tree<U32>, +right_len: U32, +right_data: Tree.Tree<U32>, +delta: Nat, +limit: Nat,
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)), starts: Offset.offset(delta, s, t),
  +sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), +to: MNat.le(U32.to_nat(t), U32.to_nat(other)),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  left_state: Field.state_snapshot(name, old, id, retry, Sse.St{name, Bytes.Bytes{left_len, Tree.reify(U32, left_data)}, id, retry}, limit),
  right_state: Field.state_snapshot(name, old, id, retry, Sse.St{name, Bytes.Bytes{right_len, Tree.reify(U32, right_data)}, id, retry}, limit)) ->
  Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) |
    continuation_split_type(future, len, other,
      Sse.line(Tree.reify(U32, a), len, s, s, False{}, Sse.St{name, Bytes.Bytes{left_len, Tree.reify(U32, left_data)}, id, retry}),
      Sse.line(Tree.reify(U32, b), other, t, t, False{}, Sse.St{name, Bytes.Bytes{right_len, Tree.reify(U32, right_data)}, id, retry}), limit):
  continuation_or_split(Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s),
    future, len, other,
    Sse.line(Tree.reify(U32, a), len, s, s, False{}, Sse.St{name, Bytes.Bytes{left_len, Tree.reify(U32, left_data)}, id, retry}),
    Sse.line(Tree.reify(U32, b), other, t, t, False{}, Sse.St{name, Bytes.Bytes{right_len, Tree.reify(U32, right_data)}, id, retry}), limit,
    line_pending_exhausted(a, len, s, Sse.St{name, Bytes.Bytes{left_len, Tree.reify(U32, left_data)}, id, retry}, limit, sl,
      MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl), hu),
    line_pending_exhausted(b, other, t, Sse.St{name, Bytes.Bytes{right_len, Tree.reify(U32, right_data)}, id, retry}, limit, to,
      MNat.lt_of_le_of_lt(U32.to_nat(other), Nat.add(U32.to_nat(other), 3n), limit, MNat.le_add_right(U32.to_nat(other), 3n), hr), hu),
    line_prefix_refines(future, old, name, id, retry, a, b, len, other, s, t, False{},
      Sse.St{name, Bytes.Bytes{left_len, Tree.reify(U32, left_data)}, id, retry},
      Sse.St{name, Bytes.Bytes{right_len, Tree.reify(U32, right_data)}, id, retry}, delta, limit,
      hl, hr, hu, starts, sl, to, reserve, same, left_shape, right_shape, left_state, right_state))

def line_prefix_ready(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)), starts: Offset.offset(delta, s, t),
  sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), to: MNat.le(U32.to_nat(t), U32.to_nat(other)),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), 1n), 3n), limit),
  same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit)) ->
  Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) |
    continuation_split_type(future, len, other,
      Sse.line(Tree.reify(U32, a), len, s, s, False{}, st), Sse.line(Tree.reify(U32, b), other, t, t, False{}, next), limit):
  (+left_len, +left_data, +ea, left_data_shape, left_width, left_bound, left_reads) = left_state
  (+right_len, +right_data, +eb, right_data_shape, right_width, right_bound, right_reads) = right_state
  %Equal.sym(Sse.St, st, Sse.St{name, Bytes.Bytes{left_len, Tree.reify(U32, left_data)}, id, retry}, ea) :
    Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) |
      continuation_split_type(future, len, other,
        Sse.line(Tree.reify(U32, a), len, s, s, False{}, _), Sse.line(Tree.reify(U32, b), other, t, t, False{}, next), limit)
  %Equal.sym(Sse.St, next, Sse.St{name, Bytes.Bytes{right_len, Tree.reify(U32, right_data)}, id, retry}, eb) :
    Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) |
      continuation_split_type(future, len, other,
        Sse.line(Tree.reify(U32, a), len, s, s, False{}, Sse.St{name, Bytes.Bytes{left_len, Tree.reify(U32, left_data)}, id, retry}),
        Sse.line(Tree.reify(U32, b), other, t, t, False{}, _), limit)
  line_prefix_ready_canonical(future, old, name, id, retry, a, b, len, other, s, t,
    left_len, left_data, right_len, right_data, delta, limit, hl, hr, hu, starts, sl, to, reserve, same, left_shape, right_shape,
    (left_len, left_data, {==}, left_data_shape, left_width, left_bound, left_reads),
    (right_len, right_data, {==}, right_data_shape, right_width, right_bound, right_reads))

def line_future_reserved(+future: Nat, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +src: Tree.Tree<U32>, +len: U32, +pos: U32, +cr: Bool, st: Sse.St, +limit: Nat,
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  upper: MNat.le(U32.to_nat(pos), U32.to_nat(len)),
  +reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - pos : U32))), future), 1n), 3n), limit),
  snapshot: Field.state_snapshot(name, old, id, retry, st, limit)) ->
  MNat.lt(Nat.add(Nat.add(Nat.add(Budget.line_mass(len, Sse.line(Tree.reify(U32, src), len, pos, pos, cr, st)), future), 1n), 3n), limit):
  future_reserve(Budget.line_mass(len, Sse.line(Tree.reify(U32, src), len, pos, pos, cr, st)),
    Nat.add(String.length(old), U32.to_nat((len - pos : U32))), future, limit,
    Budget.line_mass_bounded(old, name, id, retry, src, len, pos, cr, st, limit, hl, hu, upper,
      future_reserve_base(Nat.add(String.length(old), U32.to_nat((len - pos : U32))), future, limit, reserve), snapshot),
    reserve)

def prefix_mass_reserved(+old: Nat, +width: Nat, +future: Nat, +right: Nat, +limit: Nat,
  same: {Nat.add(width, future) == right : Nat},
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Nat.add(old, width), future), 1n), 3n), limit)) ->
  MNat.lt(Nat.add(Nat.add(Nat.add(old, right), 1n), 3n), limit):
  %same : MNat.lt(Nat.add(Nat.add(Nat.add(old, _), 1n), 3n), limit)
  %MNat.add_assoc(old, width, future) : MNat.lt(Nat.add(Nat.add(_, 1n), 3n), limit)
  reserve

def prefix_offsets(+s: U32, +t: U32, +len: U32, +other: U32, +future: Nat, +delta: Nat,
  +sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), +to: MNat.le(U32.to_nat(t), U32.to_nat(other)),
  ends: {Nat.add(U32.to_nat(len), future) == Nat.add(delta, U32.to_nat(other)) : Nat},
  +width: {Nat.add(U32.to_nat((len - s : U32)), future) == U32.to_nat((other - t : U32)) : Nat}) ->
  Offset.offset(delta, s, t):
  Budget.offsets_from_spans(U32.to_nat(s), U32.to_nat(t), Nat.add(U32.to_nat(len), future), U32.to_nat(other),
    Nat.add(U32.to_nat((len - s : U32)), future), delta,
    Equal.trans(Nat, Nat.add(U32.to_nat(s), Nat.add(U32.to_nat((len - s : U32)), future)),
      Nat.add(Nat.add(U32.to_nat(s), U32.to_nat((len - s : U32))), future), Nat.add(U32.to_nat(len), future),
      Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat(s), U32.to_nat((len - s : U32))), future),
        Nat.add(U32.to_nat(s), Nat.add(U32.to_nat((len - s : U32)), future)),
        MNat.add_assoc(U32.to_nat(s), U32.to_nat((len - s : U32)), future)),
      Equal.cong(Nat, Nat, value => Nat.add(value, future),
        Nat.add(U32.to_nat(s), U32.to_nat((len - s : U32))), U32.to_nat(len), Budget.span_complete(s, len, sl))),
    (%Equal.sym(Nat, Nat.add(U32.to_nat((len - s : U32)), future), U32.to_nat((other - t : U32)), width) :
      {Nat.add(U32.to_nat(t), _) == U32.to_nat(other) : Nat};
     Budget.span_complete(t, other, to)), ends)

def line_prefix_reserved(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +src: Tree.Tree<U32>, +len: U32, +pos: U32, +cr: Bool, st: Sse.St, +limit: Nat,
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  upper: MNat.le(U32.to_nat(pos), U32.to_nat(len)),
  +reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - pos : U32))), 1n), 3n), limit),
  snapshot: Field.state_snapshot(name, old, id, retry, st, limit)) ->
  Budget.line_reserved(len, Sse.line(Tree.reify(U32, src), len, pos, pos, cr, st), limit):
  Budget.reserve_bound(Budget.line_mass(len, Sse.line(Tree.reify(U32, src), len, pos, pos, cr, st)),
    Nat.add(String.length(old), U32.to_nat((len - pos : U32))), limit,
    Budget.line_mass_bounded(old, name, id, retry, src, len, pos, cr, st, limit, hl, hu, upper, reserve, snapshot), reserve)

def line_future_reserved_snapshot(+future: Nat, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +src: Tree.Tree<U32>, +len: U32, +pos: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: MNat.le(limit, Lemmas.pow2(32n)),
  upper: MNat.le(U32.to_nat(pos), U32.to_nat(len)),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - pos : U32))), future), 1n), 3n), limit),
  snapshot: Field.state_snapshot(name, old, id, retry, st, limit)) ->
  MNat.lt(Nat.add(Nat.add(Nat.add(Budget.line_mass(len, Sse.line(Tree.reify(U32, src), len, pos, pos, cr, st)), future), 1n), 3n), limit):
  (+data_len, +data, +eq, shape, width, bound, reads) = snapshot
  %Equal.sym(Sse.St, st, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, eq) :
    MNat.lt(Nat.add(Nat.add(Nat.add(Budget.line_mass(len, Sse.line(Tree.reify(U32, src), len, pos, pos, cr, _)), future), 1n), 3n), limit)
  line_future_reserved(future, old, name, id, retry, src, len, pos, cr,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit, hl, hu, upper, reserve,
    (data_len, data, {==}, shape, width, bound, reads))

def line_reserved_snapshot(+old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +src: Tree.Tree<U32>, +len: U32, +pos: U32, +cr: Bool, -st: Sse.St, +limit: Nat,
  hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: MNat.le(limit, Lemmas.pow2(32n)),
  upper: MNat.le(U32.to_nat(pos), U32.to_nat(len)),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - pos : U32))), 1n), 3n), limit),
  snapshot: Field.state_snapshot(name, old, id, retry, st, limit)) ->
  Budget.line_reserved(len, Sse.line(Tree.reify(U32, src), len, pos, pos, cr, st), limit):
  (+data_len, +data, +eq, shape, width, bound, reads) = snapshot
  %Equal.sym(Sse.St, st, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, eq) :
    Budget.line_reserved(len, Sse.line(Tree.reify(U32, src), len, pos, pos, cr, _), limit)
  line_prefix_reserved(old, name, id, retry, src, len, pos, cr,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit, hl, hu, upper, reserve,
    (data_len, data, {==}, shape, width, bound, reads))

def line_prefix_budgeted_copies(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  +hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  +hu: MNat.le(limit, Lemmas.pow2(32n)), starts: Offset.offset(delta, s, t),
  +sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), +to: MNat.le(U32.to_nat(t), U32.to_nat(other)),
  +reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), String.length(future)), 1n), 3n), limit),
  +same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  states: (Field.state_snapshot(name, old, id, retry, st, limit) & Field.state_snapshot(name, old, id, retry, st, limit)) &
    (Field.state_snapshot(name, old, id, retry, next, limit) & Field.state_snapshot(name, old, id, retry, next, limit))) ->
  (Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) |
    continuation_split_type(future, len, other,
      Sse.line(Tree.reify(U32, a), len, s, s, False{}, st), Sse.line(Tree.reify(U32, b), other, t, t, False{}, next), limit)) &
    MNat.lt(Nat.add(Nat.add(Nat.add(Budget.line_mass(len, Sse.line(Tree.reify(U32, a), len, s, s, False{}, st)), String.length(future)), 1n), 3n), limit) &
    Budget.line_reserved(other, Sse.line(Tree.reify(U32, b), other, t, t, False{}, next), limit):
  ((left_ready, left_mass), (right_ready, right_mass)) = states
  (line_prefix_ready(future, old, name, id, retry, a, b, len, other, s, t, st, next, delta, limit,
      hl, hr, hu, starts, sl, to,
      future_reserve_base(Nat.add(String.length(old), U32.to_nat((len - s : U32))), String.length(future), limit, reserve),
      same, left_shape, right_shape, left_ready, right_ready),
    line_future_reserved_snapshot(String.length(future), old, name, id, retry, a, len, s, False{}, st, limit,
      hl, hu, sl, reserve, left_mass),
    line_reserved_snapshot(old, name, id, retry, b, other, t, False{}, next, limit, hr, hu, to,
      prefix_mass_reserved(String.length(old), U32.to_nat((len - s : U32)), String.length(future),
        U32.to_nat((other - t : U32)), limit,
        prefix_width(U32.to_nat((len - s : U32)), U32.to_nat((other - t : U32)), a, b, s, t, future, same), reserve),
      right_mass))

def line_prefix_budgeted(+future: String, +old: String, +name: String, +id: String, +retry: Maybe<&2, U32>,
  +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +other: U32, +s: U32, +t: U32,
  -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)), starts: Offset.offset(delta, s, t),
  sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), to: MNat.le(U32.to_nat(t), U32.to_nat(other)),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Nat.add(String.length(old), U32.to_nat((len - s : U32))), String.length(future)), 1n), 3n), limit),
  same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  left_state: Field.state_snapshot(name, old, id, retry, st, limit),
  right_state: Field.state_snapshot(name, old, id, retry, next, limit)) ->
  (Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) |
    continuation_split_type(future, len, other,
      Sse.line(Tree.reify(U32, a), len, s, s, False{}, st), Sse.line(Tree.reify(U32, b), other, t, t, False{}, next), limit)) &
    MNat.lt(Nat.add(Nat.add(Nat.add(Budget.line_mass(len, Sse.line(Tree.reify(U32, a), len, s, s, False{}, st)), String.length(future)), 1n), 3n), limit) &
    Budget.line_reserved(other, Sse.line(Tree.reify(U32, b), other, t, t, False{}, next), limit):
  line_prefix_budgeted_copies(future, old, name, id, retry, a, b, len, other, s, t, st, next, delta, limit,
    hl, hr, hu, starts, sl, to, reserve, same, left_shape, right_shape,
    (Budget.snapshot_copy(old, name, id, retry, st, limit, left_state),
      Budget.snapshot_copy(old, name, id, retry, next, limit, right_state)))

def prefix_step_type(+future: String, +len: U32, +other: U32, -a: Array<U32>, -b: Array<U32>,
  +s: U32, +t: U32, -st: Sse.St, -next: Sse.St, +limit: Nat) -> Type:
  (Scan.clean_prefix(U32.to_nat((len - s : U32)), Bytes.peek(a, s), s) |
    continuation_split_type(future, len, other,
      Sse.line(a, len, s, s, False{}, st), Sse.line(b, other, t, t, False{}, next), limit)) &
    MNat.lt(Nat.add(Nat.add(Nat.add(Budget.line_mass(len, Sse.line(a, len, s, s, False{}, st)), String.length(future)), 1n), 3n), limit) &
    Budget.line_reserved(other, Sse.line(b, other, t, t, False{}, next), limit)

def prefix_step_snapshots(+future: String, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
  +len: U32, +other: U32, +s: U32, +t: U32, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  hl: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hr: MNat.lt(Nat.add(U32.to_nat(other), 3n), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  +sl: MNat.le(U32.to_nat(s), U32.to_nat(len)), +to: MNat.le(U32.to_nat(t), U32.to_nat(other)),
  ends: {Nat.add(U32.to_nat(len), String.length(future)) == Nat.add(delta, U32.to_nat(other)) : Nat},
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.line_mass(len, Sse.LMore{Tree.reify(U32, a), s, False{}, st}), String.length(future)), 1n), 3n), limit),
  left_shape: Bound.shape(Local.depth(Local.words(len)), Model.as_bits(a)),
  right_shape: Bound.shape(Local.depth(Local.words(other)), Model.as_bits(b)),
  +same: {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(Tree.reify(U32, a), s), s) ++ future ==
    Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, b), t), t) : String},
  states: Budget.common_states(st, next, limit)) ->
  prefix_step_type(future, len, other, Tree.reify(U32, a), Tree.reify(U32, b), s, t, st, next, limit):
  (+name, +old, +id, +retry, (+data_len, +data, +eq, shape, +width, bound, reads), right_state) = states
  line_prefix_budgeted(future, old, name, id, retry, a, b, len, other, s, t, st, next, delta, limit, hl, hr, hu,
    prefix_offsets(s, t, len, other, String.length(future), delta, sl, to, ends,
      prefix_width(U32.to_nat((len - s : U32)), U32.to_nat((other - t : U32)), a, b, s, t, future, same)),
    sl, to,
    (%Equal.trans(Nat, Budget.state_size(st), U32.to_nat(data_len), String.length(old),
      Equal.cong(Sse.St, Nat, Budget.state_size, st, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, eq), width) :
      MNat.lt(Nat.add(Nat.add(Nat.add(Nat.add(_, U32.to_nat((len - s : U32))), String.length(future)), 1n), 3n), limit);
     reserve),
    same, left_shape, right_shape,
    (data_len, data, eq, shape, width, bound, reads), right_state)

def prefix_step_valid(+future: String, +len: U32, +other: U32, -a: Array<U32>, -b: Array<U32>,
  +s: U32, +t: U32, -st: Sse.St, -next: Sse.St, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  ends: {Nat.add(U32.to_nat(len), String.length(future)) == Nat.add(delta, U32.to_nat(other)) : Nat},
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.line_mass(len, Sse.LMore{a, s, False{}, st}), String.length(future)), 1n), 3n), limit),
  relation: prefix_line_relation(future, len, other, Sse.LMore{a, s, False{}, st}, Sse.LMore{b, t, False{}, next}, limit)) ->
  prefix_step_type(future, len, other, a, b, s, t, st, next, limit):
  (+views,
    ((+src, prefix, tail, +ea, left_shape, hl, lower, sl, prefix_width, tail_width, reads, clean), left_state),
    ((+dst, other_prefix, other_tail, +eb, right_shape, hr, other_lower, to, other_prefix_width, other_tail_width, other_reads, other_clean), right_state)) = relation
  %Equal.sym(Array<U32>, a, Tree.reify(U32, src), ea) :
    prefix_step_type(future, len, other, _, b, s, t, st, next, limit)
  %Equal.sym(Array<U32>, b, Tree.reify(U32, dst), eb) :
    prefix_step_type(future, len, other, Tree.reify(U32, src), _, s, t, st, next, limit)
  prefix_step_snapshots(future, src, dst, len, other, s, t, st, next, delta, limit, hl, hr, hu, sl, to, ends,
    (%ea : MNat.lt(Nat.add(Nat.add(Nat.add(Budget.line_mass(len, Sse.LMore{_, s, False{}, st}), String.length(future)), 1n), 3n), limit);
     reserve),
    left_shape, right_shape,
    (%ea : {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(_, s), s) ++ future ==
      Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, dst), t), t) : String};
     %eb : {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(a, s), s) ++ future ==
      Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(_, t), t) : String};
     Equal.cong(Budget.view_type(), String, Budget.view_tail,
       extend_view(future, Drain.line_view(len, Sse.LMore{a, s, False{}, st})),
       Drain.line_view(other, Sse.LMore{b, t, False{}, next}), views)),
    Budget.common_states_valid(st, next, limit, hu,
      Equal.cong(Budget.view_type(), String & String & String & Maybe<&2, U32>, Budget.view_state,
        extend_view(future, Drain.line_view(len, Sse.LMore{a, s, False{}, st})),
        Drain.line_view(other, Sse.LMore{b, t, False{}, next}), views), left_state, right_state))

def prefix_future_reserved(+future: String, +len: U32, line: Sse.Line, +limit: Nat) -> Type:
  MNat.lt(Nat.add(Nat.add(Nat.add(Budget.line_mass(len, line), String.length(future)), 1n), 3n), limit)

def prefix_clear_certificate(+future: String, +len: U32, +other: U32,
  -left: Sse.Line, -right: Sse.Line, +limit: Nat) -> Type:
  {Budget.view_cr(Drain.line_view(len, left)) == False{} : Bool} &
    {Budget.view_cr(Drain.line_view(other, right)) == False{} : Bool} &
    prefix_line_relation(future, len, other, left, right, limit) &
    prefix_future_reserved(future, len, left, limit) & Budget.line_reserved(other, right, limit)

def prefix_pending_certificate(+future: String, +len: U32, +other: U32,
  -left: Sse.Line, -right: Sse.Line, +limit: Nat) -> Type:
  ({Budget.view_cr(Drain.line_view(len, left)) == True{} : Bool} &
    {Budget.view_tail(Drain.line_view(len, left)) == "" : String}) &
    continuation_line_relation(future, len, other, left, right, limit) &
    prefix_future_reserved(future, len, left, limit) & Budget.line_reserved(other, right, limit)

def prefix_clean_pause(+len: U32, line: Sse.Line) -> Type:
  match line:
    case Sse.LMore{a, +pos, cr, st}: Scan.clean_prefix(U32.to_nat((len - pos : U32)), Bytes.peek(a, pos), pos)
    case Sse.LWant{a, pos, cr, st}: Empty
    case Sse.LGot{a, pos, cr, st, message}: Empty

type PrefixAdvance<-fuel: Nat, -future: String, -len: U32, -other: U32,
  -left: Sse.Line, -right: Sse.Line, -limit: Nat> is Type:
  PrefixAdvanced{certificate: prefix_clear_certificate(future, len, other,
    Drain.advance(fuel, left, len), Drain.advance(fuel, right, other), limit)}
  PrefixCleanBoundary{steps: Nat, within: MNat.le(steps, fuel),
    clean: prefix_clean_pause(len, Drain.advance(steps, left, len)),
    certificate: prefix_clear_certificate(future, len, other,
      Drain.advance(steps, left, len), Drain.advance(steps, right, other), limit)}
  PrefixPendingBoundary{steps: Nat, within: MNat.le(steps, fuel),
    certificate: prefix_pending_certificate(future, len, other,
      Drain.advance(steps, left, len), Drain.advance(steps, right, other), limit)}

def prefix_more_copies(+future: String, +len: U32, +other: U32, -a: Array<U32>, -b: Array<U32>,
  +s: U32, +t: U32, -st: Sse.St, -next: Sse.St, +limit: Nat,
  +views: {extend_view(future, Drain.line_view(len, Sse.LMore{a, s, False{}, st})) ==
    Drain.line_view(other, Sse.LMore{b, t, False{}, next}) : Budget.view_type()},
  copies: (reader_valid(Sse.Reader{Bytes.Bytes{len, a}, s, s, False{}, st}, limit) &
    reader_valid(Sse.Reader{Bytes.Bytes{len, a}, s, s, False{}, st}, limit)) &
    (reader_valid(Sse.Reader{Bytes.Bytes{other, b}, t, t, False{}, next}, limit) &
    reader_valid(Sse.Reader{Bytes.Bytes{other, b}, t, t, False{}, next}, limit))) ->
  prefix_line_relation(future, len, other, Sse.LMore{a, s, False{}, st}, Sse.LMore{b, t, False{}, next}, limit) &
    prefix_line_relation(future, len, other, Sse.LMore{a, s, False{}, st}, Sse.LMore{b, t, False{}, next}, limit):
  ((left, left_again), (right, right_again)) = copies
  ((views, left, right), (views, left_again, right_again))

def prefix_more_copy(+future: String, +len: U32, +other: U32, -a: Array<U32>, -b: Array<U32>,
  +s: U32, +t: U32, -st: Sse.St, -next: Sse.St, +limit: Nat,
  relation: prefix_line_relation(future, len, other, Sse.LMore{a, s, False{}, st}, Sse.LMore{b, t, False{}, next}, limit)) ->
  prefix_line_relation(future, len, other, Sse.LMore{a, s, False{}, st}, Sse.LMore{b, t, False{}, next}, limit) &
    prefix_line_relation(future, len, other, Sse.LMore{a, s, False{}, st}, Sse.LMore{b, t, False{}, next}, limit):
  (views, left, right) = relation
  prefix_more_copies(future, len, other, a, b, s, t, st, next, limit, views,
    (reader_valid_copy(len, a, s, s, False{}, st, limit, left), reader_valid_copy(other, b, t, t, False{}, next, limit, right)))

def prefix_advance_lift(+fuel: Nat, +future: String, +len: U32, +other: U32,
  -a: Array<U32>, -b: Array<U32>, +s: U32, +t: U32, -st: Sse.St, -next: Sse.St, +limit: Nat,
  result: PrefixAdvance<fuel, future, len, other,
    Sse.line(a, len, s, s, False{}, st), Sse.line(b, other, t, t, False{}, next), limit>) ->
  PrefixAdvance<1n+fuel, future, len, other, Sse.LMore{a, s, False{}, st}, Sse.LMore{b, t, False{}, next}, limit>:
  match result:
    case PrefixAdvanced{certificate}: PrefixAdvanced{certificate}
    case PrefixCleanBoundary{+steps, within, clean, certificate}:
      PrefixCleanBoundary{1n+steps, MNat.succ_le_succ(steps, fuel, within), clean, certificate}
    case PrefixPendingBoundary{+steps, within, certificate}:
      PrefixPendingBoundary{1n+steps, MNat.succ_le_succ(steps, fuel, within), certificate}

def prefix_advance_goal(+fuel: Nat, +future: String, +len: U32, +other: U32,
  -left: Sse.Line, -right: Sse.Line, +limit: Nat) -> Type:
  prefix_clear_certificate(future, len, other, left, right, limit) ->
    PrefixAdvance<fuel, future, len, other, left, right, limit>

def prefix_advance_step(+fuel: Nat, +future: String, +len: U32, +other: U32,
  a: Array<U32>, b: Array<U32>, +s: U32, +t: U32, st: Sse.St, next: Sse.St, +limit: Nat,
  ih: @left: Sse.Line -> @right: Sse.Line -> prefix_advance_goal(fuel, future, len, other, left, right, limit),
  original: prefix_clear_certificate(future, len, other, Sse.LMore{a, s, False{}, st}, Sse.LMore{b, t, False{}, next}, limit),
  step: prefix_step_type(future, len, other, a, b, s, t, st, next, limit)) ->
  PrefixAdvance<1n+fuel, future, len, other, Sse.LMore{a, s, False{}, st}, Sse.LMore{b, t, False{}, next}, limit>:
  match step:
    case (Inl{clean}, reserved, other_reserved):
      PrefixCleanBoundary{0n, MNat.zero_le(1n+fuel), clean, original}
    case (Inr{Inl{(boundary, relation)}}, reserved, other_reserved):
      PrefixPendingBoundary{1n, MNat.succ_le_succ(0n, fuel, MNat.zero_le(fuel)), (boundary, relation, reserved, other_reserved)}
    case (Inr{Inr{(left_clear, right_clear, relation)}}, reserved, other_reserved):
      prefix_advance_lift(fuel, future, len, other, a, b, s, t, st, next, limit,
        ih(Sse.line(a, len, s, s, False{}, st), Sse.line(b, other, t, t, False{}, next),
          (left_clear, right_clear, relation, reserved, other_reserved)))

def prefix_advance_more_copies(+fuel: Nat, +future: String, +len: U32, +other: U32,
  a: Array<U32>, b: Array<U32>, +s: U32, +t: U32, st: Sse.St, next: Sse.St, +delta: Nat, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  ends: {Nat.add(U32.to_nat(len), String.length(future)) == Nat.add(delta, U32.to_nat(other)) : Nat},
  ih: @left: Sse.Line -> @right: Sse.Line -> prefix_advance_goal(fuel, future, len, other, left, right, limit),
  +reserved: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.line_mass(len, Sse.LMore{a, s, False{}, st}), String.length(future)), 1n), 3n), limit),
  other_reserved: Budget.line_reserved(other, Sse.LMore{b, t, False{}, next}, limit),
  copies: prefix_line_relation(future, len, other, Sse.LMore{a, s, False{}, st}, Sse.LMore{b, t, False{}, next}, limit) &
    prefix_line_relation(future, len, other, Sse.LMore{a, s, False{}, st}, Sse.LMore{b, t, False{}, next}, limit)) ->
  PrefixAdvance<1n+fuel, future, len, other, Sse.LMore{a, s, False{}, st}, Sse.LMore{b, t, False{}, next}, limit>:
  (original, current) = copies
  prefix_advance_step(fuel, future, len, other, a, b, s, t, st, next, limit, ih,
    ({==}, {==}, original, reserved, other_reserved),
    prefix_step_valid(future, len, other, a, b, s, t, st, next, delta, limit, hu, ends, reserved, current))

def prefix_advance_more(+fuel: Nat, +future: String, +len: U32, +other: U32,
  a: Array<U32>, b: Array<U32>, +s: U32, +t: U32, +cr: Bool, +other_cr: Bool, st: Sse.St, next: Sse.St, +delta: Nat, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  ends: {Nat.add(U32.to_nat(len), String.length(future)) == Nat.add(delta, U32.to_nat(other)) : Nat},
  ih: @left: Sse.Line -> @right: Sse.Line -> prefix_advance_goal(fuel, future, len, other, left, right, limit),
  certificate: prefix_clear_certificate(future, len, other, Sse.LMore{a, s, cr, st}, Sse.LMore{b, t, other_cr, next}, limit)) ->
  PrefixAdvance<1n+fuel, future, len, other, Sse.LMore{a, s, cr, st}, Sse.LMore{b, t, other_cr, next}, limit>:
  (+left_clear, +right_clear, relation, reserved, other_reserved) = certificate
  %Equal.sym(Bool, cr, False{}, left_clear) :
    PrefixAdvance<1n+fuel, future, len, other, Sse.LMore{a, s, _, st}, Sse.LMore{b, t, other_cr, next}, limit>
  %Equal.sym(Bool, other_cr, False{}, right_clear) :
    PrefixAdvance<1n+fuel, future, len, other, Sse.LMore{a, s, False{}, st}, Sse.LMore{b, t, _, next}, limit>
  prefix_advance_more_copies(fuel, future, len, other, a, b, s, t, st, next, delta, limit, hu, ends, ih,
    (%left_clear : prefix_future_reserved(future, len, Sse.LMore{a, s, _, st}, limit); reserved),
    (%right_clear : Budget.line_reserved(other, Sse.LMore{b, t, _, next}, limit); other_reserved),
    prefix_more_copy(future, len, other, a, b, s, t, st, next, limit,
      (%left_clear : prefix_line_relation(future, len, other, Sse.LMore{a, s, _, st}, Sse.LMore{b, t, False{}, next}, limit);
       %right_clear : prefix_line_relation(future, len, other, Sse.LMore{a, s, cr, st}, Sse.LMore{b, t, _, next}, limit);
       relation)))

def prefix_advance_mismatch(+fuel: Nat, +future: String, +len: U32, +other: U32,
  -left: Sse.Line, -right: Sse.Line, +limit: Nat, +i: U32, +j: U32,
  left_tag: {Budget.view_tag(extend_view(future, Drain.line_view(len, left))) == i : U32},
  right_tag: {Budget.view_tag(Drain.line_view(other, right)) == j : U32},
  different: {Nat.is_eq(U32.to_nat(i), U32.to_nat(j)) == False{} : Bool},
  certificate: prefix_clear_certificate(future, len, other, left, right, limit)) ->
  PrefixAdvance<fuel, future, len, other, left, right, limit>:
  (left_clear, right_clear, (views, left_valid, right_valid), reserved, other_reserved) = certificate
  Empty.absurd(PrefixAdvance<fuel, future, len, other, left, right, limit>,
    Budget.unequal_tags(i, j, different,
      Equal.trans(U32, i, Budget.view_tag(extend_view(future, Drain.line_view(len, left))), j,
        Equal.sym(U32, Budget.view_tag(extend_view(future, Drain.line_view(len, left))), i, left_tag),
        Equal.trans(U32, Budget.view_tag(extend_view(future, Drain.line_view(len, left))),
          Budget.view_tag(Drain.line_view(other, right)), j,
          Equal.cong(Budget.view_type(), U32, Budget.view_tag, extend_view(future, Drain.line_view(len, left)),
            Drain.line_view(other, right), views), right_tag))))

def prefix_advance_succ(+fuel: Nat, +future: String, +len: U32, +other: U32, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +ends: {Nat.add(U32.to_nat(len), String.length(future)) == Nat.add(delta, U32.to_nat(other)) : Nat},
  ih: @left: Sse.Line -> @right: Sse.Line -> prefix_advance_goal(fuel, future, len, other, left, right, limit),
  left: Sse.Line, right: Sse.Line) -> prefix_advance_goal(1n+fuel, future, len, other, left, right, limit):
  match left right:
    case Sse.LMore{a, +s, +cr, st} Sse.LMore{b, +t, +other_cr, next}:
      certificate => prefix_advance_more(fuel, future, len, other, a, b, s, t, cr, other_cr, st, next, delta, limit, hu, ends, ih, certificate)
    case Sse.LMore{a, s, cr, st} Sse.LWant{b, t, other_cr, next}:
      certificate => prefix_advance_mismatch(1n+fuel, future, len, other, Sse.LMore{a, s, cr, st}, Sse.LWant{b, t, other_cr, next},
        limit, 0, 1, {==}, {==}, {==}, certificate)
    case Sse.LMore{a, s, cr, st} Sse.LGot{b, t, other_cr, next, event}:
      certificate => prefix_advance_mismatch(1n+fuel, future, len, other, Sse.LMore{a, s, cr, st}, Sse.LGot{b, t, other_cr, next, event},
        limit, 0, 2, {==}, {==}, {==}, certificate)
    case Sse.LWant{a, s, cr, st} Sse.LMore{b, t, other_cr, next}:
      certificate => prefix_advance_mismatch(1n+fuel, future, len, other, Sse.LWant{a, s, cr, st}, Sse.LMore{b, t, other_cr, next},
        limit, 1, 0, {==}, {==}, {==}, certificate)
    case Sse.LWant{a, s, cr, st} Sse.LWant{b, t, other_cr, next}:
      certificate => PrefixAdvanced{certificate}
    case Sse.LWant{a, s, cr, st} Sse.LGot{b, t, other_cr, next, event}:
      certificate => prefix_advance_mismatch(1n+fuel, future, len, other, Sse.LWant{a, s, cr, st}, Sse.LGot{b, t, other_cr, next, event},
        limit, 1, 2, {==}, {==}, {==}, certificate)
    case Sse.LGot{a, s, cr, st, event} Sse.LMore{b, t, other_cr, next}:
      certificate => prefix_advance_mismatch(1n+fuel, future, len, other, Sse.LGot{a, s, cr, st, event}, Sse.LMore{b, t, other_cr, next},
        limit, 2, 0, {==}, {==}, {==}, certificate)
    case Sse.LGot{a, s, cr, st, event} Sse.LWant{b, t, other_cr, next}:
      certificate => prefix_advance_mismatch(1n+fuel, future, len, other, Sse.LGot{a, s, cr, st, event}, Sse.LWant{b, t, other_cr, next},
        limit, 2, 1, {==}, {==}, {==}, certificate)
    case Sse.LGot{a, s, cr, st, event} Sse.LGot{b, t, other_cr, next, other_event}:
      certificate => PrefixAdvanced{certificate}

def prefix_advance(fuel: Nat, +future: String, +len: U32, +other: U32, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +ends: {Nat.add(U32.to_nat(len), String.length(future)) == Nat.add(delta, U32.to_nat(other)) : Nat}) ->
  @left: Sse.Line -> @right: Sse.Line -> prefix_advance_goal(fuel, future, len, other, left, right, limit):
  match fuel:
    case 0n: left => right => certificate => PrefixAdvanced{certificate}
    case 1n+ +p:
      left => right => prefix_advance_succ(p, future, len, other, delta, limit, hu, ends,
        prefix_advance(p, future, len, other, delta, limit, hu, ends), left, right)

def loop_frontier(+steps: Nat, +fuel: Nat, line: Sse.Line, +len: U32,
  within: MNat.le(steps, fuel)) ->
  {Sse.loop(fuel, line, len) == Sse.loop(Nat.sub(fuel, steps), Drain.advance(steps, line, len), len) : Sse.Reader & Sse.Next}:
  %Equal.trans(Nat, Nat.add(steps, Nat.sub(fuel, steps)), Nat.add(Nat.sub(fuel, steps), steps), fuel,
    MNat.add_comm(steps, Nat.sub(fuel, steps)), MNat.sub_add_cancel(fuel, steps, within)) :
    {Sse.loop(_, line, len) == Sse.loop(Nat.sub(fuel, steps), Drain.advance(steps, line, len), len) : Sse.Reader & Sse.Next}
  Drain.loop_add(steps, Nat.sub(fuel, steps), line, len)

def next_at_frontier(+steps: Nat, +len: U32, a: Array<U32>, +pos: U32, +cr: Bool, st: Sse.St,
  within: MNat.le(steps, 1n+Nat.add(U32.to_nat((len - pos : U32)), 2n))) ->
  {Sse.next.at(len, pos, st, (a, pos, cr)) ==
    Sse.loop(Nat.sub(1n+Nat.add(U32.to_nat((len - pos : U32)), 2n), steps),
      Drain.advance(steps, Sse.LMore{a, pos, cr, st}, len), len) : Sse.Reader & Sse.Next}:
  Equal.trans(Sse.Reader & Sse.Next, Sse.next.at(len, pos, st, (a, pos, cr)),
    Sse.loop(1n+Nat.add(U32.to_nat((len - pos : U32)), 2n), Sse.LMore{a, pos, cr, st}, len),
    Sse.loop(Nat.sub(1n+Nat.add(U32.to_nat((len - pos : U32)), 2n), steps),
      Drain.advance(steps, Sse.LMore{a, pos, cr, st}, len), len),
    {==}, loop_frontier(steps, 1n+Nat.add(U32.to_nat((len - pos : U32)), 2n), Sse.LMore{a, pos, cr, st}, len, within))

def loop_stopped(+fuel: Nat, line: Sse.Line, +len: U32,
  stopped: {Budget.is_more(line) == False{} : Bool}) ->
  {Sse.loop(fuel, line, len) == Sse.stop(line, len) : Sse.Reader & Sse.Next}:
  match line:
    case Sse.LMore{a, pos, cr, st}:
      Empty.absurd({Sse.loop(fuel, Sse.LMore{a, pos, cr, st}, len) == Sse.stop(Sse.LMore{a, pos, cr, st}, len) : Sse.Reader & Sse.Next},
        MBool.true_ne_false()(stopped))
    case Sse.LWant{a, +pos, cr, st}: Drain.loop_want(fuel, a, len, pos, cr, st)
    case Sse.LGot{a, +pos, cr, st, event}: Drain.loop_got(fuel, a, len, pos, cr, st, event)

def loop_to_stopped(steps: Nat, budget: Nat, line: Sse.Line, +len: U32,
  within: MNat.le(steps, budget), stopped: {Budget.is_more(Drain.advance(steps, line, len)) == False{} : Bool}) ->
  {Sse.loop(budget, line, len) == Sse.stop(Drain.advance(steps, line, len), len) : Sse.Reader & Sse.Next}:
  match steps budget:
    case 0n +n: loop_stopped(n, line, len, stopped)
    case 1n+ +p 0n:
      Empty.absurd({Sse.loop(0n, line, len) == Sse.stop(Drain.advance(1n+p, line, len), len) : Sse.Reader & Sse.Next},
        MNat.lt_zero(p)(MNat.lt_of_succ_le(p, 0n, within)))
    case 1n+ +p 1n+ +q:
      match line:
        case Sse.LMore{a, +pos, cr, st}:
          loop_to_stopped(p, q, Sse.line(a, len, pos, pos, cr, st), len,
            MNat.le_of_succ_le_succ(p, q, within), stopped)
        case Sse.LWant{a, +pos, cr, st}: Drain.loop_want(1n+q, a, len, pos, cr, st)
        case Sse.LGot{a, +pos, cr, st, event}: Drain.loop_got(1n+q, a, len, pos, cr, st, event)

def prefix_stopped_pair(+future: String, +len: U32, +other: U32, left: Sse.Line, right: Sse.Line,
  stopped: {Budget.is_more(left) == False{} : Bool},
  same: {extend_view(future, Drain.line_view(len, left)) == Drain.line_view(other, right) : Budget.view_type()}) ->
  {Budget.is_more(right) == False{} : Bool}:
  match left right:
    case Sse.LMore{a, s, cr, st} Sse.LMore{b, t, other_cr, next}:
      Empty.absurd({True{} == False{} : Bool}, MBool.true_ne_false()(stopped))
    case Sse.LMore{a, s, cr, st} Sse.LWant{b, t, other_cr, next}: {==}
    case Sse.LMore{a, s, cr, st} Sse.LGot{b, t, other_cr, next, message}: {==}
    case Sse.LWant{a, +s, +cr, st} Sse.LMore{b, +t, +other_cr, next}:
      Empty.absurd({True{} == False{} : Bool},
        Budget.unequal_tags(1, 0, {==},
          Equal.cong(Budget.view_type(), U32, Budget.view_tag,
            extend_view(future, Drain.line_view(len, Sse.LWant{a, s, cr, st})),
            Drain.line_view(other, Sse.LMore{b, t, other_cr, next}), same)))
    case Sse.LWant{a, s, cr, st} Sse.LWant{b, t, other_cr, next}: {==}
    case Sse.LWant{a, s, cr, st} Sse.LGot{b, t, other_cr, next, message}: {==}
    case Sse.LGot{a, +s, +cr, st, event} Sse.LMore{b, +t, +other_cr, next}:
      Empty.absurd({True{} == False{} : Bool},
        Budget.unequal_tags(2, 0, {==},
          Equal.cong(Budget.view_type(), U32, Budget.view_tag,
            extend_view(future, Drain.line_view(len, Sse.LGot{a, s, cr, st, event})),
            Drain.line_view(other, Sse.LMore{b, t, other_cr, next}), same)))
    case Sse.LGot{a, s, cr, st, event} Sse.LWant{b, t, other_cr, next}: {==}
    case Sse.LGot{a, s, cr, st, event} Sse.LGot{b, t, other_cr, next, message}: {==}

def prefix_stop_clear_parts(+future: String, +len: U32, +other: U32, -left: Sse.Line, -right: Sse.Line, +limit: Nat,
  certificate: prefix_clear_certificate(future, len, other, left, right, limit),
  facts: ({Budget.result_line(Sse.stop(left, len)) == left : Sse.Line} & Budget.canonical_seen(Sse.stop(left, len))) &
    ({Budget.result_line(Sse.stop(right, other)) == right : Sse.Line} & Budget.canonical_seen(Sse.stop(right, other)))) ->
  prefix_clear_certificate(future, len, other, Budget.result_line(Sse.stop(left, len)), Budget.result_line(Sse.stop(right, other)), limit) &
    Budget.canonical_seen(Sse.stop(left, len)) & Budget.canonical_seen(Sse.stop(right, other)):
  ((ea, left_seen), (eb, right_seen)) = facts
  ((%Equal.sym(Sse.Line, Budget.result_line(Sse.stop(left, len)), left, ea) :
      prefix_clear_certificate(future, len, other, _, Budget.result_line(Sse.stop(right, other)), limit);
    %Equal.sym(Sse.Line, Budget.result_line(Sse.stop(right, other)), right, eb) :
      prefix_clear_certificate(future, len, other, left, _, limit);
    certificate), left_seen, right_seen)

def prefix_stop_clear(+future: String, +len: U32, +other: U32, left: Sse.Line, right: Sse.Line, +limit: Nat,
  left_stopped: {Budget.is_more(left) == False{} : Bool}, right_stopped: {Budget.is_more(right) == False{} : Bool},
  certificate: prefix_clear_certificate(future, len, other, left, right, limit)) ->
  prefix_clear_certificate(future, len, other, Budget.result_line(Sse.stop(left, len)), Budget.result_line(Sse.stop(right, other)), limit) &
    Budget.canonical_seen(Sse.stop(left, len)) & Budget.canonical_seen(Sse.stop(right, other)):
  prefix_stop_clear_parts(future, len, other, left, right, limit, certificate,
    (Budget.stop_certificate(len, left, left_stopped), Budget.stop_certificate(other, right, right_stopped)))

def seed_loop_budget(+seed: ReaderSeed) -> Nat:
  ReaderSeed{+len, src, +pos, seen, cr, name, data_len, data, id, retry} = seed
  1n+Nat.add(U32.to_nat((len - pos : U32)), 2n)

def seed_next_at(seed: ReaderSeed) -> Sse.Reader & Sse.Next:
  ReaderSeed{+len, src, +pos, seen, cr, name, data_len, data, id, retry} = seed
  Sse.next.at(len, pos, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry},
    (Tree.reify(U32, src), pos, cr))

def seed_next_at_stopped(+steps: Nat, +seed: ReaderSeed,
  within: MNat.le(steps, seed_loop_budget(seed)),
  stopped: {Budget.is_more(Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))) == False{} : Bool}) ->
  {seed_next_at(seed) == Sse.stop(Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), seed_length(seed)) : Sse.Reader & Sse.Next}:
  ReaderSeed{+len, +src, +pos, +seen, +cr, +name, +data_len, +data, +id, +retry} = seed
  loop_to_stopped(steps, 1n+Nat.add(U32.to_nat((len - pos : U32)), 2n),
    Sse.LMore{Tree.reify(U32, src), pos, cr, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, len, within, stopped)

def seed_prefix_matched(+steps: Nat, +future: String, +left: ReaderSeed, +right: ReaderSeed, +limit: Nat,
  left_within: MNat.le(steps, seed_loop_budget(left)), right_within: MNat.le(steps, seed_loop_budget(right)),
  +left_stopped: {Budget.is_more(Drain.advance(steps, reader_line(seed_reader(left)), seed_length(left))) == False{} : Bool},
  certificate: prefix_clear_certificate(future, seed_length(left), seed_length(right),
    Drain.advance(steps, reader_line(seed_reader(left)), seed_length(left)),
    Drain.advance(steps, reader_line(seed_reader(right)), seed_length(right)), limit)) ->
  prefix_clear_certificate(future, seed_length(left), seed_length(right),
    Budget.result_line(seed_next_at(left)), Budget.result_line(seed_next_at(right)), limit) &
    Budget.canonical_seen(seed_next_at(left)) & Budget.canonical_seen(seed_next_at(right)):
  (left_clear, right_clear, (+views, left_valid, right_valid), reserve, other_reserve) = certificate
  +right_stopped = prefix_stopped_pair(future, seed_length(left), seed_length(right),
    Drain.advance(steps, reader_line(seed_reader(left)), seed_length(left)),
    Drain.advance(steps, reader_line(seed_reader(right)), seed_length(right)), left_stopped, views)
  %Equal.sym(Sse.Reader & Sse.Next, seed_next_at(left),
    Sse.stop(Drain.advance(steps, reader_line(seed_reader(left)), seed_length(left)), seed_length(left)),
    seed_next_at_stopped(steps, left, left_within, left_stopped)) :
    prefix_clear_certificate(future, seed_length(left), seed_length(right), Budget.result_line(_), Budget.result_line(seed_next_at(right)), limit) &
      Budget.canonical_seen(_) & Budget.canonical_seen(seed_next_at(right))
  %Equal.sym(Sse.Reader & Sse.Next, seed_next_at(right),
    Sse.stop(Drain.advance(steps, reader_line(seed_reader(right)), seed_length(right)), seed_length(right)),
    seed_next_at_stopped(steps, right, right_within, right_stopped)) :
    prefix_clear_certificate(future, seed_length(left), seed_length(right),
      Budget.result_line(Sse.stop(Drain.advance(steps, reader_line(seed_reader(left)), seed_length(left)), seed_length(left))), Budget.result_line(_), limit) &
      Budget.canonical_seen(Sse.stop(Drain.advance(steps, reader_line(seed_reader(left)), seed_length(left)), seed_length(left))) & Budget.canonical_seen(_)
  prefix_stop_clear(future, seed_length(left), seed_length(right),
    Drain.advance(steps, reader_line(seed_reader(left)), seed_length(left)),
    Drain.advance(steps, reader_line(seed_reader(right)), seed_length(right)), limit, left_stopped, right_stopped,
    (left_clear, right_clear, (views, left_valid, right_valid), reserve, other_reserve))

def seed_loop_halts(+seed: ReaderSeed, +limit: Nat, hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserved: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  valid: Drain.line_valid(seed_length(seed), reader_line(seed_reader(seed)), limit)) ->
  Drain.halts_within(seed_loop_budget(seed), reader_line(seed_reader(seed)), seed_length(seed)):
  ReaderSeed{+len, +src, +pos, +seen, +cr, +name, +data_len, +data, +id, +retry} = seed
  Budget.loop_halts(1n+Nat.add(U32.to_nat((len - pos : U32)), 2n), len, limit, hu,
    Sse.LMore{Tree.reify(U32, src), pos, cr, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}},
    more => MNat.lt_of_lt_of_le(U32.to_nat((len - pos : U32)), 1n+U32.to_nat((len - pos : U32)),
      1n+Nat.add(U32.to_nat((len - pos : U32)), 2n), MNat.lt_succ_self(U32.to_nat((len - pos : U32))),
      MNat.succ_le_succ(U32.to_nat((len - pos : U32)), Nat.add(U32.to_nat((len - pos : U32)), 2n),
        MNat.le_add_right(U32.to_nat((len - pos : U32)), 2n))),
    reserved, valid)

def prefix_budget_order(+left: Nat, +right: Nat, +future: Nat,
  same: {Nat.add(left, future) == right : Nat}) ->
  MNat.le(1n+Nat.add(left, 2n), 1n+Nat.add(right, 2n)):
  MNat.succ_le_succ(Nat.add(left, 2n), Nat.add(right, 2n),
    MNat.add_le_add_right(left, right, 2n,
      (%same : MNat.le(left, _); MNat.le_add_right(left, future))))

def seed_prefix_budget(+future: String, left: ReaderSeed, right: ReaderSeed,
  same: {extend_view(future, Drain.line_view(seed_length(left), reader_line(seed_reader(left)))) ==
    Drain.line_view(seed_length(right), reader_line(seed_reader(right))) : Budget.view_type()}) ->
  MNat.le(seed_loop_budget(left), seed_loop_budget(right)):
  ReaderSeed{+len, +src, +pos, seen, +cr, name, data_len, data, id, retry} = left
  ReaderSeed{+other, +dst, +at, other_seen, +other_cr, other_name, other_data_len, other_data, other_id, other_retry} = right
  prefix_budget_order(U32.to_nat((len - pos : U32)), U32.to_nat((other - at : U32)), String.length(future),
    prefix_width(U32.to_nat((len - pos : U32)), U32.to_nat((other - at : U32)), src, dst, pos, at, future,
      Equal.cong(Budget.view_type(), String, Budget.view_tail,
        extend_view(future, Drain.line_view(len, reader_line(seed_reader(ReaderSeed{len, src, pos, seen, cr, name, data_len, data, id, retry})))),
        Drain.line_view(other, reader_line(seed_reader(ReaderSeed{other, dst, at, other_seen, other_cr, other_name, other_data_len, other_data, other_id, other_retry}))),
        same)))

type SeedPrefix<-future: String, -left: ReaderSeed, -right: ReaderSeed, -limit: Nat> is Type:
  SeedPrefixMatched{certificate:
    prefix_clear_certificate(future, seed_length(left), seed_length(right),
      Budget.result_line(seed_next_at(left)), Budget.result_line(seed_next_at(right)), limit) &
      Budget.canonical_seen(seed_next_at(left)) & Budget.canonical_seen(seed_next_at(right))}
  SeedPrefixClean{steps: Nat, left_within: MNat.le(steps, seed_loop_budget(left)), right_within: MNat.le(steps, seed_loop_budget(right)),
    clean: prefix_clean_pause(seed_length(left), Drain.advance(steps, reader_line(seed_reader(left)), seed_length(left))),
    certificate: prefix_clear_certificate(future, seed_length(left), seed_length(right),
      Drain.advance(steps, reader_line(seed_reader(left)), seed_length(left)),
      Drain.advance(steps, reader_line(seed_reader(right)), seed_length(right)), limit)}
  SeedPrefixPending{steps: Nat, left_within: MNat.le(steps, seed_loop_budget(left)), right_within: MNat.le(steps, seed_loop_budget(right)),
    certificate: prefix_pending_certificate(future, seed_length(left), seed_length(right),
      Drain.advance(steps, reader_line(seed_reader(left)), seed_length(left)),
      Drain.advance(steps, reader_line(seed_reader(right)), seed_length(right)), limit)}

def seed_prefix_runtime_result(+future: String, +left: ReaderSeed, +right: ReaderSeed, +limit: Nat,
  +budgets: MNat.le(seed_loop_budget(left), seed_loop_budget(right)),
  stopped: {Budget.is_more(Drain.advance(seed_loop_budget(left), reader_line(seed_reader(left)), seed_length(left))) == False{} : Bool},
  result: PrefixAdvance<seed_loop_budget(left), future, seed_length(left), seed_length(right),
    reader_line(seed_reader(left)), reader_line(seed_reader(right)), limit>) ->
  SeedPrefix<future, left, right, limit>:
  match result:
    case PrefixAdvanced{certificate}:
      SeedPrefixMatched{seed_prefix_matched(seed_loop_budget(left), future, left, right, limit,
        MNat.le_refl(seed_loop_budget(left)), budgets, stopped, certificate)}
    case PrefixCleanBoundary{+steps, +within, clean, certificate}:
      SeedPrefixClean{steps, within, MNat.le_trans(steps, seed_loop_budget(left), seed_loop_budget(right), within, budgets), clean, certificate}
    case PrefixPendingBoundary{+steps, +within, certificate}:
      SeedPrefixPending{steps, within, MNat.le_trans(steps, seed_loop_budget(left), seed_loop_budget(right), within, budgets), certificate}

def seed_prefix_runtime_copies(+future: String, +left: ReaderSeed, +right: ReaderSeed, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  ends: {Nat.add(U32.to_nat(seed_length(left)), String.length(future)) == Nat.add(delta, U32.to_nat(seed_length(right))) : Nat},
  left_clear: {Budget.view_cr(Drain.line_view(seed_length(left), reader_line(seed_reader(left)))) == False{} : Bool},
  right_clear: {Budget.view_cr(Drain.line_view(seed_length(right), reader_line(seed_reader(right)))) == False{} : Bool},
  +views: {extend_view(future, Drain.line_view(seed_length(left), reader_line(seed_reader(left)))) ==
    Drain.line_view(seed_length(right), reader_line(seed_reader(right))) : Budget.view_type()},
  +reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.line_mass(seed_length(left), reader_line(seed_reader(left))), String.length(future)), 1n), 3n), limit),
  other_reserve: Budget.line_reserved(seed_length(right), reader_line(seed_reader(right)), limit),
  right_valid: Drain.line_valid(seed_length(right), reader_line(seed_reader(right)), limit),
  copies: Drain.line_valid(seed_length(left), reader_line(seed_reader(left)), limit) &
    Drain.line_valid(seed_length(left), reader_line(seed_reader(left)), limit)) ->
  SeedPrefix<future, left, right, limit>:
  (halt_valid, scan_valid) = copies
  seed_prefix_runtime_result(future, left, right, limit, seed_prefix_budget(future, left, right, views),
    Budget.advance_stopped(seed_loop_budget(left), reader_line(seed_reader(left)), seed_length(left),
      seed_loop_halts(left, limit, hu,
        future_reserve_base(Budget.line_mass(seed_length(left), reader_line(seed_reader(left))), String.length(future), limit, reserve), halt_valid)),
    prefix_advance(seed_loop_budget(left), future, seed_length(left), seed_length(right), delta, limit, hu, ends,
      reader_line(seed_reader(left)), reader_line(seed_reader(right)),
      (left_clear, right_clear, (views, scan_valid, right_valid), reserve, other_reserve)))

def seed_line_valid_copy(+seed: ReaderSeed, +limit: Nat,
  valid: Drain.line_valid(seed_length(seed), reader_line(seed_reader(seed)), limit)) ->
  Drain.line_valid(seed_length(seed), reader_line(seed_reader(seed)), limit) &
    Drain.line_valid(seed_length(seed), reader_line(seed_reader(seed)), limit):
  ReaderSeed{+len, +src, +pos, +seen, +cr, +name, +data_len, +data, +id, +retry} = seed
  reader_valid_copy(len, Tree.reify(U32, src), pos, pos, cr,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit, valid)

def seed_prefix_runtime(+future: String, +left: ReaderSeed, +right: ReaderSeed, +delta: Nat, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  ends: {Nat.add(U32.to_nat(seed_length(left)), String.length(future)) == Nat.add(delta, U32.to_nat(seed_length(right))) : Nat},
  certificate: prefix_clear_certificate(future, seed_length(left), seed_length(right),
    reader_line(seed_reader(left)), reader_line(seed_reader(right)), limit)) ->
  SeedPrefix<future, left, right, limit>:
  (left_clear, right_clear, (views, left_valid, right_valid), reserve, other_reserve) = certificate
  seed_prefix_runtime_copies(future, left, right, delta, limit, hu, ends, left_clear, right_clear, views, reserve, other_reserve,
    right_valid, seed_line_valid_copy(left, limit, left_valid))

def halted_want(fuel: Nat, -a: Array<U32>, +pos: U32, +cr: Bool, -st: Sse.St, +len: U32) ->
  Drain.halts_within(fuel, Sse.LWant{a, pos, cr, st}, len):
  match fuel:
    case 0n: Unit{}
    case 1n+p: Unit{}

def halted_got(fuel: Nat, -a: Array<U32>, +pos: U32, +cr: Bool, -st: Sse.St, -event: Sse.Message, +len: U32) ->
  Drain.halts_within(fuel, Sse.LGot{a, pos, cr, st, event}, len):
  match fuel:
    case 0n: Unit{}
    case 1n+p: Unit{}

def advance_halted(steps: Nat, budget: Nat, line: Sse.Line, +len: U32,
  within: MNat.le(steps, budget), halted: Drain.halts_within(budget, line, len)) ->
  Drain.halts_within(Nat.sub(budget, steps), Drain.advance(steps, line, len), len):
  match steps budget:
    case 0n +n:
      %Equal.sym(Nat, Nat.sub(n, 0n), n, MNat.sub_zero(n)) : Drain.halts_within(_, line, len)
      halted
    case 1n+ +p 0n:
      Empty.absurd(Drain.halts_within(Nat.sub(0n, 1n+p), Drain.advance(1n+p, line, len), len),
        MNat.lt_zero(p)(MNat.lt_of_succ_le(p, 0n, within)))
    case 1n+ +p 1n+ +q:
      match line:
        case Sse.LMore{a, +pos, cr, st}:
          advance_halted(p, q, Sse.line(a, len, pos, pos, cr, st), len, MNat.le_of_succ_le_succ(p, q, within), halted)
        case Sse.LWant{a, +pos, +cr, st}: halted_want(Nat.sub(q, p), a, pos, cr, st, len)
        case Sse.LGot{a, +pos, +cr, st, event}: halted_got(Nat.sub(q, p), a, pos, cr, st, event, len)

def clean_loop_halted(fuel: Nat, +len: U32, +src: Tree.Tree<U32>, +pos: U32, -st: Sse.St, +limit: Nat,
  upper: MNat.le(U32.to_nat(pos), U32.to_nat(len)), hl: MNat.lt(U32.to_nat(len), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  clean: Scan.clean_prefix(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, src), pos), pos),
  halted: Drain.halts_within(fuel, Sse.LMore{Tree.reify(U32, src), pos, False{}, st}, len)) ->
  {Sse.loop(fuel, Sse.LMore{Tree.reify(U32, src), pos, False{}, st}, len) ==
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, len, False{}, st}, Sse.Want{}) : Sse.Reader & Sse.Next}:
  match fuel:
    case 0n:
      Empty.absurd({Sse.loop(0n, Sse.LMore{Tree.reify(U32, src), pos, False{}, st}, len) ==
        (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, len, False{}, st}, Sse.Want{}) : Sse.Reader & Sse.Next}, halted)
    case 1n+ +p:
      Equal.trans(Sse.Reader & Sse.Next, Sse.loop(p, Sse.line(Tree.reify(U32, src), len, pos, pos, False{}, st), len),
        Sse.loop(p, Sse.LWant{Tree.reify(U32, src), pos, False{}, st}, len),
        (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, len, False{}, st}, Sse.Want{}),
        Equal.cong(Sse.Line, Sse.Reader & Sse.Next, line => Sse.loop(p, line, len),
          Sse.line(Tree.reify(U32, src), len, pos, pos, False{}, st), Sse.LWant{Tree.reify(U32, src), pos, False{}, st},
          Drain.line_want_scanned(src, len, pos, False{}, st,
            Equal.cong(Array<U32> & U32, U32, Buffer.index,
              Sse.eol(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, src), pos), pos), (Tree.reify(U32, src), len),
              clean_scanner_end(len, src, pos, limit, upper, hl, hu, clean)))),
        Drain.loop_want(p, Tree.reify(U32, src), len, pos, False{}, st))

def clean_want(line: Sse.Line) -> Sse.Line:
  match line:
    case Sse.LMore{a, pos, cr, st}: Sse.LWant{a, pos, cr, st}
    case Sse.LWant{a, pos, cr, st}: Sse.LWant{a, pos, cr, st}
    case Sse.LGot{a, pos, cr, st, event}: Sse.LGot{a, pos, cr, st, event}

def seed_next_at_frontier(+steps: Nat, +seed: ReaderSeed, within: MNat.le(steps, seed_loop_budget(seed))) ->
  {seed_next_at(seed) == Sse.loop(Nat.sub(seed_loop_budget(seed), steps),
    Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), seed_length(seed)) : Sse.Reader & Sse.Next}:
  ReaderSeed{+len, +src, +pos, +seen, +cr, +name, +data_len, +data, +id, +retry} = seed
  next_at_frontier(steps, len, Tree.reify(U32, src), pos, cr, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, within)

def clean_loop_valid(+fuel: Nat, +len: U32, line: Sse.Line, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  +clear: {Budget.view_cr(Drain.line_view(len, line)) == False{} : Bool},
  clean: prefix_clean_pause(len, line), valid: Drain.line_valid(len, line, limit),
  halted: Drain.halts_within(fuel, line, len)) ->
  {Sse.loop(fuel, line, len) == Sse.stop(clean_want(line), len) : Sse.Reader & Sse.Next}:
  match line:
    case Sse.LMore{a, +pos, +cr, st}:
      ((+src, prefix, tail, +eq, shape, hl, lower, upper, width, length, reads, scanned), state) = valid
      %Equal.sym(Bool, cr, False{}, clear) :
        {Sse.loop(fuel, Sse.LMore{a, pos, _, st}, len) == Sse.stop(clean_want(Sse.LMore{a, pos, _, st}), len) : Sse.Reader & Sse.Next}
      %Equal.sym(Array<U32>, a, Tree.reify(U32, src), eq) :
        {Sse.loop(fuel, Sse.LMore{_, pos, False{}, st}, len) == Sse.stop(clean_want(Sse.LMore{_, pos, False{}, st}), len) : Sse.Reader & Sse.Next}
      clean_loop_halted(fuel, len, src, pos, st, limit, upper,
        MNat.lt_of_le_of_lt(U32.to_nat(len), Nat.add(U32.to_nat(len), 3n), limit, MNat.le_add_right(U32.to_nat(len), 3n), hl), hu,
        (%eq : Scan.clean_prefix(U32.to_nat((len - pos : U32)), Bytes.peek(_, pos), pos); clean),
        (%eq : Drain.halts_within(fuel, Sse.LMore{_, pos, False{}, st}, len);
         %clear : Drain.halts_within(fuel, Sse.LMore{a, pos, _, st}, len); halted))
    case Sse.LWant{a, pos, cr, st}:
      Empty.absurd({Sse.loop(fuel, Sse.LWant{a, pos, cr, st}, len) == Sse.stop(clean_want(Sse.LWant{a, pos, cr, st}), len) : Sse.Reader & Sse.Next}, clean)
    case Sse.LGot{a, pos, cr, st, event}:
      Empty.absurd({Sse.loop(fuel, Sse.LGot{a, pos, cr, st, event}, len) == Sse.stop(clean_want(Sse.LGot{a, pos, cr, st, event}), len) : Sse.Reader & Sse.Next}, clean)

def seed_next_clean_frontier(+steps: Nat, +seed: ReaderSeed, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), +within: MNat.le(steps, seed_loop_budget(seed)),
  clear: {Budget.view_cr(Drain.line_view(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)))) == False{} : Bool},
  clean: prefix_clean_pause(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))),
  valid: Drain.line_valid(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), limit),
  halted: Drain.halts_within(seed_loop_budget(seed), reader_line(seed_reader(seed)), seed_length(seed))) ->
  {seed_next_at(seed) == Sse.stop(clean_want(Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))), seed_length(seed)) : Sse.Reader & Sse.Next}:
  Equal.trans(Sse.Reader & Sse.Next, seed_next_at(seed),
    Sse.loop(Nat.sub(seed_loop_budget(seed), steps), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), seed_length(seed)),
    Sse.stop(clean_want(Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))), seed_length(seed)),
    seed_next_at_frontier(steps, seed, within),
    clean_loop_valid(Nat.sub(seed_loop_budget(seed), steps), seed_length(seed),
      Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), limit, hu, clear, clean, valid,
      advance_halted(steps, seed_loop_budget(seed), reader_line(seed_reader(seed)), seed_length(seed), within, halted)))

def empty_unread_position(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +limit: Nat,
  empty: {Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(a, pos), pos) == "" : String},
  valid: Drain.buffer_valid(len, a, pos, seen, limit)) -> {pos == len : U32}:
  (+src, prefix, tail, +eq, shape, hl, lower, upper, width, length, reads, clean) = valid
  Next.empty_position(pos, len, MNat.le_trans(U32.to_nat(pos), U32.to_nat(seen), U32.to_nat(len), lower, upper),
    Next.observed_width("", src, pos, len,
      (%eq : {Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(_, pos), pos) == "" : String};
       empty)))

def loop_at_end(fuel: Nat, +src: Tree.Tree<U32>, +len: U32, +cr: Bool, -st: Sse.St) ->
  {Sse.loop(fuel, Sse.LMore{Tree.reify(U32, src), len, cr, st}, len) ==
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, Sse.Want{}) : Sse.Reader & Sse.Next}:
  match fuel:
    case 0n: {==}
    case 1n+ +p:
      Equal.trans(Sse.Reader & Sse.Next,
        Sse.loop(p, Sse.line(Tree.reify(U32, src), len, len, len, cr, st), len),
        Sse.loop(p, Sse.LWant{Tree.reify(U32, src), len, cr, st}, len),
        (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, Sse.Want{}),
        Equal.cong(Sse.Line, Sse.Reader & Sse.Next, line => Sse.loop(p, line, len),
          Sse.line(Tree.reify(U32, src), len, len, len, cr, st),
          Sse.LWant{Tree.reify(U32, src), len, cr, st}, line_at_end(src, len, cr, st)),
        Drain.loop_want(p, Tree.reify(U32, src), len, len, cr, st))

def empty_loop_valid(+fuel: Nat, +len: U32, line: Sse.Line, +limit: Nat,
  empty: {Budget.view_tail(Drain.line_view(len, line)) == "" : String},
  valid: Drain.line_valid(len, line, limit)) ->
  {Sse.loop(fuel, line, len) == Sse.stop(clean_want(line), len) : Sse.Reader & Sse.Next}:
  match line:
    case Sse.LMore{a, +pos, +cr, st}:
      ((+src, prefix, tail, +eq, shape, hl, lower, upper, width, length, reads, clean), state) = valid
      %Equal.sym(U32, pos, len,
        empty_unread_position(len, a, pos, pos, limit, empty,
          (src, prefix, tail, eq, shape, hl, lower, upper, width, length, reads, clean))) :
        {Sse.loop(fuel, Sse.LMore{a, _, cr, st}, len) ==
          Sse.stop(clean_want(Sse.LMore{a, _, cr, st}), len) : Sse.Reader & Sse.Next}
      %Equal.sym(Array<U32>, a, Tree.reify(U32, src), eq) :
        {Sse.loop(fuel, Sse.LMore{_, len, cr, st}, len) ==
          Sse.stop(clean_want(Sse.LMore{_, len, cr, st}), len) : Sse.Reader & Sse.Next}
      loop_at_end(fuel, src, len, cr, st)
    case Sse.LWant{a, +pos, cr, st}: Drain.loop_want(fuel, a, len, pos, cr, st)
    case Sse.LGot{a, +pos, cr, st, event}: Drain.loop_got(fuel, a, len, pos, cr, st, event)

def seed_next_pending_frontier(+steps: Nat, +seed: ReaderSeed, +limit: Nat,
  within: MNat.le(steps, seed_loop_budget(seed)),
  empty: {Budget.view_tail(Drain.line_view(seed_length(seed),
    Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)))) == "" : String},
  valid: Drain.line_valid(seed_length(seed),
    Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), limit)) ->
  {seed_next_at(seed) ==
    Sse.stop(clean_want(Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))), seed_length(seed)) : Sse.Reader & Sse.Next}:
  Equal.trans(Sse.Reader & Sse.Next, seed_next_at(seed),
    Sse.loop(Nat.sub(seed_loop_budget(seed), steps),
      Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), seed_length(seed)),
    Sse.stop(clean_want(Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))), seed_length(seed)),
    seed_next_at_frontier(steps, seed, within),
    empty_loop_valid(Nat.sub(seed_loop_budget(seed), steps), seed_length(seed),
      Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), limit, empty, valid))

def drain_got_at_end(+fuel: Nat, +src: Tree.Tree<U32>, +len: U32, +cr: Bool, -st: Sse.St,
  -event: Sse.Message, -acc: List<&1, Sse.Message>) ->
  {Laws.drain(1n+fuel,
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, Sse.Got{event}), acc) ==
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, Con{event, acc}) : Sse.Reader & List<&1, Sse.Message>}:
  Equal.trans(Sse.Reader & List<&1, Sse.Message>,
    Laws.drain(fuel, Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}), Con{event, acc}),
    Laws.drain(fuel, (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, Sse.Want{}), Con{event, acc}),
    (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, Con{event, acc}),
    Equal.cong(Sse.Reader & Sse.Next, Sse.Reader & List<&1, Sse.Message>,
      result => Laws.drain(fuel, result, Con{event, acc}),
      Sse.next(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}),
      (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, Sse.Want{}),
      next_at_end(src, len, cr, st)),
    drain_want(fuel, Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr, st}, Con{event, acc}))

def frontier_acc(line: Sse.Line, acc: List<&1, Sse.Message>) -> List<&1, Sse.Message>:
  match line:
    case Sse.LMore{a, pos, cr, st}: acc
    case Sse.LWant{a, pos, cr, st}: acc
    case Sse.LGot{a, pos, cr, st, event}: Con{event, acc}

def frontier_reader(+len: U32, line: Sse.Line) -> Sse.Reader:
  match line:
    case Sse.LMore{a, pos, cr, st}: Sse.Reader{Bytes.Bytes{len, a}, len, len, cr, st}
    case Sse.LWant{a, pos, cr, st}: Sse.Reader{Bytes.Bytes{len, a}, len, len, cr, st}
    case Sse.LGot{a, pos, cr, st, event}: Sse.Reader{Bytes.Bytes{len, a}, len, len, cr, st}

def empty_frontier_drain(+fuel: Nat, +len: U32, line: Sse.Line, +limit: Nat,
  empty: {Budget.view_tail(Drain.line_view(len, line)) == "" : String},
  valid: Drain.line_valid(len, line, limit), -acc: List<&1, Sse.Message>) ->
  {Laws.drain(1n+fuel, Sse.stop(clean_want(line), len), acc) ==
    (frontier_reader(len, line), frontier_acc(line, acc)) : Sse.Reader & List<&1, Sse.Message>}:
  match line:
    case Sse.LMore{a, +pos, cr, st}:
      (buffer, state) = valid
      %Equal.sym(U32, pos, len, empty_unread_position(len, a, pos, pos, limit, empty, buffer)) :
        {Laws.drain(1n+fuel, Sse.stop(clean_want(Sse.LMore{a, _, cr, st}), len), acc) ==
          (frontier_reader(len, Sse.LMore{a, _, cr, st}), frontier_acc(Sse.LMore{a, _, cr, st}, acc)) : Sse.Reader & List<&1, Sse.Message>}
      {==}
    case Sse.LWant{a, +pos, cr, st}:
      (buffer, state) = valid
      %Equal.sym(U32, pos, len, empty_unread_position(len, a, pos, len, limit, empty, buffer)) :
        {Laws.drain(1n+fuel, Sse.stop(clean_want(Sse.LWant{a, _, cr, st}), len), acc) ==
          (frontier_reader(len, Sse.LWant{a, _, cr, st}), frontier_acc(Sse.LWant{a, _, cr, st}, acc)) : Sse.Reader & List<&1, Sse.Message>}
      {==}
    case Sse.LGot{a, +pos, +cr, st, event}:
      ((+src, prefix, tail, +eq, shape, hl, lower, upper, width, length, reads, clean), state, message) = valid
      %Equal.sym(U32, pos, len,
        empty_unread_position(len, a, pos, pos, limit, empty,
          (src, prefix, tail, eq, shape, hl, lower, upper, width, length, reads, clean))) :
        {Laws.drain(1n+fuel, Sse.stop(clean_want(Sse.LGot{a, _, cr, st, event}), len), acc) ==
          (frontier_reader(len, Sse.LGot{a, _, cr, st, event}), frontier_acc(Sse.LGot{a, _, cr, st, event}, acc)) : Sse.Reader & List<&1, Sse.Message>}
      %Equal.sym(Array<U32>, a, Tree.reify(U32, src), eq) :
        {Laws.drain(1n+fuel, Sse.stop(clean_want(Sse.LGot{_, len, cr, st, event}), len), acc) ==
          (frontier_reader(len, Sse.LGot{_, len, cr, st, event}), frontier_acc(Sse.LGot{_, len, cr, st, event}, acc)) : Sse.Reader & List<&1, Sse.Message>}
      drain_got_at_end(fuel, src, len, cr, st, event, acc)

def message_valid_copies(-data: Bytes.Bytes,
  +text: String, +len: U32, +src: Tree.Tree<U32>, +limit: Nat,
  +eq: {data == Bytes.Bytes{len, Tree.reify(U32, src)} : Bytes.Bytes},
  +length: {U32.to_nat(len) == String.length(text) : Nat}, +bound: MNat.lt(U32.to_nat(len), limit),
  copies: Model.Reads(text, src, 0) & Model.Reads(text, src, 0)) ->
  (&value: String -> &n: U32 -> &tree: Tree.Tree<U32> ->
    {data == Bytes.Bytes{n, Tree.reify(U32, tree)} : Bytes.Bytes} &
    {U32.to_nat(n) == String.length(value) : Nat} & MNat.lt(U32.to_nat(n), limit) & Model.Reads(value, tree, 0)) &
  (&value: String -> &n: U32 -> &tree: Tree.Tree<U32> ->
    {data == Bytes.Bytes{n, Tree.reify(U32, tree)} : Bytes.Bytes} &
    {U32.to_nat(n) == String.length(value) : Nat} & MNat.lt(U32.to_nat(n), limit) & Model.Reads(value, tree, 0)):
  (left, right) = copies
  ((text, len, src, eq, length, bound, left), (text, len, src, eq, length, bound, right))

def message_valid_copy(event: Sse.Message, +limit: Nat, valid: Drain.message_valid(event, limit)) ->
  Drain.message_valid(event, limit) & Drain.message_valid(event, limit):
  Sse.Message{name, data, id} = event
  (+text, +len, +src, +eq, +length, +bound, reads) = valid
  message_valid_copies(data, text, len, src, limit, eq, length, bound, Budget.reads_copy(text, src, 0, reads))

def got_valid_copies(+len: U32, -a: Array<U32>, +pos: U32, +cr: Bool, -st: Sse.St, -event: Sse.Message, +limit: Nat,
  readers: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, pos, cr, st}, limit) &
    reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, pos, cr, st}, limit),
  messages: Drain.message_valid(event, limit) & Drain.message_valid(event, limit)) ->
  Drain.line_valid(len, Sse.LGot{a, pos, cr, st, event}, limit) &
    Drain.line_valid(len, Sse.LGot{a, pos, cr, st, event}, limit):
  ((left_buffer, left_state), (right_buffer, right_state)) = readers
  (left_message, right_message) = messages
  ((left_buffer, left_state, left_message), (right_buffer, right_state, right_message))

def line_valid_copy(+len: U32, line: Sse.Line, +limit: Nat, valid: Drain.line_valid(len, line, limit)) ->
  Drain.line_valid(len, line, limit) & Drain.line_valid(len, line, limit):
  match line:
    case Sse.LMore{a, +pos, +cr, st}:
      reader_valid_copy(len, a, pos, pos, cr, st, limit, valid)
    case Sse.LWant{a, +pos, +cr, st}:
      reader_valid_copy(len, a, pos, len, cr, st, limit, valid)
    case Sse.LGot{a, +pos, +cr, st, event}:
      (buffer, state, message) = valid
      got_valid_copies(len, a, pos, cr, st, event, limit,
        reader_valid_copy(len, a, pos, pos, cr, st, limit, (buffer, state)),
        message_valid_copy(event, limit, message))

def frontier_drain_transport(+fuel: Nat, +len: U32, -actual: Sse.Reader & Sse.Next,
  line: Sse.Line, +limit: Nat,
  eq: {actual == Sse.stop(clean_want(line), len) : Sse.Reader & Sse.Next},
  empty: {Budget.view_tail(Drain.line_view(len, line)) == "" : String},
  valid: Drain.line_valid(len, line, limit), -acc: List<&1, Sse.Message>) ->
  {Laws.drain(1n+fuel, actual, acc) ==
    (frontier_reader(len, line), frontier_acc(line, acc)) : Sse.Reader & List<&1, Sse.Message>}:
  Equal.trans(Sse.Reader & List<&1, Sse.Message>,
    Laws.drain(1n+fuel, actual, acc), Laws.drain(1n+fuel, Sse.stop(clean_want(line), len), acc),
    (frontier_reader(len, line), frontier_acc(line, acc)),
    Equal.cong(Sse.Reader & Sse.Next, Sse.Reader & List<&1, Sse.Message>,
      result => Laws.drain(1n+fuel, result, acc), actual, Sse.stop(clean_want(line), len), eq),
    empty_frontier_drain(fuel, len, line, limit, empty, valid, acc))

def seed_pending_frontier_drain_copies(+steps: Nat, +fuel: Nat, +seed: ReaderSeed, +limit: Nat,
  within: MNat.le(steps, seed_loop_budget(seed)),
  +empty: {Budget.view_tail(Drain.line_view(seed_length(seed),
    Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)))) == "" : String},
  copies: Drain.line_valid(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), limit) &
    Drain.line_valid(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), limit),
  -acc: List<&1, Sse.Message>) ->
  {Laws.drain(1n+fuel, seed_next_at(seed), acc) ==
    (frontier_reader(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))),
      frontier_acc(Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), acc)) : Sse.Reader & List<&1, Sse.Message>}:
  (loop_valid, drain_valid) = copies
  frontier_drain_transport(fuel, seed_length(seed), seed_next_at(seed),
    Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), limit,
    seed_next_pending_frontier(steps, seed, limit, within, empty, loop_valid), empty, drain_valid, acc)

def seed_pending_frontier_drain(+steps: Nat, +fuel: Nat, +seed: ReaderSeed, +limit: Nat,
  within: MNat.le(steps, seed_loop_budget(seed)),
  empty: {Budget.view_tail(Drain.line_view(seed_length(seed),
    Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)))) == "" : String},
  valid: Drain.line_valid(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), limit),
  -acc: List<&1, Sse.Message>) ->
  {Laws.drain(1n+fuel, seed_next_at(seed), acc) ==
    (frontier_reader(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))),
      frontier_acc(Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), acc)) : Sse.Reader & List<&1, Sse.Message>}:
  seed_pending_frontier_drain_copies(steps, fuel, seed, limit, within, empty,
    line_valid_copy(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), limit, valid), acc)

def clear_next_at(+len: U32, -a: Array<U32>, +pos: U32, +cr: Bool, -st: Sse.St,
  clear: {cr == False{} : Bool}) ->
  {Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, pos, cr, st}) ==
    Sse.next.at(len, pos, st, (a, pos, cr)) : Sse.Reader & Sse.Next}:
  %Equal.sym(Bool, cr, False{}, clear) :
    {Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, pos, _, st}) ==
      Sse.next.at(len, pos, st, (a, pos, _)) : Sse.Reader & Sse.Next}
  {==}

def clear_normalized_next(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St,
  +limit: Nat, clear: {cr == False{} : Bool},
  normalized: {Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}) ==
    Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, pos, cr, st}) : Sse.Reader & Sse.Next} &
    Drain.line_valid(len, Sse.LMore{a, pos, cr, st}, limit)) ->
  {Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}) ==
    Sse.next.at(len, pos, st, (a, pos, cr)) : Sse.Reader & Sse.Next} &
    Drain.line_valid(len, Sse.LMore{a, pos, cr, st}, limit):
  (eq, valid) = normalized
  (Equal.trans(Sse.Reader & Sse.Next,
    Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}),
    Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, pos, cr, st}),
    Sse.next.at(len, pos, st, (a, pos, cr)), eq, clear_next_at(len, a, pos, cr, st, clear)), valid)

def seed_clear_normalized(+seed: ReaderSeed, +limit: Nat,
  clear: {Budget.view_cr(Drain.line_view(seed_length(seed), reader_line(seed_reader(seed)))) == False{} : Bool},
  normalized: {Sse.next(seed_reader(seed)) ==
    Sse.next(result_reader(Sse.stop(reader_line(seed_reader(seed)), seed_length(seed)))) : Sse.Reader & Sse.Next} &
    Drain.line_valid(seed_length(seed), reader_line(seed_reader(seed)), limit)) ->
  {Sse.next(seed_reader(seed)) == seed_next_at(seed) : Sse.Reader & Sse.Next} &
    Drain.line_valid(seed_length(seed), reader_line(seed_reader(seed)), limit):
  ReaderSeed{+len, +src, +pos, +seen, +cr, +name, +data_len, +data, +id, +retry} = seed
  clear_normalized_next(len, Tree.reify(U32, src), pos, seen, cr,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit, clear, normalized)

def seed_clear_normalize(+seed: ReaderSeed, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  clear: {Budget.view_cr(Drain.line_view(seed_length(seed), reader_line(seed_reader(seed)))) == False{} : Bool},
  valid: reader_valid(seed_reader(seed), limit)) ->
  {Sse.next(seed_reader(seed)) == seed_next_at(seed) : Sse.Reader & Sse.Next} &
    Drain.line_valid(seed_length(seed), reader_line(seed_reader(seed)), limit):
  ReaderSeed{+len, +src, +pos, +seen, +cr, +name, +data_len, +data, +id, +retry} = seed
  seed_clear_normalized(ReaderSeed{len, src, pos, seen, cr, name, data_len, data, id, retry}, limit, clear,
    normalize_reader(len, Tree.reify(U32, src), pos, seen, cr,
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit, hu, valid))

def seed_prefix_seen_parts(+future: String, +left: ReaderSeed, +right: ReaderSeed, +delta: Nat, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  ends: {Nat.add(U32.to_nat(seed_length(left)), String.length(future)) == Nat.add(delta, U32.to_nat(seed_length(right))) : Nat},
  left_clear: {Budget.view_cr(Drain.line_view(seed_length(left), reader_line(seed_reader(left)))) == False{} : Bool},
  right_clear: {Budget.view_cr(Drain.line_view(seed_length(right), reader_line(seed_reader(right)))) == False{} : Bool},
  views: {extend_view(future, Drain.line_view(seed_length(left), reader_line(seed_reader(left)))) ==
    Drain.line_view(seed_length(right), reader_line(seed_reader(right))) : Budget.view_type()},
  reserve: prefix_future_reserved(future, seed_length(left), reader_line(seed_reader(left)), limit),
  other_reserve: Budget.line_reserved(seed_length(right), reader_line(seed_reader(right)), limit),
  normalized_left: {Sse.next(seed_reader(left)) == seed_next_at(left) : Sse.Reader & Sse.Next} &
    Drain.line_valid(seed_length(left), reader_line(seed_reader(left)), limit),
  normalized_right: {Sse.next(seed_reader(right)) == seed_next_at(right) : Sse.Reader & Sse.Next} &
    Drain.line_valid(seed_length(right), reader_line(seed_reader(right)), limit)) ->
  {Sse.next(seed_reader(left)) == seed_next_at(left) : Sse.Reader & Sse.Next} &
    {Sse.next(seed_reader(right)) == seed_next_at(right) : Sse.Reader & Sse.Next} &
    SeedPrefix<future, left, right, limit>:
  (left_eq, left_valid) = normalized_left
  (right_eq, right_valid) = normalized_right
  (left_eq, right_eq,
    seed_prefix_runtime(future, left, right, delta, limit, hu, ends,
      (left_clear, right_clear, (views, left_valid, right_valid), reserve, other_reserve)))

def seed_prefix_seen_runtime(+future: String, +left: ReaderSeed, +right: ReaderSeed, +delta: Nat, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  ends: {Nat.add(U32.to_nat(seed_length(left)), String.length(future)) == Nat.add(delta, U32.to_nat(seed_length(right))) : Nat},
  +left_clear: {Budget.view_cr(Drain.line_view(seed_length(left), reader_line(seed_reader(left)))) == False{} : Bool},
  +right_clear: {Budget.view_cr(Drain.line_view(seed_length(right), reader_line(seed_reader(right)))) == False{} : Bool},
  views: {extend_view(future, Drain.line_view(seed_length(left), reader_line(seed_reader(left)))) ==
    Drain.line_view(seed_length(right), reader_line(seed_reader(right))) : Budget.view_type()},
  reserve: prefix_future_reserved(future, seed_length(left), reader_line(seed_reader(left)), limit),
  other_reserve: Budget.line_reserved(seed_length(right), reader_line(seed_reader(right)), limit),
  left_valid: reader_valid(seed_reader(left), limit), right_valid: reader_valid(seed_reader(right), limit)) ->
  {Sse.next(seed_reader(left)) == seed_next_at(left) : Sse.Reader & Sse.Next} &
    {Sse.next(seed_reader(right)) == seed_next_at(right) : Sse.Reader & Sse.Next} &
    SeedPrefix<future, left, right, limit>:
  seed_prefix_seen_parts(future, left, right, delta, limit, hu, ends, left_clear, right_clear, views, reserve, other_reserve,
    seed_clear_normalize(left, limit, hu, left_clear, left_valid),
    seed_clear_normalize(right, limit, hu, right_clear, right_valid))

def prefix_got_continue(+future: String, +len: U32, +other: U32,
  -a: Array<U32>, -b: Array<U32>, +s: U32, +t: U32, +cr: Bool, +other_cr: Bool,
  -st: Sse.St, -next: Sse.St, left: Sse.Message, right: Sse.Message, +limit: Nat,
  certificate: prefix_clear_certificate(future, len, other,
    Sse.LGot{a, s, cr, st, left}, Sse.LGot{b, t, other_cr, next, right}, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  prefix_clear_certificate(future, len, other, Sse.LMore{a, s, cr, st}, Sse.LMore{b, t, other_cr, next}, limit) &
    {Laws.show(Con{left, acc}) == Laws.show(Con{right, other_acc}) : List<&2, String>}:
  match left right:
    case Sse.Message{+name, data, +id} Sse.Message{+other_name, other_data, +other_id}:
      (left_clear, right_clear, (+views, (left_buffer, left_state, left_message),
        (right_buffer, right_state, right_message)), reserve, other_reserve) = certificate
      ((left_clear, right_clear,
        (Equal.cong(Budget.view_type(), Budget.view_type(), stripped,
          extend_view(future, Drain.line_view(len, Sse.LGot{a, s, cr, st, Sse.Message{name, data, id}})),
          Drain.line_view(other, Sse.LGot{b, t, other_cr, next, Sse.Message{other_name, other_data, other_id}}), views),
          (left_buffer, left_state), (right_buffer, right_state)), reserve, other_reserve),
        prepend_equal(name, data, id, other_name, other_data, other_id, acc, other_acc,
          Equal.cong(Budget.view_type(), String, render_view,
            extend_view(future, Drain.line_view(len, Sse.LGot{a, s, cr, st, Sse.Message{name, data, id}})),
            Drain.line_view(other, Sse.LGot{b, t, other_cr, next, Sse.Message{other_name, other_data, other_id}}), views),
          same))

def seed_feed_drain_succ(+seed: ReaderSeed, -acc: List<&1, Sse.Message>) ->
  {Laws.feed_drain(seed_reader(seed), acc) ==
    Laws.drain(1n+U32.to_nat(seed_length(seed)), Sse.next(seed_reader(seed)), acc) : Sse.Reader & List<&1, Sse.Message>}:
  Equal.trans(Sse.Reader & List<&1, Sse.Message>, Laws.feed_drain(seed_reader(seed), acc),
    Laws.drain(Nat.add(U32.to_nat(seed_length(seed)), 1n), Sse.next(seed_reader(seed)), acc),
    Laws.drain(1n+U32.to_nat(seed_length(seed)), Sse.next(seed_reader(seed)), acc),
    seed_feed_drain(seed, acc),
    Equal.cong(Nat, Sse.Reader & List<&1, Sse.Message>,
      fuel => Laws.drain(fuel, Sse.next(seed_reader(seed)), acc),
      Nat.add(U32.to_nat(seed_length(seed)), 1n), 1n+U32.to_nat(seed_length(seed)),
      MNat.add_comm(U32.to_nat(seed_length(seed)), 1n)))

def seed_pending_actual_parts(+steps: Nat, +seed: ReaderSeed, +limit: Nat,
  within: MNat.le(steps, seed_loop_budget(seed)),
  empty: {Budget.view_tail(Drain.line_view(seed_length(seed),
    Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)))) == "" : String},
  valid: Drain.line_valid(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), limit),
  normalized: {Sse.next(seed_reader(seed)) == seed_next_at(seed) : Sse.Reader & Sse.Next} &
    Drain.line_valid(seed_length(seed), reader_line(seed_reader(seed)), limit),
  -acc: List<&1, Sse.Message>) ->
  {Laws.feed_drain(seed_reader(seed), acc) ==
    (frontier_reader(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))),
      frontier_acc(Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), acc)) : Sse.Reader & List<&1, Sse.Message>}:
  (eq, original_valid) = normalized
  Equal.trans(Sse.Reader & List<&1, Sse.Message>, Laws.feed_drain(seed_reader(seed), acc),
    Laws.drain(1n+U32.to_nat(seed_length(seed)), seed_next_at(seed), acc),
    (frontier_reader(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))),
      frontier_acc(Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), acc)),
    Equal.trans(Sse.Reader & List<&1, Sse.Message>, Laws.feed_drain(seed_reader(seed), acc),
      Laws.drain(1n+U32.to_nat(seed_length(seed)), Sse.next(seed_reader(seed)), acc),
      Laws.drain(1n+U32.to_nat(seed_length(seed)), seed_next_at(seed), acc),
      seed_feed_drain_succ(seed, acc),
      Equal.cong(Sse.Reader & Sse.Next, Sse.Reader & List<&1, Sse.Message>,
        result => Laws.drain(1n+U32.to_nat(seed_length(seed)), result, acc),
        Sse.next(seed_reader(seed)), seed_next_at(seed), eq)),
    seed_pending_frontier_drain(steps, U32.to_nat(seed_length(seed)), seed, limit, within, empty, valid, acc))

def seed_pending_actual_drain(+steps: Nat, +seed: ReaderSeed, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), within: MNat.le(steps, seed_loop_budget(seed)),
  clear: {Budget.view_cr(Drain.line_view(seed_length(seed), reader_line(seed_reader(seed)))) == False{} : Bool},
  empty: {Budget.view_tail(Drain.line_view(seed_length(seed),
    Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)))) == "" : String},
  original_valid: reader_valid(seed_reader(seed), limit),
  frontier_valid: Drain.line_valid(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), limit),
  -acc: List<&1, Sse.Message>) ->
  {Laws.feed_drain(seed_reader(seed), acc) ==
    (frontier_reader(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))),
      frontier_acc(Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), acc)) : Sse.Reader & List<&1, Sse.Message>}:
  seed_pending_actual_parts(steps, seed, limit, within, empty, frontier_valid,
    seed_clear_normalize(seed, limit, hu, clear, original_valid), acc)

def seed_pending_actual_feed(+steps: Nat, +seed: ReaderSeed, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), within: MNat.le(steps, seed_loop_budget(seed)),
  clear: {Budget.view_cr(Drain.line_view(seed_length(seed), reader_line(seed_reader(seed)))) == False{} : Bool},
  empty: {Budget.view_tail(Drain.line_view(seed_length(seed),
    Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)))) == "" : String},
  original_valid: reader_valid(seed_reader(seed), limit),
  frontier_valid: Drain.line_valid(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), limit),
  +lb: U32, +chunk: Tree.Tree<U32>, -acc: List<&1, Sse.Message>) ->
  {feed_after(lb, chunk, Laws.feed_drain(seed_reader(seed), acc)) ==
    feed_after(lb, chunk,
      (frontier_reader(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))),
        frontier_acc(Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), acc))) : Sse.Reader & List<&1, Sse.Message>}:
  Equal.cong(Sse.Reader & List<&1, Sse.Message>, Sse.Reader & List<&1, Sse.Message>, feed_after(lb, chunk),
    Laws.feed_drain(seed_reader(seed), acc),
    (frontier_reader(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))),
      frontier_acc(Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), acc)),
    seed_pending_actual_drain(steps, seed, limit, hu, within, clear, empty, original_valid, frontier_valid, acc))

def seed_loop_budgets(+left: Nat, +right: Nat, +seed: ReaderSeed,
  left_halted: Drain.halts_within(left, reader_line(seed_reader(seed)), seed_length(seed)),
  right_halted: Drain.halts_within(right, reader_line(seed_reader(seed)), seed_length(seed))) ->
  {Sse.loop(left, reader_line(seed_reader(seed)), seed_length(seed)) ==
    Sse.loop(right, reader_line(seed_reader(seed)), seed_length(seed)) : Sse.Reader & Sse.Next}:
  Equal.trans(Sse.Reader & Sse.Next,
    Sse.loop(left, reader_line(seed_reader(seed)), seed_length(seed)),
    Sse.loop(Nat.add(left, right), reader_line(seed_reader(seed)), seed_length(seed)),
    Sse.loop(right, reader_line(seed_reader(seed)), seed_length(seed)),
    Equal.sym(Sse.Reader & Sse.Next,
      Sse.loop(Nat.add(left, right), reader_line(seed_reader(seed)), seed_length(seed)),
      Sse.loop(left, reader_line(seed_reader(seed)), seed_length(seed)),
      Drain.loop_sufficient(left, right, reader_line(seed_reader(seed)), seed_length(seed), left_halted)),
    Equal.trans(Sse.Reader & Sse.Next,
      Sse.loop(Nat.add(left, right), reader_line(seed_reader(seed)), seed_length(seed)),
      Sse.loop(Nat.add(right, left), reader_line(seed_reader(seed)), seed_length(seed)),
      Sse.loop(right, reader_line(seed_reader(seed)), seed_length(seed)),
      Equal.cong(Nat, Sse.Reader & Sse.Next,
        fuel => Sse.loop(fuel, reader_line(seed_reader(seed)), seed_length(seed)),
        Nat.add(left, right), Nat.add(right, left), MNat.add_comm(left, right)),
      Drain.loop_sufficient(right, left, reader_line(seed_reader(seed)), seed_length(seed), right_halted)))

def seed_next_at_loop(+seed: ReaderSeed) ->
  {seed_next_at(seed) == Sse.loop(seed_loop_budget(seed), reader_line(seed_reader(seed)), seed_length(seed)) : Sse.Reader & Sse.Next}:
  ReaderSeed{len, src, pos, seen, cr, name, data_len, data, id, retry} = seed
  {==}

def seed_next_at_sufficient(+fuel: Nat, +seed: ReaderSeed, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  halted: Drain.halts_within(fuel, reader_line(seed_reader(seed)), seed_length(seed)),
  reserve: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  valid: Drain.line_valid(seed_length(seed), reader_line(seed_reader(seed)), limit)) ->
  {Sse.loop(fuel, reader_line(seed_reader(seed)), seed_length(seed)) == seed_next_at(seed) : Sse.Reader & Sse.Next}:
  Equal.trans(Sse.Reader & Sse.Next,
    Sse.loop(fuel, reader_line(seed_reader(seed)), seed_length(seed)),
    Sse.loop(seed_loop_budget(seed), reader_line(seed_reader(seed)), seed_length(seed)), seed_next_at(seed),
    seed_loop_budgets(fuel, seed_loop_budget(seed), seed, halted, seed_loop_halts(seed, limit, hu, reserve, valid)),
    Equal.sym(Sse.Reader & Sse.Next, seed_next_at(seed),
      Sse.loop(seed_loop_budget(seed), reader_line(seed_reader(seed)), seed_length(seed)), seed_next_at_loop(seed)))

def frontier_loop_seed(+fuel: Nat, +len: U32, -line: Sse.Line, +frontier: ReaderSeed, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  +length: {len == seed_length(frontier) : U32},
  +eq: {line == reader_line(seed_reader(frontier)) : Sse.Line},
  halted: Drain.halts_within(fuel, line, len),
  reserve: Budget.line_reserved(len, line, limit), valid: Drain.line_valid(len, line, limit)) ->
  {Sse.loop(fuel, line, len) == seed_next_at(frontier) : Sse.Reader & Sse.Next}:
  %Equal.sym(U32, len, seed_length(frontier), length) :
    {Sse.loop(fuel, line, _) == seed_next_at(frontier) : Sse.Reader & Sse.Next}
  %Equal.sym(Sse.Line, line, reader_line(seed_reader(frontier)), eq) :
    {Sse.loop(fuel, _, seed_length(frontier)) == seed_next_at(frontier) : Sse.Reader & Sse.Next}
  seed_next_at_sufficient(fuel, frontier, limit, hu,
    (%length : Drain.halts_within(fuel, reader_line(seed_reader(frontier)), _);
     %eq : Drain.halts_within(fuel, _, len); halted),
    (%length : Budget.line_reserved(_, reader_line(seed_reader(frontier)), limit);
     %eq : Budget.line_reserved(len, _, limit); reserve),
    (%length : Drain.line_valid(_, reader_line(seed_reader(frontier)), limit);
     %eq : Drain.line_valid(len, _, limit); valid))

def seed_frontier_resume(+steps: Nat, +original: ReaderSeed, +frontier: ReaderSeed, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), +within: MNat.le(steps, seed_loop_budget(original)),
  length: {seed_length(original) == seed_length(frontier) : U32},
  eq: {Drain.advance(steps, reader_line(seed_reader(original)), seed_length(original)) ==
    reader_line(seed_reader(frontier)) : Sse.Line},
  halted: Drain.halts_within(seed_loop_budget(original), reader_line(seed_reader(original)), seed_length(original)),
  reserve: Budget.line_reserved(seed_length(original),
    Drain.advance(steps, reader_line(seed_reader(original)), seed_length(original)), limit),
  valid: Drain.line_valid(seed_length(original),
    Drain.advance(steps, reader_line(seed_reader(original)), seed_length(original)), limit)) ->
  {seed_next_at(original) == seed_next_at(frontier) : Sse.Reader & Sse.Next}:
  Equal.trans(Sse.Reader & Sse.Next, seed_next_at(original),
    Sse.loop(Nat.sub(seed_loop_budget(original), steps),
      Drain.advance(steps, reader_line(seed_reader(original)), seed_length(original)), seed_length(original)),
    seed_next_at(frontier), seed_next_at_frontier(steps, original, within),
    frontier_loop_seed(Nat.sub(seed_loop_budget(original), steps), seed_length(original),
      Drain.advance(steps, reader_line(seed_reader(original)), seed_length(original)), frontier, limit, hu, length, eq,
      advance_halted(steps, seed_loop_budget(original), reader_line(seed_reader(original)), seed_length(original), within, halted),
      reserve, valid))

def prefix_reader_certificate(+future: String, +len: U32, +other: U32,
  -left: Sse.Reader, -right: Sse.Reader, +limit: Nat) -> Type:
  {Budget.view_cr(Drain.line_view(len, reader_line(left))) == False{} : Bool} &
    {Budget.view_cr(Drain.line_view(other, reader_line(right))) == False{} : Bool} &
    {extend_view(future, Drain.line_view(len, reader_line(left))) ==
      Drain.line_view(other, reader_line(right)) : Budget.view_type()} &
    reader_valid(left, limit) & reader_valid(right, limit) &
    prefix_future_reserved(future, len, reader_line(left), limit) &
    Budget.line_reserved(other, reader_line(right), limit)

def prefix_seed_inputs(+future: String, +len: U32, +other: U32,
  -left: Sse.Reader, -right: Sse.Reader, +limit: Nat) -> Type:
  &a: ReaderSeed -> &b: ReaderSeed ->
    {len == seed_length(a) : U32} & {other == seed_length(b) : U32} &
    {left == seed_reader(a) : Sse.Reader} & {right == seed_reader(b) : Sse.Reader} &
    prefix_reader_certificate(future, seed_length(a), seed_length(b), seed_reader(a), seed_reader(b), limit)

def prefix_seed_parts(+future: String, +len: U32, +other: U32,
  -left: Sse.Reader, -right: Sse.Reader, +limit: Nat,
  +clear: {Budget.view_cr(Drain.line_view(len, reader_line(left))) == False{} : Bool},
  +other_clear: {Budget.view_cr(Drain.line_view(other, reader_line(right))) == False{} : Bool},
  +views: {extend_view(future, Drain.line_view(len, reader_line(left))) ==
    Drain.line_view(other, reader_line(right)) : Budget.view_type()},
  reserve: prefix_future_reserved(future, len, reader_line(left), limit),
  left_inputs: seed_inputs(len, left, limit), right_inputs: seed_inputs(other, right, limit)) ->
  prefix_seed_inputs(future, len, other, left, right, limit):
  (+a, +la, +ea, left_valid, left_reserve) = left_inputs
  (+b, +lb, +eb, right_valid, right_reserve) = right_inputs
  (a, b, la, lb, ea, eb,
    ((%la : {Budget.view_cr(Drain.line_view(_, reader_line(seed_reader(a)))) == False{} : Bool};
      %ea : {Budget.view_cr(Drain.line_view(len, reader_line(_))) == False{} : Bool}; clear),
     (%lb : {Budget.view_cr(Drain.line_view(_, reader_line(seed_reader(b)))) == False{} : Bool};
      %eb : {Budget.view_cr(Drain.line_view(other, reader_line(_))) == False{} : Bool}; other_clear),
     (%la : {extend_view(future, Drain.line_view(_, reader_line(seed_reader(a)))) ==
          Drain.line_view(seed_length(b), reader_line(seed_reader(b))) : Budget.view_type()};
       %lb : {extend_view(future, Drain.line_view(len, reader_line(seed_reader(a)))) ==
          Drain.line_view(_, reader_line(seed_reader(b))) : Budget.view_type()};
       %ea : {extend_view(future, Drain.line_view(len, reader_line(_))) ==
          Drain.line_view(other, reader_line(seed_reader(b))) : Budget.view_type()};
       %eb : {extend_view(future, Drain.line_view(len, reader_line(left))) ==
          Drain.line_view(other, reader_line(_)) : Budget.view_type()}; views),
     left_valid, right_valid,
     (%la : prefix_future_reserved(future, _, reader_line(seed_reader(a)), limit);
      %ea : prefix_future_reserved(future, len, reader_line(_), limit); reserve),
     right_reserve))

def prefix_seed_pair(+future: String, +len: U32, +other: U32,
  a: Array<U32>, -b: Array<U32>, +s: U32, +t: U32, +cr: Bool, +other_cr: Bool,
  st: Sse.St, -next: Sse.St, +limit: Nat,
  certificate: prefix_clear_certificate(future, len, other,
    Sse.LMore{a, s, cr, st}, Sse.LMore{b, t, other_cr, next}, limit)) ->
  prefix_seed_inputs(future, len, other,
    Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st},
    Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next}, limit):
  (clear, other_clear, (views, left_valid, right_valid), reserve, other_reserve) = certificate
  +room = {reserve : MNat.lt(Nat.add(Nat.add(Nat.add(Budget.line_mass(len, Sse.LMore{a, s, cr, st}), String.length(future)), 1n), 3n), limit)}
  prefix_seed_parts(future, len, other,
    Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st},
    Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next}, limit,
    clear, other_clear, views, room,
    reader_seed(len, a, s, s, cr, st, limit,
      future_reserve_base(Budget.line_mass(len, Sse.LMore{a, s, cr, st}), String.length(future), limit, room),
      left_valid),
    reader_seed(other, b, t, t, other_cr, next, limit, other_reserve, right_valid))

def prefix_seed_seen(+future: String, +left: ReaderSeed, +right: ReaderSeed, +delta: Nat, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  ends: {Nat.add(U32.to_nat(seed_length(left)), String.length(future)) == Nat.add(delta, U32.to_nat(seed_length(right))) : Nat},
  certificate: prefix_reader_certificate(future, seed_length(left), seed_length(right), seed_reader(left), seed_reader(right), limit)) ->
  {Sse.next(seed_reader(left)) == seed_next_at(left) : Sse.Reader & Sse.Next} &
    {Sse.next(seed_reader(right)) == seed_next_at(right) : Sse.Reader & Sse.Next} &
    SeedPrefix<future, left, right, limit>:
  (clear, other_clear, views, left_valid, right_valid, reserve, other_reserve) = certificate
  seed_prefix_seen_runtime(future, left, right, delta, limit, hu, ends,
    clear, other_clear, views, reserve, other_reserve, left_valid, right_valid)

def prefix_seed_ends(+future: String, +len: U32, +other: U32, +delta: Nat,
  +a: ReaderSeed, +b: ReaderSeed,
  la: {len == seed_length(a) : U32}, lb: {other == seed_length(b) : U32},
  ends: {Nat.add(U32.to_nat(len), String.length(future)) == Nat.add(delta, U32.to_nat(other)) : Nat}) ->
  {Nat.add(U32.to_nat(seed_length(a)), String.length(future)) == Nat.add(delta, U32.to_nat(seed_length(b))) : Nat}:
  %la : {Nat.add(U32.to_nat(_), String.length(future)) == Nat.add(delta, U32.to_nat(seed_length(b))) : Nat}
  %lb : {Nat.add(U32.to_nat(len), String.length(future)) == Nat.add(delta, U32.to_nat(_)) : Nat}
  ends

def prefix_got_seeded_parts(-P: Type, +future: String, +len: U32, +other: U32,
  a: Array<U32>, -b: Array<U32>, +s: U32, +t: U32, +cr: Bool, +other_cr: Bool,
  st: Sse.St, -next: Sse.St, -left: Sse.Message, -right: Sse.Message, +limit: Nat,
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  continue: prefix_seed_inputs(future, len, other,
      Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}, Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next}, limit) ->
    {Laws.show(Con{left, acc}) == Laws.show(Con{right, other_acc}) : List<&2, String>} -> P,
  result: prefix_clear_certificate(future, len, other,
      Sse.LMore{a, s, cr, st}, Sse.LMore{b, t, other_cr, next}, limit) &
    {Laws.show(Con{left, acc}) == Laws.show(Con{right, other_acc}) : List<&2, String>}) -> P:
  (post, messages) = result
  continue(prefix_seed_pair(future, len, other, a, b, s, t, cr, other_cr, st, next, limit, post), messages)

def prefix_got_seeded(-P: Type, +future: String, +len: U32, +other: U32,
  a: Array<U32>, -b: Array<U32>, +s: U32, +t: U32, +cr: Bool, +other_cr: Bool,
  st: Sse.St, -next: Sse.St, left: Sse.Message, right: Sse.Message, +limit: Nat,
  certificate: prefix_clear_certificate(future, len, other,
    Sse.LGot{a, s, cr, st, left}, Sse.LGot{b, t, other_cr, next, right}, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>},
  continue: prefix_seed_inputs(future, len, other,
      Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}, Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next}, limit) ->
    {Laws.show(Con{left, acc}) == Laws.show(Con{right, other_acc}) : List<&2, String>} -> P) -> P:
  prefix_got_seeded_parts(P, future, len, other, a, b, s, t, cr, other_cr, st, next,
    left, right, limit, acc, other_acc, continue,
    prefix_got_continue(future, len, other, a, b, s, t, cr, other_cr, st, next,
      left, right, limit, certificate, acc, other_acc, same))

def clean_frontier_reader(+len: U32, line: Sse.Line) -> Sse.Reader:
  match line:
    case Sse.LMore{a, pos, cr, st}: Sse.Reader{Bytes.Bytes{len, a}, pos, len, cr, st}
    case Sse.LWant{a, pos, cr, st}: Sse.Reader{Bytes.Bytes{len, a}, pos, len, cr, st}
    case Sse.LGot{a, +pos, cr, st, event}: Sse.Reader{Bytes.Bytes{len, a}, pos, pos, cr, st}

def clean_frontier_drain(+fuel: Nat, +len: U32, line: Sse.Line,
  clean: prefix_clean_pause(len, line), -acc: List<&1, Sse.Message>) ->
  {Laws.drain(fuel, Sse.stop(clean_want(line), len), acc) ==
    (clean_frontier_reader(len, line), acc) : Sse.Reader & List<&1, Sse.Message>}:
  match line:
    case Sse.LMore{a, pos, cr, st}: drain_want(fuel, Sse.Reader{Bytes.Bytes{len, a}, pos, len, cr, st}, acc)
    case Sse.LWant{a, pos, cr, st}:
      Empty.absurd({Laws.drain(fuel, Sse.stop(clean_want(Sse.LWant{a, pos, cr, st}), len), acc) ==
        (clean_frontier_reader(len, Sse.LWant{a, pos, cr, st}), acc) : Sse.Reader & List<&1, Sse.Message>}, clean)
    case Sse.LGot{a, pos, cr, st, event}:
      Empty.absurd({Laws.drain(fuel, Sse.stop(clean_want(Sse.LGot{a, pos, cr, st, event}), len), acc) ==
        (clean_frontier_reader(len, Sse.LGot{a, pos, cr, st, event}), acc) : Sse.Reader & List<&1, Sse.Message>}, clean)

def clean_frontier_transport(+fuel: Nat, +len: U32, -actual: Sse.Reader & Sse.Next,
  line: Sse.Line, eq: {actual == Sse.stop(clean_want(line), len) : Sse.Reader & Sse.Next},
  clean: prefix_clean_pause(len, line), -acc: List<&1, Sse.Message>) ->
  {Laws.drain(fuel, actual, acc) == (clean_frontier_reader(len, line), acc) : Sse.Reader & List<&1, Sse.Message>}:
  Equal.trans(Sse.Reader & List<&1, Sse.Message>, Laws.drain(fuel, actual, acc),
    Laws.drain(fuel, Sse.stop(clean_want(line), len), acc), (clean_frontier_reader(len, line), acc),
    Equal.cong(Sse.Reader & Sse.Next, Sse.Reader & List<&1, Sse.Message>,
      result => Laws.drain(fuel, result, acc), actual, Sse.stop(clean_want(line), len), eq),
    clean_frontier_drain(fuel, len, line, clean, acc))

def seed_clean_frontier_drain(+steps: Nat, +fuel: Nat, +seed: ReaderSeed, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), within: MNat.le(steps, seed_loop_budget(seed)),
  clear: {Budget.view_cr(Drain.line_view(seed_length(seed),
    Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)))) == False{} : Bool},
  cleans: prefix_clean_pause(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))) &
    prefix_clean_pause(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))),
  valid: Drain.line_valid(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), limit),
  halted: Drain.halts_within(seed_loop_budget(seed), reader_line(seed_reader(seed)), seed_length(seed)),
  -acc: List<&1, Sse.Message>) ->
  {Laws.drain(fuel, seed_next_at(seed), acc) ==
    (clean_frontier_reader(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))), acc) :
    Sse.Reader & List<&1, Sse.Message>}:
  (loop_clean, drain_clean) = cleans
  clean_frontier_transport(fuel, seed_length(seed), seed_next_at(seed),
    Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)),
    seed_next_clean_frontier(steps, seed, limit, hu, within, clear, loop_clean, valid, halted), drain_clean, acc)

def clean_pause_copy(+len: U32, line: Sse.Line, clean: prefix_clean_pause(len, line)) ->
  prefix_clean_pause(len, line) & prefix_clean_pause(len, line):
  match line:
    case Sse.LMore{a, +pos, cr, st}:
      Boundary.duplicate_clean(U32.to_nat((len - pos : U32)), Bytes.peek(a, pos), pos, clean)
    case Sse.LWant{a, pos, cr, st}:
      Empty.absurd(prefix_clean_pause(len, Sse.LWant{a, pos, cr, st}) &
        prefix_clean_pause(len, Sse.LWant{a, pos, cr, st}), clean)
    case Sse.LGot{a, pos, cr, st, event}:
      Empty.absurd(prefix_clean_pause(len, Sse.LGot{a, pos, cr, st, event}) &
        prefix_clean_pause(len, Sse.LGot{a, pos, cr, st, event}), clean)

def seed_clean_actual_parts(+steps: Nat, +seed: ReaderSeed, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), within: MNat.le(steps, seed_loop_budget(seed)),
  clear: {Budget.view_cr(Drain.line_view(seed_length(seed),
    Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)))) == False{} : Bool},
  clean: prefix_clean_pause(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))),
  valid: Drain.line_valid(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), limit),
  reserve: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  normalized: {Sse.next(seed_reader(seed)) == seed_next_at(seed) : Sse.Reader & Sse.Next} &
    Drain.line_valid(seed_length(seed), reader_line(seed_reader(seed)), limit),
  -acc: List<&1, Sse.Message>) ->
  {Laws.feed_drain(seed_reader(seed), acc) ==
    (clean_frontier_reader(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))), acc) :
    Sse.Reader & List<&1, Sse.Message>}:
  (eq, original_valid) = normalized
  Equal.trans(Sse.Reader & List<&1, Sse.Message>, Laws.feed_drain(seed_reader(seed), acc),
    Laws.drain(1n+U32.to_nat(seed_length(seed)), seed_next_at(seed), acc),
    (clean_frontier_reader(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))), acc),
    Equal.trans(Sse.Reader & List<&1, Sse.Message>, Laws.feed_drain(seed_reader(seed), acc),
      Laws.drain(1n+U32.to_nat(seed_length(seed)), Sse.next(seed_reader(seed)), acc),
      Laws.drain(1n+U32.to_nat(seed_length(seed)), seed_next_at(seed), acc),
      seed_feed_drain_succ(seed, acc),
      Equal.cong(Sse.Reader & Sse.Next, Sse.Reader & List<&1, Sse.Message>,
        result => Laws.drain(1n+U32.to_nat(seed_length(seed)), result, acc),
        Sse.next(seed_reader(seed)), seed_next_at(seed), eq)),
    seed_clean_frontier_drain(steps, 1n+U32.to_nat(seed_length(seed)), seed, limit, hu, within, clear,
      clean_pause_copy(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), clean),
      valid, seed_loop_halts(seed, limit, hu, reserve, original_valid), acc))

def seed_clean_actual_drain(+steps: Nat, +seed: ReaderSeed, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), within: MNat.le(steps, seed_loop_budget(seed)),
  original_clear: {Budget.view_cr(Drain.line_view(seed_length(seed), reader_line(seed_reader(seed)))) == False{} : Bool},
  clear: {Budget.view_cr(Drain.line_view(seed_length(seed),
    Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)))) == False{} : Bool},
  clean: prefix_clean_pause(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))),
  original_valid: reader_valid(seed_reader(seed), limit),
  frontier_valid: Drain.line_valid(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), limit),
  reserve: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  -acc: List<&1, Sse.Message>) ->
  {Laws.feed_drain(seed_reader(seed), acc) ==
    (clean_frontier_reader(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))), acc) :
    Sse.Reader & List<&1, Sse.Message>}:
  seed_clean_actual_parts(steps, seed, limit, hu, within, clear, clean, frontier_valid, reserve,
    seed_clear_normalize(seed, limit, hu, original_clear, original_valid), acc)

def seed_clean_actual_feed(+steps: Nat, +seed: ReaderSeed, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), within: MNat.le(steps, seed_loop_budget(seed)),
  original_clear: {Budget.view_cr(Drain.line_view(seed_length(seed), reader_line(seed_reader(seed)))) == False{} : Bool},
  clear: {Budget.view_cr(Drain.line_view(seed_length(seed),
    Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)))) == False{} : Bool},
  clean: prefix_clean_pause(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))),
  original_valid: reader_valid(seed_reader(seed), limit),
  frontier_valid: Drain.line_valid(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed)), limit),
  reserve: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  +lb: U32, +chunk: Tree.Tree<U32>, -acc: List<&1, Sse.Message>) ->
  {feed_after(lb, chunk, Laws.feed_drain(seed_reader(seed), acc)) ==
    feed_after(lb, chunk,
      (clean_frontier_reader(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))), acc)) :
    Sse.Reader & List<&1, Sse.Message>}:
  Equal.cong(Sse.Reader & List<&1, Sse.Message>, Sse.Reader & List<&1, Sse.Message>, feed_after(lb, chunk),
    Laws.feed_drain(seed_reader(seed), acc),
    (clean_frontier_reader(seed_length(seed), Drain.advance(steps, reader_line(seed_reader(seed)), seed_length(seed))), acc),
    seed_clean_actual_drain(steps, seed, limit, hu, within, original_clear, clear, clean,
      original_valid, frontier_valid, reserve, acc))

def prefix_context(+lb: U32, +chunk: Tree.Tree<U32>, +tail: List<&2, String>,
  -left: Sse.Reader & List<&1, Sse.Message>, -right: Sse.Reader & List<&1, Sse.Message>) -> Type:
  {Laws.show(Laws.got(Laws.feed(tail, feed_after(lb, chunk, left)))) ==
    Laws.show(Laws.got(Laws.feed(tail, right))) : List<&2, String>}

def prefix_context_goal(+fuel: Nat, +lb: U32, +chunk: Tree.Tree<U32>, +tail: List<&2, String>,
  +left: ReaderSeed, +right: ReaderSeed, -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>) -> Type:
  prefix_context(lb, chunk, tail,
    Laws.drain(fuel, Sse.next(seed_reader(left)), acc),
    Laws.drain(fuel, Sse.next(seed_reader(right)), other_acc))

def prefix_context_seeded(+fuel: Nat, +future: String, +lb: U32, +chunk: Tree.Tree<U32>, +tail: List<&2, String>,
  +len: U32, +other: U32, -left: Sse.Reader, -right: Sse.Reader, +delta: Nat, +limit: Nat,
  +ends: {Nat.add(U32.to_nat(len), String.length(future)) == Nat.add(delta, U32.to_nat(other)) : Nat},
  ih: @a: ReaderSeed -> @b: ReaderSeed ->
    {Nat.add(U32.to_nat(seed_length(a)), String.length(future)) == Nat.add(delta, U32.to_nat(seed_length(b))) : Nat} ->
    prefix_reader_certificate(future, seed_length(a), seed_length(b), seed_reader(a), seed_reader(b), limit) ->
    event_halted(fuel, Sse.next(seed_reader(a))) -> event_halted(fuel, Sse.next(seed_reader(b))) ->
    @-xs: List<&1, Sse.Message> -> @-ys: List<&1, Sse.Message> ->
    {Laws.show(xs) == Laws.show(ys) : List<&2, String>} ->
    prefix_context_goal(fuel, lb, chunk, tail, a, b, xs, ys),
  inputs: prefix_seed_inputs(future, len, other, left, right, limit),
  left_halted: event_halted(fuel, Sse.next(left)), right_halted: event_halted(fuel, Sse.next(right)),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  prefix_context(lb, chunk, tail,
    Laws.drain(fuel, Sse.next(left), acc), Laws.drain(fuel, Sse.next(right), other_acc)):
  (+a, +b, la, lb_eq, +ea, +eb, certificate) = inputs
  %Equal.sym(Sse.Reader, left, seed_reader(a), ea) :
    prefix_context(lb, chunk, tail, Laws.drain(fuel, Sse.next(_), acc), Laws.drain(fuel, Sse.next(right), other_acc))
  %Equal.sym(Sse.Reader, right, seed_reader(b), eb) :
    prefix_context(lb, chunk, tail, Laws.drain(fuel, Sse.next(seed_reader(a)), acc), Laws.drain(fuel, Sse.next(_), other_acc))
  ih(a, b, prefix_seed_ends(future, len, other, delta, a, b, la, lb_eq, ends), certificate,
    (%ea : event_halted(fuel, Sse.next(_)); left_halted),
    (%eb : event_halted(fuel, Sse.next(_)); right_halted), acc, other_acc, same)

def prefix_context_got(+fuel: Nat, +future: String, +lb: U32, +chunk: Tree.Tree<U32>, +tail: List<&2, String>,
  +len: U32, +other: U32, a: Array<U32>, -b: Array<U32>, +s: U32, +t: U32, +cr: Bool, +other_cr: Bool,
  st: Sse.St, -next: Sse.St, left: Sse.Message, right: Sse.Message, +delta: Nat, +limit: Nat,
  ends: {Nat.add(U32.to_nat(len), String.length(future)) == Nat.add(delta, U32.to_nat(other)) : Nat},
  ih: @x: ReaderSeed -> @y: ReaderSeed ->
    {Nat.add(U32.to_nat(seed_length(x)), String.length(future)) == Nat.add(delta, U32.to_nat(seed_length(y))) : Nat} ->
    prefix_reader_certificate(future, seed_length(x), seed_length(y), seed_reader(x), seed_reader(y), limit) ->
    event_halted(fuel, Sse.next(seed_reader(x))) -> event_halted(fuel, Sse.next(seed_reader(y))) ->
    @-xs: List<&1, Sse.Message> -> @-ys: List<&1, Sse.Message> ->
    {Laws.show(xs) == Laws.show(ys) : List<&2, String>} ->
    prefix_context_goal(fuel, lb, chunk, tail, x, y, xs, ys),
  certificate: prefix_clear_certificate(future, len, other,
    Sse.LGot{a, s, cr, st, left}, Sse.LGot{b, t, other_cr, next, right}, limit),
  left_halted: event_halted(1n+fuel, (Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}, Sse.Got{left})),
  right_halted: event_halted(1n+fuel, (Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next}, Sse.Got{right})),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  prefix_context(lb, chunk, tail,
    Laws.drain(1n+fuel, (Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}, Sse.Got{left}), acc),
    Laws.drain(1n+fuel, (Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next}, Sse.Got{right}), other_acc)):
  prefix_got_seeded(
    prefix_context(lb, chunk, tail,
      Laws.drain(1n+fuel, (Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}, Sse.Got{left}), acc),
      Laws.drain(1n+fuel, (Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next}, Sse.Got{right}), other_acc)),
    future, len, other, a, b, s, t, cr, other_cr, st, next, left, right, limit, certificate, acc, other_acc, same,
    inputs => messages => prefix_context_seeded(fuel, future, lb, chunk, tail, len, other,
      Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}, Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next},
      delta, limit, ends, ih, inputs,
      event_halted_tail(fuel, Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}, left, left_halted),
      event_halted_tail(fuel, Sse.Reader{Bytes.Bytes{other, b}, t, t, other_cr, next}, right, right_halted),
      Con{left, acc}, Con{right, other_acc}, messages))

def common_state_mass(-left: Sse.St, -right: Sse.St, +a: Nat, +b: Nat, +limit: Nat,
  width: {a == b : Nat}, states: Budget.common_states(left, right, limit)) ->
  {Nat.add(Budget.state_size(left), a) == Nat.add(Budget.state_size(right), b) : Nat}:
  (+name, +old, +id, +retry, left_state, right_state) = states
  %Equal.sym(Nat, Budget.state_size(left), String.length(old),
    Budget.snapshot_size(name, old, id, retry, left, limit, left_state)) :
    {Nat.add(_, a) == Nat.add(Budget.state_size(right), b) : Nat}
  %Equal.sym(Nat, Budget.state_size(right), String.length(old),
    Budget.snapshot_size(name, old, id, retry, right, limit, right_state)) :
    {Nat.add(String.length(old), a) == Nat.add(_, b) : Nat}
  Equal.cong(Nat, Nat, size => Nat.add(String.length(old), size), a, b, width)

def reader_mass_equal(+len: U32, +other: U32, -a: Array<U32>, -b: Array<U32>,
  +s: U32, +t: U32, +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool,
  -st: Sse.St, -next: Sse.St, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +views: {reader_view(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}) ==
    reader_view(Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}) : Budget.view_type()},
  left_valid: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, limit),
  right_valid: reader_valid(Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, limit)) ->
  {Budget.line_mass(len, Sse.LMore{a, s, cr, st}) ==
    Budget.line_mass(other, Sse.LMore{b, t, other_cr, next}) : Nat}:
  ((+src, prefix, tail, +ea, buffer), left_state) = left_valid
  ((+dst, other_prefix, other_tail, +eb, other_buffer), right_state) = right_valid
  common_state_mass(st, next, U32.to_nat((len - s : U32)), U32.to_nat((other - t : U32)), limit,
    Budget.observed_widths(src, dst, len, other, s, t,
      (%ea : {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(_, s), s) ==
          Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(Tree.reify(U32, dst), t), t) : String};
       %eb : {Buffer.observed(U32.to_nat((len - s : U32)), Bytes.peek(a, s), s) ==
          Buffer.observed(U32.to_nat((other - t : U32)), Bytes.peek(_, t), t) : String};
       Equal.cong(Budget.view_type(), String, Budget.view_tail,
         reader_view(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}),
         reader_view(Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}), views))),
    Budget.common_states_valid(st, next, limit, hu,
      Equal.cong(Budget.view_type(), String & String & String & Maybe<&2, U32>, Budget.view_state,
        reader_view(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}),
        reader_view(Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}), views),
      left_state, right_state))

def reader_relation_reverse_parts(+len: U32, +other: U32, -a: Array<U32>, -b: Array<U32>,
  +s: U32, +t: U32, +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool,
  -st: Sse.St, -next: Sse.St, +limit: Nat, hu: MNat.le(limit, Lemmas.pow2(32n)),
  +views: {reader_view(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}) ==
    reader_view(Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}) : Budget.view_type()},
  reserve: Budget.line_reserved(len, Sse.LMore{a, s, cr, st}, limit),
  left_copies: reader_valid(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, limit) &
    reader_valid(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, limit),
  right_copies: reader_valid(Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, limit) &
    reader_valid(Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, limit)) ->
  reader_relation(other, len,
    Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next},
    Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, limit):
  (left_mass, left_keep) = left_copies
  (right_mass, right_keep) = right_copies
  ({==}, {==}, Equal.sym(Budget.view_type(),
      reader_view(Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}),
      reader_view(Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}), views),
    right_keep, left_keep,
    (%reader_mass_equal(len, other, a, b, s, t, seen, other_seen, cr, other_cr, st, next, limit, hu, views, left_mass, right_mass) :
      MNat.lt(Nat.add(Nat.add(_, 1n), 3n), limit); reserve))

def reader_relation_reverse(+len: U32, +other: U32, left: Sse.Reader, right: Sse.Reader, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), relation: reader_relation(len, other, left, right, limit)) ->
  reader_relation(other, len, right, left, limit):
  Sse.Reader{Bytes.Bytes{+la, a}, +s, +seen, +cr, st} = left
  Sse.Reader{Bytes.Bytes{+lb, b}, +t, +other_seen, +other_cr, next} = right
  (+ea, +eb, views, left_valid, right_valid, reserve) = relation
  %ea : reader_relation(other, _, Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next},
    Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}, limit)
  %eb : reader_relation(_, la, Sse.Reader{Bytes.Bytes{lb, b}, t, other_seen, other_cr, next},
    Sse.Reader{Bytes.Bytes{la, a}, s, seen, cr, st}, limit)
  reader_relation_reverse_parts(la, lb, a, b, s, t, seen, other_seen, cr, other_cr, st, next, limit, hu, views,
    (%Equal.sym(U32, la, len, ea) : Budget.line_reserved(_, Sse.LMore{a, s, cr, st}, limit); reserve),
    reader_valid_copy(la, a, s, seen, cr, st, limit, left_valid),
    reader_valid_copy(lb, b, t, other_seen, other_cr, next, limit, right_valid))

def drain_relation_reverse(+len: U32, +other: U32,
  left: Sse.Reader & List<&1, Sse.Message>, right: Sse.Reader & List<&1, Sse.Message>, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), relation: drain_relation(len, other, left, right, limit)) ->
  drain_relation(other, len, right, left, limit):
  (rd, acc) = left
  (other_rd, other_acc) = right
  (readers, messages) = relation
  (reader_relation_reverse(len, other, rd, other_rd, limit, hu, readers),
    Equal.sym(List<&2, String>, Laws.show(acc), Laws.show(other_acc), messages))

def prefix_context_next_transport(+fuel: Nat, +lb: U32, +chunk: Tree.Tree<U32>, +tail: List<&2, String>,
  -left: Sse.Reader & Sse.Next, -right: Sse.Reader & Sse.Next,
  -a: Sse.Reader & Sse.Next, -b: Sse.Reader & Sse.Next,
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  ea: {left == a : Sse.Reader & Sse.Next}, eb: {right == b : Sse.Reader & Sse.Next},
  proof: prefix_context(lb, chunk, tail, Laws.drain(fuel, a, acc), Laws.drain(fuel, b, other_acc))) ->
  prefix_context(lb, chunk, tail, Laws.drain(fuel, left, acc), Laws.drain(fuel, right, other_acc)):
  %Equal.sym(Sse.Reader & Sse.Next, left, a, ea) :
    prefix_context(lb, chunk, tail, Laws.drain(fuel, _, acc), Laws.drain(fuel, right, other_acc))
  %Equal.sym(Sse.Reader & Sse.Next, right, b, eb) :
    prefix_context(lb, chunk, tail, Laws.drain(fuel, a, acc), Laws.drain(fuel, _, other_acc))
  proof

def prefix_context_got_seen(+fuel: Nat, +future: String, +lb: U32, +chunk: Tree.Tree<U32>, +tail: List<&2, String>,
  +len: U32, +other: U32, a: Array<U32>, -b: Array<U32>, +s: U32, +t: U32,
  +seen: U32, +other_seen: U32, +cr: Bool, +other_cr: Bool,
  st: Sse.St, -next: Sse.St, left: Sse.Message, right: Sse.Message, +delta: Nat, +limit: Nat,
  ends: {Nat.add(U32.to_nat(len), String.length(future)) == Nat.add(delta, U32.to_nat(other)) : Nat},
  ih: @x: ReaderSeed -> @y: ReaderSeed ->
    {Nat.add(U32.to_nat(seed_length(x)), String.length(future)) == Nat.add(delta, U32.to_nat(seed_length(y))) : Nat} ->
    prefix_reader_certificate(future, seed_length(x), seed_length(y), seed_reader(x), seed_reader(y), limit) ->
    event_halted(fuel, Sse.next(seed_reader(x))) -> event_halted(fuel, Sse.next(seed_reader(y))) ->
    @-xs: List<&1, Sse.Message> -> @-ys: List<&1, Sse.Message> ->
    {Laws.show(xs) == Laws.show(ys) : List<&2, String>} ->
    prefix_context_goal(fuel, lb, chunk, tail, x, y, xs, ys),
  certificate: prefix_clear_certificate(future, len, other,
    Sse.LGot{a, s, cr, st, left}, Sse.LGot{b, t, other_cr, next, right}, limit),
  +left_seen: {seen == s : U32}, +right_seen: {other_seen == t : U32},
  left_halted: event_halted(1n+fuel, (Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, Sse.Got{left})),
  right_halted: event_halted(1n+fuel, (Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, Sse.Got{right})),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  prefix_context(lb, chunk, tail,
    Laws.drain(1n+fuel, (Sse.Reader{Bytes.Bytes{len, a}, s, seen, cr, st}, Sse.Got{left}), acc),
    Laws.drain(1n+fuel, (Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, Sse.Got{right}), other_acc)):
  %Equal.sym(U32, seen, s, left_seen) :
    prefix_context(lb, chunk, tail,
      Laws.drain(1n+fuel, (Sse.Reader{Bytes.Bytes{len, a}, s, _, cr, st}, Sse.Got{left}), acc),
      Laws.drain(1n+fuel, (Sse.Reader{Bytes.Bytes{other, b}, t, other_seen, other_cr, next}, Sse.Got{right}), other_acc))
  %Equal.sym(U32, other_seen, t, right_seen) :
    prefix_context(lb, chunk, tail,
      Laws.drain(1n+fuel, (Sse.Reader{Bytes.Bytes{len, a}, s, s, cr, st}, Sse.Got{left}), acc),
      Laws.drain(1n+fuel, (Sse.Reader{Bytes.Bytes{other, b}, t, _, other_cr, next}, Sse.Got{right}), other_acc))
  prefix_context_got(fuel, future, lb, chunk, tail, len, other, a, b, s, t, cr, other_cr, st, next,
    left, right, delta, limit, ends, ih, certificate,
    (%left_seen : event_halted(1n+fuel, (Sse.Reader{Bytes.Bytes{len, a}, s, _, cr, st}, Sse.Got{left})); left_halted),
    (%right_seen : event_halted(1n+fuel, (Sse.Reader{Bytes.Bytes{other, b}, t, _, other_cr, next}, Sse.Got{right})); right_halted),
    acc, other_acc, same)

def initial_state() -> Sse.St:
  Sse.St{"", Bytes.new(0), "", None{}}

def initial_state_valid(+limit: Nat, bound: MNat.lt(3n, limit)) ->
  Drain.state_valid(initial_state(), limit):
  ("", "", "", None{}, 0, Model.alloc(0), {==}, Unit{}, {==}, bound, Unit{})

def initial_buffer_valid(+limit: Nat, bound: MNat.lt(3n, limit)) ->
  Reader.valid_buffer("", "", 0, Model.alloc(0), 0, 0, limit):
  (Unit{}, bound, {==}, {==}, {==}, {==}, Unit{}, Unit{})

def initial_feed_certificate(+text: String, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +bound: MNat.lt(Nat.add(String.length(text), 4n), limit)) ->
  feed_certificate((0 + Local.count(text, 0) : U32), Model.mask(text), False{}, initial_state(),
    Sse.feed(Sse.reader(), Bytes.from_string(text)), limit):
  +small = MNat.lt_of_le_of_lt(Nat.add(String.length(text), 3n), Nat.add(String.length(text), 4n), limit,
    MNat.add_le_add_left(3n, 4n, String.length(text), {==}), bound)
  +empty_bound = MNat.lt_of_le_of_lt(3n, Nat.add(String.length(text), 4n), limit,
    MNat.le_trans(3n, 4n, Nat.add(String.length(text), 4n), {==}, MNat.le_add_left(4n, String.length(text))), bound)
  %Equal.sym(Bytes.Bytes, Bytes.from_string(text),
    Bytes.Bytes{Local.count(text, 0), Tree.reify(U32, Model.from_string(text))}, Packed.from_bridge(text)) :
    feed_certificate((0 + Local.count(text, 0) : U32), Model.mask(text), False{}, initial_state(),
      Sse.feed(Sse.reader(), _), limit)
  feed_observed_certificate("", "", "", Model.mask(text), 0, Model.alloc(0), 0, 0, False{}, initial_state(),
    Local.count(text, 0), Model.from_string(text), limit, hu,
    Equal.trans(Nat, U32.to_nat(Local.count(text, 0)), String.length(text), String.length(Model.mask(text)),
      Model.canonical_length(text, limit, small, hu),
      Equal.sym(Nat, String.length(Model.mask(text)), String.length(text), Model.mask_length(text))),
    {==},
    (%Equal.sym(Nat, Nat.add(Nat.add(String.length(Model.mask(text)), 1n), 3n), Nat.add(String.length(Model.mask(text)), 4n),
      MNat.add_assoc(String.length(Model.mask(text)), 1n, 3n)) :
      MNat.lt(_, limit);
     %Equal.sym(Nat, String.length(Model.mask(text)), String.length(text), Model.mask_length(text)) :
      MNat.lt(Nat.add(_, 4n), limit); bound),
    initial_state_valid(limit, empty_bound), Model.canonical_reads(text, "", limit, small, hu),
    initial_buffer_valid(limit, empty_bound))

def initial_seed(+text: String) -> ReaderSeed:
  ReaderSeed{(0 + Local.count(text, 0) : U32),
    Model.append(0, Model.alloc(0), Local.count(text, 0), Model.from_string(text)),
    0, 0, False{}, "", 0, Model.alloc(0), "", None{}}

def initial_seed_eq(+text: String) ->
  {Sse.feed(Sse.reader(), Bytes.from_string(text)) == seed_reader(initial_seed(text)) : Sse.Reader}:
  %Equal.sym(Bytes.Bytes, Bytes.from_string(text),
    Bytes.Bytes{Local.count(text, 0), Tree.reify(U32, Model.from_string(text))}, Packed.from_bridge(text)) :
    {Sse.feed(Sse.reader(), _) == seed_reader(initial_seed(text)) : Sse.Reader}
  Equal.cong(Bytes.Bytes, Sse.Reader, buffer => Sse.Reader{buffer, 0, 0, False{}, initial_state()},
    Bytes.append(Bytes.Bytes{0, Tree.reify(U32, Model.alloc(0))},
      Bytes.Bytes{Local.count(text, 0), Tree.reify(U32, Model.from_string(text))}),
    Bytes.Bytes{(0 + Local.count(text, 0) : U32),
      Tree.reify(U32, Model.append(0, Model.alloc(0), Local.count(text, 0), Model.from_string(text)))},
    Packed.append_bridge(0, Model.alloc(0), Local.count(text, 0), Model.from_string(text)))

def initial_seed_certificate(+text: String, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(Nat.add(String.length(text), 4n), limit)) ->
  feed_certificate(seed_length(initial_seed(text)), Model.mask(text), False{}, initial_state(),
    seed_reader(initial_seed(text)), limit):
  %initial_seed_eq(text) :
    feed_certificate(seed_length(initial_seed(text)), Model.mask(text), False{}, initial_state(), _, limit)
  initial_feed_certificate(text, limit, hu, bound)

def initial_seed_length_parts(+text: String, +limit: Nat,
  certificate: feed_certificate(seed_length(initial_seed(text)), Model.mask(text), False{}, initial_state(),
    seed_reader(initial_seed(text)), limit)) ->
  {U32.to_nat(seed_length(initial_seed(text))) == String.length(text) : Nat}:
  (length, width, views, valid, reserve) = certificate
  Equal.trans(Nat, U32.to_nat(seed_length(initial_seed(text))), String.length(Model.mask(text)), String.length(text),
    width, Model.mask_length(text))

def initial_seed_length(+text: String, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(Nat.add(String.length(text), 4n), limit)) ->
  {U32.to_nat(seed_length(initial_seed(text))) == String.length(text) : Nat}:
  initial_seed_length_parts(text, limit, initial_seed_certificate(text, limit, hu, bound))

def initial_seed_mass(+text: String, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(Nat.add(String.length(text), 4n), limit)) ->
  {Budget.line_mass(seed_length(initial_seed(text)), reader_line(seed_reader(initial_seed(text)))) == String.length(text) : Nat}:
  Equal.trans(Nat, U32.to_nat((seed_length(initial_seed(text)) - 0 : U32)),
    Nat.sub(U32.to_nat(seed_length(initial_seed(text))), 0n), String.length(text),
    Lemmas.u32_sub_nat(seed_length(initial_seed(text)), 0, MNat.zero_le(U32.to_nat(seed_length(initial_seed(text))))),
    Equal.trans(Nat, Nat.sub(U32.to_nat(seed_length(initial_seed(text))), 0n), U32.to_nat(seed_length(initial_seed(text))),
      String.length(text), MNat.sub_zero(U32.to_nat(seed_length(initial_seed(text)))),
      initial_seed_length(text, limit, hu, bound)))

def initial_prefix_bound(+a: String, +b: String, +limit: Nat,
  bound: MNat.lt(Nat.add(String.length(a ++ b), 4n), limit)) ->
  MNat.lt(Nat.add(String.length(a), 4n), limit):
  MNat.lt_of_le_of_lt(Nat.add(String.length(a), 4n), Nat.add(String.length(a ++ b), 4n), limit,
    MNat.add_le_add_right(String.length(a), String.length(a ++ b), 4n, Reader.prefix_length(a, b)), bound)

def initial_prefix_ends(+a: String, +b: String, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +bound: MNat.lt(Nat.add(String.length(a ++ b), 4n), limit)) ->
  {Nat.add(U32.to_nat(seed_length(initial_seed(a))), String.length(Model.mask(b))) ==
    Nat.add(0n, U32.to_nat(seed_length(initial_seed(a ++ b)))) : Nat}:
  %Equal.sym(Nat, U32.to_nat(seed_length(initial_seed(a))), String.length(a),
    initial_seed_length(a, limit, hu, initial_prefix_bound(a, b, limit, bound))) :
    {Nat.add(_, String.length(Model.mask(b))) == U32.to_nat(seed_length(initial_seed(a ++ b))) : Nat}
  %Equal.sym(Nat, String.length(Model.mask(b)), String.length(b), Model.mask_length(b)) :
    {Nat.add(String.length(a), _) == U32.to_nat(seed_length(initial_seed(a ++ b))) : Nat}
  Equal.trans(Nat, Nat.add(String.length(a), String.length(b)), String.length(a ++ b),
    U32.to_nat(seed_length(initial_seed(a ++ b))),
    Equal.sym(Nat, String.length(a ++ b), Nat.add(String.length(a), String.length(b)), Model.length_append(a, b)),
    Equal.sym(Nat, U32.to_nat(seed_length(initial_seed(a ++ b))), String.length(a ++ b),
      initial_seed_length(a ++ b, limit, hu, bound)))

def initial_prefix_reserved(+a: String, +b: String, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +bound: MNat.lt(Nat.add(String.length(a ++ b), 4n), limit)) ->
  prefix_future_reserved(Model.mask(b), seed_length(initial_seed(a)), reader_line(seed_reader(initial_seed(a))), limit):
  %Equal.sym(Nat, Budget.line_mass(seed_length(initial_seed(a)), reader_line(seed_reader(initial_seed(a)))), String.length(a),
    initial_seed_mass(a, limit, hu, initial_prefix_bound(a, b, limit, bound))) :
    MNat.lt(Nat.add(Nat.add(Nat.add(_, String.length(Model.mask(b))), 1n), 3n), limit)
  %Equal.sym(Nat, String.length(Model.mask(b)), String.length(b), Model.mask_length(b)) :
    MNat.lt(Nat.add(Nat.add(Nat.add(String.length(a), _), 1n), 3n), limit)
  %Equal.sym(Nat, Nat.add(Nat.add(Nat.add(String.length(a), String.length(b)), 1n), 3n),
    Nat.add(Nat.add(String.length(a), String.length(b)), 4n),
    MNat.add_assoc(Nat.add(String.length(a), String.length(b)), 1n, 3n)) : MNat.lt(_, limit)
  %Model.length_append(a, b) : MNat.lt(Nat.add(_, 4n), limit)
  bound

def initial_prefix_views(+a: String, +b: String,
  left: {reader_view(seed_reader(initial_seed(a))) == (0, Model.mask(a), False{}, Drain.state_view(initial_state()), None{}) : Budget.view_type()},
  right: {reader_view(seed_reader(initial_seed(a ++ b))) == (0, Model.mask(a ++ b), False{}, Drain.state_view(initial_state()), None{}) : Budget.view_type()}) ->
  {extend_view(Model.mask(b), reader_view(seed_reader(initial_seed(a)))) ==
    reader_view(seed_reader(initial_seed(a ++ b))) : Budget.view_type()}:
  Equal.trans(Budget.view_type(), extend_view(Model.mask(b), reader_view(seed_reader(initial_seed(a)))),
    (0, Model.mask(a) ++ Model.mask(b), False{}, Drain.state_view(initial_state()), None{}),
    reader_view(seed_reader(initial_seed(a ++ b))),
    Equal.cong(Budget.view_type(), Budget.view_type(), extend_view(Model.mask(b)),
      reader_view(seed_reader(initial_seed(a))), (0, Model.mask(a), False{}, Drain.state_view(initial_state()), None{}), left),
    Equal.trans(Budget.view_type(), (0, Model.mask(a) ++ Model.mask(b), False{}, Drain.state_view(initial_state()), None{}),
      (0, Model.mask(a ++ b), False{}, Drain.state_view(initial_state()), None{}),
      reader_view(seed_reader(initial_seed(a ++ b))),
      Equal.cong(String, Budget.view_type(), text => (0, text, False{}, Drain.state_view(initial_state()), None{}),
        Model.mask(a) ++ Model.mask(b), Model.mask(a ++ b),
        Equal.sym(String, Model.mask(a ++ b), Model.mask(a) ++ Model.mask(b), Packed.mask_append(a, b))),
      Equal.sym(Budget.view_type(), reader_view(seed_reader(initial_seed(a ++ b))),
        (0, Model.mask(a ++ b), False{}, Drain.state_view(initial_state()), None{}), right)))

def initial_prefix_parts(+a: String, +b: String, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), bound: MNat.lt(Nat.add(String.length(a ++ b), 4n), limit),
  left: feed_certificate(seed_length(initial_seed(a)), Model.mask(a), False{}, initial_state(), seed_reader(initial_seed(a)), limit),
  right: feed_certificate(seed_length(initial_seed(a ++ b)), Model.mask(a ++ b), False{}, initial_state(), seed_reader(initial_seed(a ++ b)), limit)) ->
  prefix_reader_certificate(Model.mask(b), seed_length(initial_seed(a)), seed_length(initial_seed(a ++ b)),
    seed_reader(initial_seed(a)), seed_reader(initial_seed(a ++ b)), limit):
  (left_length, left_width, +left_view, left_valid, left_reserve) = left
  (right_length, right_width, +right_view, right_valid, right_reserve) = right
  (Equal.cong(Budget.view_type(), Bool, Budget.view_cr, reader_view(seed_reader(initial_seed(a))),
      (0, Model.mask(a), False{}, Drain.state_view(initial_state()), None{}), left_view),
    Equal.cong(Budget.view_type(), Bool, Budget.view_cr, reader_view(seed_reader(initial_seed(a ++ b))),
      (0, Model.mask(a ++ b), False{}, Drain.state_view(initial_state()), None{}), right_view),
    initial_prefix_views(a, b, left_view, right_view), left_valid, right_valid,
    initial_prefix_reserved(a, b, limit, hu, bound), right_reserve)

def initial_prefix_certificate(+a: String, +b: String, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +bound: MNat.lt(Nat.add(String.length(a ++ b), 4n), limit)) ->
  prefix_reader_certificate(Model.mask(b), seed_length(initial_seed(a)), seed_length(initial_seed(a ++ b)),
    seed_reader(initial_seed(a)), seed_reader(initial_seed(a ++ b)), limit):
  initial_prefix_parts(a, b, limit, hu, bound,
    initial_seed_certificate(a, limit, hu, initial_prefix_bound(a, b, limit, bound)),
    initial_seed_certificate(a ++ b, limit, hu, bound))

def initial_prefix_runtime(+a: String, +b: String, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), +bound: MNat.lt(Nat.add(String.length(a ++ b), 4n), limit)) ->
  {Sse.next(seed_reader(initial_seed(a))) == seed_next_at(initial_seed(a)) : Sse.Reader & Sse.Next} &
    {Sse.next(seed_reader(initial_seed(a ++ b))) == seed_next_at(initial_seed(a ++ b)) : Sse.Reader & Sse.Next} &
    SeedPrefix<Model.mask(b), initial_seed(a), initial_seed(a ++ b), limit>:
  prefix_seed_seen(Model.mask(b), initial_seed(a), initial_seed(a ++ b), 0n, limit, hu,
    initial_prefix_ends(a, b, limit, hu, bound), initial_prefix_certificate(a, b, limit, hu, bound))

def normalized_relation_reverse(+len: U32, +other: U32, -left: Sse.Reader, -right: Sse.Reader, +limit: Nat,
  relation: normalized_reader_relation(len, other, left, right, limit)) ->
  normalized_reader_relation(other, len, right, left, limit):
  (la, lb, normal, states, left_valid, right_valid, left_reserve, right_reserve) = relation
  (lb, la, Equal.sym(Bool & String, normalized_pending(reader_view(left)), normalized_pending(reader_view(right)), normal),
    Equal.sym(String & String & String & Maybe<&2, U32>, Budget.view_state(reader_view(left)),
      Budget.view_state(reader_view(right)), states), right_valid, left_valid, right_reserve, left_reserve)

def length_offset(+len: U32, +other: U32, lower: MNat.le(U32.to_nat(other), U32.to_nat(len))) ->
  Offset.offset(Nat.sub(U32.to_nat(len), U32.to_nat(other)), len, other):
  Equal.sym(Nat, Nat.add(Nat.sub(U32.to_nat(len), U32.to_nat(other)), U32.to_nat(other)), U32.to_nat(len),
    MNat.sub_add_cancel(U32.to_nat(len), U32.to_nat(other), lower))

def normalized_seed_drain_order(+left: ReaderSeed, +right: ReaderSeed,
  order: Or(MNat.le(U32.to_nat(seed_length(right)), U32.to_nat(seed_length(left))),
    MNat.le(U32.to_nat(seed_length(left)), U32.to_nat(seed_length(right)))),
  +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)),
  relation: normalized_reader_relation(seed_length(left), seed_length(right), seed_reader(left), seed_reader(right), limit),
  acc: List<&1, Sse.Message>, other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(seed_length(left), seed_length(right),
    Laws.feed_drain(seed_reader(left), acc), Laws.feed_drain(seed_reader(right), other_acc), limit):
  match order:
    case Inl{lower}:
      normalized_readers_drain(seed_length(left), seed_length(right), seed_reader(left), seed_reader(right),
        Nat.sub(U32.to_nat(seed_length(left)), U32.to_nat(seed_length(right))), limit, hu,
        length_offset(seed_length(left), seed_length(right), lower), relation, acc, other_acc, same)
    case Inr{lower}:
      drain_relation_reverse(seed_length(right), seed_length(left),
        Laws.feed_drain(seed_reader(right), other_acc), Laws.feed_drain(seed_reader(left), acc), limit, hu,
        normalized_readers_drain(seed_length(right), seed_length(left), seed_reader(right), seed_reader(left),
          Nat.sub(U32.to_nat(seed_length(right)), U32.to_nat(seed_length(left))), limit, hu,
          length_offset(seed_length(right), seed_length(left), lower),
          normalized_relation_reverse(seed_length(left), seed_length(right), seed_reader(left), seed_reader(right), limit, relation),
          other_acc, acc, Equal.sym(List<&2, String>, Laws.show(acc), Laws.show(other_acc), same)))

def normalized_seed_drain(+left: ReaderSeed, +right: ReaderSeed, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  relation: normalized_reader_relation(seed_length(left), seed_length(right), seed_reader(left), seed_reader(right), limit),
  acc: List<&1, Sse.Message>, other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(seed_length(left), seed_length(right),
    Laws.feed_drain(seed_reader(left), acc), Laws.feed_drain(seed_reader(right), other_acc), limit):
  normalized_seed_drain_order(left, right, MNat.le_total(U32.to_nat(seed_length(right)), U32.to_nat(seed_length(left))),
    limit, hu, relation, acc, other_acc, same)

def accumulator_suffix(suffix: List<&1, Sse.Message>, result: Sse.Reader & List<&1, Sse.Message>) ->
  Sse.Reader & List<&1, Sse.Message>:
  (rd, acc) = result
  (rd, List.append(&1, Sse.Message, acc, suffix))

def drain_accumulator_suffix(fuel: Nat, result: Sse.Reader & Sse.Next,
  -acc: List<&1, Sse.Message>, -suffix: List<&1, Sse.Message>) ->
  {Laws.drain(fuel, result, List.append(&1, Sse.Message, acc, suffix)) ==
    accumulator_suffix(suffix, Laws.drain(fuel, result, acc)) : Sse.Reader & List<&1, Sse.Message>}:
  match fuel:
    case 0n:
      (rd, next) = result
      {==}
    case 1n+ +p:
      (rd, next) = result
      match next:
        case Sse.Want{}: {==}
        case Sse.Got{message}:
          drain_accumulator_suffix(p, Sse.next(rd), Con{message, acc}, suffix)

def feed_drain_accumulator_suffix(rd: Sse.Reader,
  -acc: List<&1, Sse.Message>, -suffix: List<&1, Sse.Message>) ->
  {Laws.feed_drain(rd, List.append(&1, Sse.Message, acc, suffix)) ==
    accumulator_suffix(suffix, Laws.feed_drain(rd, acc)) : Sse.Reader & List<&1, Sse.Message>}:
  Sse.Reader{Bytes.Bytes{+len, a}, pos, seen, cr, st} = rd
  drain_accumulator_suffix(Nat.add(U32.to_nat(len), 1n),
    Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}), acc, suffix)

def show_append(xs: List<&1, Sse.Message>, -ys: List<&1, Sse.Message>) ->
  {Laws.show(List.append(&1, Sse.Message, xs, ys)) ==
    List.append(&2, String, Laws.show(xs), Laws.show(ys)) : List<&2, String>}:
  match xs:
    case Nil{}: {==}
    case Con{Sse.Message{name, data, id}, rest}:
      Equal.cong(List<&2, String>, List<&2, String>,
        values => Con{name ++ "|" ++ Bytes.to_string(data) ++ "|" ++ id, values},
        Laws.show(List.append(&1, Sse.Message, rest, ys)),
        List.append(&2, String, Laws.show(rest), Laws.show(ys)), show_append(rest, ys))

def shown_append_equal(-xs: List<&2, String>, -ys: List<&2, String>,
  -a: List<&2, String>, -b: List<&2, String>,
  left: {xs == ys : List<&2, String>}, right: {a == b : List<&2, String>}) ->
  {List.append(&2, String, xs, a) == List.append(&2, String, ys, b) : List<&2, String>}:
  Equal.trans(List<&2, String>, List.append(&2, String, xs, a), List.append(&2, String, ys, a),
    List.append(&2, String, ys, b),
    Equal.cong(List<&2, String>, List<&2, String>, values => List.append(&2, String, values, a), xs, ys, left),
    Equal.cong(List<&2, String>, List<&2, String>, values => List.append(&2, String, ys, values), a, b, right))

def show_append_equal(xs: List<&1, Sse.Message>, ys: List<&1, Sse.Message>,
  -a: List<&1, Sse.Message>, -b: List<&1, Sse.Message>,
  left: {Laws.show(xs) == Laws.show(ys) : List<&2, String>},
  right: {Laws.show(a) == Laws.show(b) : List<&2, String>}) ->
  {Laws.show(List.append(&1, Sse.Message, xs, a)) ==
    Laws.show(List.append(&1, Sse.Message, ys, b)) : List<&2, String>}:
  Equal.trans(List<&2, String>, Laws.show(List.append(&1, Sse.Message, xs, a)),
    List.append(&2, String, Laws.show(xs), Laws.show(a)),
    Laws.show(List.append(&1, Sse.Message, ys, b)), show_append(xs, a),
    Equal.trans(List<&2, String>, List.append(&2, String, Laws.show(xs), Laws.show(a)),
      List.append(&2, String, Laws.show(ys), Laws.show(b)),
      Laws.show(List.append(&1, Sse.Message, ys, b)),
      shown_append_equal(Laws.show(xs), Laws.show(ys), Laws.show(a), Laws.show(b), left, right),
      Equal.sym(List<&2, String>, Laws.show(List.append(&1, Sse.Message, ys, b)),
        List.append(&2, String, Laws.show(ys), Laws.show(b)), show_append(ys, b))))

def drain_relation_suffix(+len: U32, +other: U32,
  left: Sse.Reader & List<&1, Sse.Message>, right: Sse.Reader & List<&1, Sse.Message>, +limit: Nat,
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  relation: drain_relation(len, other, left, right, limit),
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(len, other, accumulator_suffix(acc, left), accumulator_suffix(other_acc, right), limit):
  (rd, xs) = left
  (other_rd, ys) = right
  (readers, messages) = relation
  (readers, show_append_equal(xs, ys, acc, other_acc, messages, same))

def normalized_seed_drain_erased(+left: ReaderSeed, +right: ReaderSeed, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  relation: normalized_reader_relation(seed_length(left), seed_length(right), seed_reader(left), seed_reader(right), limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(seed_length(left), seed_length(right),
    Laws.feed_drain(seed_reader(left), acc), Laws.feed_drain(seed_reader(right), other_acc), limit):
  drain_relation_transport(seed_length(left), seed_length(right), limit,
    Laws.feed_drain(seed_reader(left), acc), Laws.feed_drain(seed_reader(right), other_acc),
    accumulator_suffix(acc, Laws.feed_drain(seed_reader(left), Nil{})),
    accumulator_suffix(other_acc, Laws.feed_drain(seed_reader(right), Nil{})),
    feed_drain_accumulator_suffix(seed_reader(left), Nil{}, acc),
    feed_drain_accumulator_suffix(seed_reader(right), Nil{}, other_acc),
    drain_relation_suffix(seed_length(left), seed_length(right),
      Laws.feed_drain(seed_reader(left), Nil{}), Laws.feed_drain(seed_reader(right), Nil{}), limit,
      acc, other_acc, normalized_seed_drain(left, right, limit, hu, relation, Nil{}, Nil{}, {==}), same))

def raw_normal_relation(+len: U32, +other: U32, -left: Sse.Reader, -right: Sse.Reader, +limit: Nat,
  la: {reader_length(left) == len : U32}, lb: {reader_length(right) == other : U32},
  +views: {reader_view(left) == reader_view(right) : Budget.view_type()},
  left_valid: reader_valid(left, limit), right_valid: reader_valid(right, limit),
  left_reserve: Budget.line_reserved(len, reader_line(left), limit),
  right_reserve: Budget.line_reserved(other, reader_line(right), limit)) ->
  normalized_reader_relation(len, other, left, right, limit):
  (la, lb, Equal.cong(Budget.view_type(), Bool & String, normalized_pending, reader_view(left), reader_view(right), views),
    Equal.cong(Budget.view_type(), String & String & String & Maybe<&2, U32>, Budget.view_state,
      reader_view(left), reader_view(right), views), left_valid, right_valid, left_reserve, right_reserve)

def prefix_fed_relation(+len: U32, +other: U32, +text: String, +future: String, +cr: Bool, -st: Sse.St,
  -left: Sse.Reader, -right: Sse.Reader, -fed: Sse.Reader, +limit: Nat,
  old_view: {reader_view(left) == (0, text, cr, Drain.state_view(st), None{}) : Budget.view_type()},
  views: {extend_view(future, reader_view(left)) == reader_view(right) : Budget.view_type()},
  right_length: {reader_length(right) == other : U32},
  right_valid: reader_valid(right, limit), right_reserve: Budget.line_reserved(other, reader_line(right), limit),
  certificate: feed_certificate(len, text ++ future, cr, st, fed, limit)) ->
  normalized_reader_relation(len, other, fed, right, limit):
  (length, width, fed_view, valid, reserve) = certificate
  raw_normal_relation(len, other, fed, right, limit, length, right_length,
    Equal.trans(Budget.view_type(), reader_view(fed), (0, text ++ future, cr, Drain.state_view(st), None{}),
      reader_view(right), fed_view,
      Equal.trans(Budget.view_type(), (0, text ++ future, cr, Drain.state_view(st), None{}),
        extend_view(future, reader_view(left)), reader_view(right),
        Equal.sym(Budget.view_type(), extend_view(future, reader_view(left)),
          (0, text ++ future, cr, Drain.state_view(st), None{}),
          Equal.cong(Budget.view_type(), Budget.view_type(), extend_view(future), reader_view(left),
            (0, text, cr, Drain.state_view(st), None{}), old_view)), views)),
    valid, right_valid, reserve, right_reserve)

def prefix_feed_readers(+prefix: String, +tail: String, +future: String,
  +len: U32, +other: U32, +src: Tree.Tree<U32>, +pos: U32, +seen: U32, +cr: Bool, -st: Sse.St,
  -right: Sse.Reader, +lb: U32, +chunk: Tree.Tree<U32>, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), eb: {U32.to_nat(lb) == String.length(future) : Nat},
  views: {extend_view(future, reader_view(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st})) ==
    reader_view(right) : Budget.view_type()},
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), String.length((prefix ++ tail) ++ future)), 1n), 3n), limit),
  right_length: {reader_length(right) == other : U32},
  right_reserve: Budget.line_reserved(other, reader_line(right), limit), right_valid: reader_valid(right, limit),
  state: Drain.state_valid(st, limit), reads: Model.Reads(future, chunk, 0),
  buffers: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit) &
    Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit)) ->
  normalized_reader_relation((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), other,
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, chunk)}), right, limit):
  (observe, feed_valid) = buffers
  prefix_fed_relation((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), other, prefix ++ tail, future, cr, st,
    Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}, right,
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, chunk)}), limit,
    Equal.cong(String, Budget.view_type(), text => (0, text, cr, Drain.state_view(st), None{}),
      Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, src), pos), pos), prefix ++ tail,
      valid_buffer_observed(prefix, tail, len, src, pos, seen, limit, observe)),
    views, right_length, right_valid, right_reserve,
    feed_observed_certificate(prefix, tail, prefix ++ tail, future, len, src, pos, seen, cr, st, lb, chunk, limit,
      hu, eb, {==}, reserve, state, reads, feed_valid))

def normalized_seed_inputs(+len: U32, +other: U32, -left: Sse.Reader, -right: Sse.Reader, +limit: Nat) -> Type:
  &a: ReaderSeed -> &b: ReaderSeed ->
    {len == seed_length(a) : U32} & {other == seed_length(b) : U32} &
    {left == seed_reader(a) : Sse.Reader} & {right == seed_reader(b) : Sse.Reader} &
    normalized_reader_relation(seed_length(a), seed_length(b), seed_reader(a), seed_reader(b), limit)

def normalized_inputs_parts(+len: U32, +other: U32, -left: Sse.Reader, -right: Sse.Reader, +limit: Nat,
  normal: {normalized_pending(reader_view(left)) == normalized_pending(reader_view(right)) : Bool & String},
  states: {Budget.view_state(reader_view(left)) == Budget.view_state(reader_view(right)) : String & String & String & Maybe<&2, U32>},
  left_inputs: seed_inputs(len, left, limit), right_inputs: seed_inputs(other, right, limit)) ->
  normalized_seed_inputs(len, other, left, right, limit):
  (+a, +la, +ea, left_valid, left_reserve) = left_inputs
  (+b, +lb, +eb, right_valid, right_reserve) = right_inputs
  (a, b, la, lb, ea, eb, seed_reader_length(a), seed_reader_length(b),
    (%ea : {normalized_pending(reader_view(_)) == normalized_pending(reader_view(seed_reader(b))) : Bool & String};
     %eb : {normalized_pending(reader_view(left)) == normalized_pending(reader_view(_)) : Bool & String}; normal),
    (%ea : {Budget.view_state(reader_view(_)) == Budget.view_state(reader_view(seed_reader(b))) : String & String & String & Maybe<&2, U32>};
     %eb : {Budget.view_state(reader_view(left)) == Budget.view_state(reader_view(_)) : String & String & String & Maybe<&2, U32>}; states),
    left_valid, right_valid, left_reserve, right_reserve)

def normalized_inputs(+len: U32, +other: U32, left: Sse.Reader, right: Sse.Reader, +limit: Nat,
  relation: normalized_reader_relation(len, other, left, right, limit)) ->
  normalized_seed_inputs(len, other, left, right, limit):
  (la, lb, normal, states, left_valid, right_valid, left_reserve, right_reserve) = relation
  normalized_inputs_parts(len, other, left, right, limit, normal, states,
    reader_seed_any(len, left, limit, la, left_reserve, left_valid),
    reader_seed_any(other, right, limit, lb, right_reserve, right_valid))

def normalized_drain_inputs(+len: U32, +other: U32, -left: Sse.Reader, -right: Sse.Reader, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), inputs: normalized_seed_inputs(len, other, left, right, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(len, other, Laws.feed_drain(left, acc), Laws.feed_drain(right, other_acc), limit):
  (+a, +b, la, lb, ea, eb, relation) = inputs
  %Equal.sym(U32, len, seed_length(a), la) :
    drain_relation(_, other, Laws.feed_drain(left, acc), Laws.feed_drain(right, other_acc), limit)
  %Equal.sym(U32, other, seed_length(b), lb) :
    drain_relation(seed_length(a), _, Laws.feed_drain(left, acc), Laws.feed_drain(right, other_acc), limit)
  %Equal.sym(Sse.Reader, left, seed_reader(a), ea) :
    drain_relation(seed_length(a), seed_length(b), Laws.feed_drain(_, acc), Laws.feed_drain(right, other_acc), limit)
  %Equal.sym(Sse.Reader, right, seed_reader(b), eb) :
    drain_relation(seed_length(a), seed_length(b), Laws.feed_drain(seed_reader(a), acc), Laws.feed_drain(_, other_acc), limit)
  normalized_seed_drain_erased(a, b, limit, hu, relation, acc, other_acc, same)

def normalized_drain_any(+len: U32, +other: U32, left: Sse.Reader, right: Sse.Reader, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), relation: normalized_reader_relation(len, other, left, right, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation(len, other, Laws.feed_drain(left, acc), Laws.feed_drain(right, other_acc), limit):
  normalized_drain_inputs(len, other, left, right, limit, hu,
    normalized_inputs(len, other, left, right, limit, relation), acc, other_acc, same)

def future_reserve_width(+size: Nat, +width: Nat, +text: String, +future: String, +limit: Nat,
  width_eq: {width == String.length(text) : Nat},
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Nat.add(size, width), String.length(future)), 1n), 3n), limit)) ->
  MNat.lt(Nat.add(Nat.add(Nat.add(size, String.length(text ++ future)), 1n), 3n), limit):
  %Equal.sym(Nat, String.length(text ++ future), Nat.add(String.length(text), String.length(future)),
    Model.length_append(text, future)) :
    MNat.lt(Nat.add(Nat.add(Nat.add(size, _), 1n), 3n), limit)
  %width_eq :
    MNat.lt(Nat.add(Nat.add(Nat.add(size, Nat.add(_, String.length(future))), 1n), 3n), limit)
  %MNat.add_assoc(size, width, String.length(future)) :
    MNat.lt(Nat.add(Nat.add(_, 1n), 3n), limit)
  reserve

def future_reserve_state_parts(+name: String, +old: String, +id: String, +retry: Maybe<&2, U32>,
  -st: Sse.St, +width: Nat, +text: String, +future: String, +limit: Nat,
  width_eq: {width == String.length(text) : Nat},
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Nat.add(Budget.state_size(st), width), String.length(future)), 1n), 3n), limit),
  states: Field.state_snapshot(name, old, id, retry, st, limit) & Field.state_snapshot(name, old, id, retry, st, limit)) ->
  MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), String.length(text ++ future)), 1n), 3n), limit) &
    Drain.state_valid(st, limit):
  (observe, keep) = states
  +size = Budget.snapshot_size(name, old, id, retry, st, limit, observe)
  ((%Equal.sym(Nat, Budget.state_size(st), String.length(old), size) :
      MNat.lt(Nat.add(Nat.add(Nat.add(_, String.length(text ++ future)), 1n), 3n), limit);
    future_reserve_width(String.length(old), width, text, future, limit, width_eq,
      (%size : MNat.lt(Nat.add(Nat.add(Nat.add(Nat.add(_, width), String.length(future)), 1n), 3n), limit); reserve))),
    name, old, id, retry, keep)

def future_reserve_state(-st: Sse.St, +width: Nat, +text: String, +future: String, +limit: Nat,
  width_eq: {width == String.length(text) : Nat},
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Nat.add(Budget.state_size(st), width), String.length(future)), 1n), 3n), limit),
  state: Drain.state_valid(st, limit)) ->
  MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), String.length(text ++ future)), 1n), 3n), limit) &
    Drain.state_valid(st, limit):
  (+name, +old, +id, +retry, snapshot) = state
  future_reserve_state_parts(name, old, id, retry, st, width, text, future, limit, width_eq, reserve,
    Budget.snapshot_copy(old, name, id, retry, st, limit, snapshot))

def prefix_feed_drain_bound(+prefix: String, +tail: String, +future: String,
  +len: U32, +other: U32, +src: Tree.Tree<U32>, +pos: U32, +seen: U32, +cr: Bool, st: Sse.St,
  right: Sse.Reader, +lb: U32, +chunk: Tree.Tree<U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), eb: {U32.to_nat(lb) == String.length(future) : Nat},
  views: {extend_view(future, reader_view(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st})) ==
    reader_view(right) : Budget.view_type()},
  bound: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.state_size(st), String.length((prefix ++ tail) ++ future)), 1n), 3n), limit) &
    Drain.state_valid(st, limit),
  right_length: {reader_length(right) == other : U32},
  right_reserve: Budget.line_reserved(other, reader_line(right), limit), right_valid: reader_valid(right, limit),
  reads: Model.Reads(future, chunk, 0),
  buffers: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit) &
    Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), other,
    Laws.feed_drain(Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st},
      Bytes.Bytes{lb, Tree.reify(U32, chunk)}), acc), Laws.feed_drain(right, other_acc), limit):
  (reserve, state) = bound
  normalized_drain_any((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), other,
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}, Bytes.Bytes{lb, Tree.reify(U32, chunk)}),
    right, limit, hu,
    prefix_feed_readers(prefix, tail, future, len, other, src, pos, seen, cr, st, right, lb, chunk, limit, hu, eb, views,
      reserve, right_length, right_reserve, right_valid, state, reads, buffers),
    acc, other_acc, same)

def prefix_feed_drain(+prefix: String, +tail: String, +future: String,
  +len: U32, +other: U32, +src: Tree.Tree<U32>, +pos: U32, +seen: U32, +cr: Bool, st: Sse.St,
  right: Sse.Reader, +lb: U32, +chunk: Tree.Tree<U32>, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), eb: {U32.to_nat(lb) == String.length(future) : Nat},
  views: {extend_view(future, reader_view(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st})) ==
    reader_view(right) : Budget.view_type()},
  reserve: prefix_future_reserved(future, len, Sse.LMore{Tree.reify(U32, src), pos, cr, st}, limit),
  right_length: {reader_length(right) == other : U32},
  right_reserve: Budget.line_reserved(other, reader_line(right), limit), right_valid: reader_valid(right, limit),
  state: Drain.state_valid(st, limit), reads: Model.Reads(future, chunk, 0),
  buffers: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit) &
    Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), other,
    Laws.feed_drain(Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st},
      Bytes.Bytes{lb, Tree.reify(U32, chunk)}), acc), Laws.feed_drain(right, other_acc), limit):
  (width_buffer, feed_buffers) = buffers
  prefix_feed_drain_bound(prefix, tail, future, len, other, src, pos, seen, cr, st, right, lb, chunk, limit,
    hu, eb, views,
    future_reserve_state(st, U32.to_nat((len - pos : U32)), prefix ++ tail, future, limit,
      Next.observed_width(prefix ++ tail, src, pos, len, valid_buffer_observed(prefix, tail, len, src, pos, seen, limit, width_buffer)),
      reserve, state), right_length, right_reserve, right_valid, reads,
    Boundary.duplicate_valid(prefix, tail, len, src, pos, seen, limit, feed_buffers), acc, other_acc, same)

def clean_buffer_valid_parts(+prefix: String, +tail: String, +len: U32, +src: Tree.Tree<U32>,
  +pos: U32, +seen: U32, +limit: Nat,
  clean: Scan.clean_prefix(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, src), pos), pos),
  buffers: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit) &
    Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit)) ->
  Reader.valid_buffer(prefix ++ tail, "", len, src, pos, len, limit):
  (observe, keep) = buffers
  clean_want_buffer(prefix, tail, len, src, pos, seen, limit,
    Next.observed_width(prefix ++ tail, src, pos, len, valid_buffer_observed(prefix, tail, len, src, pos, seen, limit, observe)),
    keep, clean)

def clean_buffer_valid(+prefix: String, +tail: String, +len: U32, +src: Tree.Tree<U32>,
  +pos: U32, +seen: U32, +limit: Nat,
  clean: Scan.clean_prefix(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, src), pos), pos),
  buffer: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit)) ->
  Reader.valid_buffer(prefix ++ tail, "", len, src, pos, len, limit):
  clean_buffer_valid_parts(prefix, tail, len, src, pos, seen, limit, clean,
    Boundary.duplicate_valid(prefix, tail, len, src, pos, seen, limit, buffer))

def clean_prefix_more_drain(+prefix: String, +tail: String, +future: String,
  +len: U32, +other: U32, +src: Tree.Tree<U32>, +pos: U32, +seen: U32, +cr: Bool, st: Sse.St,
  right: Sse.Reader, +lb: U32, +chunk: Tree.Tree<U32>, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)), eb: {U32.to_nat(lb) == String.length(future) : Nat},
  views: {extend_view(future, reader_view(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st})) ==
    reader_view(right) : Budget.view_type()},
  clean: Scan.clean_prefix(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, src), pos), pos),
  reserve: prefix_future_reserved(future, len, Sse.LMore{Tree.reify(U32, src), pos, cr, st}, limit),
  right_length: {reader_length(right) == other : U32},
  right_reserve: Budget.line_reserved(other, reader_line(right), limit), right_valid: reader_valid(right, limit),
  state: Drain.state_valid(st, limit), reads: Model.Reads(future, chunk, 0),
  buffer: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), other,
    Laws.feed_drain(Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, len, cr, st},
      Bytes.Bytes{lb, Tree.reify(U32, chunk)}), acc), Laws.feed_drain(right, other_acc), limit):
  prefix_feed_drain(prefix ++ tail, "", future, len, other, src, pos, len, cr, st, right, lb, chunk, limit,
    hu, eb, views, reserve, right_length, right_reserve, right_valid, state, reads,
    Boundary.duplicate_valid(prefix ++ tail, "", len, src, pos, len, limit,
      clean_buffer_valid(prefix, tail, len, src, pos, seen, limit, clean, buffer)), acc, other_acc, same)

def clean_prefix_commutes(+prefix: String, +tail: String, +future: String,
  +len: U32, +other: U32, +src: Tree.Tree<U32>, +pos: U32, +seen: U32,
  +name: String, +data_len: U32, +data: Tree.Tree<U32>, +id: String, +retry: Maybe<&2, U32>,
  right: Sse.Reader, +lb: U32, +chunk: Tree.Tree<U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), eb: {U32.to_nat(lb) == String.length(future) : Nat},
  views: {extend_view(future, reader_view(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, False{},
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}})) == reader_view(right) : Budget.view_type()},
  reserve: prefix_future_reserved(future, len,
    Sse.LMore{Tree.reify(U32, src), pos, False{}, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, limit),
  right_length: {reader_length(right) == other : U32},
  right_reserve: Budget.line_reserved(other, reader_line(right), limit), right_valid: reader_valid(right, limit),
  state: Drain.state_valid(Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit),
  reads: Model.Reads(future, chunk, 0),
  buffers: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit) &
    Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit),
  cleans: Scan.clean_prefix(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, src), pos), pos) &
    Scan.clean_prefix(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, src), pos), pos),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), other,
    feed_after(lb, chunk, Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, False{},
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, acc)), Laws.feed_drain(right, other_acc), limit):
  (drain_buffer, feed_buffer) = buffers
  (drain_clean, feed_clean) = cleans
  drain_relation_transport((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), other, limit,
    feed_after(lb, chunk, Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, False{},
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, acc)), Laws.feed_drain(right, other_acc),
    feed_after(lb, chunk, (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, len, False{},
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, acc)), Laws.feed_drain(right, other_acc),
    Equal.cong(Sse.Reader & List<&1, Sse.Message>, Sse.Reader & List<&1, Sse.Message>, feed_after(lb, chunk),
      Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, False{},
        Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, acc),
      (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, len, False{},
        Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, acc),
      clean_feed_drain_seen(prefix, tail, len, src, pos, seen,
        Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit, hu, drain_buffer, drain_clean, acc)),
    {==},
    clean_prefix_more_drain(prefix, tail, future, len, other, src, pos, seen, False{},
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, right, lb, chunk, limit, hu, eb,
      views, feed_clean, reserve, right_length, right_reserve, right_valid, state, reads, feed_buffer, acc, other_acc, same))

def pending_coordinates(view: Budget.view_type()) -> Bool & String:
  (tag, tail, cr, state, message) = view
  (cr, tail)

def pending_view_coordinates(+tag: U32, -state: String & String & String & Maybe<&2, U32>,
  -message: Maybe<&1, String & String & String>, normalized: Bool & String) ->
  {pending_coordinates(pending_view(tag, state, message, normalized)) == normalized : Bool & String} &
    {Budget.view_state(pending_view(tag, state, message, normalized)) == state : String & String & String & Maybe<&2, U32>}:
  (cr, text) = normalized
  ({==}, {==})

def appended_normal(+future: String, view: Budget.view_type()) -> Bool & String:
  (tag, tail, cr, state, message) = view
  pending_normal(cr, tail ++ future)

def continuation_coordinates(+future: String, view: Budget.view_type()) ->
  {pending_coordinates(continuation_view(future, view)) == appended_normal(future, view) : Bool & String} &
    {Budget.view_state(continuation_view(future, view)) == Budget.view_state(view) : String & String & String & Maybe<&2, U32>}:
  (tag, tail, cr, state, message) = view
  pending_view_coordinates(tag, state, message, pending_normal(cr, tail ++ future))

def continuation_feed_parts(+future: String, -left: Budget.view_type(), -right: Budget.view_type(),
  +views: {continuation_view(future, left) == continuation_view("", right) : Budget.view_type()},
  left_facts: {pending_coordinates(continuation_view(future, left)) == appended_normal(future, left) : Bool & String} &
    {Budget.view_state(continuation_view(future, left)) == Budget.view_state(left) : String & String & String & Maybe<&2, U32>},
  right_facts: {pending_coordinates(continuation_view("", right)) == appended_normal("", right) : Bool & String} &
    {Budget.view_state(continuation_view("", right)) == Budget.view_state(right) : String & String & String & Maybe<&2, U32>},
  empty: {appended_normal("", right) == normalized_pending(right) : Bool & String}) ->
  {appended_normal(future, left) == normalized_pending(right) : Bool & String} &
    {Budget.view_state(left) == Budget.view_state(right) : String & String & String & Maybe<&2, U32>}:
  (left_normal, left_state) = left_facts
  (right_normal, right_state) = right_facts
  (Equal.trans(Bool & String, appended_normal(future, left), pending_coordinates(continuation_view(future, left)),
      normalized_pending(right), Equal.sym(Bool & String, pending_coordinates(continuation_view(future, left)),
        appended_normal(future, left), left_normal),
      Equal.trans(Bool & String, pending_coordinates(continuation_view(future, left)),
        pending_coordinates(continuation_view("", right)), normalized_pending(right),
        Equal.cong(Budget.view_type(), Bool & String, pending_coordinates,
          continuation_view(future, left), continuation_view("", right), views),
        Equal.trans(Bool & String, pending_coordinates(continuation_view("", right)), appended_normal("", right),
          normalized_pending(right), right_normal, empty))),
    Equal.trans(String & String & String & Maybe<&2, U32>, Budget.view_state(left),
      Budget.view_state(continuation_view(future, left)), Budget.view_state(right),
      Equal.sym(String & String & String & Maybe<&2, U32>, Budget.view_state(continuation_view(future, left)),
        Budget.view_state(left), left_state),
      Equal.trans(String & String & String & Maybe<&2, U32>, Budget.view_state(continuation_view(future, left)),
        Budget.view_state(continuation_view("", right)), Budget.view_state(right),
        Equal.cong(Budget.view_type(), String & String & String & Maybe<&2, U32>, Budget.view_state,
          continuation_view(future, left), continuation_view("", right), views), right_state)))

def continuation_empty_coordinates(view: Budget.view_type()) ->
  ({pending_coordinates(continuation_view("", view)) == appended_normal("", view) : Bool & String} &
    {Budget.view_state(continuation_view("", view)) == Budget.view_state(view) : String & String & String & Maybe<&2, U32>}) &
    {appended_normal("", view) == normalized_pending(view) : Bool & String}:
  (+tag, +tail, +cr, state, message) = view
  (pending_view_coordinates(tag, state, message, pending_normal(cr, tail ++ "")),
    Equal.cong(String, Bool & String, pending_normal(cr), tail ++ "", tail, Model.append_nil(tail)))

def continuation_feed_finish(+future: String, -left: Budget.view_type(), -right: Budget.view_type(),
  views: {continuation_view(future, left) == continuation_view("", right) : Budget.view_type()},
  left_facts: {pending_coordinates(continuation_view(future, left)) == appended_normal(future, left) : Bool & String} &
    {Budget.view_state(continuation_view(future, left)) == Budget.view_state(left) : String & String & String & Maybe<&2, U32>},
  right_facts: ({pending_coordinates(continuation_view("", right)) == appended_normal("", right) : Bool & String} &
    {Budget.view_state(continuation_view("", right)) == Budget.view_state(right) : String & String & String & Maybe<&2, U32>}) &
    {appended_normal("", right) == normalized_pending(right) : Bool & String}) ->
  {appended_normal(future, left) == normalized_pending(right) : Bool & String} &
    {Budget.view_state(left) == Budget.view_state(right) : String & String & String & Maybe<&2, U32>}:
  (coordinates, empty) = right_facts
  continuation_feed_parts(future, left, right, views, left_facts, coordinates, empty)

def continuation_feed_views(+future: String, left: Budget.view_type(), right: Budget.view_type(),
  views: {continuation_view(future, left) == continuation_view("", right) : Budget.view_type()}) ->
  {appended_normal(future, left) == normalized_pending(right) : Bool & String} &
    {Budget.view_state(left) == Budget.view_state(right) : String & String & String & Maybe<&2, U32>}:
  continuation_feed_finish(future, left, right, views,
    continuation_coordinates(future, left), continuation_empty_coordinates(right))

def continuation_fed_relation(+len: U32, +other: U32, +text: String, +future: String, +cr: Bool, -st: Sse.St,
  -left: Sse.Reader, -right: Sse.Reader, -fed: Sse.Reader, +limit: Nat,
  +old_view: {reader_view(left) == (0, text, cr, Drain.state_view(st), None{}) : Budget.view_type()},
  right_length: {reader_length(right) == other : U32},
  right_valid: reader_valid(right, limit), right_reserve: Budget.line_reserved(other, reader_line(right), limit),
  facts: {appended_normal(future, reader_view(left)) == normalized_pending(reader_view(right)) : Bool & String} &
    {Budget.view_state(reader_view(left)) == Budget.view_state(reader_view(right)) : String & String & String & Maybe<&2, U32>},
  certificate: feed_certificate(len, text ++ future, cr, st, fed, limit)) ->
  normalized_reader_relation(len, other, fed, right, limit):
  (normal, states) = facts
  (length, width, +fed_view, valid, reserve) = certificate
  (length, right_length,
    Equal.trans(Bool & String, normalized_pending(reader_view(fed)), pending_normal(cr, text ++ future),
      normalized_pending(reader_view(right)),
      Equal.cong(Budget.view_type(), Bool & String, normalized_pending, reader_view(fed),
        (0, text ++ future, cr, Drain.state_view(st), None{}), fed_view),
      Equal.trans(Bool & String, pending_normal(cr, text ++ future), appended_normal(future, reader_view(left)),
        normalized_pending(reader_view(right)),
        Equal.sym(Bool & String, appended_normal(future, reader_view(left)), pending_normal(cr, text ++ future),
          Equal.cong(Budget.view_type(), Bool & String, appended_normal(future), reader_view(left),
            (0, text, cr, Drain.state_view(st), None{}), old_view)), normal)),
    Equal.trans(String & String & String & Maybe<&2, U32>, Budget.view_state(reader_view(fed)), Drain.state_view(st),
      Budget.view_state(reader_view(right)),
      Equal.cong(Budget.view_type(), String & String & String & Maybe<&2, U32>, Budget.view_state,
        reader_view(fed), (0, text ++ future, cr, Drain.state_view(st), None{}), fed_view),
      Equal.trans(String & String & String & Maybe<&2, U32>, Drain.state_view(st), Budget.view_state(reader_view(left)),
        Budget.view_state(reader_view(right)),
        Equal.sym(String & String & String & Maybe<&2, U32>, Budget.view_state(reader_view(left)), Drain.state_view(st),
          Equal.cong(Budget.view_type(), String & String & String & Maybe<&2, U32>, Budget.view_state,
            reader_view(left), (0, text, cr, Drain.state_view(st), None{}), old_view)), states)),
    valid, right_valid, reserve, right_reserve)

def continuation_feed_readers(+prefix: String, +tail: String, +future: String,
  +len: U32, +src: Tree.Tree<U32>, +pos: U32, +seen: U32, +cr: Bool,
  +name: String, +data_len: U32, +data: Tree.Tree<U32>, +id: String, +retry: Maybe<&2, U32>,
  +right: ReaderSeed, +lb: U32, +chunk: Tree.Tree<U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), eb: {U32.to_nat(lb) == String.length(future) : Nat},
  views: {continuation_view(future, reader_view(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}})) ==
    continuation_view("", reader_view(seed_reader(right))) : Budget.view_type()},
  reserve: prefix_future_reserved(future, len,
    Sse.LMore{Tree.reify(U32, src), pos, cr, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, limit),
  right_reserve: Budget.line_reserved(seed_length(right), reader_line(seed_reader(right)), limit),
  right_valid: reader_valid(seed_reader(right), limit),
  state: Drain.state_valid(Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit),
  reads: Model.Reads(future, chunk, 0),
  buffers: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit) &
    Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit) &
    Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit)) ->
  normalized_reader_relation((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), seed_length(right),
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr,
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, Bytes.Bytes{lb, Tree.reify(U32, chunk)}),
    seed_reader(right), limit):
  (width_buffer, observe, feed_valid) = buffers
  continuation_fed_relation((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), seed_length(right),
    prefix ++ tail, future, cr, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry},
    Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr,
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}},
    seed_reader(right),
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr,
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, Bytes.Bytes{lb, Tree.reify(U32, chunk)}), limit,
    Equal.cong(String, Budget.view_type(), text => (0, text, cr,
        Drain.state_view(Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}), None{}),
      Buffer.observed(U32.to_nat((len - pos : U32)), Bytes.peek(Tree.reify(U32, src), pos), pos), prefix ++ tail,
      valid_buffer_observed(prefix, tail, len, src, pos, seen, limit, observe)),
    seed_reader_length(right), right_valid, right_reserve,
    continuation_feed_views(future,
      reader_view(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr,
        Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}),
      reader_view(seed_reader(right)), views),
    feed_observed_certificate(prefix, tail, prefix ++ tail, future, len, src, pos, seen, cr,
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, lb, chunk, limit, hu, eb, {==},
      future_reserve_width(U32.to_nat(data_len), U32.to_nat((len - pos : U32)), prefix ++ tail, future, limit,
        Next.observed_width(prefix ++ tail, src, pos, len, valid_buffer_observed(prefix, tail, len, src, pos, seen, limit, width_buffer)),
        reserve), state, reads, feed_valid))

def continuation_feed_drain(+prefix: String, +tail: String, +future: String,
  +len: U32, +src: Tree.Tree<U32>, +pos: U32, +seen: U32, +cr: Bool,
  +name: String, +data_len: U32, +data: Tree.Tree<U32>, +id: String, +retry: Maybe<&2, U32>,
  +right: ReaderSeed, +lb: U32, +chunk: Tree.Tree<U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), eb: {U32.to_nat(lb) == String.length(future) : Nat},
  views: {continuation_view(future, reader_view(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}})) ==
    continuation_view("", reader_view(seed_reader(right))) : Budget.view_type()},
  reserve: prefix_future_reserved(future, len,
    Sse.LMore{Tree.reify(U32, src), pos, cr, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, limit),
  right_reserve: Budget.line_reserved(seed_length(right), reader_line(seed_reader(right)), limit),
  right_valid: reader_valid(seed_reader(right), limit),
  state: Drain.state_valid(Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit),
  reads: Model.Reads(future, chunk, 0),
  buffers: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit) &
    Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit) &
    Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), seed_length(right),
    Laws.feed_drain(Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr,
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, Bytes.Bytes{lb, Tree.reify(U32, chunk)}), acc),
    Laws.feed_drain(seed_reader(right), other_acc), limit):
  normalized_drain_any((Feed.input_length(U32.is_zero(pos), len, pos) + lb : U32), seed_length(right),
    Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr,
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, Bytes.Bytes{lb, Tree.reify(U32, chunk)}),
    seed_reader(right), limit, hu,
    continuation_feed_readers(prefix, tail, future, len, src, pos, seen, cr, name, data_len, data, id, retry,
      right, lb, chunk, limit, hu, eb, views, reserve, right_reserve, right_valid, state, reads, buffers),
    acc, other_acc, same)

def exhausted_prefix_commutes(+prefix: String, +tail: String, +future: String,
  +len: U32, +src: Tree.Tree<U32>, +cr: Bool,
  +name: String, +data_len: U32, +data: Tree.Tree<U32>, +id: String, +retry: Maybe<&2, U32>,
  +right: ReaderSeed, +lb: U32, +chunk: Tree.Tree<U32>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)), eb: {U32.to_nat(lb) == String.length(future) : Nat},
  views: {continuation_view(future, reader_view(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr,
    Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}})) ==
    continuation_view("", reader_view(seed_reader(right))) : Budget.view_type()},
  reserve: prefix_future_reserved(future, len,
    Sse.LMore{Tree.reify(U32, src), len, cr, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, limit),
  right_reserve: Budget.line_reserved(seed_length(right), reader_line(seed_reader(right)), limit),
  right_valid: reader_valid(seed_reader(right), limit),
  state: Drain.state_valid(Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, limit),
  reads: Model.Reads(future, chunk, 0),
  buffers: Reader.valid_buffer(prefix, tail, len, src, len, len, limit) &
    Reader.valid_buffer(prefix, tail, len, src, len, len, limit) &
    Reader.valid_buffer(prefix, tail, len, src, len, len, limit),
  -acc: List<&1, Sse.Message>, -other_acc: List<&1, Sse.Message>,
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  drain_relation((Feed.input_length(U32.is_zero(len), len, len) + lb : U32), seed_length(right),
    feed_after(lb, chunk, Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr,
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, acc)),
    Laws.feed_drain(seed_reader(right), other_acc), limit):
  drain_relation_transport((Feed.input_length(U32.is_zero(len), len, len) + lb : U32), seed_length(right), limit,
    feed_after(lb, chunk, Laws.feed_drain(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr,
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, acc)),
    Laws.feed_drain(seed_reader(right), other_acc),
    feed_after(lb, chunk, (Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, len, len, cr,
      Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}}, acc)),
    Laws.feed_drain(seed_reader(right), other_acc),
    exhausted_feed_commutes(src, len, cr, Sse.St{name, Bytes.Bytes{data_len, Tree.reify(U32, data)}, id, retry}, lb, chunk, acc),
    {==},
    continuation_feed_drain(prefix, tail, future, len, src, len, len, cr, name, data_len, data, id, retry,
      right, lb, chunk, limit, hu, eb, views, reserve, right_reserve, right_valid, state, reads, buffers, acc, other_acc, same))


def feed_after_accumulator_suffix(+lb: U32, +chunk: Tree.Tree<U32>,
  result: Sse.Reader & List<&1, Sse.Message>, -suffix: List<&1, Sse.Message>) ->
  {feed_after(lb, chunk, accumulator_suffix(suffix, result)) ==
    accumulator_suffix(suffix, feed_after(lb, chunk, result)) : Sse.Reader & List<&1, Sse.Message>}:
  (rd, acc) = result
  feed_drain_accumulator_suffix(Sse.feed(rd, Bytes.Bytes{lb, Tree.reify(U32, chunk)}), acc, suffix)


def feed_suffix_fed(+pieces: List<&2, String>, rd: Sse.Reader,
  -acc: List<&1, Sse.Message>, -suffix: List<&1, Sse.Message>,
  ih: @fuel: Nat -> @result: Sse.Reader & Sse.Next ->
    {Laws.feed(pieces, Laws.drain(fuel, result, List.append(&1, Sse.Message, acc, suffix))) ==
      accumulator_suffix(suffix, Laws.feed(pieces, Laws.drain(fuel, result, acc))) : Sse.Reader & List<&1, Sse.Message>}) ->
  {Laws.feed(pieces, Laws.feed_drain(rd, List.append(&1, Sse.Message, acc, suffix))) ==
    accumulator_suffix(suffix, Laws.feed(pieces, Laws.feed_drain(rd, acc))) : Sse.Reader & List<&1, Sse.Message>}:
  Sse.Reader{Bytes.Bytes{+len, a}, pos, seen, cr, st} = rd
  ih(Nat.add(U32.to_nat(len), 1n), Sse.next(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}))

def feed_suffix_head(+head: String, +tail: List<&2, String>, rd: Sse.Reader,
  -acc: List<&1, Sse.Message>, -suffix: List<&1, Sse.Message>,
  ih: @fed: Sse.Reader ->
    {Laws.feed(tail, Laws.feed_drain(fed, List.append(&1, Sse.Message, acc, suffix))) ==
      accumulator_suffix(suffix, Laws.feed(tail, Laws.feed_drain(fed, acc))) : Sse.Reader & List<&1, Sse.Message>}) ->
  {Laws.feed(Con{head, tail}, (rd, List.append(&1, Sse.Message, acc, suffix))) ==
    accumulator_suffix(suffix, Laws.feed(Con{head, tail}, (rd, acc))) : Sse.Reader & List<&1, Sse.Message>}:
  ih(Sse.feed(rd, Laws.b(head)))

def feed_drain_suffix(pieces: List<&2, String>, fuel: Nat, result: Sse.Reader & Sse.Next,
  -acc: List<&1, Sse.Message>, -suffix: List<&1, Sse.Message>) ->
  {Laws.feed(pieces, Laws.drain(fuel, result, List.append(&1, Sse.Message, acc, suffix))) ==
    accumulator_suffix(suffix, Laws.feed(pieces, Laws.drain(fuel, result, acc))) : Sse.Reader & List<&1, Sse.Message>}:
  match pieces:
    case Nil{}: drain_accumulator_suffix(fuel, result, acc, suffix)
    case Con{+head, +tail}:
      match fuel:
        case 0n:
          (rd, next) = result
          feed_suffix_head(head, tail, rd, acc, suffix,
            fed => feed_suffix_fed(tail, fed, acc, suffix,
              f => r => feed_drain_suffix(tail, f, r, acc, suffix)))
        case 1n+ +p:
          (rd, next) = result
          match next:
            case Sse.Want{}:
              feed_suffix_head(head, tail, rd, acc, suffix,
                fed => feed_suffix_fed(tail, fed, acc, suffix,
                  f => r => feed_drain_suffix(tail, f, r, acc, suffix)))
            case Sse.Got{message}:
              feed_drain_suffix(Con{head, tail}, p, Sse.next(rd), Con{message, acc}, suffix)

def feed_accumulator_suffix(pieces: List<&2, String>,
  result: Sse.Reader & List<&1, Sse.Message>, -suffix: List<&1, Sse.Message>) ->
  {Laws.feed(pieces, accumulator_suffix(suffix, result)) ==
    accumulator_suffix(suffix, Laws.feed(pieces, result)) : Sse.Reader & List<&1, Sse.Message>}:
  match pieces:
    case Nil{}: {==}
    case Con{+head, +tail}:
      (rd, acc) = result
      feed_suffix_head(head, tail, rd, acc, suffix,
        fed => feed_suffix_fed(tail, fed, acc, suffix,
          f => r => feed_drain_suffix(tail, f, r, acc, suffix)))

type MessageSeed is Data:
  MessageSeed{name: String, len: U32, src: Tree.Tree<U32>, id: String}

def seed_message(seed: MessageSeed) -> Sse.Message:
  MessageSeed{name, len, src, id} = seed
  Sse.Message{name, Bytes.Bytes{len, Tree.reify(U32, src)}, id}

def seed_messages(seeds: List<&2, MessageSeed>) -> List<&1, Sse.Message>:
  match seeds:
    case Nil{}: Nil{}
    case Con{head, tail}: Con{seed_message(head), seed_messages(tail)}


def message_seed_prepend(event: Sse.Message, +limit: Nat,
  +seeds: List<&2, MessageSeed>, -acc: List<&1, Sse.Message>,
  valid: Drain.message_valid(event, limit),
  eq: {acc == seed_messages(seeds) : List<&1, Sse.Message>}) ->
  &next: List<&2, MessageSeed> ->
    {Con{event, acc} == seed_messages(next) : List<&1, Sse.Message>}:
  Sse.Message{+name, data, +id} = event
  (text, +len, +src, head, length, bound, reads) = valid
  (Con{MessageSeed{name, len, src, id}, seeds},
    Equal.trans(List<&1, Sse.Message>, Con{Sse.Message{name, data, id}, acc},
      Con{Sse.Message{name, Bytes.Bytes{len, Tree.reify(U32, src)}, id}, acc},
      Con{seed_message(MessageSeed{name, len, src, id}), seed_messages(seeds)},
      Equal.cong(Bytes.Bytes, List<&1, Sse.Message>,
        bytes => Con{Sse.Message{name, bytes, id}, acc}, data, Bytes.Bytes{len, Tree.reify(U32, src)}, head),
      Equal.cong(List<&1, Sse.Message>, List<&1, Sse.Message>,
        messages => Con{seed_message(MessageSeed{name, len, src, id}), messages}, acc, seed_messages(seeds), eq)))

def show_reverse_go(xs: List<&1, Sse.Message>, -acc: List<&1, Sse.Message>) ->
  {Laws.show(List.reverse.go(&1, Sse.Message, xs, acc)) ==
    List.reverse.go(&2, String, Laws.show(xs), Laws.show(acc)) : List<&2, String>}:
  match xs:
    case Nil{}: {==}
    case Con{Sse.Message{name, data, id}, rest}:
      show_reverse_go(rest, Con{Sse.Message{name, data, id}, acc})

def seed_show_reverse_equal(+left: List<&2, MessageSeed>, +right: List<&2, MessageSeed>,
  same: {Laws.show(seed_messages(left)) == Laws.show(seed_messages(right)) : List<&2, String>}) ->
  {Laws.show(List.reverse(&1, Sse.Message, seed_messages(left))) ==
    Laws.show(List.reverse(&1, Sse.Message, seed_messages(right))) : List<&2, String>}:
  Equal.trans(List<&2, String>, Laws.show(List.reverse(&1, Sse.Message, seed_messages(left))),
    List.reverse(&2, String, Laws.show(seed_messages(left))),
    Laws.show(List.reverse(&1, Sse.Message, seed_messages(right))), show_reverse_go(seed_messages(left), Nil{}),
    Equal.trans(List<&2, String>, List.reverse(&2, String, Laws.show(seed_messages(left))),
      List.reverse(&2, String, Laws.show(seed_messages(right))),
      Laws.show(List.reverse(&1, Sse.Message, seed_messages(right))),
      Equal.cong(List<&2, String>, List<&2, String>, List.reverse(&2, String),
        Laws.show(seed_messages(left)), Laws.show(seed_messages(right)), same),
      Equal.sym(List<&2, String>, Laws.show(List.reverse(&1, Sse.Message, seed_messages(right))),
        List.reverse(&2, String, Laws.show(seed_messages(right))), show_reverse_go(seed_messages(right), Nil{}))))

def drained_messages(result: Sse.Reader & List<&1, Sse.Message>) -> List<&1, Sse.Message>:
  (rd, acc) = result
  acc

def history_valid(-acc: List<&1, Sse.Message>) -> Type:
  &seeds: List<&2, MessageSeed> -> {acc == seed_messages(seeds) : List<&1, Sse.Message>}

def history_step_valid(+len: U32, -result: Sse.Reader & Sse.Next, +limit: Nat) -> Type:
  {result_length(result) == len : U32} & Budget.canonical_seen(result) &
    Drain.line_valid(len, Budget.result_line(result), limit) &
    Budget.line_reserved(len, Budget.result_line(result), limit)

def history_after_next(+len: U32, -rd: Sse.Reader, +limit: Nat,
  facts: after_next(len, len, rd, rd, limit)) -> history_step_valid(len, Sse.next(rd), limit):
  (left_length, right_length, (((views, left_valid, right_valid), bound), canonical, other_canonical)) = facts
  (left_length, canonical, left_valid, bound)

def seed_history_certificate(+seed: ReaderSeed, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  valid: reader_valid(seed_reader(seed), limit)) ->
  history_step_valid(seed_length(seed), Sse.next(seed_reader(seed)), limit):
  history_after_next(seed_length(seed), seed_reader(seed), limit, seed_self(seed, limit, hu, reserve, valid))

def drain_history_goal(+fuel: Nat, +len: U32, -result: Sse.Reader & Sse.Next,
  +seeds: List<&2, MessageSeed>) -> Type:
  history_valid(drained_messages(Laws.drain(fuel, result, seed_messages(seeds))))

def history_acc_transport(+fuel: Nat, -result: Sse.Reader & Sse.Next,
  -acc: List<&1, Sse.Message>, -other: List<&1, Sse.Message>,
  eq: {acc == other : List<&1, Sse.Message>},
  proof: history_valid(drained_messages(Laws.drain(fuel, result, other)))) ->
  history_valid(drained_messages(Laws.drain(fuel, result, acc))):
  %Equal.sym(List<&1, Sse.Message>, acc, other, eq) :
    history_valid(drained_messages(Laws.drain(fuel, result, _)))
  proof

def history_next_from_seed(+fuel: Nat, +len: U32, -rd: Sse.Reader, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  ih: @n: U32 -> @result: Sse.Reader & Sse.Next -> history_step_valid(n, result, limit) ->
    @seeds: List<&2, MessageSeed> -> drain_history_goal(fuel, n, result, seeds),
  inputs: seed_inputs(len, rd, limit), +seeds: List<&2, MessageSeed>) ->
  drain_history_goal(fuel, len, Sse.next(rd), seeds):
  (+seed, +length, +eq, valid, reserve) = inputs
  %Equal.sym(Sse.Reader, rd, seed_reader(seed), eq) :
    drain_history_goal(fuel, len, Sse.next(_), seeds)
  ih(seed_length(seed), Sse.next(seed_reader(seed)),
    seed_history_certificate(seed, limit, hu, reserve, valid), seeds)

def got_reader_valid(+len: U32, -a: Array<U32>, +pos: U32, +seen: U32, +cr: Bool,
  -st: Sse.St, +limit: Nat, canonical: {seen == pos : U32},
  buffer: Drain.buffer_valid(len, a, pos, pos, limit), state: Drain.state_valid(st, limit)) ->
  reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, seen, cr, st}, limit):
  %Equal.sym(U32, seen, pos, canonical) :
    reader_valid(Sse.Reader{Bytes.Bytes{len, a}, pos, _, cr, st}, limit)
  (buffer, state)

def history_got_witness(+fuel: Nat, +len: U32, -rd: Sse.Reader, -event: Sse.Message, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  ih: @n: U32 -> @next: Sse.Reader & Sse.Next -> history_step_valid(n, next, limit) ->
    @seeds: List<&2, MessageSeed> -> drain_history_goal(fuel, n, next, seeds),
  inputs: seed_inputs(len, rd, limit), +seeds: List<&2, MessageSeed>,
  witness: history_valid(Con{event, seed_messages(seeds)})) ->
  history_valid(drained_messages(Laws.drain(fuel, Sse.next(rd), Con{event, seed_messages(seeds)}))):
  (+new_seeds, eq) = witness
  history_acc_transport(fuel, Sse.next(rd), Con{event, seed_messages(seeds)}, seed_messages(new_seeds), eq,
    history_next_from_seed(fuel, len, rd, limit, hu, ih, inputs, new_seeds))


def drain_history_succ(+fuel: Nat, +len: U32, result: Sse.Reader & Sse.Next, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  ih: @n: U32 -> @next: Sse.Reader & Sse.Next -> history_step_valid(n, next, limit) ->
    @seeds: List<&2, MessageSeed> -> drain_history_goal(fuel, n, next, seeds),
  facts: history_step_valid(len, result, limit), +seeds: List<&2, MessageSeed>) ->
  drain_history_goal(1n+fuel, len, result, seeds):
  (Sse.Reader{Bytes.Bytes{+la, a}, +pos, +seen, +cr, st}, next) = result
  match next:
    case Sse.Want{}:
      (seeds, {==})
    case Sse.Got{event}:
      (+length, canonical, (buffer, state, message), reserve) = facts
      history_got_witness(fuel, len, Sse.Reader{Bytes.Bytes{la, a}, pos, seen, cr, st}, event, limit, hu, ih,
        reader_seed_any(len, Sse.Reader{Bytes.Bytes{la, a}, pos, seen, cr, st}, limit, length,
          reserve,
          got_reader_valid(la, a, pos, seen, cr, st, limit, canonical,
            (%Equal.sym(U32, la, len, length) : Drain.buffer_valid(_, a, pos, pos, limit); buffer), state)),
        seeds, message_seed_prepend(event, limit, seeds, seed_messages(seeds), message, {==}))

def drain_history_zero(+len: U32, result: Sse.Reader & Sse.Next, +seeds: List<&2, MessageSeed>) ->
  drain_history_goal(0n, len, result, seeds):
  (rd, next) = result
  (seeds, {==})

def drain_history(fuel: Nat, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n))) ->
  @len: U32 -> @result: Sse.Reader & Sse.Next -> history_step_valid(len, result, limit) ->
    @seeds: List<&2, MessageSeed> -> drain_history_goal(fuel, len, result, seeds):
  match fuel:
    case 0n:
      len => result => facts => seeds => drain_history_zero(len, result, seeds)
    case 1n+ +p:
      len => result => facts => seeds =>
        drain_history_succ(p, len, result, limit, hu, drain_history(p, limit, hu), facts, seeds)

def seed_feed_drain_history(+seed: ReaderSeed, +seeds: List<&2, MessageSeed>, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  valid: reader_valid(seed_reader(seed), limit)) ->
  history_valid(drained_messages(Laws.feed_drain(seed_reader(seed), seed_messages(seeds)))):
  %Equal.sym(Sse.Reader & List<&1, Sse.Message>,
    Laws.feed_drain(seed_reader(seed), seed_messages(seeds)),
    Laws.drain(Nat.add(U32.to_nat(seed_length(seed)), 1n), Sse.next(seed_reader(seed)), seed_messages(seeds)),
    seed_feed_drain(seed, seed_messages(seeds))) : history_valid(drained_messages(_))
  drain_history(Nat.add(U32.to_nat(seed_length(seed)), 1n), limit, hu,
    seed_length(seed), Sse.next(seed_reader(seed)),
    seed_history_certificate(seed, limit, hu, reserve, valid), seeds)

def history_reverse_parts(-left: List<&1, Sse.Message>, -right: List<&1, Sse.Message>,
  +a: List<&2, MessageSeed>, +b: List<&2, MessageSeed>,
  +ea: {left == seed_messages(a) : List<&1, Sse.Message>},
  +eb: {right == seed_messages(b) : List<&1, Sse.Message>},
  same: {Laws.show(left) == Laws.show(right) : List<&2, String>}) ->
  {Laws.show(List.reverse(&1, Sse.Message, left)) ==
    Laws.show(List.reverse(&1, Sse.Message, right)) : List<&2, String>}:
  %Equal.sym(List<&1, Sse.Message>, left, seed_messages(a), ea) :
    {Laws.show(List.reverse(&1, Sse.Message, _)) ==
      Laws.show(List.reverse(&1, Sse.Message, right)) : List<&2, String>}
  %Equal.sym(List<&1, Sse.Message>, right, seed_messages(b), eb) :
    {Laws.show(List.reverse(&1, Sse.Message, seed_messages(a))) ==
      Laws.show(List.reverse(&1, Sse.Message, _)) : List<&2, String>}
  seed_show_reverse_equal(a, b,
    Equal.trans(List<&2, String>, Laws.show(seed_messages(a)), Laws.show(left), Laws.show(seed_messages(b)),
      Equal.sym(List<&2, String>, Laws.show(left), Laws.show(seed_messages(a)),
        Equal.cong(List<&1, Sse.Message>, List<&2, String>, Laws.show, left, seed_messages(a), ea)),
      Equal.trans(List<&2, String>, Laws.show(left), Laws.show(right), Laws.show(seed_messages(b)), same,
        Equal.cong(List<&1, Sse.Message>, List<&2, String>, Laws.show, right, seed_messages(b), eb))))

def history_reverse_right(-left: List<&1, Sse.Message>, -right: List<&1, Sse.Message>,
  +a: List<&2, MessageSeed>, ea: {left == seed_messages(a) : List<&1, Sse.Message>},
  right_history: history_valid(right), same: {Laws.show(left) == Laws.show(right) : List<&2, String>}) ->
  {Laws.show(List.reverse(&1, Sse.Message, left)) ==
    Laws.show(List.reverse(&1, Sse.Message, right)) : List<&2, String>}:
  (+b, eb) = right_history
  history_reverse_parts(left, right, a, b, ea, eb, same)

def history_reverse_equal(-left: List<&1, Sse.Message>, -right: List<&1, Sse.Message>,
  left_history: history_valid(left), right_history: history_valid(right),
  same: {Laws.show(left) == Laws.show(right) : List<&2, String>}) ->
  {Laws.show(List.reverse(&1, Sse.Message, left)) ==
    Laws.show(List.reverse(&1, Sse.Message, right)) : List<&2, String>}:
  (+a, ea) = left_history
  history_reverse_right(left, right, a, ea, right_history, same)

def drain_trace_equal(+len: U32, +other: U32,
  left: Sse.Reader & List<&1, Sse.Message>, right: Sse.Reader & List<&1, Sse.Message>, +limit: Nat,
  left_history: history_valid(drained_messages(left)), right_history: history_valid(drained_messages(right)),
  relation: drain_relation(len, other, left, right, limit)) ->
  {Laws.show(Laws.got(left)) == Laws.show(Laws.got(right)) : List<&2, String>}:
  (rd, acc) = left
  (other_rd, other_acc) = right
  (readers, same) = relation
  history_reverse_equal(acc, other_acc, left_history, right_history, same)

def seed_feed_drain_history_from(+seed: ReaderSeed, -acc: List<&1, Sse.Message>, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: Budget.line_reserved(seed_length(seed), reader_line(seed_reader(seed)), limit),
  valid: reader_valid(seed_reader(seed), limit), history: history_valid(acc)) ->
  history_valid(drained_messages(Laws.feed_drain(seed_reader(seed), acc))):
  (+seeds, eq) = history
  %Equal.sym(List<&1, Sse.Message>, acc, seed_messages(seeds), eq) :
    history_valid(drained_messages(Laws.feed_drain(seed_reader(seed), _)))
  seed_feed_drain_history(seed, seeds, limit, hu, reserve, valid)

def suffix_reader(result: Sse.Reader & List<&1, Sse.Message>, -suffix: List<&1, Sse.Message>) ->
  {drained_reader(accumulator_suffix(suffix, result)) == drained_reader(result) : Sse.Reader}:
  (rd, acc) = result
  {==}

def seed_feed_drain_reader_empty(+seed: ReaderSeed, -acc: List<&1, Sse.Message>) ->
  {drained_reader(Laws.feed_drain(seed_reader(seed), acc)) ==
    drained_reader(Laws.feed_drain(seed_reader(seed), Nil{})) : Sse.Reader}:
  Equal.trans(Sse.Reader,
    drained_reader(Laws.feed_drain(seed_reader(seed), acc)),
    drained_reader(accumulator_suffix(acc, Laws.feed_drain(seed_reader(seed), Nil{}))),
    drained_reader(Laws.feed_drain(seed_reader(seed), Nil{})),
    Equal.cong(Sse.Reader & List<&1, Sse.Message>, Sse.Reader, drained_reader,
      Laws.feed_drain(seed_reader(seed), acc), accumulator_suffix(acc, Laws.feed_drain(seed_reader(seed), Nil{})),
      feed_drain_accumulator_suffix(seed_reader(seed), Nil{}, acc)),
    suffix_reader(Laws.feed_drain(seed_reader(seed), Nil{}), acc))

def seed_feed_drain_future_reserve_erased(+seed: ReaderSeed, -acc: List<&1, Sse.Message>, +future: Nat, +limit: Nat,
  hu: MNat.le(limit, Lemmas.pow2(32n)),
  reserve: MNat.lt(Nat.add(Nat.add(Nat.add(Budget.line_mass(seed_length(seed), reader_line(seed_reader(seed))), future), 1n), 3n), limit),
  valid: reader_valid(seed_reader(seed), limit)) ->
  MNat.lt(Nat.add(Nat.add(Nat.add(
    Budget.line_mass(seed_length(seed), reader_line(drained_reader(Laws.feed_drain(seed_reader(seed), acc)))), future), 1n), 3n), limit):
  %Equal.sym(Sse.Reader, drained_reader(Laws.feed_drain(seed_reader(seed), acc)),
    drained_reader(Laws.feed_drain(seed_reader(seed), Nil{})), seed_feed_drain_reader_empty(seed, acc)) :
    MNat.lt(Nat.add(Nat.add(Nat.add(Budget.line_mass(seed_length(seed), reader_line(_)), future), 1n), 3n), limit)
  seed_feed_drain_future_reserve(seed, Nil{}, future, limit, hu, reserve, valid)
def normalized_seed_drain_trace_parts(+left: ReaderSeed, +right: ReaderSeed, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +la: {reader_length(seed_reader(left)) == seed_length(left) : U32},
  +lb: {reader_length(seed_reader(right)) == seed_length(right) : U32},
  +coordinates: {normalized_pending(reader_view(seed_reader(left))) ==
    normalized_pending(reader_view(seed_reader(right))) : Bool & String},
  +states: {Budget.view_state(reader_view(seed_reader(left))) ==
    Budget.view_state(reader_view(seed_reader(right))) : String & String & String & Maybe<&2, U32>},
  left_reserves: Budget.line_reserved(seed_length(left), reader_line(seed_reader(left)), limit) &
    Budget.line_reserved(seed_length(left), reader_line(seed_reader(left)), limit),
  right_reserves: Budget.line_reserved(seed_length(right), reader_line(seed_reader(right)), limit) &
    Budget.line_reserved(seed_length(right), reader_line(seed_reader(right)), limit),
  left_copies: reader_valid(seed_reader(left), limit) & reader_valid(seed_reader(left), limit),
  right_copies: reader_valid(seed_reader(right), limit) & reader_valid(seed_reader(right), limit),
  acc: List<&1, Sse.Message>, other_acc: List<&1, Sse.Message>,
  left_history: history_valid(acc), right_history: history_valid(other_acc),
  same: {Laws.show(acc) == Laws.show(other_acc) : List<&2, String>}) ->
  {Laws.show(Laws.got(Laws.feed_drain(seed_reader(left), acc))) ==
    Laws.show(Laws.got(Laws.feed_drain(seed_reader(right), other_acc))) : List<&2, String>}:
  (left_reserve, left_history_reserve) = left_reserves
  (right_reserve, right_history_reserve) = right_reserves
  (left_relation, left_history_valid) = left_copies
  (right_relation, right_history_valid) = right_copies
  drain_trace_equal(seed_length(left), seed_length(right),
    Laws.feed_drain(seed_reader(left), acc), Laws.feed_drain(seed_reader(right), other_acc), limit,
    seed_feed_drain_history_from(left, acc, limit, hu, left_history_reserve, left_history_valid, left_history),
    seed_feed_drain_history_from(right, other_acc, limit, hu, right_history_reserve, right_history_valid, right_history),
    normalized_seed_drain_erased(left, right, limit, hu,
      (la, lb, coordinates, states, left_relation, right_relation, left_reserve, right_reserve),
      acc, other_acc, same))

def normalized_seed_drain_trace(+left: ReaderSeed, +right: ReaderSeed, +limit: Nat,
  +hu: MNat.le(limit, Lemmas.pow2(32n)),
  relation: normalized_reader_relation(seed_length(left), seed_length(right), seed_reader(left), seed_reader(right), limit),
  +xs: List<&2, MessageSeed>, +ys: List<&2, MessageSeed>,
  same: {Laws.show(seed_messages(xs)) == Laws.show(seed_messages(ys)) : List<&2, String>}) ->
  {Laws.show(Laws.got(Laws.feed_drain(seed_reader(left), seed_messages(xs)))) ==
    Laws.show(Laws.got(Laws.feed_drain(seed_reader(right), seed_messages(ys)))) : List<&2, String>}:
  (la, lb, coordinates, states, left_valid, right_valid, left_reserve, right_reserve) = relation
  normalized_seed_drain_trace_parts(left, right, limit, hu, la, lb, coordinates, states,
    reserve_copies(Budget.line_mass(seed_length(left), reader_line(seed_reader(left))), limit, left_reserve),
    reserve_copies(Budget.line_mass(seed_length(right), reader_line(seed_reader(right))), limit, right_reserve),
    seed_valid_copy(left, limit, left_valid), seed_valid_copy(right, limit, right_valid),
    seed_messages(xs), seed_messages(ys), (xs, {==}), (ys, {==}), same)

