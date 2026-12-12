import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-decode-sequence-proof.bend as Seq
import ./huff-lookup-tape-proof.bend as Tape
import ./huff-reverse-geometry-proof.bend as Reverse
import ./huff-short-index-proof.bend as Short
import ./huff-window-growth-proof.bend as G
import ./huff-writer-sequence-proof.bend as Model
import ./huff-writer-step-frame-proof.bend as Frame
import ./invariant-proof.bend as I
import ./prefix-proof.bend as P
import ./readback-proof.bend as Read
import ./writer-proof.bend as W

type FormatField<-len: U32, -code: U32> is Data:
  Field{nonzero: N.lt(0n, U32.to_nat(len)), width: N.le(U32.to_nat(len), 32n), fit: N.lt(U32.to_nat(code), L.pow2(U32.to_nat(len)))}

def Format(es: List<&2, B.Encoding>) -> Data:
  match es:
    case Nil{}: Unit
    case Con{B.Encoding{sym, +len, +code}, tail}:
      +Sigma<FormatField<len, code>, _ => Format(tail)>

def wire_fits(msb: Bool, +n: U32, +v: U32, width: N.le(U32.to_nat(n), 32n), fit: N.lt(U32.to_nat(v), L.pow2(U32.to_nat(n)))) ->
    N.lt(U32.to_nat(Short.wire(msb, n, v)), L.pow2(U32.to_nat(n))):
  match msb:
    case True{}: fit
    case False{}: Reverse.reversed_fits(U32.to_nat(n), v, width)

def image_eq(s: W.State) -> {P.image(s) == Read.image(s) : A.Tree}:
  match s:
    case W.State{t, _, _}: {==}

def written(+msb: Bool, s: W.State, +n: U32, +v: U32, +limit: Nat, valid: W.valid(msb, s),
    room: N.lt(Nat.add(Nat.add(W.position(s), U32.to_nat(n)), 31n), limit), cap: N.le(limit, L.pow2(35n)), width: N.le(U32.to_nat(n), 32n),
    fit: N.lt(U32.to_nat(v), L.pow2(U32.to_nat(n)))) ->
    {G.field(msb, P.image(W.write(msb, s, n, v)), W.position(s), n) == v : U32}:
  match s:
    case W.State{+t, +d, +p}:
      +out = W.write(msb, W.State{t, d, p}, n, v)
      +got = G.field(msb, Read.image(out), p, n)
      +mod = Nat.mod(U32.to_nat(v), L.pow2(U32.to_nat(n)))
      %Equal.sym(A.Tree, P.image(out), Read.image(out), image_eq(out)) : {G.field(msb, _, p, n) == v : U32}
      L.u32_to_nat_inj(got, v, Equal.trans(Nat, U32.to_nat(got), mod, U32.to_nat(v),
        Read.write_field(msb, t, d, p, n, v, valid, I.room_limit(p, U32.to_nat(n), limit, room, cap), width),
        N.mod_eq_of_lt(U32.to_nat(v), L.pow2(U32.to_nat(n)), fit)))

def exact_end(+msb: Bool, +s: W.State, +n: U32, +v: U32, width: N.le(U32.to_nat(n), 32n)) ->
    {W.position(W.write(msb, s, n, v)) == Nat.add(W.position(s), U32.to_nat(n)) : Nat}:
  %Read.min_width(n, width) : {W.position(W.write(msb, s, n, v)) == Nat.add(W.position(s), U32.to_nat(_)) : Nat}
  W.write_position_nat(msb, s, n, v)

def next_valid(+msb: Bool, +s: W.State, +n: U32, +v: U32, width: N.le(U32.to_nat(n), 32n),
    room: N.lt(Nat.add(Nat.add(W.position(s), U32.to_nat(n)), 31n), L.pow2(35n)), valid: W.valid(msb, s)) -> W.valid(msb, W.write(msb, s, n, v)):
  I.write_preserves_state(msb, s, n, v,
    (%Equal.sym(U32, U32.min(n, 32), n, Read.min_width(n, width)) : N.lt(Nat.add(Nat.add(W.position(s), U32.to_nat(_)), 31n), L.pow2(35n)); room), valid)

def finish(+msb: Bool, +s: W.State, +es: List<&2, B.Encoding>) -> W.State:
  W.puts(Model.fields(msb, es), msb, s)

def tail_step(+msb: Bool, +s: W.State, +n: U32, +code: U32, +tail: List<&2, B.Encoding>, +limit: Nat, cap: N.le(limit, L.pow2(35n)), head: FormatField<n, code>,
    copies: W.valid(msb, s) & W.valid(msb, s),
    +room: N.lt(Nat.add(Nat.add(W.position(s), Nat.add(U32.to_nat(n), Seq.span(tail))), 31n), limit),
    go: @+current: W.State -> N.lt(Nat.add(Nat.add(W.position(current), Seq.span(tail)), 31n), limit) ->
      W.valid(msb, current) -> Frame.Framed(msb, current, finish(msb, current, tail))) ->
    Frame.Framed(msb, s, finish(msb, W.write(msb, s, n, Short.wire(msb, n, code)), tail)):
  Field{+nz, +width, fit} = head
  (old, active) = copies
  +v = Short.wire(msb, n, code)
  +p = W.position(s)
  +current = W.write(msb, s, n, v)
  +q = W.position(current)
  +end = exact_end(msb, s, n, v, width)
  +one = I.room_limit(p, U32.to_nat(n), limit, I.prefix_room_step(p, U32.to_nat(n), Seq.span(tail), limit, room), cap)
  Frame.compose(msb, s, current, finish(msb, current, tail),
    (%Equal.sym(Nat, q, Nat.add(p, U32.to_nat(n)), end) : N.le(p, _); N.le_add_right(p, U32.to_nat(n))),
    Frame.framed(msb, s, n, v, old, one, nz, width),
    go(current, I.prefix_room_next(p, q, U32.to_nat(n), Seq.span(tail), limit, end, room), next_valid(msb, s, n, v, width, one, active)))

def tail_frame(es: List<&2, B.Encoding>, +msb: Bool, +s: W.State, +limit: Nat, +cap: N.le(limit, L.pow2(35n)), valid: W.valid(msb, s), fmt: Format(es),
    room: N.lt(Nat.add(Nat.add(W.position(s), Seq.span(es)), 31n), limit)) -> Frame.Framed(msb, s, finish(msb, s, es)):
  match es:
    case Nil{}: p => n => prior => nz => width => {==}
    case Con{B.Encoding{+sym, +n, +code}, +tail}:
      (head, rest) = fmt
      tail_step(msb, s, n, code, tail, limit, cap, head, I.valid_copy(msb, s, valid), room,
        current => bound => next => tail_frame(tail, msb, current, limit, cap, next, rest, bound))

def wire_after(+msb: Bool, +s: W.State, +current: W.State, +out: W.State, +n: U32, +v: U32, +tail: List<&2, B.Encoding>,
    +width: N.le(U32.to_nat(n), 32n), nz: N.lt(0n, U32.to_nat(n)),
    +end: {W.position(current) == Nat.add(W.position(s), U32.to_nat(n)) : Nat},
    head: {G.field(msb, P.image(current), W.position(s), n) == v : U32}, frame: Frame.Framed(msb, current, out),
    rest: Tape.Wire(msb, P.image(out), W.position(current), tail)) ->
    {G.field(msb, P.image(out), W.position(s), n) == v : U32} & Tape.Wire(msb, P.image(out), Nat.add(W.position(s), U32.to_nat(n)), tail):
  +p = W.position(s)
  +q = W.position(current)
  +next = Nat.add(p, U32.to_nat(n))
  +from = G.field(msb, P.image(out), p, n)
  +to = G.field(msb, P.image(current), p, n)
  (Equal.trans(U32, from, to, v, frame(p, n, (%Equal.sym(Nat, q, next, end) : N.le(next, _); N.le_refl(next)), nz, width), head),
   (%end : Tape.Wire(msb, P.image(out), _, tail); rest))

def wire_next(+msb: Bool, +s: W.State, +current: W.State, +out: W.State, +n: U32, +v: U32, +tail: List<&2, B.Encoding>, +limit: Nat,
    width: N.le(U32.to_nat(n), 32n), nz: N.lt(0n, U32.to_nat(n)), end: {W.position(current) == Nat.add(W.position(s), U32.to_nat(n)) : Nat},
    head: {G.field(msb, P.image(current), W.position(s), n) == v : U32}, fmt: Format(tail), copies: W.valid(msb, current) & W.valid(msb, current),
    +room: N.lt(Nat.add(Nat.add(W.position(current), Seq.span(tail)), 31n), limit),
    go: W.valid(msb, current) -> Tape.Wire(msb, P.image(out), W.position(current), tail),
    frame: W.valid(msb, current) -> Format(tail) -> N.lt(Nat.add(Nat.add(W.position(current), Seq.span(tail)), 31n), limit) -> Frame.Framed(msb, current, out)) ->
    {G.field(msb, P.image(out), W.position(s), n) == v : U32} & Tape.Wire(msb, P.image(out), Nat.add(W.position(s), U32.to_nat(n)), tail):
  (a, b) = copies
  wire_after(msb, s, current, out, n, v, tail, width, nz, end, head, frame(a, fmt, room), go(b))

def wire_step(+msb: Bool, +s: W.State, +n: U32, +code: U32, +tail: List<&2, B.Encoding>, +limit: Nat, +cap: N.le(limit, L.pow2(35n)), head: FormatField<n, code>, format: Format(tail),
    copies: W.valid(msb, s) & W.valid(msb, s),
    +room: N.lt(Nat.add(Nat.add(W.position(s), Nat.add(U32.to_nat(n), Seq.span(tail))), 31n), limit),
    go: @+current: W.State -> N.lt(Nat.add(Nat.add(W.position(current), Seq.span(tail)), 31n), limit) -> W.valid(msb, current) ->
      Tape.Wire(msb, P.image(finish(msb, current, tail)), W.position(current), tail)) ->
    {G.field(msb, P.image(finish(msb, W.write(msb, s, n, Short.wire(msb, n, code)), tail)), W.position(s), n) == Short.wire(msb, n, code) : U32} &
      Tape.Wire(msb, P.image(finish(msb, W.write(msb, s, n, Short.wire(msb, n, code)), tail)), Nat.add(W.position(s), U32.to_nat(n)), tail):
  Field{nz, +width, fit} = head
  (old, active) = copies
  +v = Short.wire(msb, n, code)
  +p = W.position(s)
  +current = W.write(msb, s, n, v)
  +out = finish(msb, current, tail)
  +end = exact_end(msb, s, n, v, width)
  +one = I.prefix_room_step(p, U32.to_nat(n), Seq.span(tail), limit, room)
  +after = I.prefix_room_next(p, W.position(current), U32.to_nat(n), Seq.span(tail), limit, end, room)
  wire_next(msb, s, current, out, n, v, tail, limit, width, nz, end, written(msb, s, n, v, limit, old, one, cap, width, wire_fits(msb, n, code, width, fit)), format,
    I.valid_copy(msb, current, next_valid(msb, s, n, v, width, I.room_limit(p, U32.to_nat(n), limit, one, cap), active)), after,
    ready => go(current, after, ready), ready => fmt => bound => tail_frame(tail, msb, current, limit, cap, ready, fmt, bound))

def wire(es: List<&2, B.Encoding>, +msb: Bool, +s: W.State, +limit: Nat, +cap: N.le(limit, L.pow2(35n)), valid: W.valid(msb, s), +fmt: Format(es),
    room: N.lt(Nat.add(Nat.add(W.position(s), Seq.span(es)), 31n), limit)) ->
    Tape.Wire(msb, P.image(finish(msb, s, es)), W.position(s), es):
  match es:
    case Nil{}: Unit{}
    case Con{B.Encoding{+sym, +n, +code}, +tail}:
      (+head, +rest) = fmt
      wire_step(msb, s, n, code, tail, limit, cap, head, rest, I.valid_copy(msb, s, valid), room,
        current => bound => next => wire(tail, msb, current, limit, cap, next, rest, bound))
