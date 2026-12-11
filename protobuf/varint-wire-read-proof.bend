import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ./protobuf.bend as P
import ./cursor-proof.bend as C
import ./varint-decode-proof.bend as V

def Reads(s: String, +start: C.PbWindow, +end: C.PbWindow) -> Type:
  match s:
    case SNil{}:
      {start == end : C.PbWindow}
    case SCon{Chr{+b}, tail}:
      &next: C.PbWindow -> {C.u8(start) == (next, Some{b}) : C.PbWindow & Maybe<&2, U32>} & Reads(tail, next, end)

def overflow(+i: U32, +last: U32, +max: U32, +b: U32) -> Bool:
  Bool.and(U32.is_eq(i, last), U32.is_gt(b, max))

def Wire(fuel: Nat, s: String, +i: U32, +last: U32, +max: U32) -> Type:
  match fuel s:
    case 0n _: Empty
    case 1n+p SNil{}: Empty
    case 1n+p SCon{Chr{+b}, SNil{}}:
      {overflow(i, last, max, b) == False{} : Bool} & {U32.is_lt(b, 128) == True{} : Bool}
    case 1n+p SCon{Chr{+b}, SCon{c, tail}}:
      {overflow(i, last, max, b) == False{} : Bool} & {U32.is_lt(b, 128) == False{} : Bool} & Wire(p, SCon{c, tail}, U32.add(i, 1), last, max)

def digits(s: String, +i: U32, w: P.Word64) -> P.Word64:
  match s:
    case SNil{}: w
    case SCon{Chr{b}, tail}:
      digits(tail, U32.add(i, 1), V.advance(w, i, b))

def run(+fuel: Nat, +i: U32, +last: U32, +max: U32, +w: P.Word64, +c: C.PbWindow) -> V.Read:
  V.go(fuel, C.classify(i, last, max, C.u8(c)), i, last, max, w)

def last_byte(+fuel: Nat, +i: U32, +last: U32, +max: U32, +w: P.Word64, +c: C.PbWindow, +end: C.PbWindow, +b: U32,
    h: Reads(SCon{Chr{b}, SNil{}}, c, end), flags: Wire(1n+fuel, SCon{Chr{b}, SNil{}}, i, last, max)) ->
    {run(1n+fuel, i, last, max, w, c) == V.VRead{end, V.advance(w, i, b)} : V.Read}:
  (+next, (read, pos)) = h
  (ok, done) = flags
  %Equal.sym(C.PbWindow & Maybe<&2, U32>, C.u8(c), (next, Some{b}), read) :
    {V.go(1n+fuel, C.classify(i, last, max, _), i, last, max, w) == V.VRead{end, V.advance(w, i, b)} : V.Read}
  %Equal.sym(Bool, overflow(i, last, max, b), False{}, ok) :
    {V.go(1n+fuel, (next, Some{P.VarintByte{_, U32.is_lt(b, 128), b}}), i, last, max, w) == V.VRead{end, V.advance(w, i, b)} : V.Read}
  %Equal.sym(Bool, U32.is_lt(b, 128), True{}, done) :
    {V.go(1n+fuel, (next, Some{P.VarintByte{False{}, _, b}}), i, last, max, w) == V.VRead{end, V.advance(w, i, b)} : V.Read}
  %pos : {V.VRead{next, V.advance(w, i, b)} == V.VRead{_, V.advance(w, i, b)} : V.Read}
  {==}

def more_byte(+fuel: Nat, +rest: String, +i: U32, +last: U32, +max: U32, +w: P.Word64, +c: C.PbWindow, +end: C.PbWindow, +b: U32,
    h: Reads(SCon{Chr{b}, rest}, c, end), ok: {overflow(i, last, max, b) == False{} : Bool}, more: {U32.is_lt(b, 128) == False{} : Bool},
    rec: @next: C.PbWindow -> Reads(rest, next, end) ->
      {run(fuel, U32.add(i, 1), last, max, V.advance(w, i, b), next) == V.VRead{end, digits(rest, U32.add(i, 1), V.advance(w, i, b))} : V.Read}) ->
    {run(1n+fuel, i, last, max, w, c) == V.VRead{end, digits(SCon{Chr{b}, rest}, i, w)} : V.Read}:
  (+next, (read, tail)) = h
  %Equal.sym(C.PbWindow & Maybe<&2, U32>, C.u8(c), (next, Some{b}), read) :
    {V.go(1n+fuel, C.classify(i, last, max, _), i, last, max, w) == V.VRead{end, digits(SCon{Chr{b}, rest}, i, w)} : V.Read}
  %Equal.sym(Bool, overflow(i, last, max, b), False{}, ok) :
    {V.go(1n+fuel, (next, Some{P.VarintByte{_, U32.is_lt(b, 128), b}}), i, last, max, w) == V.VRead{end, digits(SCon{Chr{b}, rest}, i, w)} : V.Read}
  %Equal.sym(Bool, U32.is_lt(b, 128), False{}, more) :
    {V.go(1n+fuel, (next, Some{P.VarintByte{False{}, _, b}}), i, last, max, w) == V.VRead{end, digits(SCon{Chr{b}, rest}, i, w)} : V.Read}
  rec(next, tail)

def exact(fuel: Nat, s: String, +i: U32, +last: U32, +max: U32, +w: P.Word64, +c: C.PbWindow, +end: C.PbWindow,
    reads: Reads(s, c, end), safe: Wire(fuel, s, i, last, max)) ->
    {run(fuel, i, last, max, w, c) == V.VRead{end, digits(s, i, w)} : V.Read}:
  match fuel s:
    case 0n _:
      Empty.absurd({run(0n, i, last, max, w, c) == V.VRead{end, digits(s, i, w)} : V.Read}, safe)
    case 1n+p SNil{}:
      Empty.absurd({run(1n+p, i, last, max, w, c) == V.VRead{end, w} : V.Read}, safe)
    case 1n+p SCon{Chr{b}, SNil{}}:
      last_byte(p, i, last, max, w, c, end, b, reads, safe)
    case 1n+ +p SCon{Chr{+b}, SCon{+ch, +tail}}:
      (ok, more, rest) = safe
      more_byte(p, SCon{ch, tail}, i, last, max, w, c, end, b, reads, ok, more,
        next => span => exact(p, SCon{ch, tail}, U32.add(i, 1), last, max, V.advance(w, i, b), next, end, span, rest))

def read(+fuel: Nat, +s: String, +last: U32, +max: U32, +start: C.PbWindow, +end: C.PbWindow,
    reads: Reads(s, start, end), safe: Wire(fuel, s, 0, last, max)) ->
    {P.varint.go(fuel, P.varint.read(0, last, max, C.cursor(start)), 0, last, max, P.Word64{0, 0}) ==
      Done{(C.cursor(end), digits(s, 0, P.Word64{0, 0}))} : Result<&2, &1, P.Error, B.Cursor & P.Word64>}:
  +out : V.Read = V.VRead{end, digits(s, 0, P.Word64{0, 0})}
  %Equal.sym(Result<&2, &1, P.Error, B.Cursor & P.Word64>,
    P.varint.go(fuel, P.varint.read(0, last, max, C.cursor(start)), 0, last, max, P.Word64{0, 0}),
    V.view(run(fuel, 0, last, max, P.Word64{0, 0}, start)), V.read(fuel, last, max, start)) :
    {_ == V.view(out) : Result<&2, &1, P.Error, B.Cursor & P.Word64>}
  Equal.cong(V.Read, Result<&2, &1, P.Error, B.Cursor & P.Word64>, V.view, run(fuel, 0, last, max, P.Word64{0, 0}, start), out,
    exact(fuel, s, 0, last, max, P.Word64{0, 0}, start, end, reads, safe))
