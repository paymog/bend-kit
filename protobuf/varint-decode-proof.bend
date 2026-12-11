import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ./protobuf.bend as P
import ./cursor-proof.bend as C

type Read is Data:
  VRead{next: C.PbWindow, word: P.Word64}
  VFail{error: P.Error}

def view(r: Read) -> Result<&2, &1, P.Error, B.Cursor & P.Word64>:
  match r:
    case VRead{w, v}:
      Done{(C.cursor(w), v)}
    case VFail{e}:
      Fail{e}

def advance(+w: P.Word64, i: U32, b: U32) -> P.Word64:
  P.varint.add(i, U32.and(b, 127), w)

def go(fuel: Nat, r: C.PbWindow & Maybe<&2, P.VarintByte>, +i: U32, +last: U32, +max: U32, w: P.Word64) -> Read:
  match fuel:
    case 0n:
      VFail{P.Malformed{}}
    case 1n+p:
      (c, v) = r
      match v:
        case None{}:
          VFail{P.Incomplete{}}
        case Some{P.VarintByte{True{}, done, b}}:
          VFail{P.Malformed{}}
        case Some{P.VarintByte{False{}, True{}, b}}:
          VRead{c, advance(w, i, b)}
        case Some{P.VarintByte{False{}, False{}, b}}:
          +j = U32.add(i, 1)
          go(p, C.classify(j, last, max, C.u8(c)), j, last, max, advance(w, i, b))

def step(+fuel: Nat, r: C.PbWindow & Maybe<&2, P.VarintByte>, +i: U32, +last: U32, +max: U32, +w: P.Word64,
    tail: @c: C.PbWindow -> @a: P.Word64 ->
      {P.varint.go(fuel, C.lift(~P.VarintByte, C.classify(U32.add(i, 1), last, max, C.u8(c))), U32.add(i, 1), last, max, a) ==
        view(go(fuel, C.classify(U32.add(i, 1), last, max, C.u8(c)), U32.add(i, 1), last, max, a)) : Result<&2, &1, P.Error, B.Cursor & P.Word64>}) ->
    {P.varint.go(1n+fuel, C.lift(~P.VarintByte, r), i, last, max, w) == view(go(1n+fuel, r, i, last, max, w)) : Result<&2, &1, P.Error, B.Cursor & P.Word64>}:
  (c, m) = r
  match m:
    case None{}:
      {==}
    case Some{P.VarintByte{True{}, done, b}}:
      {==}
    case Some{P.VarintByte{False{}, True{}, b}}:
      {==}
    case Some{P.VarintByte{False{}, False{}, b}}:
      +c = c
      +j = U32.add(i, 1)
      +a = advance(w, i, b)
      %Equal.sym(B.Cursor & Maybe<&2, P.VarintByte>, P.varint.read(j, last, max, C.cursor(c)),
        C.lift(~P.VarintByte, C.classify(j, last, max, C.u8(c))), C.varint(j, last, max, c)) :
        {P.varint.go(fuel, _, j, last, max, a) == view(go(fuel, C.classify(j, last, max, C.u8(c)), j, last, max, a)) : Result<&2, &1, P.Error, B.Cursor & P.Word64>}
      tail(c, a)

def exact(fuel: Nat, r: C.PbWindow & Maybe<&2, P.VarintByte>, +i: U32, +last: U32, +max: U32, w: P.Word64) ->
    {P.varint.go(fuel, C.lift(~P.VarintByte, r), i, last, max, w) == view(go(fuel, r, i, last, max, w)) : Result<&2, &1, P.Error, B.Cursor & P.Word64>}:
  match fuel:
    case 0n:
      {==}
    case 1n+ +p:
      step(p, r, i, last, max, w, c => a => exact(p, C.classify(U32.add(i, 1), last, max, C.u8(c)), U32.add(i, 1), last, max, a))

def read(+fuel: Nat, +last: U32, +max: U32, +w: C.PbWindow) ->
    {P.varint.go(fuel, P.varint.read(0, last, max, C.cursor(w)), 0, last, max, P.Word64{0, 0}) ==
      view(go(fuel, C.classify(0, last, max, C.u8(w)), 0, last, max, P.Word64{0, 0})) : Result<&2, &1, P.Error, B.Cursor & P.Word64>}:
  %Equal.sym(B.Cursor & Maybe<&2, P.VarintByte>, P.varint.read(0, last, max, C.cursor(w)),
    C.lift(~P.VarintByte, C.classify(0, last, max, C.u8(w))), C.varint(0, last, max, w)) :
    {P.varint.go(fuel, _, 0, last, max, P.Word64{0, 0}) ==
      view(go(fuel, C.classify(0, last, max, C.u8(w)), 0, last, max, P.Word64{0, 0})) : Result<&2, &1, P.Error, B.Cursor & P.Word64>}
  exact(fuel, C.classify(0, last, max, C.u8(w)), 0, last, max, P.Word64{0, 0})
