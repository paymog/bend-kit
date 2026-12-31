# A name compared inside its block is the name read out and compared.
import Base
import ./pure.bend as Http

def go(n: Nat, +w: U32, +i: U32, fresh: Bool, +ws: Http.Block, k: String, ok: Bool) ->
    {Http.block.eq.go(n, w, i, fresh, ws, k, ok) == Http.name.eq.go(Http.block.text.go(n, w, i, fresh, ws), k, ok) : Bool}:
  match n fresh k ok:
    case 0n _ SNil{} False{}:
      {==}
    case 0n _ SNil{} True{}:
      {==}
    case 0n _ SCon{Chr{y}, t} False{}:
      {==}
    case 0n _ SCon{Chr{y}, t} True{}:
      {==}
    case 1n+p False{} SNil{} False{}:
      {==}
    case 1n+p False{} SNil{} True{}:
      {==}
    case 1n+p False{} SCon{Chr{y}, t} False{}:
      {==}
    case 1n+p False{} SCon{Chr{y}, t} True{}:
      +v = w
      +j = (i + 1 : U32)
      go(p, (v >> 8n : U32), (j .&. 31 : U32), U32.is_eq((j .&. 3 : U32), 0), Http.block.if(U32.is_eq(j, 32), ws), t, U32.is_eq(Http.name.low((v .&. 255 : U32)), Http.name.low(y)))
    case 1n+p True{} SNil{} False{}:
      {==}
    case 1n+p True{} SNil{} True{}:
      {==}
    case 1n+p True{} SCon{Chr{y}, t} False{}:
      {==}
    case 1n+p True{} SCon{Chr{y}, t} True{}:
      +v = Http.block.word(ws, (i >> 2n : U32))
      +j = (i + 1 : U32)
      go(p, (v >> 8n : U32), (j .&. 31 : U32), U32.is_eq((j .&. 3 : U32), 0), Http.block.if(U32.is_eq(j, 32), ws), t, U32.is_eq(Http.name.low((v .&. 255 : U32)), Http.name.low(y)))

def same(+ws: Http.Block, +at: U32, +n: U32, +k: String) -> {Http.block.eq(ws, at, n, k) == Http.name.eq.go(Http.block.text(ws, at, n), k, True{}) : Bool}:
  +i = (at .&. 31 : U32)
  +b = Http.block.drop(U32.to_nat((at >> 5n : U32)), ws)
  go(U32.to_nat(n), (Http.block.word(b, (i >> 2n : U32)) >> U32.to_nat(((i .&. 3) * 8 : U32)) : U32), i, False{}, b, k, True{})
