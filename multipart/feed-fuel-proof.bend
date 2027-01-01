import Base
import bend-mathlib@0.8.0.0/bool.bend as BoolProof
import ./multipart.bend as Mp

def settled(fuel: Nat, +d: String, +dlen: U32, step: Mp.Step) -> Bool:
  match fuel step:
    case _ Mp.Bad{e}: True{}
    case _ Mp.Pause{st, buf, out}: True{}
    case 0n Mp.More{st, buf, out}: False{}
    case 1n+p Mp.More{st, buf, out}:
      settled(p, d, dlen, Mp.step(st, d, dlen, buf, out))

def extra(fuel: Nat, step: Mp.Step, +more: Nat, +d: String, +dlen: U32, h: {settled(fuel, d, dlen, step) == True{} : Bool}) ->
    {Mp.go(Nat.add(fuel, more), d, dlen, step) == Mp.go(fuel, d, dlen, step) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}:
  match fuel step:
    case 0n Mp.Bad{e}:
      match more:
        case 0n: {==}
        case 1n+p: {==}
    case 0n Mp.Pause{st, buf, out}:
      match more:
        case 0n: {==}
        case 1n+p: {==}
    case 0n Mp.More{st, buf, out}:
      Empty.absurd({Mp.go(more, d, dlen, Mp.More{st, buf, out}) == Mp.go(0n, d, dlen, Mp.More{st, buf, out}) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>},
        BoolProof.false_ne_true()(h))
    case 1n+p Mp.Bad{e}: {==}
    case 1n+p Mp.Pause{st, buf, out}: {==}
    case 1n+p Mp.More{st, buf, out}:
      extra(p, Mp.step(st, d, dlen, buf, out), more, d, dlen, h)
