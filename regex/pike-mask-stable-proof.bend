import Base
import ./regex.bend as R
import ./closure-graph-proof.bend as G
import ./closure-budget-proof.bend as Budget
import ./pike-closure-mask-proof.bend as Mask
import ./pike-proof-table.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

type Setting is Data:
  Setting{g: G.Graph, mask: R.Trie<Unit>}

def CellAt(on: Bool, g: G.Graph, mask: R.Trie<Unit>, p: U32) -> Data:
  match on:
    case True{}:
      Unit
    case False{}:
      Mask.EmptyMask(G.succ(g, p), mask)

def Cell(+setting: Setting, +p: U32) -> Data:
  Setting{g, +mask} = setting
  CellAt(Budget.marked(mask, p), g, mask, p)

def Closed(n: Nat, g: G.Graph, mask: R.Trie<Unit>) -> Data:
  T.Table(Setting, Cell, n, Setting{g, mask})

def next(+n: Nat, +g: G.Graph, +mask: R.Trie<Unit>, +p: U32, live: N.lt(U32.to_nat(p), n),
    off: {Budget.marked(mask, p) == False{} : Bool}, closed: Closed(n, g, mask)) -> Mask.EmptyMask(G.succ(g, p), mask):
  %off : CellAt(_, g, mask, p)
  T.word(Setting, Cell, n, p, Setting{g, mask}, closed, live)
