import Base
import ./powers.bend as P
import ./decimal-cache-edges.bend as E

def get(+idx: Nat) -> P.Power:
  P.get(U32.from_nat(idx))

def pred(idx: Nat) -> Nat:
  match idx:
    case 0n: 0n
    case 1n+k: k

def next(up: Bool,+idx: Nat) -> Nat:
  match up:
    case True{}: 1n+idx
    case False{}: pred(idx)

def edge(up: Bool,+idx: Nat,+lo: U32,+hi: U32,+l: U32,+h: U32,+k: U32) -> Bool:
  match up:
    case True{}: E.up(get(idx),lo,hi,get(1n+idx),l,h,k)
    case False{}: E.down(get(idx),lo,hi,get(pred(idx)),l,h,k)

type Chain<-up: Bool,-idx: Nat,-lo: U32,-hi: U32,-count: Nat> is Type:
  End{done: {count == 0n : Nat}}
  Step{l: U32,h: U32,k: U32,left: Nat,count_eq: {count == 1n+left : Nat},
    valid: {edge(up,idx,lo,hi,l,h,k) == True{} : Bool},tail: Chain<up,next(up,idx),l,h,left>}

def ends(fuel: Nat,+up: Bool,+idx: Nat,+lo: U32,+hi: U32,+count: Nat,rows: Chain<up,idx,lo,hi,count>) -> U32 & U32:
  match fuel rows:
    case 0n _: (lo,hi)
    case 1n+n End{eq}: (lo,hi)
    case 1n+ +n Step{+l,+h,k,+left,eq,proof,tail}: ends(n,up,next(up,idx),l,h,left,tail)
