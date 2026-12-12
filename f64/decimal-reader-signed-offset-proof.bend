import Base
import ./decimal-printer-offset-proof.bend as O
import ./decimal-positive-cut-proof.bend as Min
import ./trunc-proof.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

def flip(b: Bool,q: Bool,p: {Bool.not(b) == q : Bool}) -> {b == Bool.not(q) : Bool}:
  match b q:
    case False{} True{}: {==}
    case True{} False{}: {==}
    case False{} False{}: Empty.absurd({False{} == True{} : Bool},T.false_true(Equal.sym(Bool,True{},False{},p)))
    case True{} True{}: Equal.sym(Bool,False{},True{},p)

def compare(+eb: U32,+bias: U32,+positive: Bool,gate: {U32.is_ge(eb,bias) == positive : Bool}) ->
    {U32.is_lt(eb,bias) == Bool.not(positive) : Bool}:
  +b = U32.is_lt(eb,bias)
  +a = U32.is_ge(eb,bias)
  flip(b,positive,Equal.trans(Bool,Bool.not(b),a,positive,Equal.sym(Bool,a,Bool.not(b),O.not_ge(U32.cmp(eb,bias))),gate))

def positive(+eb: U32,+bias: U32,gate: {U32.is_ge(eb,bias) == True{} : Bool}) ->
    {O.plus(eb,bias) == U32.to_nat(U32.sub(eb,bias)) : Nat} & {O.minus(eb,bias) == 0n : Nat} &
    {U32.to_nat(eb) == Nat.add(U32.to_nat(bias),U32.to_nat(U32.sub(eb,bias))) : Nat}:
  +lt = compare(eb,bias,True{},gate)
  +mi = U32.min(eb,bias)
  +a = U32.to_nat(eb)
  +b = U32.to_nat(bias)
  +n = U32.to_nat(U32.sub(eb,bias))
  +eq = Equal.trans(U32,mi,Bool.pick(U32,U32.is_lt(eb,bias),eb,bias),bias,Min.min_pick(eb,bias),
    Equal.cong(Bool,U32,c => Bool.pick(U32,c,eb,bias),U32.is_lt(eb,bias),False{},lt))
  (Equal.cong(U32,Nat,j => U32.to_nat(U32.sub(eb,j)),mi,bias,eq),
   Equal.trans(Nat,O.minus(eb,bias),U32.to_nat(U32.sub(bias,bias)),0n,Equal.cong(U32,Nat,j => U32.to_nat(U32.sub(bias,j)),mi,bias,eq),O.zero_rank(bias)),
   Equal.trans(Nat,a,Nat.add(n,b),Nat.add(b,n),Equal.sym(Nat,Nat.add(n,b),a,O.difference(eb,bias,O.reverse_le(eb,bias,lt))),N.add_comm(n,b)))

def negative(+eb: U32,+bias: U32,gate: {U32.is_ge(eb,bias) == False{} : Bool}) ->
    {O.plus(eb,bias) == 0n : Nat} & {O.minus(eb,bias) == U32.to_nat(U32.sub(bias,eb)) : Nat} &
    {Nat.add(U32.to_nat(eb),U32.to_nat(U32.sub(bias,eb))) == U32.to_nat(bias) : Nat}:
  +lt = compare(eb,bias,False{},gate)
  +mi = U32.min(eb,bias)
  +a = U32.to_nat(eb)
  +b = U32.to_nat(bias)
  +n = U32.to_nat(U32.sub(bias,eb))
  +eq = Equal.trans(U32,mi,Bool.pick(U32,U32.is_lt(eb,bias),eb,bias),eb,Min.min_pick(eb,bias),
    Equal.cong(Bool,U32,c => Bool.pick(U32,c,eb,bias),U32.is_lt(eb,bias),True{},lt))
  (Equal.trans(Nat,O.plus(eb,bias),U32.to_nat(U32.sub(eb,eb)),0n,Equal.cong(U32,Nat,j => U32.to_nat(U32.sub(eb,j)),mi,eb,eq),O.zero_rank(eb)),
   Equal.cong(U32,Nat,j => U32.to_nat(U32.sub(bias,j)),mi,eb,eq),
   Equal.trans(Nat,Nat.add(a,n),Nat.add(n,a),b,N.add_comm(a,n),O.difference(bias,eb,O.le(eb,bias,lt))))
