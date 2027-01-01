import Base
import ./decimal-printer-offset-proof.bend as O
import ./decimal-reader-signed-offset-proof.bend as Signed
import ./decimal-render-balance-proof.bend as Dec
import bend-mathlib@0.8.0.0/nat.bend as N

def numerator(+c: Nat,+eb: U32,+bias: U32) -> Nat: Nat.mul(c,Dec.power(O.plus(eb,bias)))
def denominator(+eb: U32,+bias: U32) -> Nat: Dec.power(O.minus(eb,bias))

def pos_at(+c: Nat,+eb: U32,+bias: U32,proof:
    {O.plus(eb,bias) == U32.to_nat(U32.sub(eb,bias)) : Nat} & {O.minus(eb,bias) == 0n : Nat} &
      {U32.to_nat(eb) == Nat.add(U32.to_nat(bias),U32.to_nat(U32.sub(eb,bias))) : Nat}) ->
    {numerator(c,eb,bias) == Nat.mul(c,Dec.power(U32.to_nat(U32.sub(eb,bias)))) : Nat} &
    {denominator(eb,bias) == 1n : Nat} & {U32.to_nat(eb) == Nat.add(U32.to_nat(bias),U32.to_nat(U32.sub(eb,bias))) : Nat}:
  (n,d,index) = proof
  (Equal.cong(Nat,Nat,t => Nat.mul(c,Dec.power(t)),O.plus(eb,bias),U32.to_nat(U32.sub(eb,bias)),n),
   Equal.cong(Nat,Nat,t => Dec.power(t),O.minus(eb,bias),0n,d),index)

def positive(+c: Nat,+eb: U32,+bias: U32,gate: {U32.is_ge(eb,bias) == True{} : Bool}) ->
    {numerator(c,eb,bias) == Nat.mul(c,Dec.power(U32.to_nat(U32.sub(eb,bias)))) : Nat} &
    {denominator(eb,bias) == 1n : Nat} & {U32.to_nat(eb) == Nat.add(U32.to_nat(bias),U32.to_nat(U32.sub(eb,bias))) : Nat}:
  pos_at(c,eb,bias,Signed.positive(eb,bias,gate))

def neg_at(+c: Nat,+eb: U32,+bias: U32,proof:
    {O.plus(eb,bias) == 0n : Nat} & {O.minus(eb,bias) == U32.to_nat(U32.sub(bias,eb)) : Nat} &
      {Nat.add(U32.to_nat(eb),U32.to_nat(U32.sub(bias,eb))) == U32.to_nat(bias) : Nat}) ->
    {numerator(c,eb,bias) == c : Nat} & {denominator(eb,bias) == Dec.power(U32.to_nat(U32.sub(bias,eb))) : Nat} &
    {Nat.add(U32.to_nat(eb),U32.to_nat(U32.sub(bias,eb))) == U32.to_nat(bias) : Nat}:
  (n,d,index) = proof
  (Equal.trans(Nat,numerator(c,eb,bias),Nat.mul(c,1n),c,Equal.cong(Nat,Nat,t => Nat.mul(c,Dec.power(t)),O.plus(eb,bias),0n,n),N.mul_one(c)),
   Equal.cong(Nat,Nat,t => Dec.power(t),O.minus(eb,bias),U32.to_nat(U32.sub(bias,eb)),d),index)

def negative(+c: Nat,+eb: U32,+bias: U32,gate: {U32.is_ge(eb,bias) == False{} : Bool}) ->
    {numerator(c,eb,bias) == c : Nat} & {denominator(eb,bias) == Dec.power(U32.to_nat(U32.sub(bias,eb))) : Nat} &
    {Nat.add(U32.to_nat(eb),U32.to_nat(U32.sub(bias,eb))) == U32.to_nat(bias) : Nat}:
  neg_at(c,eb,bias,Signed.negative(eb,bias,gate))
