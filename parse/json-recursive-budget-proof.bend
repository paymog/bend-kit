import Base
import bend-mathlib@0.8.0.0/nat.bend as N

# At a value or finished-value boundary, leave four ticks per unread byte and four for termination.
def budget(+remaining: Nat) -> Nat:
  Nat.add(Nat.mul(4n,remaining),4n)

def split(+used: Nat,+remaining: Nat) ->
    {budget(Nat.add(used,remaining)) == Nat.add(Nat.mul(4n,used),budget(remaining)) : Nat}:
  +a = Nat.mul(4n,used)
  +b = Nat.mul(4n,remaining)
  %N.mul_add_sym(4n,used,remaining) : {Nat.add(_,4n) == Nat.add(a,budget(remaining)) : Nat}
  N.add_assoc(a,b,4n)

def pays(+used: Nat,+remaining: Nat,+cost: Nat,+fuel: Nat,
    charge: N.le(cost,Nat.mul(4n,used)),fits: N.le(budget(Nat.add(used,remaining)),fuel)) ->
    N.le(Nat.add(cost,budget(remaining)),fuel):
  +need = budget(remaining)
  +credits = Nat.mul(4n,used)
  N.le_trans(Nat.add(cost,need),Nat.add(credits,need),fuel,N.add_le_add_right(cost,credits,need,charge),
    (%split(used,remaining) : N.le(_,fuel); fits))

def after(+cost: Nat,+fuel: Nat,+remaining: Nat,paid: N.le(Nat.add(cost,budget(remaining)),fuel)) ->
    N.le(budget(remaining),Nat.sub(fuel,cost)):
  +need = budget(remaining)
  +bound : N.le(Nat.add(need,cost),fuel) = (%N.add_comm(cost,need) : N.le(_,fuel); paid)
  %N.add_sub_cancel(need,cost) : N.le(_,Nat.sub(fuel,cost))
  N.sub_le_sub_right(Nat.add(need,cost),fuel,bound,cost)

def remainders(+used: Nat,+remaining: Nat,+cost: Nat,+fuel: Nat,
    charge: N.le(cost,Nat.mul(4n,used)),fits: N.le(budget(Nat.add(used,remaining)),fuel)) ->
    {fuel == Nat.add(cost,Nat.sub(fuel,cost)) : Nat} & N.le(budget(remaining),Nat.sub(fuel,cost)):
  +paid = pays(used,remaining,cost,fuel,charge,fits)
  +x = Nat.add(cost,budget(remaining))
  +before = N.le_trans(cost,x,fuel,N.le_add_right(cost,budget(remaining)),paid)
  (Equal.sym(Nat,Nat.add(cost,Nat.sub(fuel,cost)),fuel,N.add_sub_of_le(cost,fuel,before)),after(cost,fuel,remaining,paid))
