import Base
import ./decimal-render-balance-proof.bend as Balance
import ./decimal-estimate-balance-proof.bend as Add
import ./decimal-estimate-room-proof.bend as Pow
import ./decimal-limb-proof.bend as Big
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def swap_sum(+a: Nat,+b: Nat,+c: Nat) -> {Nat.add(a,Nat.add(b,c)) == Nat.add(b,Nat.add(a,c)) : Nat}:
  Equal.trans(Nat,Nat.add(a,Nat.add(b,c)),Nat.add(Nat.add(a,b),c),Nat.add(b,Nat.add(a,c)),
    Equal.sym(Nat,Nat.add(Nat.add(a,b),c),Nat.add(a,Nat.add(b,c)),N.add_assoc(a,b,c)),
    Equal.trans(Nat,Nat.add(Nat.add(a,b),c),Nat.add(Nat.add(b,a),c),Nat.add(b,Nat.add(a,c)),
      Equal.cong(Nat,Nat,j => Nat.add(j,c),Nat.add(a,b),Nat.add(b,a),N.add_comm(a,b)),N.add_assoc(b,a,c)))

def binary(+s: Nat,+be: Nat,+e: Nat,+p: Nat,+q: Nat,shift: {Nat.add(s,Nat.add(be,e)) == 3061n : Nat},
    biased: {Nat.add(p,1075n) == Nat.add(q,be) : Nat}) ->
    {Nat.add(Nat.add(Nat.add(s,64n),e),p) == Nat.add(2048n,Nat.add(q,2n)) : Nat}:
  +t = Nat.add(Nat.add(s,64n),e)
  +a = Nat.add(t,be)
  +b = Nat.add(Nat.add(Nat.add(s,64n),be),e)
  +c = Nat.add(Nat.add(Nat.add(s,be),64n),e)
  +d = Nat.add(Nat.add(Nat.add(s,be),e),64n)
  +r = Nat.add(s,Nat.add(be,e))
  +first = Add.sum_swap(Nat.add(s,64n),e,be)
  +second = Equal.cong(Nat,Nat,j => Nat.add(j,e),Nat.add(Nat.add(s,64n),be),Nat.add(Nat.add(s,be),64n),Add.sum_swap(s,64n,be))
  +third = Add.sum_swap(Nat.add(s,be),64n,e)
  +end = Equal.cong(Nat,Nat,j => Nat.add(j,64n),Nat.add(Nat.add(s,be),e),3061n,
    Equal.trans(Nat,Nat.add(Nat.add(s,be),e),r,3061n,N.add_assoc(s,be,e),shift))
  +ledger = Equal.trans(Nat,a,b,3125n,first,Equal.trans(Nat,b,c,3125n,second,Equal.trans(Nat,c,d,3125n,third,end)))
  +x = Nat.add(t,p)
  +y = Nat.add(q,2050n)
  +z = Nat.add(Nat.add(q,2n),2048n)
  Equal.trans(Nat,x,y,Nat.add(2048n,Nat.add(q,2n)),
    Balance.balance_at(t,2050n,p,q,be,1075n,Equal.sym(Nat,a,Nat.add(2050n,1075n),ledger),biased),
    Equal.trans(Nat,y,z,Nat.add(2048n,Nat.add(q,2n)),Equal.sym(Nat,z,y,N.add_assoc(q,2n,2048n)),N.add_comm(Nat.add(q,2n),2048n)))

def decimal(+i: Nat,+j: Nat,+k: Nat,+p: Nat,+q: Nat,index: {Nat.add(j,k) == i : Nat},
    offset: {Nat.add(p,350n) == Nat.add(q,j) : Nat}) -> {Nat.add(Nat.add(350n,k),p) == Nat.add(i,q) : Nat}:
  +a = Nat.add(Nat.add(350n,k),p)
  +b = Nat.add(Nat.add(350n,p),k)
  +c = Nat.add(Nat.add(p,350n),k)
  +d = Nat.add(Nat.add(q,j),k)
  +e = Nat.add(q,Nat.add(j,k))
  +f = Nat.add(q,i)
  Equal.trans(Nat,a,b,Nat.add(i,q),Add.sum_swap(350n,k,p),
    Equal.trans(Nat,b,c,Nat.add(i,q),Equal.cong(Nat,Nat,x => Nat.add(x,k),Nat.add(350n,p),Nat.add(p,350n),N.add_comm(350n,p)),
      Equal.trans(Nat,c,d,Nat.add(i,q),Equal.cong(Nat,Nat,x => Nat.add(x,k),Nat.add(p,350n),Nat.add(q,j),offset),
        Equal.trans(Nat,d,e,Nat.add(i,q),N.add_assoc(q,j,k),Equal.trans(Nat,e,f,Nat.add(i,q),
          Equal.cong(Nat,Nat,x => Nat.add(q,x),Nat.add(j,k),i,index),N.add_comm(q,i))))))

def binary_mul(+s: Nat,+p: Nat,+k: Nat,+q: Nat,ledger: {Nat.add(s,p) == Nat.add(k,q) : Nat}) ->
    {Nat.mul(L.pow2(s),L.pow2(p)) == Nat.mul(L.pow2(k),L.pow2(q)) : Nat}:
  +a = Nat.mul(L.pow2(s),L.pow2(p))
  +b = Nat.mul(L.pow2(k),L.pow2(q))
  Equal.trans(Nat,a,L.pow2(Nat.add(k,q)),b,Pow.split_power(s,p,Nat.add(k,q),ledger),Equal.sym(Nat,b,L.pow2(Nat.add(k,q)),Pow.split_power(k,q,Nat.add(k,q),{==})))

def decimal_mul(+i: Nat,+j: Nat,+k: Nat,+p: Nat,+q: Nat,+h: Nat,den: {Nat.pow(10n,h) == k : Nat},
    ledger: {Nat.add(Nat.add(h,j),p) == Nat.add(i,q) : Nat}) ->
    {Nat.mul(Nat.mul(k,Nat.pow(10n,j)),Nat.pow(10n,p)) == Nat.mul(Nat.pow(10n,i),Nat.pow(10n,q)) : Nat}:
  +a = Nat.mul(Nat.mul(k,Nat.pow(10n,j)),Nat.pow(10n,p))
  +b = Nat.mul(Nat.mul(Nat.pow(10n,h),Nat.pow(10n,j)),Nat.pow(10n,p))
  +c = Nat.mul(Nat.pow(10n,i),Nat.pow(10n,q))
  +d = Nat.pow(10n,Nat.add(Nat.add(h,j),p))
  +e = Nat.pow(10n,Nat.add(i,q))
  Equal.trans(Nat,a,b,c,Equal.cong(Nat,Nat,x => Nat.mul(Nat.mul(x,Nat.pow(10n,j)),Nat.pow(10n,p)),k,Nat.pow(10n,h),Equal.sym(Nat,Nat.pow(10n,h),k,den)),
    Equal.trans(Nat,b,Nat.mul(Nat.pow(10n,Nat.add(h,j)),Nat.pow(10n,p)),c,
      Equal.cong(Nat,Nat,x => Nat.mul(x,Nat.pow(10n,p)),Nat.mul(Nat.pow(10n,h),Nat.pow(10n,j)),Nat.pow(10n,Nat.add(h,j)),
        Equal.sym(Nat,Nat.pow(10n,Nat.add(h,j)),Nat.mul(Nat.pow(10n,h),Nat.pow(10n,j)),Balance.power_add(h,j))),
      Equal.trans(Nat,Nat.mul(Nat.pow(10n,Nat.add(h,j)),Nat.pow(10n,p)),d,c,
        Equal.sym(Nat,d,Nat.mul(Nat.pow(10n,Nat.add(h,j)),Nat.pow(10n,p)),Balance.power_add(Nat.add(h,j),p)),
        Equal.trans(Nat,d,e,c,Equal.cong(Nat,Nat,x => Nat.pow(10n,x),Nat.add(Nat.add(h,j),p),Nat.add(i,q),ledger),Balance.power_add(i,q)))))
