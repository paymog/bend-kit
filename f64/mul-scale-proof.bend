import Base
import ./decimal-estimate-balance-proof.bend as Order
import ./decimal-fast-rational-ledger-proof.bend as Ledger
import ./decimal-estimate-room-proof.bend as Pow
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def regroup(+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
    {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}:
  +z = Nat.add(Nat.add(a,c),Nat.add(b,d))
  +x = Nat.add(b,Nat.add(c,d))
  +y = Nat.add(c,Nat.add(b,d))
  Equal.trans(Nat,Nat.add(Nat.add(a,b),Nat.add(c,d)),Nat.add(a,x),z,N.add_assoc(a,b,Nat.add(c,d)),
    Equal.trans(Nat,Nat.add(a,x),Nat.add(a,y),z,Equal.cong(Nat,Nat,t => Nat.add(a,t),x,y,Ledger.swap_sum(b,c,d)),
      Equal.sym(Nat,z,Nat.add(a,y),N.add_assoc(a,c,Nat.add(b,d)))))

def sums(+a: Nat,+b: Nat,+c: Nat,+d: Nat,p: {a == c : Nat},q: {b == d : Nat}) -> {Nat.add(a,b) == Nat.add(c,d) : Nat}:
  Equal.trans(Nat,Nat.add(a,b),Nat.add(c,b),Nat.add(c,d),Equal.cong(Nat,Nat,j => Nat.add(j,b),a,c,p),Equal.cong(Nat,Nat,j => Nat.add(c,j),b,d,q))

def centered(+p: Nat,+q: Nat,+a: Nat,+b: Nat,+i: Nat,+j: Nat,+bias: Nat,+ref: Nat,+shift: Nat,+gap: Nat,+e: Nat,
    word_a: {i == Nat.add(a,bias) : Nat},word_b: {j == Nat.add(b,bias) : Nat},
    decimal: {Nat.add(q,Nat.add(a,b)) == Nat.add(p,Nat.add(ref,ref)) : Nat},
    native: {Nat.add(e,shift) == Nat.add(i,j) : Nat},stitch: {Nat.add(Nat.add(ref,ref),Nat.add(bias,bias)) == Nat.add(gap,shift) : Nat}) ->
    {Nat.add(e,q) == Nat.add(p,gap) : Nat}:
  +d = Nat.add(i,j)
  +x = Nat.add(e,q)
  +z = Nat.add(p,gap)
  +res = Nat.add(z,shift)
  +base = Nat.add(a,b)
  +bb = Nat.add(bias,bias)
  +rr = Nat.add(ref,ref)
  +first = Equal.trans(Nat,d,Nat.add(Nat.add(a,bias),Nat.add(b,bias)),Nat.add(base,bb),sums(i,j,Nat.add(a,bias),Nat.add(b,bias),word_a,word_b),regroup(a,bias,b,bias))
  +n0 = Nat.add(Nat.add(e,shift),q)
  +n1 = Nat.add(d,q)
  +n2 = Nat.add(Nat.add(base,bb),q)
  +n3 = Nat.add(q,Nat.add(base,bb))
  +n4 = Nat.add(Nat.add(q,base),bb)
  +n5 = Nat.add(Nat.add(p,rr),bb)
  +n6 = Nat.add(p,Nat.add(rr,bb))
  +n7 = Nat.add(p,Nat.add(gap,shift))
  +early = Equal.trans(Nat,Nat.add(x,shift),n0,n2,Order.sum_swap(e,q,shift),
    Equal.trans(Nat,n0,n1,n2,Equal.cong(Nat,Nat,t => Nat.add(t,q),Nat.add(e,shift),d,native),
      Equal.cong(Nat,Nat,t => Nat.add(t,q),d,Nat.add(base,bb),first)))
  +middle = Equal.trans(Nat,n2,n3,n5,N.add_comm(Nat.add(base,bb),q),
    Equal.trans(Nat,n3,n4,n5,Equal.sym(Nat,n4,n3,N.add_assoc(q,base,bb)),
      Equal.cong(Nat,Nat,t => Nat.add(t,bb),Nat.add(q,base),Nat.add(p,rr),decimal)))
  +late = Equal.trans(Nat,n5,n6,res,N.add_assoc(p,rr,bb),
    Equal.trans(Nat,n6,n7,res,Equal.cong(Nat,Nat,t => Nat.add(p,t),Nat.add(rr,bb),Nat.add(gap,shift),stitch),
      Equal.sym(Nat,res,n7,N.add_assoc(p,gap,shift))))
  N.add_right_cancel(x,shift,z,Equal.trans(Nat,Nat.add(x,shift),n2,res,early,Equal.trans(Nat,n2,n5,res,middle,late)))

def aligned(+e: Nat,+q: Nat,+p: Nat,+gap: Nat,+left: Nat,+goal: Nat,
    middle: {Nat.add(e,q) == Nat.add(p,gap) : Nat},place: {Nat.add(gap,left) == goal : Nat}) ->
    {Nat.add(left,Nat.add(e,q)) == Nat.add(p,goal) : Nat}:
  +s = Nat.add(p,gap)
  +a = Nat.add(left,s)
  +b = Nat.add(s,left)
  +c = Nat.add(p,Nat.add(gap,left))
  +out = Nat.add(p,goal)
  Equal.trans(Nat,Nat.add(left,Nat.add(e,q)),a,out,Equal.cong(Nat,Nat,t => Nat.add(left,t),Nat.add(e,q),s,middle),
    Equal.trans(Nat,a,b,out,N.add_comm(left,s),Equal.trans(Nat,b,c,out,N.add_assoc(p,gap,left),
      Equal.cong(Nat,Nat,t => Nat.add(p,t),Nat.add(gap,left),goal,place))))

def value(+raw: Nat,+p: Nat,+q: Nat,+e: Nat,+k: Nat,+ref: Nat,+W: Nat,
    rank: {W == Nat.mul(raw,L.pow2(k)) : Nat},power: {Nat.add(k,Nat.add(e,q)) == Nat.add(p,ref) : Nat}) ->
    {Nat.mul(Nat.mul(W,L.pow2(e)),L.pow2(q)) == Nat.mul(Nat.mul(raw,L.pow2(p)),L.pow2(ref)) : Nat}:
  +a = L.pow2(k)
  +b = L.pow2(e)
  +c = L.pow2(q)
  +d = L.pow2(p)
  +f = L.pow2(ref)
  +lhs = Nat.mul(Nat.mul(W,b),c)
  +rhs = Nat.mul(Nat.mul(raw,d),f)
  +pair = Nat.mul(a,L.pow2(Nat.add(e,q)))
  +left = Equal.trans(Nat,Nat.mul(a,Nat.mul(b,c)),pair,Nat.mul(d,f),
    Equal.cong(Nat,Nat,t => Nat.mul(a,t),Nat.mul(b,c),L.pow2(Nat.add(e,q)),Pow.split_power(e,q,Nat.add(e,q),{==})),
    Ledger.binary_mul(k,Nat.add(e,q),p,ref,power))
  Equal.trans(Nat,lhs,Nat.mul(Nat.mul(Nat.mul(raw,a),b),c),rhs,
    Equal.cong(Nat,Nat,t => Nat.mul(Nat.mul(t,b),c),W,Nat.mul(raw,a),rank),
    Equal.trans(Nat,Nat.mul(Nat.mul(Nat.mul(raw,a),b),c),Nat.mul(Nat.mul(raw,a),Nat.mul(b,c)),rhs,N.mul_assoc(Nat.mul(raw,a),b,c),
      Equal.trans(Nat,Nat.mul(Nat.mul(raw,a),Nat.mul(b,c)),Nat.mul(raw,Nat.mul(a,Nat.mul(b,c))),rhs,N.mul_assoc(raw,a,Nat.mul(b,c)),
        Equal.trans(Nat,Nat.mul(raw,Nat.mul(a,Nat.mul(b,c))),Nat.mul(raw,Nat.mul(d,f)),rhs,
          Equal.cong(Nat,Nat,t => Nat.mul(raw,t),Nat.mul(a,Nat.mul(b,c)),Nat.mul(d,f),left),
          Equal.sym(Nat,rhs,Nat.mul(raw,Nat.mul(d,f)),N.mul_assoc(raw,d,f))))))
