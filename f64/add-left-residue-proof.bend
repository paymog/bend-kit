import Base
import ./add-aligned-residue-proof.bend as R
import ./decimal-reader-round-cell-proof.bend as Cell
import ./add-dyadic-proof.bend as D
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Split<-r: Nat,-d: Nat> is Data:
  Below{fit: N.lt(Nat.double(r),d)}
  Above{rem: Nat,fit: N.lt(rem,d),exact: {Nat.add(d,rem) == Nat.double(r) : Nat}}

def split_at(less: Bool,+r: Nat,+d: Nat,flag: {Nat.is_lt(Nat.double(r),d) == less : Bool},+fit: N.lt(r,d)) -> Split<r,d>:
  match less:
    case True{}: Below{flag}
    case False{}:
      +n = Nat.double(r)
      +t = Nat.sub(n,d)
      +den = N.le_of_not_lt(n,d,flag)
      +bal = Equal.trans(Nat,Nat.add(d,t),Nat.add(t,d),n,N.add_comm(d,t),N.sub_add_cancel(n,d,den))
      +both : N.lt(n,Nat.add(d,d)) = (%Equal.sym(Nat,n,Nat.add(r,r),N.double_eq_add(r)) : N.lt(_,Nat.add(d,d));
        N.lt_trans(Nat.add(r,r),Nat.add(r,d),Nat.add(d,d),N.add_lt_add_left(r,d,r,fit),N.add_lt_add_right(r,d,d,fit)))
      +sum : N.lt(Nat.add(d,t),Nat.add(d,d)) = (%Equal.sym(Nat,Nat.add(d,t),n,bal) : N.lt(_,Nat.add(d,d)); both)
      Above{t,N.lt_of_add_lt_add_left(d,t,d,sum),bal}

def split(+r: Nat,+d: Nat,fit: N.lt(r,d)) -> Split<r,d>:
  split_at(Nat.is_lt(Nat.double(r),d),r,d,{==},fit)

def double_rank(+q: Nat,+r: Nat,+d: Nat) -> {R.source(Nat.double(q),d,Nat.double(r)) == Nat.mul(R.source(q,d,r),2n) : Nat}:
  +a = Nat.mul(q,d)
  +eq = Equal.trans(Nat,Nat.mul(Nat.double(q),d),Nat.mul(Nat.mul(2n,q),d),Nat.mul(a,2n),
    Equal.cong(Nat,Nat,t => Nat.mul(t,d),Nat.double(q),Nat.mul(2n,q),Equal.sym(Nat,Nat.mul(2n,q),Nat.double(q),Cell.twice(q))),
    Equal.trans(Nat,Nat.mul(Nat.mul(2n,q),d),Nat.mul(2n,a),Nat.mul(a,2n),N.mul_assoc(2n,q,d),N.mul_comm(2n,a)))
  %Equal.sym(Nat,Nat.mul(Nat.double(q),d),Nat.mul(a,2n),eq) : {Nat.add(_,Nat.double(r)) == Nat.mul(R.source(q,d,r),2n) : Nat}
  %Equal.sym(Nat,Nat.double(r),Nat.mul(r,2n),Equal.trans(Nat,Nat.double(r),Nat.mul(2n,r),Nat.mul(r,2n),Equal.sym(Nat,Nat.mul(2n,r),Nat.double(r),Cell.twice(r)),N.mul_comm(2n,r))) :
    {Nat.add(Nat.mul(a,2n),_) == Nat.mul(R.source(q,d,r),2n) : Nat}
  Equal.sym(Nat,Nat.mul(Nat.add(a,r),2n),Nat.add(Nat.mul(a,2n),Nat.mul(r,2n)),N.add_mul(a,r,2n))

def carry_rank(+q: Nat,+r: Nat,+d: Nat,+t: Nat,bal: {Nat.add(d,t) == Nat.double(r) : Nat}) ->
    {R.source(1n+Nat.double(q),d,t) == Nat.mul(R.source(q,d,r),2n) : Nat}:
  +x = Nat.double(q)
  +m = Nat.mul(x,d)
  +u = Nat.add(m,Nat.add(d,t))
  +v = R.source(x,d,Nat.double(r))
  +step = Equal.trans(Nat,Nat.mul(1n+x,d),Nat.add(Nat.mul(1n,d),m),Nat.add(m,d),N.add_mul(1n,x,d),
    Equal.trans(Nat,Nat.add(Nat.mul(1n,d),m),Nat.add(d,m),Nat.add(m,d),
      Equal.cong(Nat,Nat,z => Nat.add(z,m),Nat.mul(1n,d),d,N.one_mul(d)),N.add_comm(d,m)))
  Equal.trans(Nat,R.source(1n+x,d,t),u,Nat.mul(R.source(q,d,r),2n),
    Equal.trans(Nat,R.source(1n+x,d,t),Nat.add(Nat.add(m,d),t),u,
      Equal.cong(Nat,Nat,z => Nat.add(z,t),Nat.mul(1n+x,d),Nat.add(m,d),step),N.add_assoc(m,d,t)),
    Equal.trans(Nat,u,v,Nat.mul(R.source(q,d,r),2n),Equal.cong(Nat,Nat,z => Nat.add(m,z),Nat.add(d,t),Nat.double(r),bal),double_rank(q,r,d)))

def ledger(+n: Nat,+d: Nat,+e: Nat,+out: Nat,+C: Nat,+D: Nat,+bias: Nat,
    exp: {Nat.add(out,1n) == e : Nat},cross: {Nat.mul(Nat.mul(n,L.pow2(e)),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat}) ->
    {Nat.mul(Nat.mul(Nat.mul(n,2n),L.pow2(out)),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat}:
  +a = Nat.mul(n,L.pow2(e))
  +b = Nat.mul(Nat.mul(n,2n),L.pow2(out))
  +same = D.exponent_fit(n,e,out,1n,Equal.trans(Nat,Nat.add(1n,out),Nat.add(out,1n),e,N.add_comm(1n,out),exp))
  %Equal.sym(Nat,b,a,same) : {Nat.mul(_,D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat}
  cross
