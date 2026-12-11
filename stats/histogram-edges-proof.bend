import Base
import ./stats.bend as S
import ./histogram-mass-proof.bend as M
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L
import ../f32array/codec-model.bend as Frame
import bend-kit-f64@0.1.4.0/f64.bend as F
import bend-mathlib@0.8.0.0/nat.bend as N

def zero() -> F.F64: F.F64.zero()
def len(xs: List<&2,F.F64>) -> Nat: P.len(F.F64,zero(),xs)
def at(xs: List<&2,F.F64>,i: Nat) -> F.F64: P.nth(F.F64,zero(),xs,i)
def set(xs: List<&2,F.F64>,i: Nat,x: F.F64) -> List<&2,F.F64>: P.upd(F.F64,zero(),xs,i,x)
def build(d: Nat,xs: List<&2,F.F64>) -> Array<F.F64>: P.build(F.F64,zero(),d,xs)

def fill(xs: List<&2,F.F64>,+dst: List<&2,F.F64>,+i: Nat) -> List<&2,F.F64>:
  match xs:
    case Nil{}: dst
    case Con{x,t}: fill(t,set(dst,i,x),1n+i)

def len_list(+xs: List<&2,F.F64>) -> {len(xs) == List.length(&2,F.F64,xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{x,+t}: Equal.cong(Nat,Nat,v => 1n+v,len(t),List.length(&2,F.F64,t),len_list(t))

def lt_neq(+a: Nat,+b: Nat,h: N.lt(a,b)) -> {Nat.is_eq(a,b) == False{} : Bool}:
  match a b:
    case 0n 0n: Empty.absurd({True{} == False{} : Bool},P.ft(h))
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: lt_neq(p,q,h)

def keep_before(+xs: List<&2,F.F64>,+dst: List<&2,F.F64>,+i: Nat,+k: Nat,+h: N.lt(k,i)) ->
  {at(dst,k) == at(fill(xs,dst,i),k) : F.F64}:
  match xs:
    case Nil{}: {==}
    case Con{+x,+t}:
      +out = set(dst,i,x)
      Equal.trans(F.F64,at(dst,k),at(out,k),at(fill(t,out,1n+i),k),
        Frame.nth_upd_ne(F.F64,zero(),dst,k,i,x,lt_neq(k,i,h)),
        keep_before(t,out,1n+i,k,N.lt_of_lt_of_le(k,i,1n+i,h,N.le_succ(i))))

def wrote_at(+xs: List<&2,F.F64>,+dst: List<&2,F.F64>,+i: Nat,+k: Nat, h: N.lt(k,len(xs)),
  +fits: N.le(Nat.add(i,len(xs)),len(dst))) ->
  {at(fill(xs,dst,i),Nat.add(i,k)) == at(xs,k) : F.F64}:
  match xs k:
    case Nil{} _:
      Empty.absurd({at(fill(Nil{},dst,i),Nat.add(i,k)) == at(Nil{},k) : F.F64},N.lt_zero(k)(h))
    case Con{+x,+t} 0n:
      +out = set(dst,i,x)
      +room = N.lt_of_lt_of_le(i,Nat.add(i,1n+len(t)),len(dst),
        (%N.add_succ_sym(i,len(t)) : N.lt(i,_); N.lt_succ_of_le(i,Nat.add(i,len(t)),N.le_add_right(i,len(t)))),fits)
      %N.add_zero_sym(i) : {at(fill(t,out,1n+i),_) == x : F.F64}
      Equal.sym(F.F64,x,at(fill(t,out,1n+i),i),
        Equal.trans(F.F64,x,at(out,i),at(fill(t,out,1n+i),i),P.nth_upd_same(F.F64,zero(),dst,i,x,room),keep_before(t,out,1n+i,i,N.lt_succ_self(i))))
    case Con{+x,+t} 1n+p:
      +more : N.le(Nat.add(1n+i,len(t)),len(set(dst,i,x))) =
        (%Equal.sym(Nat,len(set(dst,i,x)),len(dst),P.len_upd(F.F64,zero(),dst,i,x)) : N.le(Nat.add(1n+i,len(t)),_)
         %N.add_succ(i,len(t)) : N.le(_,len(dst))
         fits)
      %Equal.sym(Nat,Nat.add(i,1n+p),1n+Nat.add(i,p),N.add_succ(i,p)) : {at(fill(t,set(dst,i,x),1n+i),_) == at(t,p) : F.F64}
      wrote_at(t,set(dst,i,x),1n+i,p,h,more)

def store(+d: Nat,+xs: List<&2,F.F64>,+i: U32,+index: Nat,+x: F.F64,+hd: P.lt(d,32n),
  +hi: N.lt(index,Nat.pow(2n,d)),hc: N.le(Nat.pow(2n,d),len(xs)),+eq: {U32.to_nat(i) == index : Nat}) ->
  {build(d,set(xs,index,x)) == Array.set(F.F64,build(d,xs),i,x) : Array<F.F64>}:
  %eq : {build(d,set(xs,_,x)) == Array.set(F.F64,build(d,xs),i,x) : Array<F.F64>}
  P.set_r(F.F64,zero(),d,xs,i,x,hd,(%Equal.sym(Nat,U32.to_nat(i),index,eq) : N.lt(_,Nat.pow(2n,d)); hi),hc)

def write_edges(+xs: List<&2,F.F64>,+dst: List<&2,F.F64>,+d: Nat,+bound: Nat,+index: Nat,+i: U32,
  +hd: P.lt(d,32n),+hcap: {bound == Nat.pow(2n,d) : Nat},+hw: N.lt(bound,L.pow2(32n)),+hc: N.le(bound,len(dst)),
  +fits: N.le(Nat.add(index,len(xs)),bound),+eq: {U32.to_nat(i) == index : Nat}) ->
  {S.Stats.histogram.edges(xs,build(d,dst),i) == build(d,fill(xs,dst,index)) : Array<F.F64>}:
  match xs:
    case Nil{}: {==}
    case Con{+x,+t}:
      +more : N.le(Nat.add(1n+index,len(t)),bound) = (%N.add_succ(index,len(t)) : N.le(_,bound); fits)
      +step = N.le_trans(1n+index,Nat.add(1n+index,len(t)),bound,N.le_add_right(1n+index,len(t)),more)
      +inside = N.lt_of_lt_of_le(index,1n+index,bound,N.lt_succ_self(index),step)
      +next = set(dst,index,x)
      +j = U32.add(i,1)
      +e = Equal.trans(Nat,U32.to_nat(j),1n+U32.to_nat(i),1n+index,
        M.inc_word(i,(%Equal.sym(Nat,U32.to_nat(i),index,eq) : N.lt(1n+_,L.pow2(32n)); N.lt_of_le_of_lt(1n+index,bound,L.pow2(32n),step,hw))),
        Equal.cong(Nat,Nat,v => 1n+v,U32.to_nat(i),index,eq))
      %store(d,dst,i,index,x,hd,(%hcap : N.lt(index,_); inside),(%hcap : N.le(_,len(dst)); hc),eq) :
        {S.Stats.histogram.edges(t,_,j) == build(d,fill(t,next,1n+index)) : Array<F.F64>}
      write_edges(t,next,d,bound,1n+index,j,hd,hcap,hw,
        (%Equal.sym(Nat,len(next),len(dst),P.len_upd(F.F64,zero(),dst,index,x)) : N.le(bound,_); hc),more,e)
