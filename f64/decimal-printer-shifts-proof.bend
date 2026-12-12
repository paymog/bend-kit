import Base
import ./decimal-estimate-balance-proof.bend as Balance
import ./decimal-estimate-word-proof.bend as Word
import ./decimal-positive-cut-proof.bend as Pow
import ./decimal-printer-band-proof.bend as Index
import ./decimal-printer-offset-proof.bend as Offset
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def before(+be: U32) -> U32: U32.sub(be,U32.min(be,1075))
def after(+be: U32) -> U32: U32.sub(1075,U32.min(be,1075))
def r(+be: U32,+t: U32) -> U32: U32.add(U32.add(before(be),1),t)
def s(+be: U32,+t: U32) -> U32: U32.add(U32.add(after(be),1),t)
def mp(+be: U32,+t: U32) -> U32: U32.add(before(be),t)

def min_bounds(lo: Bool,+x: U32,+y: U32,check: {U32.is_lt(x,y) == lo : Bool},
    pick: {U32.min(x,y) == Bool.pick(U32,lo,x,y) : U32}) ->
    N.le(U32.to_nat(U32.min(x,y)),U32.to_nat(x)) & N.le(U32.to_nat(U32.min(x,y)),U32.to_nat(y)):
  match lo:
    case True{}:
      %Equal.sym(U32,U32.min(x,y),x,pick) : N.le(U32.to_nat(_),U32.to_nat(x)) & N.le(U32.to_nat(_),U32.to_nat(y))
      (N.le_refl(U32.to_nat(x)),Offset.le(x,y,check))
    case False{}:
      %Equal.sym(U32,U32.min(x,y),y,pick) : N.le(U32.to_nat(_),U32.to_nat(x)) & N.le(U32.to_nat(_),U32.to_nat(y))
      (Offset.reverse_le(x,y,check),N.le_refl(U32.to_nat(y)))

def sub_bound(+x: U32,+y: U32,h: N.le(U32.to_nat(y),U32.to_nat(x))) -> N.le(U32.to_nat(U32.sub(x,y)),U32.to_nat(x)):
  +p = U32.to_nat(x)
  +q = U32.to_nat(y)
  %Equal.sym(Nat,U32.to_nat(U32.sub(x,y)),Nat.sub(p,q),L.u32_sub_nat(x,y,h)) : N.le(_,p)
  N.sub_le(p,q)

def widths(+be: U32,fit: N.le(U32.to_nat(be),2046n),bounds: N.le(U32.to_nat(U32.min(be,1075)),U32.to_nat(be)) & N.le(U32.to_nat(U32.min(be,1075)),1075n)) ->
    N.le(U32.to_nat(before(be)),2046n) & N.le(U32.to_nat(after(be)),2046n):
  (left,right) = bounds
  +mi = U32.min(be,1075)
  (N.le_trans(U32.to_nat(before(be)),U32.to_nat(be),2046n,sub_bound(be,mi,left),fit),
   N.le_trans(U32.to_nat(after(be)),1075n,2046n,sub_bound(1075,mi,right),{==}))

def with_one(+x: U32,+t: U32,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},x_fit: N.le(U32.to_nat(x),2046n),t_fit: N.le(U32.to_nat(t),1n)) ->
    {U32.to_nat(U32.add(U32.add(x,1),t)) == Nat.add(Nat.add(U32.to_nat(x),U32.to_nat(t)),1n) : Nat}:
  +p = U32.to_nat(x)
  +q = U32.to_nat(t)
  +j = U32.add(x,1)
  +bump = Nat.add(p,1n)
  +second = Nat.add(bump,q)
  +first_fit = N.add_le_add_right(p,2046n,1n,x_fit)
  +second_fit = N.add_le_add(bump,q,2047n,1n,first_fit,t_fit)
  +e = Word.add_rank(x,1,1n,cap,word,{==},Index.word_fit(bump,cap,word,N.le_trans(bump,2047n,2099n,first_fit,{==})))
  +add_fit : N.lt(Nat.add(U32.to_nat(j),q),cap) = (%Equal.sym(Nat,U32.to_nat(j),bump,e) : N.lt(Nat.add(_,q),cap); Index.word_fit(second,cap,word,N.le_trans(second,2048n,2099n,second_fit,{==})))
  +bits = Word.add_rank(j,t,q,cap,word,{==},add_fit)
  Equal.trans(Nat,U32.to_nat(U32.add(j,t)),Nat.add(U32.to_nat(j),q),Nat.add(Nat.add(p,q),1n),bits,
    Equal.trans(Nat,Nat.add(U32.to_nat(j),q),second,Nat.add(Nat.add(p,q),1n),Equal.cong(Nat,Nat,k => Nat.add(k,q),U32.to_nat(j),bump,e),Balance.sum_swap(p,1n,q)))

type Shifts<-be: U32,-t: U32> is Data:
  Shifts{r: {U32.to_nat(r(be,t)) == Nat.add(Nat.add(Offset.plus(be,1075),U32.to_nat(t)),1n) : Nat},
    s: {U32.to_nat(s(be,t)) == Nat.add(Nat.add(Offset.minus(be,1075),U32.to_nat(t)),1n) : Nat},
    m: {U32.to_nat(mp(be,t)) == Nat.add(Offset.plus(be,1075),U32.to_nat(t)) : Nat}}

def exact_at(+be: U32,+t: U32,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+t_fit: N.le(U32.to_nat(t),1n),
    fit: N.le(U32.to_nat(before(be)),2046n) & N.le(U32.to_nat(after(be)),2046n)) -> Shifts<be,t>:
  (+a,b) = fit
  +p = Offset.plus(be,1075)
  +q = U32.to_nat(t)
  +room = Index.word_fit(Nat.add(p,q),cap,word,N.le_trans(Nat.add(p,q),2047n,2099n,N.add_le_add(p,q,2046n,1n,a,t_fit),{==}))
  Shifts{with_one(before(be),t,cap,word,a,t_fit),with_one(after(be),t,cap,word,b,t_fit),Word.add_rank(before(be),t,q,cap,word,{==},room)}

def exact(+be: U32,+t: U32,+cap: Nat,word: {L.pow2(32n) == cap : Nat},be_fit: N.le(U32.to_nat(be),2046n),t_fit: N.le(U32.to_nat(t),1n)) -> Shifts<be,t>:
  exact_at(be,t,cap,word,t_fit,widths(be,be_fit,min_bounds(U32.is_lt(be,1075),be,1075,{==},Pow.min_pick(be,1075))))
