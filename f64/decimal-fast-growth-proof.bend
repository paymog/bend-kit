import Base
import ./decimal-fast-estimate-proof.bend as Est
import ./decimal-fast-power-bounds-proof.bend as Cross
import ./decimal-estimate-margin-proof.bend as Margin
import ./decimal-estimate-balance-proof.bend as Balance
import ./decimal-estimate-word-proof.bend as Word
import ./decimal-estimate-signed-proof.bend as Signed
import ./decimal-estimate-room-proof.bend as WordRoom
import ./decimal-fast-div10-proof.bend as D
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-render-balance-proof.bend as Decimal
import ./decimal-fix-proof.bend as Fix
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def low_ledger(+z: Nat,+q: Nat,+w: Nat,shift: {Nat.add(w,4n) == z : Nat},
    proof: N.le(Nat.add(Nat.mul(z,87n),277n),Nat.mul(Nat.add(q,2n),289n))) -> N.le(Nat.mul(w,87n),Nat.mul(q,289n)):
  +p = Nat.mul(w,87n)
  +t = Nat.mul(q,289n)
  +lim = Nat.mul(Nat.add(q,2n),289n)
  +r = Nat.mul(z,87n)
  +z_move = Equal.trans(Nat,Nat.add(p,348n),Nat.mul(Nat.add(w,4n),87n),r,
    Equal.sym(Nat,Nat.mul(Nat.add(w,4n),87n),Nat.add(p,348n),N.add_mul(w,4n,87n)),
    Equal.cong(Nat,Nat,n => Nat.mul(n,87n),Nat.add(w,4n),z,shift))
  +lo = Equal.trans(Nat,Nat.add(p,578n),Nat.add(Nat.add(p,348n),230n),Nat.add(r,230n),
    Equal.sym(Nat,Nat.add(Nat.add(p,348n),230n),Nat.add(p,578n),N.add_assoc(p,348n,230n)),
    Equal.cong(Nat,Nat,n => Nat.add(n,230n),Nat.add(p,348n),r,z_move))
  +hi = N.add_mul(q,2n,289n)
  +lead = Cell.le_left_at(Nat.add(p,578n),Nat.add(r,230n),Nat.add(r,277n),lo,N.add_le_add_left(230n,277n,r,{==}))
  Signed.cancel(p,t,578n,N.le_trans(Nat.add(p,578n),Nat.add(r,277n),Nat.add(t,578n),lead,
    Cell.le_right_at(Nat.add(r,277n),lim,Nat.add(t,578n),hi,proof)))

def high_ledger(+z: Nat,+q: Nat,
    proof: N.le(Nat.mul(Nat.add(q,1n),103n),Nat.add(Nat.mul(z,31n),127n))) -> N.le(Nat.mul(q,103n),Nat.mul(31n,1n+z)):
  +p = Nat.mul(q,103n)
  +t = Nat.mul(z,31n)
  +v = Nat.mul(31n,1n+z)
  +m = Nat.mul(Nat.add(q,1n),103n)
  +lo = N.add_mul(q,1n,103n)
  +hi = Equal.trans(Nat,Nat.add(t,134n),Nat.add(Nat.add(31n,t),103n),Nat.add(v,103n),
    Equal.trans(Nat,Nat.add(t,134n),Nat.add(Nat.add(t,31n),103n),Nat.add(Nat.add(31n,t),103n),
      Equal.sym(Nat,Nat.add(Nat.add(t,31n),103n),Nat.add(t,134n),N.add_assoc(t,31n,103n)),
      Equal.cong(Nat,Nat,n => Nat.add(n,103n),Nat.add(t,31n),Nat.add(31n,t),N.add_comm(t,31n))),
    Equal.cong(Nat,Nat,n => Nat.add(n,103n),Nat.add(31n,t),v,N.mul_comm(1n+z,31n)))
  +b = N.le_trans(m,Nat.add(t,127n),Nat.add(t,134n),proof,N.add_le_add_left(127n,134n,t,{==}))
  Signed.cancel(p,v,103n,Cell.le_left_at(Nat.add(p,103n),m,Nat.add(v,103n),Equal.sym(Nat,m,Nat.add(p,103n),lo),
    Cell.le_right_at(m,Nat.add(t,134n),Nat.add(v,103n),hi,b)))

def add_key(+q: Nat,+k: Nat,+i: Nat,idx: {k == Nat.add(q,70n) : Nat},sum: {Nat.add(i,k) == 768n : Nat}) -> {Nat.add(q,i) == 698n : Nat}:
  +t = Nat.add(q,i)
  +a = Nat.add(t,70n)
  +eq = Equal.trans(Nat,a,Nat.add(Nat.add(i,q),70n),768n,
    Equal.cong(Nat,Nat,n => Nat.add(n,70n),t,Nat.add(i,q),N.add_comm(q,i)),
    Equal.trans(Nat,Nat.add(Nat.add(i,q),70n),Nat.add(i,Nat.add(q,70n)),768n,N.add_assoc(i,q,70n),
      Equal.trans(Nat,Nat.add(i,Nat.add(q,70n)),Nat.add(i,k),768n,
        Equal.cong(Nat,Nat,n => Nat.add(i,n),Nat.add(q,70n),k,Equal.sym(Nat,k,Nat.add(q,70n),idx)),sum)))
  N.add_left_cancel(70n,t,698n,Equal.trans(Nat,Nat.add(70n,t),a,Nat.add(70n,698n),N.add_comm(70n,t),eq))

type Scale<-i: Nat,-z: Nat,-full: Nat> is Data:
  Scale{lower: N.le(full,Nat.mul(L.pow2(1n+z),Nat.pow(10n,i))),
    upper: N.le(Nat.mul(L.pow2(z),Nat.pow(10n,i)),Nat.mul(L.pow2(4n),full))}

def scale(+base: Nat,+cap: Nat,+z: Nat,+q: Nat,+i: Nat,+w: Nat,+full: Nat,+radix: Fix.Radix<base,cap>,
    idx: {Nat.pow(10n,Nat.add(q,i)) == full : Nat},shift: {Nat.add(w,4n) == z : Nat},
    low: N.le(Nat.mul(q,103n),Nat.mul(31n,1n+z)),hi: N.le(Nat.mul(w,87n),Nat.mul(289n,q))) -> Scale<i,z,full>:
  +tenq = Nat.pow(10n,q)
  +teni = Nat.pow(10n,i)
  +binw = L.pow2(w)
  +bin4 = L.pow2(4n)
  +bz = L.pow2(z)
  +e = Equal.trans(Nat,Nat.mul(tenq,teni),Nat.pow(10n,Nat.add(q,i)),full,
    Equal.sym(Nat,Nat.pow(10n,Nat.add(q,i)),Nat.mul(tenq,teni),Decimal.power_add(q,i)),idx)
  +a = N.mul_le_mul_right(tenq,L.pow2(1n+z),teni,Cross.dec_to_bin(base,cap,q,1n+z,radix,low))
  +b = N.mul_le_mul_right(binw,tenq,teni,Cross.bin_to_dec(base,cap,w,q,radix,hi))
  +grow = Cell.times_right_le(Nat.mul(binw,teni),Nat.mul(tenq,teni),bin4,b)
  +rhs = Cell.le_right_at(Nat.mul(bin4,Nat.mul(binw,teni)),Nat.mul(bin4,Nat.mul(tenq,teni)),Nat.mul(bin4,full),
    Equal.cong(Nat,Nat,n => Nat.mul(bin4,n),Nat.mul(tenq,teni),full,e),grow)
  +power = Equal.trans(Nat,Nat.mul(bin4,binw),Nat.mul(binw,bin4),bz,N.mul_comm(bin4,binw),WordRoom.split_power(w,4n,z,shift))
  +left = Equal.trans(Nat,Nat.mul(bz,teni),Nat.mul(Nat.mul(bin4,binw),teni),Nat.mul(bin4,Nat.mul(binw,teni)),
    Equal.cong(Nat,Nat,n => Nat.mul(n,teni),bz,Nat.mul(bin4,binw),Equal.sym(Nat,Nat.mul(bin4,binw),bz,power)),N.mul_assoc(bin4,binw,teni))
  Scale{Cell.le_left_at(full,Nat.mul(tenq,teni),Nat.mul(L.pow2(1n+z),teni),Equal.sym(Nat,Nat.mul(tenq,teni),full,e),a),
    Cell.le_left_at(Nat.mul(bz,teni),Nat.mul(bin4,Nat.mul(binw,teni)),Nat.mul(bin4,full),left,rhs)}

def native_at(+base: Nat,+cap: Nat,+x: U32,+i: U32,+full: Nat,+radix: Fix.Radix<base,cap>,
    power: @+j: Nat -> {j == 698n : Nat} -> {Nat.pow(10n,j) == full : Nat},
    rank: {Nat.add(U32.to_nat(i),U32.to_nat(Word.estimate(78913,x))) == 768n : Nat},
    both: Margin.Between<Nat.add(U32.to_nat(Word.quotient(78913,x)),2n),Nat.add(U32.to_nat(x),24n),289n,87n,277n,578n> &
      Margin.Between<Nat.add(U32.to_nat(Word.quotient(78913,x)),1n),Nat.add(U32.to_nat(x),24n),103n,31n,0n,127n>,
    index: {U32.to_nat(Word.estimate(78913,x)) == Nat.add(U32.to_nat(Word.quotient(78913,x)),70n) : Nat}) -> Scale<U32.to_nat(i),Nat.add(U32.to_nat(x),24n),full>:
  (lower,upper) = both
  Margin.Between{lo,_} = lower
  Margin.Between{_,hi} = upper
  +v = U32.to_nat(x)
  +z = Nat.add(v,24n)
  +w = Nat.sub(z,4n)
  +q = U32.to_nat(Word.quotient(78913,x))
  +room = N.le_trans(4n,24n,z,{==},N.le_add_left(24n,v))
  +shift = N.sub_add_cancel(z,4n,room)
  +key = add_key(q,U32.to_nat(Word.estimate(78913,x)),U32.to_nat(i),index,rank)
  +idx = power(Nat.add(q,U32.to_nat(i)),key)
  low_proof : N.le(Nat.mul(q,103n),Nat.mul(31n,1n+z)) = high_ledger(z,q,hi)
  high_proof = Cell.le_right_at(Nat.mul(w,87n),Nat.mul(q,289n),Nat.mul(289n,q),N.mul_comm(q,289n),low_ledger(z,q,w,shift,lo))
  scale(base,cap,z,q,U32.to_nat(i),w,full,radix,idx,shift,low_proof,high_proof)

def power_at(+a: Nat,+b: Nat,+v: Nat,e: {a == b : Nat},rank: {Nat.pow(10n,b) == v : Nat}) -> {Nat.pow(10n,a) == v : Nat}:
  %Equal.sym(Nat,a,b,e) : {Nat.pow(10n,_) == v : Nat}
  rank

def index_of(+x: U32,+unit: Nat,p: Word.Estimate<78913,x,unit>) ->
    {U32.to_nat(Word.estimate(78913,x)) == Nat.add(U32.to_nat(Word.quotient(78913,x)),70n) : Nat}:
  Word.Estimate{_,_,index} = p
  index

def native(+base: Nat,+cap: Nat,+x: U32,+i: U32,+full: Nat,radix: Fix.Radix<base,cap>,full_eq: {Nat.pow(10n,698n) == full : Nat},+fit: N.le(U32.to_nat(x),2099n),
    rank: {Nat.add(U32.to_nat(i),U32.to_nat(Word.estimate(78913,x))) == 768n : Nat}) -> Scale<U32.to_nat(i),Nat.add(U32.to_nat(x),24n),full>:
  native_at(base,cap,x,i,full,radix,j => e => power_at(j,698n,full,e,full_eq),rank,Est.bounds(x,fit),index_of(x,L.pow2(18n),WordRoom.shipped(x,fit)))
