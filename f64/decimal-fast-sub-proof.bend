import Base
import ./f64.bend as F
import ./decimal-fast-div10-proof.bend as D
import ./decimal-nearest-proof.bend as W
import ./decimal-sub-proof.bend as Sub
import ./decimal-printer-offset-proof.bend as Offset
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def join_at(+base: Nat,+a: Nat,+b: Nat,+r: Nat,+y: Nat,+k: Nat,
    head: {Nat.add(a,1n) == b : Nat},tail: {Nat.add(r,k) == Nat.add(y,base) : Nat}) -> {Nat.add(D.push(base,a,r),k) == D.push(base,b,y) : Nat}:
  +u = Nat.mul(a,base)
  +v = Nat.mul(b,base)
  +t = Nat.add(y,base)
  +mid = Nat.add(u,t)
  +last = D.push(base,b,y)
  +bubble = Equal.cong(Nat,Nat,j => Nat.add(u,j),t,Nat.add(base,y),N.add_comm(y,base))
  +carry = Equal.trans(Nat,Nat.add(u,base),Nat.mul(Nat.add(a,1n),base),v,
    Equal.trans(Nat,Nat.add(u,base),Nat.add(u,Nat.mul(1n,base)),Nat.mul(Nat.add(a,1n),base),
      Equal.cong(Nat,Nat,j => Nat.add(u,j),base,Nat.mul(1n,base),Equal.sym(Nat,Nat.mul(1n,base),base,N.one_mul(base))),
      Equal.sym(Nat,Nat.mul(Nat.add(a,1n),base),Nat.add(u,Nat.mul(1n,base)),N.add_mul(a,1n,base))),
    Equal.cong(Nat,Nat,j => Nat.mul(j,base),Nat.add(a,1n),b,head))
  Equal.trans(Nat,Nat.add(D.push(base,a,r),k),Nat.add(u,Nat.add(r,k)),last,N.add_assoc(u,r,k),
    Equal.trans(Nat,Nat.add(u,Nat.add(r,k)),mid,last,Equal.cong(Nat,Nat,j => Nat.add(u,j),Nat.add(r,k),t,tail),
      Equal.trans(Nat,mid,Nat.add(u,Nat.add(base,y)),last,bubble,
        Equal.trans(Nat,Nat.add(u,Nat.add(base,y)),Nat.add(Nat.add(u,base),y),last,Equal.sym(Nat,Nat.add(Nat.add(u,base),y),Nat.add(u,Nat.add(base,y)),N.add_assoc(u,base,y)),
          Equal.cong(Nat,Nat,j => Nat.add(j,y),Nat.add(u,base),v,carry)))))

def head_positive(h: Nat,+y: Nat,+k: Nat,+base: Nat,low: N.lt(y,k),room: N.le(k,D.push(base,h,y))) -> N.le(1n,h):
  match h:
    case 0n: Empty.absurd(N.le(1n,0n),N.lt_irrefl(y)(N.lt_of_lt_of_le(y,k,y,low,room)))
    case 1n+p: N.succ_le_succ(0n,p,N.zero_le(p))

def borrowed(+h: U32,+l: U32,+sub: U32,+cap: Nat,word: {L.pow2(32n) == cap : Nat},
    +borrow: N.lt(U32.to_nat(l),U32.to_nat(sub)),k_room: N.le(U32.to_nat(sub),cap),fit: N.le(U32.to_nat(sub),W.rank(cap,F.W2{h,l}))) ->
    {Nat.add(W.rank(cap,F.W2{U32.sub(U32.sub(h,0),1),U32.sub(l,sub)}),U32.to_nat(sub)) == W.rank(cap,F.W2{h,l}) : Nat}:
  +a = U32.to_nat(h)
  +b = U32.to_nat(l)
  +k = U32.to_nat(sub)
  +hi = U32.sub(U32.sub(h,0),1)
  +lo = U32.sub(l,sub)
  +hi_fit = head_positive(a,b,k,cap,borrow,fit)
  +lo_fit = N.le_trans(k,cap,Nat.add(b,cap),k_room,N.le_add_left(cap,b))
  +hi_eq = Sub.word_sub(h,0,1,a,{==},hi_fit)
  +lo_eq = Equal.trans(Nat,U32.to_nat(lo),Nat.sub(Nat.add(b,L.pow2(32n)),k),Nat.sub(Nat.add(b,cap),k),L.u32_sub_wrap(l,sub,borrow),
    Equal.cong(Nat,Nat,j => Nat.sub(Nat.add(b,j),k),L.pow2(32n),cap,word))
  +hi_sum = Equal.trans(Nat,Nat.add(U32.to_nat(hi),1n),Nat.add(Nat.sub(a,1n),1n),a,
    Equal.cong(Nat,Nat,j => Nat.add(j,1n),U32.to_nat(hi),Nat.sub(a,1n),hi_eq),N.sub_add_cancel(a,1n,hi_fit))
  +lo_sum = Equal.trans(Nat,Nat.add(U32.to_nat(lo),k),Nat.add(Nat.sub(Nat.add(b,cap),k),k),Nat.add(b,cap),
    Equal.cong(Nat,Nat,j => Nat.add(j,k),U32.to_nat(lo),Nat.sub(Nat.add(b,cap),k),lo_eq),N.sub_add_cancel(Nat.add(b,cap),k,lo_fit))
  join_at(cap,U32.to_nat(hi),a,U32.to_nat(lo),b,k,hi_sum,lo_sum)

def no_borrow(+h: U32,+l: U32,+sub: U32,+cap: Nat,fit: N.le(U32.to_nat(sub),U32.to_nat(l))) ->
    {Nat.add(W.rank(cap,F.W2{U32.sub(U32.sub(h,0),0),U32.sub(l,sub)}),U32.to_nat(sub)) == W.rank(cap,F.W2{h,l}) : Nat}:
  +a = U32.to_nat(h)
  +k = U32.to_nat(sub)
  +b = U32.to_nat(l)
  +q = U32.to_nat(U32.sub(U32.sub(h,0),0))
  +r = U32.to_nat(U32.sub(l,sub))
  +hi = Equal.trans(Nat,q,Nat.sub(a,0n),a,Sub.word_sub(h,0,0,a,{==},N.zero_le(a)),N.sub_zero(a))
  +lo = Offset.difference(l,sub,fit)
  +u = Nat.mul(q,cap)
  Equal.trans(Nat,Nat.add(Nat.add(u,r),k),Nat.add(u,Nat.add(r,k)),D.push(cap,a,b),N.add_assoc(u,r,k),
    Equal.trans(Nat,Nat.add(u,Nat.add(r,k)),Nat.add(u,b),D.push(cap,a,b),Equal.cong(Nat,Nat,j => Nat.add(u,j),Nat.add(r,k),b,lo),
      Equal.cong(Nat,Nat,j => D.push(cap,j,b),q,a,hi)))

def native_branch(borrow: Bool,+cap: Nat,+h: U32,+l: U32,+sub: U32,word: {L.pow2(32n) == cap : Nat},
    fit: N.le(U32.to_nat(sub),W.rank(cap,F.W2{h,l})),k_room: N.le(U32.to_nat(sub),cap),flag: {Nat.is_lt(U32.to_nat(l),U32.to_nat(sub)) == borrow : Bool}) ->
    {Nat.add(W.rank(cap,F.W2{U32.sub(U32.sub(h,0),F.u01(borrow)),U32.sub(l,sub)}),U32.to_nat(sub)) == W.rank(cap,F.W2{h,l}) : Nat}:
  match borrow:
    case False{}: no_borrow(h,l,sub,cap,N.le_of_not_lt(U32.to_nat(l),U32.to_nat(sub),flag))
    case True{}: borrowed(h,l,sub,cap,word,flag,k_room,fit)

def native_at(+borrow: Bool,+cap: Nat,+h: U32,+l: U32,+sub: U32,word: {L.pow2(32n) == cap : Nat},
    fit: N.le(U32.to_nat(sub),W.rank(cap,F.W2{h,l})),k_room: N.le(U32.to_nat(sub),cap),+flag: {U32.is_lt(l,sub) == borrow : Bool}) ->
    {Nat.add(W.rank(cap,F.W2.sub(F.W2{h,l},F.W2{0,sub})),U32.to_nat(sub)) == W.rank(cap,F.W2{h,l}) : Nat}:
  %Equal.sym(Bool,U32.is_lt(l,sub),borrow,flag) : {Nat.add(W.rank(cap,F.W2{U32.sub(U32.sub(h,0),F.u01(_)),U32.sub(l,sub)}),U32.to_nat(sub)) == W.rank(cap,F.W2{h,l}) : Nat}
  +nat = Nat.is_lt(U32.to_nat(l),U32.to_nat(sub))
  native_branch(borrow,cap,h,l,sub,word,fit,k_room,Equal.trans(Bool,nat,U32.is_lt(l,sub),borrow,
    Equal.sym(Bool,U32.is_lt(l,sub),nat,L.u32_is_lt_nat(l,sub)),flag))

def native(+cap: Nat,w: F.W2,+sub: U32,word: {L.pow2(32n) == cap : Nat},fit: N.le(U32.to_nat(sub),W.rank(cap,w)),k_room: N.le(U32.to_nat(sub),cap)) ->
    {Nat.add(W.rank(cap,F.W2.sub(w,F.W2{0,sub})),U32.to_nat(sub)) == W.rank(cap,w) : Nat}:
  match w:
    case F.W2{+h,+l}: native_at(U32.is_lt(l,sub),cap,h,l,sub,word,fit,k_room,{==})
