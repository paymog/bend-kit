import Base
import ./pure.bend as R
import ./transition-rebase-proof.bend as Step
import ./head-step-append-proof.bend as H
import ../lemmas/lemmas.bend as Max
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cursor(+i: U32,+old: U32,+len: U32,+cut: U32,larger: N.le(U32.to_nat(old),U32.to_nat(len)),c: Step.Cursor<i,old,cut>) ->
    Step.Cursor<i,len,cut>:
  Step.Cursor{lower,upper} = c
  Step.Cursor{lower,N.le_trans(U32.to_nat(i),U32.to_nat(old),U32.to_nat(len),upper,larger)}

def predecessor(+old: U32,+len: U32,+larger: N.le(U32.to_nat(old),U32.to_nat(len)),+positive: N.le(1n,U32.to_nat(old))) ->
    N.le(U32.to_nat(U32.sub(old,1)),U32.to_nat(U32.sub(len,1))):
  +x = U32.to_nat(old)
  +y = U32.to_nat(len)
  +z = U32.to_nat(1)
  +next = N.le_trans(z,x,y,positive,larger)
  %Equal.sym(Nat,U32.to_nat(U32.sub(old,1)),Nat.sub(x,z),L.u32_sub_nat(old,1,positive)) : N.le(_,U32.to_nat(U32.sub(len,1)))
  %Equal.sym(Nat,U32.to_nat(U32.sub(len,1)),Nat.sub(y,z),L.u32_sub_nat(len,1,next)) : N.le(Nat.sub(x,z),_)
  N.sub_le_sub_right(x,y,larger,z)

def cap(+i: U32,+scan: U32,+old: U32,+len: U32,
    larger: N.le(U32.to_nat(old),U32.to_nat(len)),positive: N.le(1n,U32.to_nat(old)),
    nearby: N.le(U32.to_nat(scan),U32.to_nat(U32.max(i,U32.sub(old,1))))) ->
    N.le(U32.to_nat(scan),U32.to_nat(U32.max(i,U32.sub(len,1)))):
  +p = U32.sub(old,1)
  +q = U32.sub(len,1)
  +s = U32.max(i,p)
  +t = U32.max(i,q)
  +side = N.le_trans(U32.to_nat(p),U32.to_nat(q),U32.to_nat(t),predecessor(old,len,larger,positive),H.to_nat_le(q,t,Max.u32_le_max_r(i,q)))
  N.le_trans(U32.to_nat(scan),U32.to_nat(s),U32.to_nat(t),nearby,
    H.to_nat_le(s,t,Max.u32_max_le(i,p,t,Max.u32_le_max_l(i,q),H.to_word_le(p,t,side))))

def valid(st: R.St,+old: U32,+len: U32,+cut: U32,+larger: N.le(U32.to_nat(old),U32.to_nat(len)),ready: Step.Ready(st,old,cut)) ->
    Step.Ready(st,len,cut):
  match st:
    case R.SHead{+i,stack}: cursor(i,old,len,cut,larger,ready)
    case R.SDone{v,+i,stack}: cursor(i,old,len,cut,larger,ready)
    case R.SOk{v,+i}: cursor(i,old,len,cut,larger,ready)
    case R.SBlob{+k,+n,+i,stack}:
      Step.BlobReady{kind,tag,bound,at} = ready
      Step.BlobReady{kind,tag,bound,cursor(i,old,len,cut,larger,at)}
    case R.SLine{+t,+i,+scan,stack}:
      Step.LineReady{+inside,start,look,nearby,known} = ready
      +x = U32.to_nat(i)
      +y = U32.to_nat(old)
      +positive = N.le_trans(1n,1n+x,y,N.succ_le_succ(0n,x,N.zero_le(x)),N.succ_le_of_lt(x,y,inside))
      Step.LineReady{N.lt_of_lt_of_le(x,y,U32.to_nat(len),inside,larger),start,look,cap(U32.add(i,1),scan,old,len,larger,positive,nearby),known}
    case R.SWait{s}: valid(s,old,len,cut,larger,ready)
    case R.SBad{}: ready
    case R.SMore{}: ready
