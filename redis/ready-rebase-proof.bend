import Base
import ./pure.bend as R
import ./transition-rebase-proof.bend as Step
import ./driver-rebase-proof.bend as Driver
import ./head-rebase-proof.bend as Head
import ./head-step-rebase-proof.bend as HeadStep
import ./line-step-rebase-proof.bend as Line
import ./line-rebase-proof.bend as LineR
import ./blob-rebase-proof.bend as Blob
import ./rebase-search-proof.bend as Search
import ./depth-bound-proof.bend as Depth
import ./aggregate-finish-proof.bend as Agg
import bend-mathlib@0.8.0.0/nat.bend as N

def offset(+i: U32,+cut: U32,h: N.le(U32.to_nat(cut),U32.to_nat(i))) ->
    {U32.to_nat(i) == Nat.add(U32.to_nat(cut),U32.to_nat(U32.sub(i,cut))) : Nat}:
  +k = U32.to_nat(cut)
  +j = U32.to_nat(U32.sub(i,cut))
  Equal.sym(Nat,Nat.add(k,j),U32.to_nat(i),Search.offset_sum(i,cut,k,{==},h))

def cursor(+i: U32,+old: U32,+len: U32,+cut: U32,span: Step.Cursor<i,old,cut>,
    length: {U32.to_nat(old) == Nat.add(U32.to_nat(cut),U32.to_nat(len)) : Nat}) -> Step.Cursor<U32.sub(i,cut),len,0>:
  Step.Cursor{lower,hi} = span
  +j = U32.to_nat(U32.sub(i,cut))
  Step.Cursor{N.zero_le(j),Line.le_shift(U32.to_nat(i),U32.to_nat(old),j,U32.to_nat(len),U32.to_nat(cut),offset(i,cut,lower),length,hi)}

def positive(+i: U32,+len: U32,h: N.lt(U32.to_nat(i),U32.to_nat(len))) -> N.le(1n,U32.to_nat(len)):
  +p = U32.to_nat(i)
  +n = U32.to_nat(len)
  N.le_trans(1n,1n+p,n,N.succ_le_succ(0n,p,N.zero_le(p)),N.succ_le_of_lt(p,n,h))

def line(+t: U32,+i: U32,+scan: U32,+old: U32,+len: U32,+cut: U32,ready: Step.LineReady<t,i,scan,old,cut>,
    +length: {U32.to_nat(old) == Nat.add(U32.to_nat(cut),U32.to_nat(len)) : Nat}) ->
    Step.LineReady<t,U32.sub(i,cut),U32.sub(scan,cut),len,0>:
  Step.LineReady{+inside,+start,+look,cap,known} = ready
  +j = U32.sub(i,cut)
  +s = U32.sub(scan,cut)
  +k = U32.to_nat(cut)
  +first = offset(i,cut,start)
  +same = HeadStep.inside_shift(i,j,old,len,k,first,length)
  +in_new = Equal.trans(Bool,Nat.is_lt(U32.to_nat(j),U32.to_nat(len)),Nat.is_lt(U32.to_nat(i),U32.to_nat(old)),True{},
    Equal.sym(Bool,Nat.is_lt(U32.to_nat(i),U32.to_nat(old)),Nat.is_lt(U32.to_nat(j),U32.to_nat(len)),same),inside)
  +p = U32.add(i,1)
  +q = U32.add(j,1)
  +bound = N.le_trans(k,U32.to_nat(i),U32.to_nat(p),start,Line.next_index(i,old,inside))
  +scan_bound = N.le_trans(k,U32.to_nat(p),U32.to_nat(scan),bound,look)
  +at_scan = offset(scan,cut,scan_bound)
  +at_q = Blob.advance(i,j,1,old,len,k,first,LineR.one_room(i,old,inside),LineR.one_room(j,len,in_new))
  +old_last = U32.sub(old,1)
  +new_last = U32.sub(len,1)
  +at_last = Head.prev_offset(old,len,k,length,positive(i,old,inside),positive(j,len,in_new))
  +near = Line.le_shift(U32.to_nat(p),U32.to_nat(scan),U32.to_nat(q),U32.to_nat(s),k,at_q,at_scan,look)
  +far = Line.le_shift(U32.to_nat(scan),U32.to_nat(U32.max(p,old_last)),U32.to_nat(s),U32.to_nat(U32.max(q,new_last)),k,
    at_scan,Head.max_offset(k,p,old_last,q,new_last,at_q,at_last),cap)
  Step.LineReady{in_new,N.zero_le(U32.to_nat(j)),near,far,known}

def ready(s: R.St,+old: U32,+len: U32,+cut: U32,h: Step.Ready(s,old,cut),
    length: {U32.to_nat(old) == Nat.add(U32.to_nat(cut),U32.to_nat(len)) : Nat}) -> Step.Ready(Driver.shifted(s,cut),len,0):
  match s:
    case R.SHead{+i,stack}: cursor(i,old,len,cut,h,length)
    case R.SDone{v,+i,stack}: cursor(i,old,len,cut,h,length)
    case R.SOk{v,+i}: cursor(i,old,len,cut,h,length)
    case R.SLine{+t,+i,+scan,stack}: line(t,i,scan,old,len,cut,h,length)
    case R.SBlob{+k,+n,+i,stack}:
      Step.BlobReady{kind,tag,bound,p} = h
      Step.BlobReady{kind,tag,bound,cursor(i,old,len,cut,p,length)}
    case R.SWait{s1}: ready(s1,old,len,cut,h,length)
    case R.SBad{}: Unit{}
    case R.SMore{}: Unit{}

def depth(s: R.St,+old: U32,+cut: U32,ready: Step.Ready(s,old,cut),h: Depth.DepthBound(s,cut)) -> Depth.DepthBound(Driver.shifted(s,cut),0):
  match s:
    case R.SHead{+i,stack}:
      Step.Cursor{lower,hi} = ready
      Depth.shifted_cursor(cut,i,Agg.size(stack),lower,h)
    case R.SDone{v,+i,stack}:
      Step.Cursor{lower,hi} = ready
      Depth.shifted_cursor(cut,i,Agg.size(stack),lower,h)
    case R.SLine{t,+i,scan,stack}:
      Step.LineReady{inside,lower,look,cap,known} = ready
      Depth.shifted_cursor(cut,i,Agg.size(stack),lower,h)
    case R.SBlob{k,n,+i,stack}:
      Step.BlobReady{kind,tag,bound,p} = ready
      Step.Cursor{lower,hi} = p
      Depth.shifted_cursor(cut,i,Agg.size(stack),lower,h)
    case R.SWait{s1}: depth(s1,old,cut,ready,h)
    case R.SOk{v,i}: Unit{}
    case R.SBad{}: Unit{}
    case R.SMore{}: Unit{}
