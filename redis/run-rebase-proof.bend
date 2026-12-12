import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./driver-rebase-proof.bend as Driver
import ./blob-rebase-proof.bend as Blob
import ./transition-rebase-proof.bend as Step
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def active(st: R.St) -> Bool:
  match st:
    case R.SHead{i,stack}: True{}
    case R.SLine{t,i,s,stack}: True{}
    case R.SBlob{k,n,i,stack}: True{}
    case R.SDone{v,i,stack}: True{}
    case _: False{}

def buf(r: Bytes.Bytes & R.St) -> Bytes.Bytes:
  (b,s) = r
  b

def state(r: Bytes.Bytes & R.St) -> R.St:
  (b,s) = r
  s

def pair(r: Bytes.Bytes & R.St) -> {r == (buf(r),state(r)) : Bytes.Bytes & R.St}:
  (b,s) = r
  {==}

def step_shape(-r: Bytes.Bytes & R.St,-b: Bytes.Bytes,h: {buf(r) == b : Bytes.Bytes}) ->
    {r == (b,state(r)) : Bytes.Bytes & R.St}:
  Equal.trans(Bytes.Bytes & R.St,r,(buf(r),state(r)),(b,state(r)),pair(r),
    Equal.cong(Bytes.Bytes,Bytes.Bytes & R.St,a => (a,state(r)),buf(r),b,h))

def Conditions(fuel: Nat,-st: R.St,+len: U32,+tree: Tree.Tree<U32>,+cut: U32) -> Type:
  match fuel:
    case 0n: Unit
    case 1n+f:
      match active(st):
        case False{}: Unit
        case True{}:
          Step.Ready(st,len,cut) & {buf(Step.step(st,D.Buf(len,tree))) == D.Buf(len,tree) : Bytes.Bytes} &
            Conditions(f,state(Step.step(st,D.Buf(len,tree))),len,tree,cut)

def push(+f: Nat,-before: Bytes.Bytes & R.St,-after: Bytes.Bytes & R.St,-b: Bytes.Bytes,+cut: U32,
    -plain: Bytes.Bytes & R.St,
    left: {before == plain : Bytes.Bytes & R.St},
    right: {Driver.buffer_shift(b,plain,cut) == after : Bytes.Bytes & R.St},
    tail: {Driver.buffer_shift(b,R.run.state(f,plain),cut) == R.run.state(f,Driver.buffer_shift(b,plain,cut)) : Bytes.Bytes & R.St}) ->
    {Driver.buffer_shift(b,R.run.state(f,before),cut) == R.run.state(f,after) : Bytes.Bytes & R.St}:
  %Equal.sym(Bytes.Bytes & R.St,before,plain,left) :
    {Driver.buffer_shift(b,R.run.state(f,_),cut) == R.run.state(f,after) : Bytes.Bytes & R.St}
  %right : {Driver.buffer_shift(b,R.run.state(f,plain),cut) == R.run.state(f,_) : Bytes.Bytes & R.St}
  tail

def shape_right(-b: Bytes.Bytes,+cut: U32,-r: Bytes.Bytes & R.St,-s: Bytes.Bytes & R.St,-q: Bytes.Bytes & R.St,
    shape: {r == q : Bytes.Bytes & R.St},step: {Driver.buffer_shift(b,r,cut) == s : Bytes.Bytes & R.St}) ->
    {Driver.buffer_shift(b,q,cut) == s : Bytes.Bytes & R.St}:
  %shape : {Driver.buffer_shift(b,_,cut) == s : Bytes.Bytes & R.St}
  step

def run(fuel: Nat,st: R.St,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,
    +cut: U32,+prior: String,+limit: Nat,+env: Blob.Compacted<old,a,len,b,prior,limit>,
    +prefix: {U32.to_nat(cut) == String.length(prior) : Nat},+width: N.lt(2n,limit),path: Conditions(fuel,st,old,a,cut)) ->
    {Driver.buffer_shift(D.Buf(len,b),R.run.state(fuel,(D.Buf(old,a),st)),cut) ==
      R.run.state(fuel,(D.Buf(len,b),Driver.shifted(st,cut))) : Bytes.Bytes & R.St}:
  match fuel st:
    case 0n _: {==}
    case 1n+f R.SOk{v,i}: {==}
    case 1n+f R.SWait{s}: {==}
    case 1n+f R.SBad{}: {==}
    case 1n+f R.SMore{}: {==}
    case 1n+f R.SHead{+i,stack}:
      -s = R.SHead{i,stack}
      -b1 = D.Buf(old,a)
      -b2 = D.Buf(len,b)
      -r = Step.step(s,b1)
      -q = (b1,state(r))
      (ready,+copy,more) = path
      +eq = step_shape(r,b1,copy)
      +short = shape_right(b2,cut,r,Step.step(Driver.shifted(s,cut),b2),q,eq,
        Step.rebase(s,old,a,len,b,cut,prior,limit,env,prefix,width,ready))
      push(f,r,Step.step(Driver.shifted(s,cut),b2),b2,cut,q,eq,short,
        run(f,state(r),old,a,len,b,cut,prior,limit,env,prefix,width,more))
    case 1n+f R.SLine{+t,+i,+scan,stack}:
      -s = R.SLine{t,i,scan,stack}
      -b1 = D.Buf(old,a)
      -b2 = D.Buf(len,b)
      -r = Step.step(s,b1)
      -q = (b1,state(r))
      (ready,+copy,more) = path
      +eq = step_shape(r,b1,copy)
      +short = shape_right(b2,cut,r,Step.step(Driver.shifted(s,cut),b2),q,eq,
        Step.rebase(s,old,a,len,b,cut,prior,limit,env,prefix,width,ready))
      push(f,r,Step.step(Driver.shifted(s,cut),b2),b2,cut,q,eq,short,
        run(f,state(r),old,a,len,b,cut,prior,limit,env,prefix,width,more))
    case 1n+f R.SBlob{+k,+n,+i,stack}:
      -s = R.SBlob{k,n,i,stack}
      -b1 = D.Buf(old,a)
      -b2 = D.Buf(len,b)
      -r = Step.step(s,b1)
      -q = (b1,state(r))
      (ready,+copy,more) = path
      +eq = step_shape(r,b1,copy)
      +short = shape_right(b2,cut,r,Step.step(Driver.shifted(s,cut),b2),q,eq,
        Step.rebase(s,old,a,len,b,cut,prior,limit,env,prefix,width,ready))
      push(f,r,Step.step(Driver.shifted(s,cut),b2),b2,cut,q,eq,short,
        run(f,state(r),old,a,len,b,cut,prior,limit,env,prefix,width,more))
    case 1n+f R.SDone{v,+i,stack}:
      -s = R.SDone{v,i,stack}
      -b1 = D.Buf(old,a)
      -b2 = D.Buf(len,b)
      -r = Step.step(s,b1)
      -q = (b1,state(r))
      (ready,copy,more) = path
      +eq = step_shape(r,b1,copy)
      +short = shape_right(b2,cut,r,Step.step(Driver.shifted(s,cut),b2),q,eq,
        Step.rebase(s,old,a,len,b,cut,prior,limit,env,prefix,width,ready))
      push(f,r,Step.step(Driver.shifted(s,cut),b2),b2,cut,q,eq,short,
        run(f,state(r),old,a,len,b,cut,prior,limit,env,prefix,width,more))
