import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./blob-step-append-proof.bend as Move
import ./blob-prefix-proof.bend as Blob
import ./head-invariant-proof.bend as Head
import ./transition-invariant-proof.bend as Inv
import ./transition-rebase-proof.bend as Step
import ./run-invariant-proof.bend as Run
import ./run-append-proof.bend as Append
import ./run-fuel-proof.bend as Fuel
import ./decoder-entry-proof.bend as E
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def endpoint(s: R.St) -> U32:
  match s:
    case R.SOk{v,i}: i
    case _: 0

def state(r: Bytes.Bytes & R.St) -> R.St:
  (b,s) = r
  s

def upper(s: R.St,+len: U32,h: Step.Ready(s,len,0)) -> N.le(U32.to_nat(endpoint(s)),U32.to_nat(len)):
  match s:
    case R.SOk{v,+i}:
      Step.Cursor{lower,hi} = h
      hi
    case R.SHead{i,stack}: N.zero_le(U32.to_nat(len))
    case R.SLine{t,i,scan,stack}: N.zero_le(U32.to_nat(len))
    case R.SBlob{k,n,i,stack}: N.zero_le(U32.to_nat(len))
    case R.SDone{v,i,stack}: N.zero_le(U32.to_nat(len))
    case R.SWait{st}: N.zero_le(U32.to_nat(len))
    case R.SMore{}: N.zero_le(U32.to_nat(len))
    case R.SBad{}: N.zero_le(U32.to_nat(len))

def waiting(s: R.St,-b: Bytes.Bytes,phase: {Move.waiting(s) == True{} : Bool}) ->
    {R.run.step((b,s)) == (b,R.More{}) : Bytes.Bytes & R.Step}:
  match s:
    case R.SOk{v,i}: Empty.absurd({R.run.step((b,R.SOk{v,i})) == (b,R.More{}) : Bytes.Bytes & R.Step},Fuel.contradiction(phase))
    case R.SBad{}: Empty.absurd({R.run.step((b,R.SBad{})) == (b,R.More{}) : Bytes.Bytes & R.Step},Fuel.contradiction(phase))
    case R.SHead{i,stack}: {==}
    case R.SLine{t,i,scan,stack}: {==}
    case R.SBlob{k,n,i,stack}: {==}
    case R.SDone{v,i,stack}: {==}
    case R.SWait{st}: {==}
    case R.SMore{}: {==}

def after(-s: R.St,+old: U32,+len: U32,eq: {endpoint(s) == len : U32},
    bound: N.le(U32.to_nat(endpoint(s)),U32.to_nat(old)),short: N.lt(U32.to_nat(old),U32.to_nat(len))) -> Empty:
  +o = U32.to_nat(old)
  +n = U32.to_nat(len)
  +near : N.le(n,o) = (%eq : N.le(U32.to_nat(_),o); bound)
  N.lt_irrefl(o)(N.lt_of_lt_of_le(o,n,o,short,near))

def conclude(+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,-older: Bytes.Bytes & R.St,-newer: Bytes.Bytes & R.St,
    replayed: Append.Replay<D.Buf(old,a),D.Buf(len,b),older,newer>,
    -v: R.Val,got: {newer == (D.Buf(len,b),R.SOk{v,len}) : Bytes.Bytes & R.St},
    w: Inv.Follows(older,old,a,0),short: N.lt(U32.to_nat(old),U32.to_nat(len))) ->
    {R.run.step(older) == (D.Buf(old,a),R.More{}) : Bytes.Bytes & R.Step}:
  match replayed:
    case Append.Unchanged{exact}:
      (s,(old_s,ready)) = w
      -q = D.Buf(len,b)
      -ok : Bytes.Bytes & R.St = (q,R.SOk{v,len})
      -p : Bytes.Bytes & R.St = (q,s)
      +same : {p == newer : Bytes.Bytes & R.St} = (%old_s : {D.replace_buffer(q,_) == newer : Bytes.Bytes & R.St}; exact)
      +st_eq = Equal.cong(Bytes.Bytes & R.St,U32,x => endpoint(state(x)),p,ok,Equal.trans(Bytes.Bytes & R.St,p,newer,ok,same,got))
      Empty.absurd({R.run.step(older) == (D.Buf(old,a),R.More{}) : Bytes.Bytes & R.Step},
        after(s,old,len,st_eq,upper(s,old,ready),short))
    case Append.Resumed{paused,fuel,phase,park,run}:
      (s,(+old_s,ready)) = w
      -p = D.Buf(old,a)
      -x : Bytes.Bytes & R.St = (p,s)
      -y : Bytes.Bytes & R.St = (p,paused)
      +eq = Equal.cong(Bytes.Bytes & R.St,Bool,r => Move.waiting(state(r)),y,x,
        Equal.trans(Bytes.Bytes & R.St,y,older,x,Equal.sym(Bytes.Bytes & R.St,older,y,park),old_s))
      +known : {Move.waiting(s) == True{} : Bool} = (%eq : {_ == True{} : Bool}; phase)
      %Equal.sym(Bytes.Bytes & R.St,older,x,old_s) : {R.run.step(_) == (p,R.More{}) : Bytes.Bytes & R.Step}
      waiting(s,p,known)

def prefix(+fuel: Nat,+extra: Nat,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+count: Nat,+limit: Nat,
    +env: Blob.Extension<old,a,len,b,tail,limit>,+width: N.lt(2n,limit),nonempty: {String.length(tail) == 1n+count : Nat},
    -v: R.Val,+halted: {Fuel.halted(fuel,(D.Buf(old,a),R.SHead{0,Nil{}})) == True{} : Bool},
    short: N.lt(U32.to_nat(old),U32.to_nat(len)),
    got: {R.run(Nat.add(fuel,extra),(D.Buf(len,b),R.SHead{0,Nil{}})) == (D.Buf(len,b),R.Reply{v,len}) : Bytes.Bytes & R.Step}) ->
    {R.run(fuel,(D.Buf(old,a),R.SHead{0,Nil{}})) == (D.Buf(old,a),R.More{}) : Bytes.Bytes & R.Step}:
  -l = R.run.state(fuel,(D.Buf(old,a),R.SHead{0,Nil{}}))
  -r = R.run.state(Nat.add(fuel,extra),(D.Buf(len,b),R.SHead{0,Nil{}}))
  +at : Step.Cursor<0,old,0> = Step.Cursor{{==},N.zero_le(U32.to_nat(old))}
  conclude(old,a,len,b,l,r,Append.run(fuel,R.SHead{0,Nil{}},extra,old,a,len,b,0,tail,count,limit,env,width,nonempty,at,halted),
    v,E.unpack_success(R.run.state(Nat.add(fuel,extra),(D.Buf(len,b),R.SHead{0,Nil{}})),D.Buf(len,b),v,len,got),
    Run.run(fuel,R.SHead{0,Nil{}},old,a,0,limit,Append.shape(old,a,len,b,tail,limit,env,width),at),short)
