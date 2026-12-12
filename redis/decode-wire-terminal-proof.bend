import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./trace-buffer-proof.bend as B
import ./decode-wire-line-proof.bend as Line
import ./decode-wire-path-proof.bend as Path
import ./blob-prefix-proof.bend as Blob
import ./fuel-adequacy-proof.bend as F
import ./fuel-credit-proof.bend as C
import ./run-fuel-proof.bend as Fuel
import ./head-invariant-proof.bend as Head
import ./transition-rebase-proof.bend as Step
import ./proper-prefix-proof.bend as Prefix
import ./decoder-entry-proof.bend as E
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def production(+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+cap: Line.Capacity<limit>,valid: B.Valid<len,a,limit>,width: N.lt(2n,limit)) ->
    F.Finished(E.decode_fuel(len),(D.Buf(len,a),R.SHead{0,Nil{}})):
  B.Valid{canon,size} = valid
  +n = U32.to_nat(len)
  +f = Nat.add(Nat.mul(n,2n),2n)
  %Equal.sym(Nat,E.decode_fuel(len),f,Prefix.decode_fuel(len)) : F.Finished(_,(D.Buf(len,a),R.SHead{0,Nil{}}))
  F.halt(f,R.SHead{0,Nil{}},len,a,0,limit,Head.Env{Blob.shape(len,a,canon),size,Line.capacity(limit,cap),width},
    Step.Cursor{{==},N.zero_le(n)},C.fresh(n))

def reply(+f: Nat,+steps: Nat,+len: U32,+a: Tree.Tree<U32>,-v: R.Val,+i: U32,
    done: F.Finished(f,(D.Buf(len,a),R.SHead{0,Nil{}})),
    reached: Path.Reached(steps,(D.Buf(len,a),R.SHead{0,Nil{}}),(D.Buf(len,a),R.SOk{v,i}))) ->
    {R.run(f,(D.Buf(len,a),R.SHead{0,Nil{}})) == (D.Buf(len,a),R.Reply{v,i}) : Bytes.Bytes & R.Step}:
  -init : Path.Phase = (D.Buf(len,a),R.SHead{0,Nil{}})
  -b : Bytes.Bytes = D.Buf(len,a)
  +later : {R.run.state(Nat.add(steps,1n),init) == (b,R.SOk{v,i}) : Path.Phase} = reached(1n)
  ok : Fuel.not_bad(R.run.state(Nat.add(steps,1n),init)) = (%Equal.sym(Path.Phase,R.run.state(Nat.add(steps,1n),init),(b,R.SOk{v,i}),later) : Fuel.not_bad(_); Unit{})
  +sum = Nat.add(f,Nat.add(steps,1n))
  +extra = Nat.add(steps,1n)
  +longer : {R.run.state(sum,init) == R.run.state(extra,init) : Path.Phase} = (
    %Equal.sym(Nat,sum,Nat.add(extra,f),N.add_comm(f,extra)) : {R.run.state(_,init) == R.run.state(extra,init) : Path.Phase}
    Fuel.extend(extra,f,(D.Buf(len,a),R.SHead{0,Nil{}}),ok))
  +shorter = Fuel.halted_extend(f,extra,(D.Buf(len,a),R.SHead{0,Nil{}}),done)
  +same = Equal.trans(Path.Phase,R.run.state(f,init),R.run.state(sum,init),R.run.state(extra,init),
    Equal.sym(Path.Phase,R.run.state(sum,init),R.run.state(f,init),shorter),longer)
  Equal.cong(Path.Phase,Bytes.Bytes & R.Step,R.run.step,R.run.state(f,init),(b,R.SOk{v,i}),
    Equal.trans(Path.Phase,R.run.state(f,init),R.run.state(extra,init),(b,R.SOk{v,i}),same,later))

def decode(+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+cap: Line.Capacity<limit>,valid: B.Valid<len,a,limit>,width: N.lt(2n,limit),
    +steps: Nat,-v: R.Val,reached: Path.Reached(steps,(D.Buf(len,a),R.SHead{0,Nil{}}),(D.Buf(len,a),R.SOk{v,len}))) ->
    {R.decode(D.Buf(len,a),0) == (D.Buf(len,a),R.Reply{v,len}) : Bytes.Bytes & R.Step}:
  reply(E.decode_fuel(len),steps,len,a,v,len,production(len,a,limit,cap,valid,width),reached)
