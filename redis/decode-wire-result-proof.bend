import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./trace-buffer-proof.bend as B
import ./roundtrip-packed-proof.bend as Pack
import ./decode-wire-line-proof.bend as Line
import ./decode-wire-cursor-proof.bend as C
import ./decode-wire-terminal-proof.bend as End
import ./decode-wire-path-proof.bend as Path
import ./decode-wire-forest-proof.bend as Walk
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def last(+len: U32,+a: Tree.Tree<U32>,+wire: String,+limit: Nat,+env: C.Buffer<len,a,limit>,+eq: {B.Text(len,a) == wire : String}) -> {C.pos(wire) == len : U32}:
  +split : {wire ++ "" == B.Text(len,a) : String} =
    Equal.trans(String,wire ++ "",wire,B.Text(len,a),P.append_nil(wire),Equal.sym(String,B.Text(len,a),wire,eq))
  +wlen : {String.length(wire) == U32.to_nat(len) : Nat} = (
    %eq : {String.length(_) == U32.to_nat(len) : Nat}
    C.length(len,a,limit,env))
  +at = C.offset(wire,"",len,a,limit,env,split)
  L.u32_to_nat_inj(C.pos(wire),len,Equal.trans(Nat,U32.to_nat(C.pos(wire)),String.length(wire),U32.to_nat(len),
    Equal.sym(Nat,String.length(wire),U32.to_nat(C.pos(wire)),at),wlen))

def finish(+len: U32,+a: Tree.Tree<U32>,+i: U32,+limit: Nat,+cap: Line.Capacity<limit>,valid: B.Valid<len,a,limit>,width: N.lt(2n,limit),
    -v: R.Val,ep: {i == len : U32},
    path: Walk.Road((D.Buf(len,a),R.SHead{0,Nil{}}),(D.Buf(len,a),R.SDone{v,i,Nil{}}))) ->
    {R.decode(D.Buf(len,a),0) == (D.Buf(len,a),R.Reply{v,len}) : Bytes.Bytes & R.Step}:
  (+steps,p) = path
  +n = Nat.add(steps,1n)
  -initial : Path.Phase = (D.Buf(len,a),R.SHead{0,Nil{}})
  -before : Path.Phase = (D.Buf(len,a),R.SDone{v,i,Nil{}})
  -done : Path.Phase = (D.Buf(len,a),R.SOk{v,i})
  -after : Path.Phase = (D.Buf(len,a),R.SOk{v,len})
  reached : Path.Reached(n,initial,after) =
    (%ep : Path.Reached(n,initial,(D.Buf(len,a),R.SOk{v,_})); Path.join(steps,1n,initial,before,done,p,Path.settle(D.Buf(len,a),v,i,Nil{})))
  End.decode(len,a,limit,cap,valid,width,n,v,reached)
