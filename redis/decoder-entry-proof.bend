import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./run-fuel-proof.bend as Fuel
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def accepted(r: Bytes.Bytes & R.Step) -> Bool:
  match r:
    case Tuple{b,R.Reply{v,i}}: True{}
    case _: False{}

def assert_bool(b: Bool) -> Type:
  match b:
    case False{}: Empty
    case True{}: Unit

def impossible(h: {False{} == True{} : Bool}) -> Empty:
  %Equal.sym(Bool,False{},True{},h) : assert_bool(_)
  Unit{}

def unpack(r: Bytes.Bytes & R.Step) -> Bytes.Bytes & R.St:
  match r:
    case Tuple{b,R.Reply{v,i}}: (b,R.SOk{v,i})
    case Tuple{b,R.More{}}: (b,R.SMore{})
    case Tuple{b,R.Bad{}}: (b,R.SBad{})

def no_other(-r: Bytes.Bytes & R.St,-b: Bytes.Bytes,-v: R.Val,-i: U32,
    not_reply: {accepted(R.run.step(r)) == False{} : Bool}, got: {R.run.step(r) == (b,R.Reply{v,i}) : Bytes.Bytes & R.Step}) ->
    {r == (b,R.SOk{v,i}) : Bytes.Bytes & R.St}:
  Empty.absurd({r == (b,R.SOk{v,i}) : Bytes.Bytes & R.St},impossible(
    Equal.trans(Bool,False{},accepted(R.run.step(r)),True{},Equal.sym(Bool,accepted(R.run.step(r)),False{},not_reply),
      Equal.cong(Bytes.Bytes & R.Step,Bool,accepted,R.run.step(r),(b,R.Reply{v,i}),got))))

def unpack_success(r: Bytes.Bytes & R.St,-b: Bytes.Bytes,-v: R.Val,-i: U32,
    got: {R.run.step(r) == (b,R.Reply{v,i}) : Bytes.Bytes & R.Step}) ->
    {r == (b,R.SOk{v,i}) : Bytes.Bytes & R.St}:
  match r:
    case Tuple{a,R.SOk{x,p}}:
      Equal.cong(Bytes.Bytes & R.Step,Bytes.Bytes & R.St,unpack,(a,R.Reply{x,p}),(b,R.Reply{v,i}),got)
    case Tuple{a,R.SHead{p,stack}}: no_other((a,R.SHead{p,stack}),b,v,i,{==},got)
    case Tuple{a,R.SLine{k,p,s,stack}}: no_other((a,R.SLine{k,p,s,stack}),b,v,i,{==},got)
    case Tuple{a,R.SBlob{k,n,p,stack}}: no_other((a,R.SBlob{k,n,p,stack}),b,v,i,{==},got)
    case Tuple{a,R.SDone{x,p,stack}}: no_other((a,R.SDone{x,p,stack}),b,v,i,{==},got)
    case Tuple{a,R.SWait{st}}: no_other((a,R.SWait{st}),b,v,i,{==},got)
    case Tuple{a,R.SMore{}}: no_other((a,R.SMore{}),b,v,i,{==},got)
    case Tuple{a,R.SBad{}}: no_other((a,R.SBad{}),b,v,i,{==},got)

def decode_fuel(+len: U32) -> Nat:
  Nat.add(Nat.mul(U32.to_nat(U32.sub(len,0)),2n),2n)

def next_fuel(+len: U32) -> Nat:
  Nat.add(Nat.mul(U32.to_nat(len),2n),4n)

def extra_fuel(+len: U32) -> {Nat.add(decode_fuel(len),2n) == next_fuel(len) : Nat}:
  +n = U32.to_nat(len)
  +m = U32.to_nat(U32.sub(len,0))
  +bytes : {m == n : Nat} = Equal.trans(Nat,m,Nat.sub(n,0n),n,L.u32_sub_nat(len,0,N.zero_le(n)),N.sub_zero(n))
  %Equal.sym(Nat,m,n,bytes) : {Nat.add(Nat.add(Nat.mul(_,2n),2n),2n) == next_fuel(len) : Nat}
  N.add_assoc(Nat.mul(n,2n),2n,2n)

def next_success(+len: U32,+tree: Tree.Tree<U32>,-out: Bytes.Bytes,-v: R.Val,+end: U32,
    got: {R.decode(D.Buf(len,tree),0) == (out,R.Reply{v,end}) : Bytes.Bytes & R.Step}) ->
    {R.next(R.Reader{D.Buf(len,tree),0,R.SHead{0,Nil{}}}) == (R.Reader{out,end,R.SHead{end,Nil{}}},R.Got{v}) : R.Reader & R.Next}:
  -r : Bytes.Bytes & R.St = (D.Buf(len,tree),R.SHead{0,Nil{}})
  +f = decode_fuel(len)
  +e = unpack_success(R.run.state(f,(D.Buf(len,tree),R.SHead{0,Nil{}})),out,v,end,got)
  ok : Fuel.not_bad(R.run.state(f,r)) = (
    %Equal.sym(Bytes.Bytes & R.St,R.run.state(f,r),(out,R.SOk{v,end}),e) : Fuel.not_bad(_)
    Unit{})
  %extra_fuel(len) : {R.next.of(0,R.run.state(_,r)) == (R.Reader{out,end,R.SHead{end,Nil{}}},R.Got{v}) : R.Reader & R.Next}
  %Equal.sym(Bytes.Bytes & R.St,R.run.state(Nat.add(f,2n),r),R.run.state(f,r),Fuel.extend(f,2n,(D.Buf(len,tree),R.SHead{0,Nil{}}),ok)) :
    {R.next.of(0,_) == (R.Reader{out,end,R.SHead{end,Nil{}}},R.Got{v}) : R.Reader & R.Next}
  %Equal.sym(Bytes.Bytes & R.St,R.run.state(f,r),(out,R.SOk{v,end}),e) :
    {R.next.of(0,_) == (R.Reader{out,end,R.SHead{end,Nil{}}},R.Got{v}) : R.Reader & R.Next}
  {==}
