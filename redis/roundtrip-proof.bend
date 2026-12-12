import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./trace-buffer-proof.bend as B
import ./encode-view.bend as V
import ./roundtrip-wire.bend as W
import ./roundtrip-admission.bend as Admit
import ./roundtrip-packed-proof.bend as Pack
import ./encode-structural-proof.bend as Enc
import ./decode-wire-line-proof.bend as Line
import ./decode-wire-cursor-proof.bend as C
import ./decode-wire-forest-proof.bend as Walk
import ./decode-wire-number-proof.bend as Num
import ./decode-wire-induction-proof.bend as Induct
import ./decode-wire-result-proof.bend as Result
import ./decimal-div10-proof.bend as Radix
import ./length-range-proof.bend as Range
import ../bytes/append-proof.bend as P
import ../int/narrow-proof.bend as NatBits
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def output(-b: Bytes.Bytes,-v: R.Val) -> Bytes.Bytes & R.Step:
  Bytes.Bytes{+len,a} = b
  (Bytes.Bytes{len,a},R.Reply{v,len})

def nonzero(+m: Nat) -> N.lt(0n,L.pow2(m)):
  N.lt_of_succ_le(0n,L.pow2(m),P.pow2_le(0n,m,N.zero_le(m)))

def radix() -> Num.Decimal<16,L.pow2(16n),L.pow2(32n),L.pow2(31n)>:
  Num.Decimal{{==},Radix.Radix{{==},{==},Equal.sym(Nat,L.pow2(32n),Nat.mul(L.pow2(16n),L.pow2(16n)),NatBits.pow2_add(16n,16n)),
    {==},nonzero(16n),N.le_trans(10n,16n,L.pow2(16n),{==},P.pow2_le(4n,16n,{==}))},nonzero(32n),Range.half()}

def single_paths(+v: V.V,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+k: U32,+b: Nat,+cap: Nat,+top: Nat,+env: C.Buffer<len,a,limit>,
    decimal: Num.Decimal<k,b,cap,top>,domain: W.Domain(Con{v,Nil{}},limit),framed: Admit.Framed(Con{v,Nil{}}),
    exact: {B.Text(len,a) == W.wire(Con{v,Nil{}}) : String}) -> Walk.Paths(Con{v,Nil{}},"",len,a):
  +s = W.wire(Con{v,Nil{}})
  Induct.paths(Con{v,Nil{}},"","",len,a,limit,k,b,cap,top,env,decimal,domain,framed,
    Equal.trans(String,s ++ "",s,B.Text(len,a),P.append_nil(s),Equal.sym(String,B.Text(len,a),s,exact)))

def decoded(+v: V.V,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+caps: Line.Capacity<limit>,+width: N.lt(2n,limit),+valid: B.Valid<len,a,limit>,
    text: {B.Text(len,a) == W.wire(Con{v,Nil{}}) : String},
    proved: Walk.Paths(Con{v,Nil{}},"",len,a)) -> {R.decode(D.Buf(len,a),0) == output(D.Buf(len,a),Walk.value(v)) : Bytes.Bytes & R.Step}:
  (call,rest) = proved
  Result.finish(len,a,C.pos(W.wire(Con{v,Nil{}})),limit,caps,valid,width,Walk.value(v),
    Result.last(len,a,W.wire(Con{v,Nil{}}),limit,C.Buffer{valid,caps,width},text),call(Walk.Root{}))

def wire_decode(+v: V.V,-buf: Bytes.Bytes,+limit: Nat,+caps: Line.Capacity<limit>,+width: N.lt(2n,limit),
    domain: W.Domain(Con{v,Nil{}},limit),framed: Admit.Framed(Con{v,Nil{}}),packed: Pack.TextOf(buf,W.wire(Con{v,Nil{}}),limit)) ->
    {R.decode(buf,0) == output(buf,Walk.value(v)) : Bytes.Bytes & R.Step}:
  (+len,r) = packed
  (+a,r1) = r
  (+valid,r2) = r1
  (+text,eq) = r2
  %Equal.sym(Bytes.Bytes,buf,D.Buf(len,a),eq) : {R.decode(_,0) == output(_,Walk.value(v)) : Bytes.Bytes & R.Step}
  decoded(v,len,a,limit,caps,width,valid,text,single_paths(v,len,a,limit,16,L.pow2(16n),L.pow2(32n),L.pow2(31n),
    C.Buffer{valid,caps,width},radix(),domain,framed,text))

def roundtrip(-v: R.Val,+view: V.V,-buf: Bytes.Bytes,+limit: Nat,+bounds: Enc.Bounds<limit>,needle: N.lt(2n,limit),
    +domain: W.Domain(Con{view,Nil{}},limit),framed: Admit.Framed(Con{view,Nil{}}),room: W.Fits(Con{view,Nil{}},limit),
    +view_eq: {Walk.value(view) == v : R.Val},accepted: {R.encode(v) == Some{buf} : Maybe<&1,Bytes.Bytes>}) ->
    {R.decode(buf,0) == output(buf,v) : Bytes.Bytes & R.Step}:
  +xs : List<&2,V.V> = Con{view,Nil{}}
  +unpacked : {V.unpack(xs) == Con{v,Nil{}} : V.Values} =
    Equal.trans(V.Values,V.unpack(xs),Con{Walk.value(view),Nil{}},Con{v,Nil{}},Walk.unpack(view,Nil{}),
      Equal.cong(R.Val,V.Values,x => Con{x,Nil{}},Walk.value(view),v,view_eq))
  %view_eq : {R.decode(buf,0) == output(buf,_) : Bytes.Bytes & R.Step}
  wire_decode(view,buf,limit,Line.Capacity{Enc.max_of(limit,bounds)},needle,domain,framed,
    Enc.encoded(v,xs,buf,limit,bounds,domain,room,unpacked,accepted))
