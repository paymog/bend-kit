import Base
import ./f32array.bend as A
import ./packed-proof.bend as B
import ./codec-model.bend as C
import ./trim-proof.bend as Trim
import ./frame-proof.bend as Frame
import ./allocation-proof.bend as Alloc
import ./trace-layout.bend as Trace
import ./layout-proof.bend as G
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def model(part: Bool,+len: U32,+xs: List<&2,A.Cell>) -> List<&2,A.Cell>:
  match part:
    case False{}: xs
    case True{}: Trim.masked(len,xs)

def ceil_mono(+a: Nat,+b: Nat,h: P.le(a,b)) -> P.le(Nat.div(Nat.add(a,7n),8n),Nat.div(Nat.add(b,7n),8n)):
  +ca = Nat.div(Nat.add(a,7n),8n)
  +cb = Nat.div(Nat.add(b,7n),8n)
  N.le_of_not_lt(cb,ca,
    (%Equal.sym(Bool,Nat.is_lt(cb,ca),Nat.is_lt(Nat.mul(cb,8n),a),Alloc.ceil_cmp(cb,a)) : {_ == False{} : Bool};
     N.not_lt_of_le(a,Nat.mul(cb,8n),
       P.le_trans(a,b,Nat.mul(cb,8n),h,
         N.le_of_not_lt(Nat.mul(cb,8n),b,
           (%Alloc.ceil_cmp(cb,b) : {_ == False{} : Bool}; N.not_lt_of_le(cb,cb,N.le_refl(cb))))))))

def trim_index(part: Bool,+len: U32,+d: Nat,cover: Frame.covers(len,d),ep: {part == U32.is_ne(B.offset(len),0) : Bool}) -> Trim.TrimIndex(part,len,d):
  match part:
    case False{}: Unit{}
    case True{}:
      +n = U32.to_nat(len)
      +q = U32.to_nat(B.slot(len))
      +r = U32.to_nat(B.offset(len))
      +c = Nat.div(Nat.add(n,7n),8n)
      +p = Nat.pow(2n,d)
      Trace.proof_lt_le(q,c,p,
        (%Equal.sym(Bool,Nat.is_lt(q,c),Nat.is_lt(Nat.mul(q,8n),n),Alloc.ceil_cmp(q,n)) : {_ == True{} : Bool};
         %Equal.sym(Nat,n,Nat.add(Nat.mul(8n,q),r),G.split3(len)) : P.lt(Nat.mul(q,8n),_);
         %N.mul_comm(8n,q) : P.lt(_,Nat.add(Nat.mul(8n,q),r));
         Trace.positive_add(Nat.mul(8n,q),r,Trace.nonzero_positive(r,B.offset(len),{==},Equal.sym(Bool,True{},U32.is_ne(B.offset(len),0),ep)))),cover)

def heap(part: Bool,+len: U32,+d: Nat,+xs: List<&2,A.Cell>,+depth: P.lt(d,32n),size: P.le(Nat.pow(2n,d),B.size(xs)),index: Trim.TrimIndex(part,len,d)) ->
  {A.trim.if(part,B.heap(d,xs),len) == B.heap(d,model(part,len,xs)) : Array<A.Cell>}:
  match part:
    case False{}: {==}
    case True{}:
      +j = B.slot(len)
      +k = B.offset(len)
      +v = A.mask(P.nth(A.Cell,A.zero(),xs,U32.to_nat(j)),k)
      +i : P.lt(U32.to_nat(j),Nat.pow(2n,d)) = index
      %P.get_r(A.Cell,A.zero(),d,xs,j,depth,i) : {A.trim.of(j,k,_) == B.heap(d,Trim.masked(len,xs)) : Array<A.Cell>}
      Equal.sym(Array<A.Cell>,B.heap(d,Trim.masked(len,xs)),Array.set(A.Cell,B.heap(d,xs),j,v),P.set_r(A.Cell,A.zero(),d,xs,j,v,depth,i,size))

def keeps_size(part: Bool,+len: U32,+xs: List<&2,A.Cell>,+cap: Nat,size: P.le(cap,B.size(xs))) ->
  P.le(cap,B.size(model(part,len,xs))):
  match part:
    case False{}: size
    case True{}:
      +j = U32.to_nat(B.slot(len))
      +v = A.mask(P.nth(A.Cell,A.zero(),xs,j),B.offset(len))
      %Equal.sym(Nat,B.size(Trim.masked(len,xs)),B.size(xs),P.len_upd(A.Cell,A.zero(),xs,j,v)) : P.le(cap,_)
      size

def before(part: Bool,+len: U32,+d: Nat,+xs: List<&2,A.Cell>,+j: U32,size: P.le(Nat.pow(2n,d),B.size(xs)),index: Trim.TrimIndex(part,len,d),hi: P.lt(U32.to_nat(j),U32.to_nat(len))) ->
  {C.peek(model(part,len,xs),j) == C.peek(xs,j) : F32}:
  match part:
    case False{}: {==}
    case True{}:
      Trim.masked_peek(xs,len,j,Trace.proof_lt_le(U32.to_nat(B.slot(len)),Nat.pow(2n,d),B.size(xs),index,size),hi)
