import Base
import ./pure.bend as R
import ./trace-buffer-proof.bend as B
import ./encode-view.bend as V
import ./roundtrip-wire.bend as W
import ./roundtrip-admission.bend as Admit
import ./decode-wire-cursor-proof.bend as C
import ./decode-wire-forest-proof.bend as Walk
import ./decode-wire-split-proof.bend as Split
import ./decode-wire-framing-proof.bend as F
import ./decode-wire-scalar-path-proof.bend as Scalar
import ./decode-wire-path-proof.bend as Path
import ./decode-wire-leaf-proof.bend as Leaf
import ./decode-wire-blob-path-proof.bend as Blob
import ./decode-wire-integer-proof.bend as Int
import ./decode-wire-aggregate-proof.bend as Agg
import ./decode-wire-aggregate-path-proof.bend as AP
import ./decode-wire-induction-steps.bend as Step
import ./decode-wire-number-proof.bend as Num
import ../lemmas/array.bend as Tree

def sibling_input(+v: V.V,+xs: List<&2,V.V>,+prefix: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,
    split: {prefix ++ (W.wire(Con{v,xs}) ++ tail) == B.Text(len,a) : String}) ->
    {(prefix ++ Split.node(v)) ++ (W.wire(xs) ++ tail) == B.Text(len,a) : String}:
  %Equal.sym(String,(prefix ++ Split.node(v)) ++ (W.wire(xs) ++ tail),prefix ++ (W.wire(Con{v,xs}) ++ tail),Split.suffix(prefix,v,xs,tail)) : {_ == B.Text(len,a) : String}
  split

def paths(+xs: List<&2,V.V>,+prefix: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,+k: U32,+b: Nat,+cap: Nat,+top: Nat,
    +env: C.Buffer<len,a,limit>,+decimal: Num.Decimal<k,b,cap,top>,domain: W.Domain(xs,limit),admission: Admit.Framed(xs),
    +split: {prefix ++ (W.wire(xs) ++ tail) == B.Text(len,a) : String}) -> Walk.Paths(xs,prefix,len,a):
  match xs:
    case Nil{}: Unit{}
    case Con{V.Simple{V.Buf{+n,+u}},+t}:
      (valid,dom) = domain
      (clean,adm) = admission
      +v : V.V = V.Simple{V.Buf{n,u}}
      +next = prefix ++ Split.node(v)
      +body = B.Text(n,u)
      +r = W.wire(t) ++ tail
      +s = F.line_input(prefix,43,body,W.wire(t),tail,len,a,split)
      (stack => Step.reend(len,a,prefix,C.after_line(prefix,43,body),next,stack,Walk.value(v),F.line_end(prefix,43,body),
          Scalar.scalar(Path.Simple{},prefix,r,len,a,n,u,limit,env,valid,stack,clean,s)),
        paths(t,next,tail,len,a,limit,k,b,cap,top,env,decimal,dom,adm,sibling_input(v,t,prefix,tail,len,a,split)))
    case Con{V.Error{V.Buf{+n,+u}},+t}:
      (valid,dom) = domain
      (clean,adm) = admission
      +v : V.V = V.Error{V.Buf{n,u}}
      +next = prefix ++ Split.node(v)
      +body = B.Text(n,u)
      +r = W.wire(t) ++ tail
      +s = F.line_input(prefix,45,body,W.wire(t),tail,len,a,split)
      (stack => Step.reend(len,a,prefix,C.after_line(prefix,45,body),next,stack,Walk.value(v),F.line_end(prefix,45,body),
          Scalar.scalar(Path.Error{},prefix,r,len,a,n,u,limit,env,valid,stack,clean,s)),
        paths(t,next,tail,len,a,limit,k,b,cap,top,env,decimal,dom,adm,sibling_input(v,t,prefix,tail,len,a,split)))
    case Con{V.Double{V.Buf{+n,+u}},+t}:
      (valid,dom) = domain
      (clean,adm) = admission
      +v : V.V = V.Double{V.Buf{n,u}}
      +next = prefix ++ Split.node(v)
      +body = B.Text(n,u)
      +r = W.wire(t) ++ tail
      +s = F.line_input(prefix,44,body,W.wire(t),tail,len,a,split)
      (stack => Step.reend(len,a,prefix,C.after_line(prefix,44,body),next,stack,Walk.value(v),F.line_end(prefix,44,body),
          Scalar.scalar(Path.Double{},prefix,r,len,a,n,u,limit,env,valid,stack,clean,s)),
        paths(t,next,tail,len,a,limit,k,b,cap,top,env,decimal,dom,adm,sibling_input(v,t,prefix,tail,len,a,split)))
    case Con{V.BigNum{V.Buf{+n,+u}},+t}:
      (valid,dom) = domain
      (clean,adm) = admission
      +v : V.V = V.BigNum{V.Buf{n,u}}
      +next = prefix ++ Split.node(v)
      +body = B.Text(n,u)
      +r = W.wire(t) ++ tail
      +s = F.line_input(prefix,40,body,W.wire(t),tail,len,a,split)
      (stack => Step.reend(len,a,prefix,C.after_line(prefix,40,body),next,stack,Walk.value(v),F.line_end(prefix,40,body),
          Scalar.scalar(Path.BigNum{},prefix,r,len,a,n,u,limit,env,valid,stack,clean,s)),
        paths(t,next,tail,len,a,limit,k,b,cap,top,env,decimal,dom,adm,sibling_input(v,t,prefix,tail,len,a,split)))
    case Con{V.Null{},+t}:
      dom = domain
      adm = admission
      +v : V.V = V.Null{}
      +next = prefix ++ Split.node(v)
      +body : String = ""
      +r = W.wire(t) ++ tail
      +s = F.line_input(prefix,95,body,W.wire(t),tail,len,a,split)
      (stack => Step.reend(len,a,prefix,C.after_line(prefix,95,body),next,stack,Walk.value(v),F.line_end(prefix,95,body),Scalar.null(prefix,r,len,a,limit,env,stack,s)),
        paths(t,next,tail,len,a,limit,k,b,cap,top,env,decimal,dom,adm,sibling_input(v,t,prefix,tail,len,a,split)))
    case Con{V.Boolean{+value},+t}:
      dom = domain
      adm = admission
      +v : V.V = V.Boolean{value}
      +next = prefix ++ Split.node(v)
      +body : String = R.boolean(value)
      +r = W.wire(t) ++ tail
      +s = F.line_input(prefix,35,body,W.wire(t),tail,len,a,split)
      (stack => Step.reend(len,a,prefix,C.after_line(prefix,35,body),next,stack,Walk.value(v),F.line_end(prefix,35,body),Scalar.boolean(value,prefix,r,len,a,limit,env,stack,s)),
        paths(t,next,tail,len,a,limit,k,b,cap,top,env,decimal,dom,adm,sibling_input(v,t,prefix,tail,len,a,split)))
    case Con{V.Int{+hi,+lo},+t}:
      dom = domain
      adm = admission
      +v : V.V = V.Int{hi,lo}
      +next = prefix ++ Split.node(v)
      +body : String = R.i64.show(hi,lo)
      +r = W.wire(t) ++ tail
      +s = F.line_input(prefix,58,body,W.wire(t),tail,len,a,split)
      (stack => Step.reend(len,a,prefix,C.after_line(prefix,58,body),next,stack,Walk.value(v),F.line_end(prefix,58,body),Int.integer(hi,lo,prefix,r,len,a,limit,k,b,cap,top,env,decimal,stack,s)),
        paths(t,next,tail,len,a,limit,k,b,cap,top,env,decimal,dom,adm,sibling_input(v,t,prefix,tail,len,a,split)))
    case Con{V.Bulk{V.Buf{+n,+u}},+t}:
      (valid,+small,dom) = domain
      adm = admission
      +shape : Blob.Shape = Blob.Bulk{}
      +v : V.V = V.Bulk{V.Buf{n,u}}
      +next = prefix ++ Split.node(v)
      +count = n
      +body = B.Text(n,u)
      +r = W.wire(t) ++ tail
      +rest = body ++ ("\r\n" ++ r)
      +s = F.blob_input(prefix,shape,count,body,W.wire(t),tail,len,a,split)
      +payload = C.frame_union(prefix,36,U32.show(count),rest,len,a,s)
      +head = Num.header(prefix,36,count,rest,len,a,limit,k,b,cap,top,env,decimal,Step.threshold(k,b,cap,top,decimal),small,s)
      (stack => Step.reend(len,a,prefix,(Blob.after(prefix,shape,count) ++ body) ++ "\r\n",next,stack,Walk.value(v),F.blob_end(prefix,shape,count,body),
          Blob.plain(False{},prefix,r,len,a,n,u,limit,stack,env,valid,small,payload,head)),
        paths(t,next,tail,len,a,limit,k,b,cap,top,env,decimal,dom,adm,sibling_input(v,t,prefix,tail,len,a,split)))
    case Con{V.BulkError{V.Buf{+n,+u}},+t}:
      (valid,+small,dom) = domain
      adm = admission
      +shape : Blob.Shape = Blob.BulkError{}
      +v : V.V = V.BulkError{V.Buf{n,u}}
      +next = prefix ++ Split.node(v)
      +count = n
      +body = B.Text(n,u)
      +r = W.wire(t) ++ tail
      +rest = body ++ ("\r\n" ++ r)
      +s = F.blob_input(prefix,shape,count,body,W.wire(t),tail,len,a,split)
      +payload = C.frame_union(prefix,33,U32.show(count),rest,len,a,s)
      +head = Num.header(prefix,33,count,rest,len,a,limit,k,b,cap,top,env,decimal,Step.threshold(k,b,cap,top,decimal),small,s)
      (stack => Step.reend(len,a,prefix,(Blob.after(prefix,shape,count) ++ body) ++ "\r\n",next,stack,Walk.value(v),F.blob_end(prefix,shape,count,body),
          Blob.plain(True{},prefix,r,len,a,n,u,limit,stack,env,valid,small,payload,head)),
        paths(t,next,tail,len,a,limit,k,b,cap,top,env,decimal,dom,adm,sibling_input(v,t,prefix,tail,len,a,split)))
    case Con{V.Verbatim{V.Buf{+nf,+f},V.Buf{+nt,+u}},+t}:
      (fmt,valid,+small,dom) = domain
      (fmt3,adm) = admission
      +shape : Blob.Shape = Blob.Verbatim{}
      +v : V.V = V.Verbatim{V.Buf{nf,f},V.Buf{nt,u}}
      +next = prefix ++ Split.node(v)
      +count = U32.add(nt,4)
      +body = Blob.verbatim_text(B.Text(nf,f),B.Text(nt,u))
      +r = W.wire(t) ++ tail
      +rest = body ++ ("\r\n" ++ r)
      +s = F.blob_input(prefix,shape,count,body,W.wire(t),tail,len,a,split)
      +payload = C.frame_union(prefix,61,U32.show(count),rest,len,a,s)
      +head = Num.header(prefix,61,count,rest,len,a,limit,k,b,cap,top,env,decimal,Step.threshold(k,b,cap,top,decimal),small,s)
      (stack => Step.reend(len,a,prefix,(Blob.after(prefix,shape,count) ++ body) ++ "\r\n",next,stack,Walk.value(v),F.blob_end(prefix,shape,count,body),
          Blob.verbatim(prefix,r,len,a,nf,f,nt,u,limit,stack,env,fmt,valid,fmt3,small,payload,head)),
        paths(t,next,tail,len,a,limit,k,b,cap,top,env,decimal,dom,adm,sibling_input(v,t,prefix,tail,len,a,split)))
    case Con{V.Arr{+items},+t}:
      (small,inside,dom) = domain
      (inside_admit,adm) = admission
      +shape : Agg.Shape = Agg.ArrayItems{}
      +v : V.V = V.Arr{items}
      +next = prefix ++ Split.node(v)
      +r = W.wire(t) ++ tail
      +header = AP.header_text(shape,items)
      +p = AP.after(prefix,shape,items)
      +s = F.agg_input(shape,items,prefix,W.wire(t),tail,len,a,split)
      +segments = C.frame_union(prefix,Agg.tag(shape),header,W.wire(items) ++ r,len,a,s)
      children = paths(items,p,r,len,a,limit,k,b,cap,top,env,decimal,inside,inside_admit,segments)
      (stack => Step.reend(len,a,prefix,p ++ W.wire(items),next,stack,Walk.value(v),F.agg_end(shape,items,prefix),
          Step.agg(shape,items,prefix,r,len,a,limit,k,b,cap,top,env,decimal,stack,small,Unit{},s,children)),
        paths(t,next,tail,len,a,limit,k,b,cap,top,env,decimal,dom,adm,sibling_input(v,t,prefix,tail,len,a,split)))
    case Con{V.Dict{+items},+t}:
      (small,inside,dom) = domain
      (parity,inside_admit,adm) = admission
      +shape : Agg.Shape = Agg.PairItems{}
      +v : V.V = V.Dict{items}
      +next = prefix ++ Split.node(v)
      +r = W.wire(t) ++ tail
      +header = AP.header_text(shape,items)
      +p = AP.after(prefix,shape,items)
      +s = F.agg_input(shape,items,prefix,W.wire(t),tail,len,a,split)
      +segments = C.frame_union(prefix,Agg.tag(shape),header,W.wire(items) ++ r,len,a,s)
      children = paths(items,p,r,len,a,limit,k,b,cap,top,env,decimal,inside,inside_admit,segments)
      (stack => Step.reend(len,a,prefix,p ++ W.wire(items),next,stack,Walk.value(v),F.agg_end(shape,items,prefix),
          Step.agg(shape,items,prefix,r,len,a,limit,k,b,cap,top,env,decimal,stack,small,parity,s,children)),
        paths(t,next,tail,len,a,limit,k,b,cap,top,env,decimal,dom,adm,sibling_input(v,t,prefix,tail,len,a,split)))
    case Con{V.Set{+items},+t}:
      (small,inside,dom) = domain
      (inside_admit,adm) = admission
      +shape : Agg.Shape = Agg.SetItems{}
      +v : V.V = V.Set{items}
      +next = prefix ++ Split.node(v)
      +r = W.wire(t) ++ tail
      +header = AP.header_text(shape,items)
      +p = AP.after(prefix,shape,items)
      +s = F.agg_input(shape,items,prefix,W.wire(t),tail,len,a,split)
      +segments = C.frame_union(prefix,Agg.tag(shape),header,W.wire(items) ++ r,len,a,s)
      children = paths(items,p,r,len,a,limit,k,b,cap,top,env,decimal,inside,inside_admit,segments)
      (stack => Step.reend(len,a,prefix,p ++ W.wire(items),next,stack,Walk.value(v),F.agg_end(shape,items,prefix),
          Step.agg(shape,items,prefix,r,len,a,limit,k,b,cap,top,env,decimal,stack,small,Unit{},s,children)),
        paths(t,next,tail,len,a,limit,k,b,cap,top,env,decimal,dom,adm,sibling_input(v,t,prefix,tail,len,a,split)))
    case Con{V.Attr{+items},+t}:
      (small,inside,dom) = domain
      (parity,inside_admit,adm) = admission
      +shape : Agg.Shape = Agg.AttrItems{}
      +v : V.V = V.Attr{items}
      +next = prefix ++ Split.node(v)
      +r = W.wire(t) ++ tail
      +header = AP.header_text(shape,items)
      +p = AP.after(prefix,shape,items)
      +s = F.agg_input(shape,items,prefix,W.wire(t),tail,len,a,split)
      +segments = C.frame_union(prefix,Agg.tag(shape),header,W.wire(items) ++ r,len,a,s)
      children = paths(items,p,r,len,a,limit,k,b,cap,top,env,decimal,inside,inside_admit,segments)
      (stack => Step.reend(len,a,prefix,p ++ W.wire(items),next,stack,Walk.value(v),F.agg_end(shape,items,prefix),
          Step.agg(shape,items,prefix,r,len,a,limit,k,b,cap,top,env,decimal,stack,small,parity,s,children)),
        paths(t,next,tail,len,a,limit,k,b,cap,top,env,decimal,dom,adm,sibling_input(v,t,prefix,tail,len,a,split)))
    case Con{V.Push{+items},+t}:
      (small,inside,dom) = domain
      (inside_admit,adm) = admission
      +shape : Agg.Shape = Agg.PushItems{}
      +v : V.V = V.Push{items}
      +next = prefix ++ Split.node(v)
      +r = W.wire(t) ++ tail
      +header = AP.header_text(shape,items)
      +p = AP.after(prefix,shape,items)
      +s = F.agg_input(shape,items,prefix,W.wire(t),tail,len,a,split)
      +segments = C.frame_union(prefix,Agg.tag(shape),header,W.wire(items) ++ r,len,a,s)
      children = paths(items,p,r,len,a,limit,k,b,cap,top,env,decimal,inside,inside_admit,segments)
      (stack => Step.reend(len,a,prefix,p ++ W.wire(items),next,stack,Walk.value(v),F.agg_end(shape,items,prefix),
          Step.agg(shape,items,prefix,r,len,a,limit,k,b,cap,top,env,decimal,stack,small,Unit{},s,children)),
        paths(t,next,tail,len,a,limit,k,b,cap,top,env,decimal,dom,adm,sibling_input(v,t,prefix,tail,len,a,split)))
