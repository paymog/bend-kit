import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./transition-rebase-proof.bend as Step
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def Follows(-r: Bytes.Bytes & R.St,+len: U32,+tree: Tree.Tree<U32>,+cut: U32) -> Type:
  &s: R.St -> {r == (D.Buf(len,tree),s) : Bytes.Bytes & R.St} & Step.Ready(s,len,cut)

def given(st: R.St,+len: U32,+tree: Tree.Tree<U32>,+cut: U32,h: Step.Ready(st,len,cut)) ->
    Follows((D.Buf(len,tree),st),len,tree,cut):
  (st,({==},h))

def transport(-r: Bytes.Bytes & R.St,-s: Bytes.Bytes & R.St,+len: U32,+tree: Tree.Tree<U32>,+cut: U32,
    e: {s == r : Bytes.Bytes & R.St},next: Follows(s,len,tree,cut)) -> Follows(r,len,tree,cut):
  %e : Follows(_,len,tree,cut)
  next

def done_last(last: Bool,+kind: U32,+left: U32,xs: List<&1,R.Val>,+i: U32,stack: List<&1,R.Frame>,
    +len: U32,+tree: Tree.Tree<U32>,+cut: U32,h: N.le(U32.to_nat(cut),U32.to_nat(i))) ->
    Follows((D.Buf(len,tree),R.done.last(last,kind,left,xs,i,stack)),len,tree,cut):
  match last:
    case True{}: given(R.SDone{R.kind.val(kind,List.reverse(&1,R.Val,xs)),i,stack},len,tree,cut,h)
    case False{}: given(R.SHead{i,Con{R.Frame{kind,U32.sub(left,1),xs},stack}},len,tree,cut,h)

def done(stack: List<&1,R.Frame>,v: R.Val,+i: U32,+len: U32,+tree: Tree.Tree<U32>,+cut: U32,
    h: N.le(U32.to_nat(cut),U32.to_nat(i))) -> Follows((D.Buf(len,tree),R.done(stack,v,i)),len,tree,cut):
  match stack:
    case Nil{}: given(R.SOk{v,i},len,tree,cut,h)
    case Con{R.Frame{+kind,+left,xs},rest}:
      done_last(U32.is_eq(left,1),kind,left,Con{v,xs},i,rest,len,tree,cut,h)
