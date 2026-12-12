import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-cell-proof.bend as Cell
import ./myers-clip-proof.bend as C
import ./myers-emission-proof.bend as E
import ./myers-greedy-trim-proof.bend as Greedy
import ./myers-index-probe-proof.bend as W
import ./myers-job-arrays-proof.bend as Arr
import ./myers-job-split-proof.bend as Split
import ./myers-job-stack-proof.bend as Stack
import ./myers-job-trim-proof.bend as Cut
import ./myers-job-window-proof.bend as Job
import ./myers-mid-plan-proof.bend as Mid
import ./myers-odd-split-proof.bend as Odd
import ./myers-plan-trim-shape-proof.bend as Shape
import ./myers-plan-wrap-proof.bend as Wrap
import ./myers-segment-proof.bend as G
import ./myers-slice-partition-proof.bend as Part
import ./myers-slide-trim-proof.bend as Slide
import ./myers-trim-proof.bend as Trim
import bend-mathlib@0.8.0.0/nat.bend as N

def Run(+left: C.Chars(),+right: C.Chars(),+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,+tail: Stack.Work<left,right,cap>) ->
  (T.Ctx<Char> & List<&2,T.Job>) -> T.Ctx<Char> & List<&2,T.Job>:
  run => T.plan.then(~Char,run,Stack.jobs(left,right,cap,tail))

def After(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,
  +os: U32,+oe: U32,+ns: U32,+ne: U32,+tail: Stack.Work<left,right,cap>,+window: Job.Segment<left,right,cap,os,oe,ns,ne,a,b>,+positive: N.lt(0n,Split.mass(a,b))) ->
  (T.Ctx<Char> & List<&2,T.Job>) -> Type:
  run => Stack.Update<left,right,cap,dl,dr,df,il,ir,Stack.Segment{os,oe,ns,ne,a,b,window,positive,tail},Run(left,right,cap,dl,dr,df,il,ir,tail,run)>

def within(+orig: Nat,+p: Nat,+n: Nat,+s: Nat,width: {orig == Nat.add(p,Nat.add(n,s)) : Nat}) -> N.le(n,orig):
  %Equal.sym(Nat,orig,Nat.add(p,Nat.add(n,s)),width) : N.le(n,_)
  N.le_trans(n,Nat.add(n,s),Nat.add(p,Nat.add(n,s)),N.le_add_right(n,s),N.le_add_left(Nat.add(n,s),p))

def finish_suffix(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+pre: C.Chars(),+ra: C.Chars(),+rb: C.Chars(),+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,
  +os: U32,+oe: U32,+ns: U32,+ne: U32,+off: U32,+p: U32,+s: U32,+vf: Cell.Words(),+vb: Cell.Words(),+tail: Stack.Work<left,right,cap>,
  +window: Job.Segment<left,right,cap,os,oe,ns,ne,a,b>,+positive: N.lt(0n,Split.mass(a,b)),+layout: Arr.Layout<left,right,off,cap,dl,dr,df>,
  prebit: {U32.to_nat(p) == Odd.end(a,b,W.width(a),0n,0n) : Nat},+plen: {W.width(pre) == Odd.end(a,b,W.width(a),0n,0n) : Nat},
  +ea: {a == Trim.cat(pre,ra) : C.Chars()},+eb: {b == Trim.cat(pre,rb) : C.Chars()},
  cropped: Job.Segment<left,right,cap,U32.add(os,p),oe,U32.add(ns,p),ne,ra,rb>,skip: Cut.Suffix<ra,rb,U32.to_nat(s)>) ->
  After(left,right,a,b,cap,dl,dr,df,il,ir,os,oe,ns,ne,tail,window,positive,
    T.plan.suf(~Char,~Char.is_eq,(Arr.old(left,dl,il),Arr.new(right,dr,ir),s),Cell.array(df,vf),Cell.array(df,vb),p,os,oe,ns,ne,off)):
  Arr.Layout{Job.Machine{+pow,_,_},_,_,_} = layout
  Job.Segment{sa,sb} = cropped
  Cut.Suffix{+post,+ma,+mb,+slen,+ca,+cb} = skip
  +ip = U32.add(os,p)
  +jp = U32.add(ns,p)
  +ie = U32.sub(oe,s)
  +je = U32.sub(ne,s)
  +plen2 = Equal.trans(Nat,W.width(pre),Odd.end(a,b,W.width(a),0n,0n),U32.to_nat(p),plen,Equal.sym(Nat,U32.to_nat(p),Odd.end(a,b,W.width(a),0n,0n),prebit))
  +postbit = Equal.sym(Nat,W.width(post),U32.to_nat(s),slen)
  +left_width = Shape.width(a,pre,ra,post,ma,U32.to_nat(p),U32.to_nat(s),plen2,slen,ea,ca)
  +right_width = Shape.width(b,pre,rb,post,mb,U32.to_nat(p),U32.to_nat(s),plen2,slen,eb,cb)
  +sub : Job.Segment<left,right,cap,ip,ie,jp,je,ma,mb> = Job.Segment{Cut.suffix(left,ra,post,ma,ip,oe,s,cap,sa,ca,postbit,pow),Cut.suffix(right,rb,post,mb,jp,ne,s,cap,sb,cb,postbit,pow)}
  +fit = N.add_le_add(W.width(ma),W.width(mb),W.width(a),W.width(b),within(W.width(a),U32.to_nat(p),W.width(ma),U32.to_nat(s),left_width),
    within(W.width(b),U32.to_nat(p),W.width(mb),U32.to_nat(s),right_width))
  +score = Equal.sym(Nat,I.optimal(a,b),I.optimal(ma,mb),Equal.trans(Nat,I.optimal(a,b),I.optimal(ra,rb),I.optimal(ma,mb),Cut.prefix_opt(a,b,pre,ra,rb,ea,eb),Cut.suffix_opt(ra,rb,post,ma,mb,ca,cb)))
  Wrap.finish(left,right,a,b,ma,mb,cap,dl,dr,df,il,ir,os,oe,ns,ne,p,s,tail,window,positive,left_width,right_width,score,
    Mid.mid(left,right,dl,dr,df,il,ir,vf,vb,ip,ie,jp,je,off),
    Mid.exact(left,right,ma,mb,cap,dl,dr,df,il,ir,vf,vb,ip,ie,jp,je,off,Split.mass(a,b),Stack.EmitJob{Wrap.same(p),tail},positive,fit,layout,sub,
      Shape.first_diff(a,b,pre,ra,rb,post,ma,mb,plen,ea,eb,ca,cb)),E.same(U32.to_nat(p)),E.same(U32.to_nat(s)))

def suffix_result(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+pre: C.Chars(),+ra: C.Chars(),+rb: C.Chars(),+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,
  +os: U32,+oe: U32,+ns: U32,+ne: U32,+off: U32,+p: U32,+vf: Cell.Words(),+vb: Cell.Words(),+tail: Stack.Work<left,right,cap>,
  +window: Job.Segment<left,right,cap,os,oe,ns,ne,a,b>,+positive: N.lt(0n,Split.mass(a,b)),layout: Arr.Layout<left,right,off,cap,dl,dr,df>,
  prebit: {U32.to_nat(p) == Odd.end(a,b,W.width(a),0n,0n) : Nat},plen: {W.width(pre) == Odd.end(a,b,W.width(a),0n,0n) : Nat},
  ea: {a == Trim.cat(pre,ra) : C.Chars()},eb: {b == Trim.cat(pre,rb) : C.Chars()},cropped: Job.Segment<left,right,cap,U32.add(os,p),oe,U32.add(ns,p),ne,ra,rb>,
  slide: Slide.Trimmed<G.rev(ra),G.rev(rb),Odd.end(G.rev(ra),G.rev(rb),W.width(ra),0n,0n),Arr.old(left,dl,il),Arr.new(right,dr,ir),
    T.slide(~Char,~Char.is_eq,Arr.old(left,dl,il),Arr.new(right,dr,ir),True{},Job.geo(U32.add(os,p),oe,U32.add(ns,p),ne,off),0,0)>) ->
  After(left,right,a,b,cap,dl,dr,df,il,ir,os,oe,ns,ne,tail,window,positive,
    T.plan.pre(~Char,~Char.is_eq,(Arr.old(left,dl,il),Arr.new(right,dr,ir),p),Cell.array(df,vf),Cell.array(df,vb),os,oe,ns,ne,off)):
  Slide.Trimmed{+s,bits,prefix,eq} = slide
  +ip = U32.add(os,p)
  +jp = U32.add(ns,p)
  +n = Odd.end(G.rev(ra),G.rev(rb),W.width(ra),0n,0n)
  %Equal.sym(U32,U32.sub(U32.sub(oe,os),p),U32.sub(oe,ip),Part.prefix_count(os,oe,p)) :
    After(left,right,a,b,cap,dl,dr,df,il,ir,os,oe,ns,ne,tail,window,positive,
      T.plan.suf(~Char,~Char.is_eq,T.slide(~Char,~Char.is_eq,Arr.old(left,dl,il),Arr.new(right,dr,ir),True{},T.Geo{ip,jp,_,U32.sub(U32.sub(ne,ns),p),off},0,0),Cell.array(df,vf),Cell.array(df,vb),p,os,oe,ns,ne,off))
  %Equal.sym(U32,U32.sub(U32.sub(ne,ns),p),U32.sub(ne,jp),Part.prefix_count(ns,ne,p)) :
    After(left,right,a,b,cap,dl,dr,df,il,ir,os,oe,ns,ne,tail,window,positive,
      T.plan.suf(~Char,~Char.is_eq,T.slide(~Char,~Char.is_eq,Arr.old(left,dl,il),Arr.new(right,dr,ir),True{},T.Geo{ip,jp,U32.sub(oe,ip),_,off},0,0),Cell.array(df,vf),Cell.array(df,vb),p,os,oe,ns,ne,off))
  %Equal.sym(Array<Char> & Array<Char> & U32,T.slide(~Char,~Char.is_eq,Arr.old(left,dl,il),Arr.new(right,dr,ir),True{},Job.geo(ip,oe,jp,ne,off),0,0),
    (Arr.old(left,dl,il),Arr.new(right,dr,ir),s),eq) :
    After(left,right,a,b,cap,dl,dr,df,il,ir,os,oe,ns,ne,tail,window,positive,T.plan.suf(~Char,~Char.is_eq,_,Cell.array(df,vf),Cell.array(df,vb),p,os,oe,ns,ne,off))
  finish_suffix(left,right,a,b,pre,ra,rb,cap,dl,dr,df,il,ir,os,oe,ns,ne,off,p,s,vf,vb,tail,window,positive,layout,prebit,plen,ea,eb,cropped,
    (%Equal.sym(Nat,U32.to_nat(s),n,bits) : Cut.Suffix<ra,rb,_>; Cut.flip(ra,rb,n,prefix)))

def trimmed_prefix(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,
  +os: U32,+oe: U32,+ns: U32,+ne: U32,+off: U32,+p: U32,+vf: Cell.Words(),+vb: Cell.Words(),+tail: Stack.Work<left,right,cap>,
  +window: Job.Segment<left,right,cap,os,oe,ns,ne,a,b>,positive: N.lt(0n,Split.mass(a,b)),+layout: Arr.Layout<left,right,off,cap,dl,dr,df>,
  +bits: {U32.to_nat(p) == Odd.end(a,b,W.width(a),0n,0n) : Nat},trim: Greedy.Prefix<a,b,Odd.end(a,b,W.width(a),0n,0n)>) ->
  After(left,right,a,b,cap,dl,dr,df,il,ir,os,oe,ns,ne,tail,window,positive,
    T.plan.pre(~Char,~Char.is_eq,(Arr.old(left,dl,il),Arr.new(right,dr,ir),p),Cell.array(df,vf),Cell.array(df,vb),os,oe,ns,ne,off)):
  Job.Segment{sa,sb} = window
  Arr.Layout{Job.Machine{+pow,_,_},_,_,_} = layout
  Greedy.Prefix{+pre,+ra,+rb,+plen,+ea,+eb} = trim
  +ip = U32.add(os,p)
  +jp = U32.add(ns,p)
  +pw = Equal.trans(Nat,U32.to_nat(p),Odd.end(a,b,W.width(a),0n,0n),W.width(pre),bits,Equal.sym(Nat,W.width(pre),Odd.end(a,b,W.width(a),0n,0n),plen))
  +xa = Cut.prefix(left,a,pre,ra,os,oe,p,cap,sa,ea,pw,pow)
  +xb = Cut.prefix(right,b,pre,rb,ns,ne,p,cap,sb,eb,pw,pow)
  suffix_result(left,right,a,b,pre,ra,rb,cap,dl,dr,df,il,ir,os,oe,ns,ne,off,p,vf,vb,tail,window,positive,layout,bits,plen,ea,eb,Job.Segment{xa,xb},
    Arr.slide(left,right,ra,rb,Job.geo(ip,oe,jp,ne,off),cap,dl,dr,df,il,ir,True{},layout,xa,xb))

def prefix_result(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,
  +os: U32,+oe: U32,+ns: U32,+ne: U32,+off: U32,+vf: Cell.Words(),+vb: Cell.Words(),+tail: Stack.Work<left,right,cap>,
  window: Job.Segment<left,right,cap,os,oe,ns,ne,a,b>,positive: N.lt(0n,Split.mass(a,b)),layout: Arr.Layout<left,right,off,cap,dl,dr,df>,
  slide: Slide.Trimmed<a,b,Odd.end(a,b,W.width(a),0n,0n),Arr.old(left,dl,il),Arr.new(right,dr,ir),
    T.slide(~Char,~Char.is_eq,Arr.old(left,dl,il),Arr.new(right,dr,ir),False{},Job.geo(os,oe,ns,ne,off),0,0)>) ->
  After(left,right,a,b,cap,dl,dr,df,il,ir,os,oe,ns,ne,tail,window,positive,
    T.plan(~Char,~Char.is_eq,Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb),os,oe,ns,ne,off)):
  Slide.Trimmed{+p,bits,trim,eq} = slide
  %Equal.sym(Array<Char> & Array<Char> & U32,T.slide(~Char,~Char.is_eq,Arr.old(left,dl,il),Arr.new(right,dr,ir),False{},Job.geo(os,oe,ns,ne,off),0,0),
    (Arr.old(left,dl,il),Arr.new(right,dr,ir),p),eq) :
    After(left,right,a,b,cap,dl,dr,df,il,ir,os,oe,ns,ne,tail,window,positive,T.plan.pre(~Char,~Char.is_eq,_,Cell.array(df,vf),Cell.array(df,vb),os,oe,ns,ne,off))
  trimmed_prefix(left,right,a,b,cap,dl,dr,df,il,ir,os,oe,ns,ne,off,p,vf,vb,tail,window,positive,layout,bits,trim)

def exact(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+cap: Nat,+off: U32,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,
  +vf: Cell.Words(),+vb: Cell.Words(),+os: U32,+oe: U32,+ns: U32,+ne: U32,+tail: Stack.Work<left,right,cap>,
  +window: Job.Segment<left,right,cap,os,oe,ns,ne,a,b>,+positive: N.lt(0n,Split.mass(a,b)),+layout: Arr.Layout<left,right,off,cap,dl,dr,df>) ->
  After(left,right,a,b,cap,dl,dr,df,il,ir,os,oe,ns,ne,tail,window,positive,T.plan(~Char,~Char.is_eq,Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb),os,oe,ns,ne,off)):
  Job.Segment{+sa,+sb} = window
  prefix_result(left,right,a,b,cap,dl,dr,df,il,ir,os,oe,ns,ne,off,vf,vb,tail,window,positive,layout,
    Arr.slide(left,right,a,b,Job.geo(os,oe,ns,ne,off),cap,dl,dr,df,il,ir,False{},layout,sa,sb))

def expand() -> Stack.Expand(): exact
