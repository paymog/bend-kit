import Base
import ./f32array.bend as A
import ./LAWS.bend as Laws
import ./slice-model-proof.bend as M
import ./copy-proof.bend as Copy
import ./copy-alloc-proof.bend as Fresh
import ./copy-list-proof.bend as CL
import ./list-view-proof.bend as V
import ./list-access-proof.bend as Access
import ./list-roundtrip-proof.bend as Round
import ./frame-proof.bend as F
import ./packed-proof.bend as B
import ./allocation-proof.bend as Alloc
import ./trace-layout.bend as Trace
import ./layout-proof.bend as G
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/u32.bend as W

def model_point(+len: U32,+src: List<&2,A.Cell>,+s: Nat,+m: Nat,+a: Nat,+b: Nat,+j: Nat,
  es: {s == M.start(a,V.length(V.gather(V.Packed{src},U32.to_nat(len),Nil{}))) : Nat},
  em: {m == M.width(a,b,V.length(V.gather(V.Packed{src},U32.to_nat(len),Nil{}))) : Nat},
  +bound: P.le(Nat.add(s,m),U32.to_nat(len)),+h: P.lt(j,m)) ->
  {V.observe(V.Window{src,s},j) == V.nth(M.view(V.gather(V.Packed{src},U32.to_nat(len),Nil{}),a,b),j) : F32}:
  +base = V.gather(V.Packed{src},U32.to_nat(len),Nil{})
  +start = M.start(a,V.length(base))
  +width = M.width(a,b,V.length(base))
  +t = M.view(base,a,b)
  +j0 = Nat.add(s,j)
  +j1 = Nat.add(start,j)
  +lift = Equal.cong(Nat,F32,k => V.nth(base,Nat.add(k,j)),s,start,es)
  Equal.trans(F32,V.observe(V.Window{src,s},j),V.nth(base,j0),V.nth(t,j),
    Equal.sym(F32,V.nth(base,j0),V.observe(V.Window{src,s},j),
      V.gather_point(U32.to_nat(len),V.Packed{src},j0,Nil{},Copy.sum_bound(s,j,m,len,h,bound))),
    Equal.trans(F32,V.nth(base,j0),V.nth(base,j1),V.nth(t,j),lift,
      Equal.sym(F32,V.nth(t,j),V.nth(base,j1),M.at(base,a,b,j,(%em : P.lt(j,_); h)))))

def model_matches(k: Nat,+len: U32,+src: List<&2,A.Cell>,+s: Nat,+m: Nat,+a: Nat,+b: Nat,
  +es: {s == M.start(a,V.length(V.gather(V.Packed{src},U32.to_nat(len),Nil{}))) : Nat},
  +em: {m == M.width(a,b,V.length(V.gather(V.Packed{src},U32.to_nat(len),Nil{}))) : Nat},
  +bound: P.le(Nat.add(s,m),U32.to_nat(len)),limit: P.le(k,m)) ->
  V.Agreement(k,V.Window{src,s},V.Listed{M.view(V.gather(V.Packed{src},U32.to_nat(len),Nil{}),a,b)}):
  match k:
    case 0n: Unit{}
    case 1n++p:
      +h = Trace.proof_lt_le(p,1n+p,m,N.lt_succ_self(p),limit)
      (model_point(len,src,s,m,a,b,p,es,em,bound,h), model_matches(p,len,src,s,m,a,b,es,em,bound,N.le_of_lt(p,m,h)))

def source_window(+len: U32,+src: List<&2,A.Cell>,+from: U32,+count: U32) ->
  {V.gather(V.Window{src,U32.to_nat(U32.min(from,len))},U32.to_nat(U32.min(count,U32.sub(len,U32.min(from,len)))),Nil{}) ==
    M.view(V.gather(V.Packed{src},U32.to_nat(len),Nil{}),U32.to_nat(from),U32.to_nat(count)) : List<&2,F32>}:
  +n = U32.to_nat(len)
  +a = U32.to_nat(from)
  +b = U32.to_nat(count)
  +s = U32.to_nat(U32.min(from,len))
  +m = U32.to_nat(U32.min(count,U32.sub(len,U32.min(from,len))))
  +base = V.gather(V.Packed{src},n,Nil{})
  +target = M.view(base,a,b)
  +p : V.Source = V.Window{src,s}
  +q : V.Source = V.Listed{target}
  +size = Equal.trans(Nat,V.length(base),Nat.add(n,0n),n,V.gather_length(V.Packed{src},n,Nil{}),N.add_zero(n))
  +es = Equal.trans(Nat,s,M.start(a,n),M.start(a,V.length(base)),W.u32_min_to_nat(from,len),
    Equal.cong(Nat,Nat,x => M.start(a,x),n,V.length(base),Equal.sym(Nat,V.length(base),n,size)))
  +em = Equal.trans(Nat,m,M.width(a,b,n),M.width(a,b,V.length(base)),M.clamp(len,from,count),
    Equal.cong(Nat,Nat,x => M.width(a,b,x),n,V.length(base),Equal.sym(Nat,V.length(base),n,size)))
  Equal.trans(List<&2,F32>,V.gather(p,m,Nil{}),V.gather(q,m,Nil{}),target,
    V.agree(m,p,q,Nil{},model_matches(m,len,src,s,m,a,b,es,em,M.buffer_span(len,from,count),N.le_refl(m))),
    CL.listed(target,m,Equal.trans(Nat,V.length(target),M.width(a,b,V.length(base)),m,M.length(base,a,b),Equal.sym(Nat,m,M.width(a,b,V.length(base)),em))))

def list_slice(+len: U32,+sd: Nat,+src: List<&2,A.Cell>,+from: U32,+count: U32,+dd: Nat,+out: List<&2,A.Cell>,
  hs: P.lt(sd,32n),cs: F.covers(len,sd),hd: P.lt(dd,32n),
  cd: F.covers(U32.min(count,U32.sub(len,U32.min(from,len))),dd),
  seg: Copy.Segment(out,src,U32.to_nat(U32.min(from,len)),0n,U32.to_nat(U32.min(count,U32.sub(len,U32.min(from,len)))))) ->
  {A.to_list(A.F32Array{U32.min(count,U32.sub(len,U32.min(from,len))),B.heap(dd,out)}) ==
    M.view(A.to_list(A.F32Array{len,B.heap(sd,src)}),U32.to_nat(from),U32.to_nat(count)) : List<&2,F32>}:
  +m = U32.min(count,U32.sub(len,U32.min(from,len)))
  +n = U32.to_nat(m)
  +s = U32.to_nat(U32.min(from,len))
  +p : V.Source = V.Window{out,0n}
  +q : V.Source = V.Window{src,s}
  %Equal.sym(List<&2,F32>,A.to_list(A.F32Array{m,B.heap(dd,out)}),V.gather(V.Packed{out},n,Nil{}),Access.gather_view(m,dd,out,hd,cd)) :
    {_ == M.view(A.to_list(A.F32Array{len,B.heap(sd,src)}),U32.to_nat(from),U32.to_nat(count)) : List<&2,F32>}
  %Equal.sym(List<&2,F32>,A.to_list(A.F32Array{len,B.heap(sd,src)}),V.gather(V.Packed{src},U32.to_nat(len),Nil{}),Access.gather_view(len,sd,src,hs,cs)) :
    {V.gather(V.Packed{out},n,Nil{}) == M.view(_,U32.to_nat(from),U32.to_nat(count)) : List<&2,F32>}
  %Equal.sym(List<&2,F32>,V.gather(V.Packed{out},n,Nil{}),V.gather(p,n,Nil{}),CL.gather_shift(out,0n,n,Nil{})) :
    {_ == M.view(V.gather(V.Packed{src},U32.to_nat(len),Nil{}),U32.to_nat(from),U32.to_nat(count)) : List<&2,F32>}
  Equal.trans(List<&2,F32>,V.gather(p,n,Nil{}),V.gather(q,n,Nil{}),M.view(V.gather(V.Packed{src},U32.to_nat(len),Nil{}),U32.to_nat(from),U32.to_nat(count)),
    V.agree(n,p,q,Nil{},seg),source_window(len,src,from,count))

def copied(+len: U32,+sd: Nat,+src: List<&2,A.Cell>,+from: U32,+count: U32,+dd: Nat,+init: List<&2,A.Cell>,
  hs: P.lt(sd,32n),cs: F.covers(len,sd),hd: P.lt(dd,32n),cd: F.covers(M.word_width(len,from,count),dd),
  cert: Copy.Copied(U32.is_eq(B.offset(U32.or(U32.min(from,len),0)),0),M.word_width(len,from,count),src,init,U32.min(from,len),0,sd,dd)) ->
  {Laws.sliced(A.slice.fin(len,M.word_width(len,from,count),A.copy(M.word_width(len,from,count),B.heap(sd,src),B.heap(dd,init),U32.min(from,len),0))) ==
    (A.F32Array{len,B.heap(sd,src)},M.view(A.to_list(A.F32Array{len,B.heap(sd,src)}),U32.to_nat(from),U32.to_nat(count))) : A.F32Array & List<&2,F32>}:
  match cert:
    case Tuple{+out,Tuple{e,Tuple{_,Tuple{_,seg}}}}:
      +s = U32.min(from,len)
      +m = M.word_width(len,from,count)
      +target = M.view(A.to_list(A.F32Array{len,B.heap(sd,src)}),U32.to_nat(from),U32.to_nat(count))
      %Equal.sym(Array<A.Cell> & Array<A.Cell>,A.copy(m,B.heap(sd,src),B.heap(dd,init),s,0),(B.heap(sd,src),B.heap(dd,out)),e) :
        {Laws.sliced(A.slice.fin(len,m,_)) == (A.F32Array{len,B.heap(sd,src)},target) : A.F32Array & List<&2,F32>}
      Equal.cong(List<&2,F32>,A.F32Array & List<&2,F32>,x => (A.F32Array{len,B.heap(sd,src)},x),
        A.to_list(A.F32Array{m,B.heap(dd,out)}),target,list_slice(len,sd,src,from,count,dd,out,hs,cs,hd,cd,seg))

def packed(+len: U32,+sd: Nat,+src: List<&2,A.Cell>,+from: U32,+count: U32,+max: Nat,+ec: {max == L.pow2(32n) : Nat},
  +hs: P.lt(sd,32n),+cs: F.covers(len,sd),fit: P.lt(Nat.add(M.width(U32.to_nat(from),U32.to_nat(count),U32.to_nat(len)),7n),max)) ->
  {Laws.sliced(A.slice(A.F32Array{len,B.heap(sd,src)},from,count)) ==
    (A.F32Array{len,B.heap(sd,src)},M.view(A.to_list(A.F32Array{len,B.heap(sd,src)}),U32.to_nat(from),U32.to_nat(count))) : A.F32Array & List<&2,F32>}:
  +s = U32.min(from,len)
  +m = M.word_width(len,from,count)
  +n = U32.to_nat(m)
  +dd = Alloc.cell_depth(m)
  +init = Fresh.fresh(m)
  +room : P.lt(Nat.add(n,7n),max) = (%Equal.sym(Nat,n,M.width(U32.to_nat(from),U32.to_nat(count),U32.to_nat(len)),M.clamp(len,from,count)) : P.lt(Nat.add(_,7n),max); fit)
  +real_fit = G.upper_rw(Nat.add(n,7n),max,L.pow2(32n),ec,room)
  +hd = Fresh.depth(m,real_fit)
  +cd = Round.capacity(m,real_fit)
  %Equal.sym(Array<A.Cell>,A.alloc(m),B.heap(dd,init),Fresh.heap(m)) :
    {Laws.sliced(A.slice.fin(len,m,A.copy(m,B.heap(sd,src),_,s,0))) ==
      (A.F32Array{len,B.heap(sd,src)},M.view(A.to_list(A.F32Array{len,B.heap(sd,src)}),U32.to_nat(from),U32.to_nat(count))) : A.F32Array & List<&2,F32>}
  copied(len,sd,src,from,count,dd,init,hs,cs,hd,cd,
    Copy.pick(U32.is_eq(B.offset(U32.or(s,0)),0),m,src,init,s,0,len,m,sd,dd,{==},max,ec,room,hs,hd,cs,cd,Fresh.size(m),M.buffer_span(len,from,count),N.le_refl(n)))

def packed_buffer(+len: U32,-buf: Array<A.Cell>,+from: U32,+count: U32,+max: Nat,ec: {max == L.pow2(32n) : Nat},valid: Laws.PackedBuffer(len,buf),
  fit: P.lt(Nat.add(M.width(U32.to_nat(from),U32.to_nat(count),U32.to_nat(len)),7n),max)) ->
  {Laws.sliced(A.slice(A.F32Array{len,buf},from,count)) ==
    (A.F32Array{len,buf},M.view(A.to_list(A.F32Array{len,buf}),U32.to_nat(from),U32.to_nat(count))) : A.F32Array & List<&2,F32>}:
  match valid:
    case Tuple{+d,Tuple{+xs,Tuple{e,Tuple{hd,Tuple{_,cover}}}}}:
      %e : {Laws.sliced(A.slice(A.F32Array{len,_},from,count)) ==
        (A.F32Array{len,_},M.view(A.to_list(A.F32Array{len,_}),U32.to_nat(from),U32.to_nat(count))) : A.F32Array & List<&2,F32>}
      packed(len,d,xs,from,count,max,ec,hd,cover,fit)

def well_packed(a: A.F32Array,+from: U32,+count: U32,valid: Laws.Packed(a),+max: Nat,ec: {max == L.pow2(32n) : Nat},
  fit: P.lt(Nat.add(M.width(U32.to_nat(from),U32.to_nat(count),U32.to_nat(Laws.len(a))),7n),max)) ->
  {Laws.sliced(A.slice(a,from,count)) == (a,M.view(A.to_list(a),U32.to_nat(from),U32.to_nat(count))) : A.F32Array & List<&2,F32>}:
  match a:
    case A.F32Array{+len,buf}: packed_buffer(len,buf,from,count,max,ec,valid,fit)
