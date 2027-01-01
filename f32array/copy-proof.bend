import Base
import ./f32array.bend as A
import ./packed-proof.bend as B
import ./codec-model.bend as C
import ./copy-align-proof.bend as Align
import ./copy-cells-proof.bend as Cells
import ./copy-element-proof.bend as Elem
import ./copy-trim-proof.bend as Trim
import ./copy-cell-view-proof.bend as CellView
import ./list-build-proof.bend as Build
import ./list-view-proof.bend as V
import ./list-roundtrip-proof.bend as Round
import ./frame-proof.bend as Frame
import ./trace-layout.bend as Trace
import ./layout-proof.bend as G
import ./allocation-proof.bend as Alloc
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def sum_bound(+a: Nat,+j: Nat,+n: Nat,+len: U32,h: P.lt(j,n),fit: P.le(Nat.add(a,n),U32.to_nat(len))) -> P.lt(Nat.add(a,j),U32.to_nat(len)):
  Trace.proof_lt_le(Nat.add(a,j),Nat.add(a,n),U32.to_nat(len),N.add_lt_add_left(j,n,a,h),fit)

def add(+a: U32,+m: U32,+len: U32,fit: P.le(Nat.add(U32.to_nat(a),U32.to_nat(m)),U32.to_nat(len))) ->
  {U32.to_nat(U32.add(a,m)) == Nat.add(U32.to_nat(a),U32.to_nat(m)) : Nat}:
  +n = Nat.add(U32.to_nat(a),U32.to_nat(m))
  L.u32_add_nat(a,m,N.lt_of_le_of_lt(n,U32.to_nat(len),L.pow2(32n),fit,L.u32_to_nat_lt(len)))

def cell_bound(+a: U32,+m: U32,+len: U32,+depth: Nat,aligned: {U32.to_nat(a) == Nat.mul(8n,U32.to_nat(B.slot(a))) : Nat},
  fit: P.le(Nat.add(U32.to_nat(a),U32.to_nat(m)),U32.to_nat(len)),cover: Frame.covers(len,depth)) ->
  P.le(Nat.add(U32.to_nat(B.slot(a)),Align.ceil(U32.to_nat(m))),Nat.pow(2n,depth)):
  +q = U32.to_nat(B.slot(a))
  +n = U32.to_nat(m)
  +base = Nat.mul(8n,q)
  +at = Nat.add(U32.to_nat(a),n)
  +limit = U32.to_nat(len)
  +bound = Trace.move_le(Nat.add(base,n),at,limit,Equal.cong(Nat,Nat,x => Nat.add(x,n),base,U32.to_nat(a),Equal.sym(Nat,U32.to_nat(a),base,aligned)),fit)
  %Align.ceil_shift(q,n) : P.le(_,Nat.pow(2n,depth))
  P.le_trans(Align.ceil(Nat.add(base,n)),Align.ceil(limit),Nat.pow(2n,depth),Trim.ceil_mono(Nat.add(base,n),limit,bound),cover)

def word_bound(+i: Nat,+d: Nat,+max: Nat,e: {max == L.pow2(32n) : Nat},hd: P.lt(d,32n),hi: P.le(i,Nat.pow(2n,d))) -> P.le(i,max):
  %Equal.sym(Nat,max,L.pow2(32n),e) : P.le(i,_)
  P.le_trans(i,L.pow2(d),L.pow2(32n),
    (%Equal.sym(Nat,L.pow2(d),Nat.pow(2n,d),Alloc.pow_bridge(d)) : P.le(i,_); hi),Alloc.pow_le(d,32n,Alloc.weaken_lt(d,32n,hd)))

def Prefix(+out: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+d: Nat) -> Type:
  V.Agreement(d,V.Packed{out},V.Packed{dst})

def Segment(+out: List<&2,A.Cell>,+src: List<&2,A.Cell>,+s: Nat,+d: Nat,+n: Nat) -> Type:
  V.Agreement(n,V.Window{out,d},V.Window{src,s})

def Copied(+aligned: Bool,+m: U32,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: U32,+d: U32,+sd: Nat,+dd: Nat) -> Type:
  Sigma<&1,&1,List<&2,A.Cell>, out =>
    {A.copy.pick(aligned,m,B.heap(sd,src),B.heap(dd,dst),s,d) == (B.heap(sd,src),B.heap(dd,out)) : Array<A.Cell> & Array<A.Cell>} &
    P.le(Nat.pow(2n,dd),B.size(out)) &
    Prefix(out,dst,U32.to_nat(d)) & Segment(out,src,U32.to_nat(s),U32.to_nat(d),U32.to_nat(m))>

def scalar_prefix(k: Nat,+n: Nat,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: Nat,+d: Nat,+len: U32,+depth: Nat,
  +size: P.le(Nat.pow(2n,depth),B.size(dst)),+cover: Frame.covers(len,depth),
  +bound: P.le(Nat.add(d,n),U32.to_nat(len)),+h: P.le(k,d)) ->
  Prefix(Build.writes(Elem.window(n,src,s),dst,d),dst,k):
  match k:
    case 0n: Unit{}
    case 1n++p:
      +i = Trace.proof_lt_le(p,1n+p,d,N.lt_succ_self(p),h)
      (Elem.before(n,src,dst,s,d,p,len,depth,size,cover,bound,i),
       scalar_prefix(p,n,src,dst,s,d,len,depth,size,cover,bound,N.le_of_lt(p,d,i)))

def scalar_segment(k: Nat,+n: Nat,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: Nat,+d: Nat,+len: U32,+depth: Nat,
  +size: P.le(Nat.pow(2n,depth),B.size(dst)),+cover: Frame.covers(len,depth),
  +bound: P.le(Nat.add(d,n),U32.to_nat(len)),+h: P.le(k,n)) ->
  Segment(Build.writes(Elem.window(n,src,s),dst,d),src,s,d,k):
  match k:
    case 0n: Unit{}
    case 1n++p:
      +i = Trace.proof_lt_le(p,1n+p,n,N.lt_succ_self(p),h)
      (Elem.point(n,src,dst,s,d,p,len,depth,size,cover,bound,i),
       scalar_segment(p,n,src,dst,s,d,len,depth,size,cover,bound,N.le_of_lt(p,n,i)))

def scalar(+m: U32,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: U32,+d: U32,+ls: U32,+ld: U32,+sd: Nat,+dd: Nat,
  hs: P.lt(sd,32n),hd: P.lt(dd,32n),cs: Frame.covers(ls,sd),+cd: Frame.covers(ld,dd),+sz: P.le(Nat.pow(2n,dd),B.size(dst)),
  sb: P.le(Nat.add(U32.to_nat(s),U32.to_nat(m)),U32.to_nat(ls)),+db: P.le(Nat.add(U32.to_nat(d),U32.to_nat(m)),U32.to_nat(ld))) ->
  Copied(False{},m,src,dst,s,d,sd,dd):
  +n = U32.to_nat(m)
  +i = U32.to_nat(s)
  +j = U32.to_nat(d)
  +xs = Elem.window(n,src,i)
  +out = Build.writes(xs,dst,j)
  e : {A.copy.pick(False{},m,B.heap(sd,src),B.heap(dd,dst),s,d) == (B.heap(sd,src),B.heap(dd,out)) : Array<A.Cell> & Array<A.Cell>} =
    (%L.u32_from_to_nat(s) : {A.copy.go(n,A.peek(B.heap(sd,src),_),B.heap(dd,dst),_,d) == (B.heap(sd,src),B.heap(dd,out)) : Array<A.Cell> & Array<A.Cell>};
     %L.u32_from_to_nat(d) : {A.copy.go(n,A.peek(B.heap(sd,src),U32.from_nat(i)),B.heap(dd,dst),U32.from_nat(i),_) == (B.heap(sd,src),B.heap(dd,out)) : Array<A.Cell> & Array<A.Cell>};
     Elem.copy(n,src,dst,i,j,ls,ld,sd,dd,hs,hd,cs,cd,sz,sb,db))
  (out,(e,(Build.writes_keeps_size(xs,dst,j,dd,sz),
    (scalar_prefix(j,n,src,dst,i,j,ld,dd,sz,cd,db,N.le_refl(j)),
     scalar_segment(n,n,src,dst,i,j,ld,dd,sz,cd,db,N.le_refl(n))))))

def bounded(+x: Nat,+len: U32,+d: Nat,lim: P.le(x,U32.to_nat(len)),cover: Frame.covers(len,d)) -> P.le(Align.ceil(x),Nat.pow(2n,d)):
  P.le_trans(Align.ceil(x),Align.ceil(U32.to_nat(len)),Nat.pow(2n,d),Trim.ceil_mono(x,U32.to_nat(len),lim),cover)

def pack_end(+a: U32,+m: U32,+len: U32,+d: Nat,
  +fit: P.le(Nat.add(U32.to_nat(a),U32.to_nat(m)),U32.to_nat(len)),cover: Frame.covers(len,d)) ->
  Frame.covers(U32.add(a,m),d):
  %Equal.sym(Nat,U32.to_nat(U32.add(a,m)),Nat.add(U32.to_nat(a),U32.to_nat(m)),add(a,m,len,fit)) : P.le(Align.ceil(_),Nat.pow(2n,d))
  bounded(Nat.add(U32.to_nat(a),U32.to_nat(m)),len,d,fit,cover)

def before_end(+d: U32,+m: U32,+end: U32,j: Nat,e: {U32.to_nat(end) == Nat.add(U32.to_nat(d),U32.to_nat(m)) : Nat},
  h: P.lt(j,U32.to_nat(d))) -> P.lt(j,U32.to_nat(end)):
  %Equal.sym(Nat,U32.to_nat(end),Nat.add(U32.to_nat(d),U32.to_nat(m)),e) : P.lt(j,_)
  Trace.proof_lt_le(j,U32.to_nat(d),Nat.add(U32.to_nat(d),U32.to_nat(m)),h,N.le_add_right(U32.to_nat(d),U32.to_nat(m)))

def trim_prefix(+m: U32,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: U32,+d: U32,+dd: Nat,+end: U32,
  +ed: {U32.to_nat(d) == Nat.mul(8n,U32.to_nat(B.slot(d))) : Nat},+ee: {U32.to_nat(end) == Nat.add(U32.to_nat(d),U32.to_nat(m)) : Nat},
  +size: P.le(Nat.pow(2n,dd),B.size(Cells.move_cells(Align.ceil(U32.to_nat(m)),src,dst,U32.to_nat(B.slot(s)),U32.to_nat(B.slot(d))))),
  +cover: Frame.covers(end,dd),+j: Nat,+h: P.lt(j,U32.to_nat(d))) ->
  {C.peek(Trim.model(U32.is_ne(B.offset(end),0),end,Cells.move_cells(Align.ceil(U32.to_nat(m)),src,dst,U32.to_nat(B.slot(s)),U32.to_nat(B.slot(d)))),U32.from_nat(j)) ==
    C.peek(dst,U32.from_nat(j)) : F32}:
  +n = Align.ceil(U32.to_nat(m))
  +si = U32.to_nat(B.slot(s))
  +di = U32.to_nat(B.slot(d))
  +out = Cells.move_cells(n,src,dst,si,di)
  +part = U32.is_ne(B.offset(end),0)
  +k = U32.from_nat(j)
  +bound = before_end(d,m,end,j,ee,h)
  +ek = Build.address(j,end,bound)
  +hi = G.move_lt(U32.to_nat(k),j,U32.to_nat(end),ek,bound)
  +frame = Trim.before(part,end,dd,out,k,size,Trim.trim_index(part,end,dd,cover,{==}),hi)
  Equal.trans(F32,C.peek(Trim.model(part,end,out),k),C.peek(out,k),C.peek(dst,k),frame,
    CellView.prefix(n,src,dst,si,di,k,
      (%ed : P.lt(U32.to_nat(k),_); G.move_lt(U32.to_nat(k),j,U32.to_nat(d),ek,h))))

def position(+j: Nat,+a: U32,+m: U32,+len: U32,+base: Nat,
  e: {U32.to_nat(a) == Nat.mul(8n,base) : Nat},+h: P.lt(j,U32.to_nat(m)),
  fit: P.le(Nat.add(U32.to_nat(a),U32.to_nat(m)),U32.to_nat(len))) ->
  {U32.to_nat(U32.from_nat(Nat.add(U32.to_nat(a),j))) == Nat.add(Nat.mul(8n,base),U32.to_nat(U32.from_nat(j))) : Nat}:
  +i = Nat.add(U32.to_nat(a),j)
  %Equal.sym(Nat,U32.to_nat(U32.from_nat(j)),j,Build.address(j,m,h)) : {U32.to_nat(U32.from_nat(i)) == Nat.add(Nat.mul(8n,base),_) : Nat}
  %e : {U32.to_nat(U32.from_nat(i)) == Nat.add(_,j) : Nat}
  Build.address(i,len,sum_bound(U32.to_nat(a),j,U32.to_nat(m),len,h,fit))

def trim_point(+m: U32,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: U32,+d: U32,+ls: U32,+dd: Nat,+end: U32,
  es: {U32.to_nat(s) == Nat.mul(8n,U32.to_nat(B.slot(s))) : Nat},ed: {U32.to_nat(d) == Nat.mul(8n,U32.to_nat(B.slot(d))) : Nat},
  +ee: {U32.to_nat(end) == Nat.add(U32.to_nat(d),U32.to_nat(m)) : Nat},
  +size: P.le(Nat.pow(2n,dd),B.size(Cells.move_cells(Align.ceil(U32.to_nat(m)),src,dst,U32.to_nat(B.slot(s)),U32.to_nat(B.slot(d))))),
  +cover: Frame.covers(end,dd),cap: P.le(Nat.add(U32.to_nat(B.slot(d)),Align.ceil(U32.to_nat(m))),B.size(dst)),
  sb: P.le(Nat.add(U32.to_nat(s),U32.to_nat(m)),U32.to_nat(ls)),+j: Nat,+h: P.lt(j,U32.to_nat(m))) ->
  {C.peek(Trim.model(U32.is_ne(B.offset(end),0),end,Cells.move_cells(Align.ceil(U32.to_nat(m)),src,dst,U32.to_nat(B.slot(s)),U32.to_nat(B.slot(d)))),U32.from_nat(Nat.add(U32.to_nat(d),j))) ==
    C.peek(src,U32.from_nat(Nat.add(U32.to_nat(s),j))) : F32}:
  +n = U32.to_nat(m)
  +si = U32.to_nat(B.slot(s))
  +di = U32.to_nat(B.slot(d))
  +i = Nat.add(U32.to_nat(d),j)
  +a = U32.from_nat(Nat.add(U32.to_nat(s),j))
  +b = U32.from_nat(i)
  +off = U32.from_nat(j)
  +out = Cells.move_cells(Align.ceil(n),src,dst,si,di)
  +part = U32.is_ne(B.offset(end),0)
  +bound : P.lt(i,U32.to_nat(end)) = (%Equal.sym(Nat,U32.to_nat(end),Nat.add(U32.to_nat(d),n),ee) : P.lt(i,_);
    N.add_lt_add_left(j,n,U32.to_nat(d),h))
  +room = Trace.move_le(Nat.add(U32.to_nat(d),n),U32.to_nat(end),U32.to_nat(end),
    Equal.sym(Nat,U32.to_nat(end),Nat.add(U32.to_nat(d),n),ee),N.le_refl(U32.to_nat(end)))
  Equal.trans(F32,C.peek(Trim.model(part,end,out),b),C.peek(out,b),C.peek(src,a),
    Trim.before(part,end,dd,out,b,size,Trim.trim_index(part,end,dd,cover,{==}),G.move_lt(U32.to_nat(b),i,U32.to_nat(end),Build.address(i,end,bound),bound)),
    CellView.point(n,src,dst,si,di,off,a,b,position(j,s,m,ls,si,es,h,sb),position(j,d,m,end,di,ed,h,room),
      G.move_lt(U32.to_nat(off),j,n,Build.address(j,m,h),h),cap))

def AlignedOut(+m: U32,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: U32,+d: U32) -> List<&2,A.Cell>:
  Cells.move_cells(Align.ceil(U32.to_nat(m)),src,dst,U32.to_nat(B.slot(s)),U32.to_nat(B.slot(d)))

def aligned_prefix(k: Nat,+m: U32,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: U32,+d: U32,+dd: Nat,+end: U32,
  +ed: {U32.to_nat(d) == Nat.mul(8n,U32.to_nat(B.slot(d))) : Nat},+ee: {U32.to_nat(end) == Nat.add(U32.to_nat(d),U32.to_nat(m)) : Nat},
  +size: P.le(Nat.pow(2n,dd),B.size(AlignedOut(m,src,dst,s,d))),+cover: Frame.covers(end,dd),+h: P.le(k,U32.to_nat(d))) ->
  Prefix(Trim.model(U32.is_ne(B.offset(end),0),end,AlignedOut(m,src,dst,s,d)),dst,k):
  match k:
    case 0n: Unit{}
    case 1n++p:
      +n = U32.to_nat(d)
      +i = Trace.proof_lt_le(p,1n+p,n,N.lt_succ_self(p),h)
      (trim_prefix(m,src,dst,s,d,dd,end,ed,ee,size,cover,p,i),
       aligned_prefix(p,m,src,dst,s,d,dd,end,ed,ee,size,cover,N.le_of_lt(p,n,i)))

def aligned_segment(k: Nat,+m: U32,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: U32,+d: U32,+ls: U32,+dd: Nat,+end: U32,
  +es: {U32.to_nat(s) == Nat.mul(8n,U32.to_nat(B.slot(s))) : Nat},+ed: {U32.to_nat(d) == Nat.mul(8n,U32.to_nat(B.slot(d))) : Nat},
  +ee: {U32.to_nat(end) == Nat.add(U32.to_nat(d),U32.to_nat(m)) : Nat},
  +size: P.le(Nat.pow(2n,dd),B.size(AlignedOut(m,src,dst,s,d))),+cover: Frame.covers(end,dd),
  +cap: P.le(Nat.add(U32.to_nat(B.slot(d)),Align.ceil(U32.to_nat(m))),B.size(dst)),
  +sb: P.le(Nat.add(U32.to_nat(s),U32.to_nat(m)),U32.to_nat(ls)),+h: P.le(k,U32.to_nat(m))) ->
  Segment(Trim.model(U32.is_ne(B.offset(end),0),end,AlignedOut(m,src,dst,s,d)),src,U32.to_nat(s),U32.to_nat(d),k):
  match k:
    case 0n: Unit{}
    case 1n++p:
      +n = U32.to_nat(m)
      +i = Trace.proof_lt_le(p,1n+p,n,N.lt_succ_self(p),h)
      (trim_point(m,src,dst,s,d,ls,dd,end,es,ed,ee,size,cover,cap,sb,p,i),
       aligned_segment(p,m,src,dst,s,d,ls,dd,end,es,ed,ee,size,cover,cap,sb,N.le_of_lt(p,n,i)))

def run_cells(+m: U32,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: U32,+d: U32,+sd: Nat,+dd: Nat,
  +max: Nat,+emax: {max == L.pow2(32n) : Nat},count: {U32.to_nat(A.cells(m)) == Align.ceil(U32.to_nat(m)) : Nat},
  +hs: P.lt(sd,32n),+hd: P.lt(dd,32n),sz: P.le(Nat.pow(2n,dd),B.size(dst)),
  +sc: P.le(Nat.add(U32.to_nat(s),Align.ceil(U32.to_nat(m))),Nat.pow(2n,sd)),
  +dc: P.le(Nat.add(U32.to_nat(d),Align.ceil(U32.to_nat(m))),Nat.pow(2n,dd))) ->
  {A.copy.cells(U32.to_nat(A.cells(m)),Array.get(A.Cell,B.heap(sd,src),s),B.heap(dd,dst),s,d) ==
    (B.heap(sd,src),B.heap(dd,Cells.move_cells(Align.ceil(U32.to_nat(m)),src,dst,U32.to_nat(s),U32.to_nat(d)))) : Array<A.Cell> & Array<A.Cell>}:
  +n = Align.ceil(U32.to_nat(m))
  +i = U32.to_nat(s)
  +j = U32.to_nat(d)
  +out = Cells.move_cells(n,src,dst,i,j)
  %Equal.sym(Nat,U32.to_nat(A.cells(m)),n,count) :
    {A.copy.cells(_,Array.get(A.Cell,B.heap(sd,src),s),B.heap(dd,dst),s,d) == (B.heap(sd,src),B.heap(dd,out)) : Array<A.Cell> & Array<A.Cell>}
  %L.u32_from_to_nat(s) :
    {A.copy.cells(n,Array.get(A.Cell,B.heap(sd,src),_),B.heap(dd,dst),_,d) == (B.heap(sd,src),B.heap(dd,out)) : Array<A.Cell> & Array<A.Cell>}
  %L.u32_from_to_nat(d) :
    {A.copy.cells(n,Array.get(A.Cell,B.heap(sd,src),U32.from_nat(i)),B.heap(dd,dst),U32.from_nat(i),_) == (B.heap(sd,src),B.heap(dd,out)) : Array<A.Cell> & Array<A.Cell>}
  Cells.copy_cells(n,src,dst,i,j,sd,dd,hs,hd,sz,max,emax,sc,dc,
    word_bound(Nat.add(i,n),sd,max,emax,hs,sc),word_bound(Nat.add(j,n),dd,max,emax,hd,dc))

def aligned(+m: U32,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: U32,+d: U32,+ls: U32,+ld: U32,+sd: Nat,+dd: Nat,
  +es: {U32.to_nat(s) == Nat.mul(8n,U32.to_nat(B.slot(s))) : Nat},+ed: {U32.to_nat(d) == Nat.mul(8n,U32.to_nat(B.slot(d))) : Nat},
  +max: Nat,+emax: {max == L.pow2(32n) : Nat},fit: P.lt(Nat.add(U32.to_nat(m),7n),max),
  hs: P.lt(sd,32n),+hd: P.lt(dd,32n),cs: Frame.covers(ls,sd),+cd: Frame.covers(ld,dd),+sz: P.le(Nat.pow(2n,dd),B.size(dst)),
  +sb: P.le(Nat.add(U32.to_nat(s),U32.to_nat(m)),U32.to_nat(ls)),+db: P.le(Nat.add(U32.to_nat(d),U32.to_nat(m)),U32.to_nat(ld))) ->
  Copied(True{},m,src,dst,s,d,sd,dd):
  +n = Align.ceil(U32.to_nat(m))
  +i = U32.to_nat(B.slot(s))
  +j = U32.to_nat(B.slot(d))
  +end = U32.add(d,m)
  +part = U32.is_ne(B.offset(end),0)
  +out = Cells.move_cells(n,src,dst,i,j)
  +dst1 = Trim.model(part,end,out)
  +ee = add(d,m,ld,db)
  +hdst = cell_bound(d,m,ld,dd,ed,db,cd)
  +cover = pack_end(d,m,ld,dd,db,cd)
  +size = Cells.preserves_size(n,src,dst,i,j,Nat.pow(2n,dd),sz)
  +room = P.le_trans(Nat.add(j,n),Nat.pow(2n,dd),B.size(dst),hdst,sz)
  count = Round.cells_exact(m,G.upper_rw(Nat.add(U32.to_nat(m),7n),max,L.pow2(32n),emax,fit))
  run = run_cells(m,src,dst,B.slot(s),B.slot(d),sd,dd,max,emax,count,hs,hd,sz,cell_bound(s,m,ls,sd,es,sb,cs),hdst)
  e : {A.copy.pick(True{},m,B.heap(sd,src),B.heap(dd,dst),s,d) == (B.heap(sd,src),B.heap(dd,dst1)) : Array<A.Cell> & Array<A.Cell>} =
    (%Equal.sym(Array<A.Cell> & Array<A.Cell>,A.copy.cells(U32.to_nat(A.cells(m)),Array.get(A.Cell,B.heap(sd,src),B.slot(s)),B.heap(dd,dst),B.slot(s),B.slot(d)),(B.heap(sd,src),B.heap(dd,out)),run) :
       {A.copy.trim(end,_) == (B.heap(sd,src),B.heap(dd,dst1)) : Array<A.Cell> & Array<A.Cell>};
     Equal.cong(Array<A.Cell>,Array<A.Cell> & Array<A.Cell>,x => (B.heap(sd,src),x),A.trim(B.heap(dd,out),end),B.heap(dd,dst1),
       Trim.heap(part,end,dd,out,hd,size,Trim.trim_index(part,end,dd,cover,{==}))))
  (dst1,(e,(Trim.keeps_size(part,end,out,Nat.pow(2n,dd),size),
    (aligned_prefix(U32.to_nat(d),m,src,dst,s,d,dd,end,ed,ee,size,cover,N.le_refl(U32.to_nat(d))),
     aligned_segment(U32.to_nat(m),m,src,dst,s,d,ls,dd,end,es,ed,ee,size,cover,room,sb,N.le_refl(U32.to_nat(m)))))))

def aligned_with_offsets(+m: U32,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: U32,+d: U32,+ls: U32,+ld: U32,+sd: Nat,+dd: Nat,
  offsets: {U32.to_nat(B.offset(s)) == 0n : Nat} & {U32.to_nat(B.offset(d)) == 0n : Nat},
  +max: Nat,emax: {max == L.pow2(32n) : Nat},fit: P.lt(Nat.add(U32.to_nat(m),7n),max),
  hs: P.lt(sd,32n),hd: P.lt(dd,32n),cs: Frame.covers(ls,sd),cd: Frame.covers(ld,dd),sz: P.le(Nat.pow(2n,dd),B.size(dst)),
  sb: P.le(Nat.add(U32.to_nat(s),U32.to_nat(m)),U32.to_nat(ls)),db: P.le(Nat.add(U32.to_nat(d),U32.to_nat(m)),U32.to_nat(ld))) ->
  Copied(True{},m,src,dst,s,d,sd,dd):
  match offsets:
    case Tuple{es,ed}:
      aligned(m,src,dst,s,d,ls,ld,sd,dd,Align.width(s,es),Align.width(d,ed),max,emax,fit,hs,hd,cs,cd,sz,sb,db)

def pick(branch: Bool,+m: U32,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+s: U32,+d: U32,+ls: U32,+ld: U32,+sd: Nat,+dd: Nat,
  eq: {U32.is_eq(B.offset(U32.or(s,d)),0) == branch : Bool},
  +max: Nat,emax: {max == L.pow2(32n) : Nat},fit: P.lt(Nat.add(U32.to_nat(m),7n),max),
  hs: P.lt(sd,32n),hd: P.lt(dd,32n),cs: Frame.covers(ls,sd),cd: Frame.covers(ld,dd),sz: P.le(Nat.pow(2n,dd),B.size(dst)),
  sb: P.le(Nat.add(U32.to_nat(s),U32.to_nat(m)),U32.to_nat(ls)),db: P.le(Nat.add(U32.to_nat(d),U32.to_nat(m)),U32.to_nat(ld))) ->
  Copied(branch,m,src,dst,s,d,sd,dd):
  match branch:
    case False{}: scalar(m,src,dst,s,d,ls,ld,sd,dd,hs,hd,cs,cd,sz,sb,db)
    case True{}:
      aligned_with_offsets(m,src,dst,s,d,ls,ld,sd,dd,Align.word_offsets(s,d,eq),max,emax,fit,hs,hd,cs,cd,sz,sb,db)
