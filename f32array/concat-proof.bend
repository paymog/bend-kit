import Base
import ./f32array.bend as A
import ./LAWS.bend as Laws
import ./packed-proof.bend as B
import ./list-view-proof.bend as V
import ./list-access-proof.bend as Access
import ./copy-list-proof.bend as CL
import ./copy-proof.bend as Copy
import ./copy-alloc-proof.bend as Fresh
import ./concat-piece-proof.bend as Piece
import ./concat-count-proof.bend as Count
import ./frame-proof.bend as F
import ./list-roundtrip-proof.bend as Round
import ./allocation-proof.bend as Alloc
import ./trace-layout.bend as Trace
import ./layout-proof.bend as G
import ../lemmas/lemmas.bend as L
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def Go(+xs: List<&2,Laws.PieceShape>,+dst: List<&2,A.Cell>,+dd: Nat,+at: U32,+len: U32) -> Type:
  {A.to_list(A.F32Array{len,A.concat.go(Laws.pack_pieces(xs),B.heap(dd,dst),at)}) ==
    V.append(V.gather(V.Packed{dst},U32.to_nat(at),Nil{}),Laws.concat_list(Laws.pack_pieces(xs))) : List<&2,F32>}

def stop(+len: U32,+at: U32,+dd: Nat,+dst: List<&2,A.Cell>,hd: P.lt(dd,32n),cd: F.covers(len,dd),
  sum: {Nat.add(U32.to_nat(at),0n) == U32.to_nat(len) : Nat}) -> Go(Nil{},dst,dd,at,len):
  +n = U32.to_nat(len)
  +a = U32.to_nat(at)
  +e = Equal.trans(Nat,n,Nat.add(a,0n),a,Equal.sym(Nat,Nat.add(a,0n),n,sum),N.add_zero(a))
  +out = V.gather(V.Packed{dst},a,Nil{})
  %Equal.sym(List<&2,F32>,A.to_list(A.F32Array{len,B.heap(dd,dst)}),V.gather(V.Packed{dst},n,Nil{}),Access.gather_view(len,dd,dst,hd,cd)) :
    {_ == V.append(out,Nil{}) : List<&2,F32>}
  %Equal.sym(Nat,n,a,e) : {V.gather(V.Packed{dst},_,Nil{}) == V.append(out,Nil{}) : List<&2,F32>}
  Equal.sym(List<&2,F32>,V.append(out,Nil{}),out,V.empty_tail(out))

def edge(+at: U32,+n: U32,+rem: Nat,+len: U32,
  sum: {Nat.add(U32.to_nat(at),Nat.add(U32.to_nat(n),rem)) == U32.to_nat(len) : Nat}) ->
  P.le(Nat.add(U32.to_nat(at),U32.to_nat(n)),U32.to_nat(len)):
  +a = U32.to_nat(at)
  +b = U32.to_nat(n)
  %sum : P.le(Nat.add(a,b),_)
  %N.add_assoc(a,b,rem) : P.le(Nat.add(a,b),_)
  N.le_add_right(Nat.add(a,b),rem)

def piece_fit(+at: U32,+n: U32,+len: U32,+cap: Nat,
  room: P.le(Nat.add(U32.to_nat(at),U32.to_nat(n)),U32.to_nat(len)),fit: P.lt(Nat.add(U32.to_nat(len),7n),cap)) ->
  P.lt(Nat.add(U32.to_nat(n),7n),cap):
  +a = U32.to_nat(at)
  +b = U32.to_nat(n)
  +m = U32.to_nat(len)
  +lo : P.le(b,Nat.add(a,b)) = (%N.add_comm(b,a) : P.le(b,_); N.le_add_right(b,a))
  N.lt_of_le_of_lt(Nat.add(b,7n),Nat.add(m,7n),cap,N.add_le_add_right(b,m,7n,P.le_trans(b,Nat.add(a,b),m,lo,room)),fit)

def joined(+t: List<&2,Laws.PieceShape>,+n: U32,+sd: Nat,+src: List<&2,A.Cell>,+dst: List<&2,A.Cell>,+dd: Nat,+at: U32,+len: U32,
  advance: {U32.to_nat(U32.add(at,n)) == Nat.add(U32.to_nat(at),U32.to_nat(n)) : Nat},
  next: @out: List<&2,A.Cell> -> P.le(Nat.pow(2n,dd),B.size(out)) -> Go(t,out,dd,U32.add(at,n),len),
  step: Piece.Written(n,sd,src,at,dd,dst)) -> Go(Con{Laws.PieceShape{n,sd,src},t},dst,dd,at,len):
  match step:
    case Tuple{+out,Tuple{written,Tuple{size,append}}}:
      +i = U32.add(at,n)
      +pre = V.gather(V.Packed{dst},U32.to_nat(at),Nil{})
      +mid = A.to_list(A.F32Array{n,B.heap(sd,src)})
      +suffix = Laws.concat_list(Laws.pack_pieces(t))
      +prefix = V.gather(V.Packed{out},U32.to_nat(i),Nil{})
      +sum = Nat.add(U32.to_nat(at),U32.to_nat(n))
      %Equal.sym(Array<A.Cell>,A.snd(A.copy(n,B.heap(sd,src),B.heap(dd,dst),0,at)),B.heap(dd,out),written) :
        {A.to_list(A.F32Array{len,A.concat.go(Laws.pack_pieces(t),_,i)}) == V.append(pre,V.append(mid,suffix)) : List<&2,F32>}
      %Equal.sym(List<&2,F32>,A.to_list(A.F32Array{len,A.concat.go(Laws.pack_pieces(t),B.heap(dd,out),i)}),V.append(prefix,suffix),next(out,size)) :
        {_ == V.append(pre,V.append(mid,suffix)) : List<&2,F32>}
      %Equal.sym(Nat,U32.to_nat(i),sum,advance) :
        {V.append(V.gather(V.Packed{out},_,Nil{}),suffix) == V.append(pre,V.append(mid,suffix)) : List<&2,F32>}
      %Equal.sym(List<&2,F32>,V.gather(V.Packed{out},sum,Nil{}),V.append(pre,mid),append) :
        {V.append(_,suffix) == V.append(pre,V.append(mid,suffix)) : List<&2,F32>}
      CL.append_assoc(pre,mid,suffix)

def go(+xs: List<&2,Laws.PieceShape>,+dst: List<&2,A.Cell>,+dd: Nat,+at: U32,+len: U32,+max: Nat,+ec: {max == L.pow2(32n) : Nat},
  +hd: P.lt(dd,32n),+cd: F.covers(len,dd),size: P.le(Nat.pow(2n,dd),B.size(dst)),+fit: P.lt(Nat.add(U32.to_nat(len),7n),max),
  +sum: {Nat.add(U32.to_nat(at),Laws.concat_size(Laws.pack_pieces(xs))) == U32.to_nat(len) : Nat},valid: Laws.PiecesWellPacked(xs)) -> Go(xs,dst,dd,at,len):
  match xs:
    case Nil{}: stop(len,at,dd,dst,hd,cd,sum)
    case Con{Laws.PieceShape{+n,+sd,+src},+t}:
      match valid:
        case Tuple{hs,Tuple{_,Tuple{cs,rest}}}:
          +r = Laws.concat_size(Laws.pack_pieces(t))
          +bound = edge(at,n,r,len,sum)
          +i = U32.add(at,n)
          +advance = Copy.add(at,n,len,bound)
          +after = Equal.trans(Nat,Nat.add(U32.to_nat(i),r),Nat.add(U32.to_nat(at),Nat.add(U32.to_nat(n),r)),U32.to_nat(len),Count.step(at,n,r,advance),sum)
          joined(t,n,sd,src,dst,dd,at,len,advance,
            out => cap => go(t,out,dd,i,len,max,ec,hd,cd,cap,fit,after,rest),
            Piece.write_piece(n,sd,src,at,dd,dst,len,hs,cs,hd,cd,size,max,ec,piece_fit(at,n,len,max,bound,fit),bound))

def by_shape(+xs: List<&2,Laws.PieceShape>,+max: Nat,+ec: {max == L.pow2(32n) : Nat},valid: Laws.PiecesWellPacked(xs),
  +fit: P.lt(Nat.add(Laws.concat_size(Laws.pack_pieces(xs)),7n),max)) ->
  {A.to_list(A.concat(Laws.pack_pieces(xs))) == Laws.concat_list(Laws.pack_pieces(xs)) : List<&2,F32>}:
  +size = Laws.concat_size(Laws.pack_pieces(xs))
  +len = U32.from_nat(size)
  +room = Trace.sum_left_bound(size,7n,max,fit)
  +e = L.u32_to_from_nat(size,G.nat_lt(size,L.pow2(32n),G.upper_rw(size,max,L.pow2(32n),ec,room)))
  +within : P.lt(Nat.add(U32.to_nat(len),7n),max) = (%Equal.sym(Nat,U32.to_nat(len),size,e) : P.lt(Nat.add(_,7n),max); fit)
  +real = G.upper_rw(Nat.add(U32.to_nat(len),7n),max,L.pow2(32n),ec,within)
  %Equal.sym(List<&1,A.F32Array> & U32,A.concat.total(Laws.pack_pieces(xs),0),(Laws.pack_pieces(xs),len),Count.total(xs,0,max,ec,room)) :
    {A.to_list(A.concat.of(_)) == Laws.concat_list(Laws.pack_pieces(xs)) : List<&2,F32>}
  %Equal.sym(Array<A.Cell>,A.alloc(len),B.heap(Alloc.cell_depth(len),Fresh.fresh(len)),Fresh.heap(len)) :
    {A.to_list(A.F32Array{len,A.concat.go(Laws.pack_pieces(xs),_,0)}) == Laws.concat_list(Laws.pack_pieces(xs)) : List<&2,F32>}
  go(xs,Fresh.fresh(len),Alloc.cell_depth(len),0,len,max,ec,Fresh.depth(len,real),Round.capacity(len,real),Fresh.size(len),within,
    Equal.sym(Nat,U32.to_nat(len),size,e),valid)

def transport(-xs: List<&1,A.F32Array>,+max: Nat,ec: {max == L.pow2(32n) : Nat},packed: Laws.PackedPieces(xs)) ->
  P.lt(Nat.add(Laws.concat_size(xs),7n),max) -> {A.to_list(A.concat(xs)) == Laws.concat_list(xs) : List<&2,F32>}:
  match packed:
    case Tuple{+shape,Tuple{e,valid}}:
      %e : P.lt(Nat.add(Laws.concat_size(_),7n),max) -> {A.to_list(A.concat(_)) == Laws.concat_list(_) : List<&2,F32>}
      fit => by_shape(shape,max,ec,valid,fit)
