import Base
import ./f32array.bend as A
import ./LAWS.bend as Laws
import ./trace-layout.bend as Trace
import ./layout-proof.bend as G
import ../lemmas/lemmas.bend as L
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def add(+a: U32,+b: U32,+max: Nat,ec: {max == L.pow2(32n) : Nat},fit: P.lt(Nat.add(U32.to_nat(a),U32.to_nat(b)),max)) ->
  {U32.to_nat(U32.add(a,b)) == Nat.add(U32.to_nat(a),U32.to_nat(b)) : Nat}:
  +n = Nat.add(U32.to_nat(a),U32.to_nat(b))
  L.u32_add_nat(a,b,G.nat_lt(n,L.pow2(32n),G.upper_rw(n,max,L.pow2(32n),ec,fit)))

def step(+a: U32,+b: U32,+rem: Nat,e: {U32.to_nat(U32.add(a,b)) == Nat.add(U32.to_nat(a),U32.to_nat(b)) : Nat}) ->
  {Nat.add(U32.to_nat(U32.add(a,b)),rem) == Nat.add(U32.to_nat(a),Nat.add(U32.to_nat(b),rem)) : Nat}:
  +i = U32.to_nat(a)
  +j = U32.to_nat(b)
  Equal.trans(Nat,Nat.add(U32.to_nat(U32.add(a,b)),rem),Nat.add(Nat.add(i,j),rem),Nat.add(i,Nat.add(j,rem)),
    Equal.cong(Nat,Nat,x => Nat.add(x,rem),U32.to_nat(U32.add(a,b)),Nat.add(i,j),e),N.add_assoc(i,j,rem))

def next(+a: U32,+b: U32,+rem: Nat,+max: Nat,ec: {max == L.pow2(32n) : Nat},
  fit: P.lt(Nat.add(U32.to_nat(a),Nat.add(U32.to_nat(b),rem)),max)) ->
  {Nat.add(U32.to_nat(U32.add(a,b)),rem) == Nat.add(U32.to_nat(a),Nat.add(U32.to_nat(b),rem)) : Nat}:
  +i = U32.to_nat(a)
  +j = U32.to_nat(b)
  +sum = Nat.add(i,j)
  +x = Nat.add(sum,rem)
  +y = Nat.add(i,Nat.add(j,rem))
  +eq = N.add_assoc(i,j,rem)
  step(a,b,rem,add(a,b,max,ec,Trace.sum_left_bound(sum,rem,max,(%Equal.sym(Nat,x,y,eq) : P.lt(_,max); fit))))

def total(+xs: List<&2,Laws.PieceShape>,+at: U32,+max: Nat,+ec: {max == L.pow2(32n) : Nat},
  +fit: P.lt(Nat.add(U32.to_nat(at),Laws.concat_size(Laws.pack_pieces(xs))),max)) ->
  {A.concat.total(Laws.pack_pieces(xs),at) == (Laws.pack_pieces(xs),U32.from_nat(Nat.add(U32.to_nat(at),Laws.concat_size(Laws.pack_pieces(xs))))) : List<&1,A.F32Array> & U32}:
  match xs:
    case Nil{}:
      %Equal.sym(Nat,Nat.add(U32.to_nat(at),0n),U32.to_nat(at),N.add_zero(U32.to_nat(at))) :
        {(Nil{},at) == (Nil{},U32.from_nat(_)) : List<&1,A.F32Array> & U32}
      %Equal.sym(U32,U32.from_nat(U32.to_nat(at)),at,L.u32_from_to_nat(at)) : {(Nil{},at) == (Nil{},_) : List<&1,A.F32Array> & U32}
      {==}
    case Con{Laws.PieceShape{+n,+d,+cells},+t}:
      +rem = Laws.concat_size(Laws.pack_pieces(t))
      +a = U32.to_nat(at)
      +b = U32.to_nat(n)
      +i = U32.add(at,n)
      +end = Nat.add(a,Nat.add(b,rem))
      +prefix = Nat.add(U32.to_nat(i),rem)
      +h = next(at,n,rem,max,ec,fit)
      e = total(t,i,max,ec,G.move_lt(prefix,end,max,h,fit))
      %Equal.sym(List<&1,A.F32Array> & U32,A.concat.total(Laws.pack_pieces(t),i),(Laws.pack_pieces(t),U32.from_nat(prefix)),e) :
        {A.concat.total.con(A.F32Array{n,P.build(A.Cell,A.zero(),d,cells)},_) == (Laws.pack_pieces(Con{Laws.PieceShape{n,d,cells},t}),U32.from_nat(end)) : List<&1,A.F32Array> & U32}
      %h : {(Laws.pack_pieces(Con{Laws.PieceShape{n,d,cells},t}),U32.from_nat(prefix)) == (Laws.pack_pieces(Con{Laws.PieceShape{n,d,cells},t}),U32.from_nat(_)) : List<&1,A.F32Array> & U32}
      {==}
