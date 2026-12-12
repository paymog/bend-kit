import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-row-slots-proof.bend as Row
import ./myers-sweep-index-proof.bend as I
import ./myers-round-replay-proof.bend as Round
import ./myers-opposite-slot-proof.bend as Opp
import ./myers-sweep-replay-proof.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def diag(+d: Nat,+i: Nat) -> U32: U32.sub(U32.from_nat(d),U32.from_nat(i))

def at_le_top(+base: Nat,+d: Nat,+i: Nat) -> N.le(Row.slot(base,d),Nat.add(Nat.add(base,Nat.add(d,i)),Nat.add(d,i))):
  +r = Nat.add(d,i)
  +z = Row.slot(base,d)
  +p = Nat.add(z,i)
  +q = Nat.add(Nat.add(base,r),d)
  +end = Nat.add(Nat.add(base,r),r)
  N.le_trans(z,p,end,N.le_add_right(z,i),(%Row.run_sum(base,d,i) : N.le(_,end); N.add_le_add_left(d,r,Nat.add(base,r),N.le_add_right(d,i))))

def word_neighbors(+g: T.Geo,+k: U32,+limit: Nat,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},
  +low: N.le(1n,U32.to_nat(C.at(g,k))),+right: N.lt(1n+U32.to_nat(C.at(g,k)),limit),fits: N.le(limit,cap)) ->
  N.lt(U32.to_nat(C.left(g,k)),limit) & (N.lt(U32.to_nat(C.right(g,k)),limit) & N.lt(U32.to_nat(C.at(g,k)),limit)):
  +a = C.at(g,k)
  +n = U32.to_nat(a)
  +next : Nat = 1n+n
  +ok = N.lt_of_lt_of_le(n,next,limit,N.lt_succ_self(n),N.le_of_lt(next,limit,right))
  +sub = L.u32_sub_nat(a,1,low)
  +lt : N.lt(next,L.pow2(32n)) = (%pow : N.lt(next,_); N.lt_of_lt_of_le(next,limit,cap,right,fits))
  +add = L.u32_inc_nat(a,lt)
  ((%Equal.sym(Nat,U32.to_nat(C.left(g,k)),Nat.sub(n,1n),sub) : N.lt(_,limit);
    N.lt_of_le_of_lt(Nat.sub(n,1n),n,limit,N.sub_le(n,1n),ok)),
    ((%Equal.sym(U32,C.right(g,k),U32.inc(a),L.u32_add_one(a)) : N.lt(U32.to_nat(_),limit);
      %Equal.sym(Nat,U32.to_nat(U32.inc(a)),next,add) : N.lt(_,limit); right), ok))

def space_from(+rev: Bool,+g: T.Geo,+r: U32,+k: U32,+limit: Nat,+cap: Nat,pow: {cap == L.pow2(32n) : Nat},
  centre: N.le(U32.to_nat(r),U32.to_nat(T.geo.off(g))),+fit: N.lt(Nat.add(U32.to_nat(T.geo.off(g)),U32.to_nat(r)),limit),capfit: N.le(limit,cap),
  neighbors: N.lt(U32.to_nat(C.left(g,k)),limit) & (N.lt(U32.to_nat(C.right(g,k)),limit) & N.lt(U32.to_nat(C.at(g,k)),limit))) ->
  S.Space<rev,g,r,k,limit>:
  (l,rest) = neighbors
  (h,m) = rest
  S.Space{l,h,m,on => Opp.active_room(rev,g,r,k,limit,cap,pow,centre,N.lt_of_lt_of_le(Nat.add(U32.to_nat(T.geo.off(g)),U32.to_nat(r)),limit,cap,fit,capfit),fit,on)}

def space(+rev: Bool,+g: T.Geo,+r: U32,+d: Nat,+i: Nat,+base: Nat,+limit: Nat,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},
  +radius: {U32.to_nat(r) == Nat.add(d,i) : Nat},+centred: {U32.to_nat(T.geo.off(g)) == Nat.add(base,Nat.add(d,i)) : Nat},
  base_pos: N.le(1n,base),+edge: N.lt(1n+Nat.add(U32.to_nat(T.geo.off(g)),U32.to_nat(r)),limit),+capfit: N.le(limit,cap)) ->
  S.Space<rev,g,r,diag(d,i),limit>:
  +n = Nat.add(d,i)
  +off = U32.to_nat(T.geo.off(g))
  +top = Nat.add(off,U32.to_nat(r))
  +slot = Row.slot(base,d)
  +k = diag(d,i)
  +bound = N.lt_of_lt_of_le(top,1n+top,limit,N.lt_succ_self(top),N.le_of_lt(1n+top,limit,edge))
  +small = N.lt_of_lt_of_le(top,limit,cap,bound,capfit)
  +rewritten : N.lt(Nat.add(Nat.add(base,n),n),cap) = (%centred : N.lt(Nat.add(_,n),cap); %radius : N.lt(Nat.add(off,_),cap); small)
  +r_width : N.lt(n,L.pow2(32n)) = (%pow : N.lt(n,_); N.lt_of_le_of_lt(n,Nat.add(Nat.add(base,n),n),cap,N.le_add_left(n,Nat.add(base,n)),rewritten))
  +d_width = N.lt_of_le_of_lt(d,n,L.pow2(32n),N.le_add_right(d,i),r_width)
  +i_width = N.lt_of_le_of_lt(i,n,L.pow2(32n),N.le_add_left(i,d),r_width)
  +room : N.lt(Nat.add(slot,i),cap) = (%Row.run_sum(base,d,i) : N.lt(_,cap);
    N.lt_of_le_of_lt(Nat.add(Nat.add(base,n),d),Nat.add(Nat.add(base,n),n),cap,N.add_le_add_left(d,n,Nat.add(base,n),N.le_add_right(d,i)),rewritten))
  +at = Row.packed_pos(g,U32.from_nat(d),U32.from_nat(i),base,d,i,cap,L.u32_to_from_nat(d,d_width),L.u32_to_from_nat(i,i_width),centred,pow,room)
  +lo : N.le(1n,U32.to_nat(C.at(g,k))) = (%Equal.sym(Nat,U32.to_nat(C.at(g,k)),slot,at) : N.le(1n,_);
    N.le_trans(1n,base,slot,base_pos,N.le_add_right(base,Nat.double(d))))
  +top_le : N.le(slot,top) = (%Equal.sym(Nat,off,Nat.add(base,n),centred) : N.le(slot,Nat.add(_,U32.to_nat(r)));
    %Equal.sym(Nat,U32.to_nat(r),n,radius) : N.le(slot,Nat.add(Nat.add(base,n),_)); at_le_top(base,d,i))
  +hi : N.lt(1n+U32.to_nat(C.at(g,k)),limit) = (%Equal.sym(Nat,U32.to_nat(C.at(g,k)),slot,at) : N.lt(1n+_,limit);
    N.lt_of_le_of_lt(1n+slot,1n+top,limit,N.succ_le_succ(slot,top,top_le),edge))
  +pos : N.le(U32.to_nat(r),off) = (%Equal.sym(Nat,U32.to_nat(r),n,radius) : N.le(_,off);
    %Equal.sym(Nat,off,Nat.add(base,n),centred) : N.le(n,_); N.le_add_left(n,base))
  space_from(rev,g,r,k,limit,cap,pow,pos,bound,capfit,word_neighbors(g,k,limit,cap,pow,lo,hi,capfit))

def advance_sum(+d: Nat,+i: Nat) -> {Nat.add(d,1n+i) == Nat.add(1n+d,i) : Nat}: N.add_succ(d,i)

def cells(i: Nat,+d: Nat,+rev: Bool,+g: T.Geo,+r: U32,+base: Nat,+limit: Nat,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},
  +radius: {U32.to_nat(r) == Nat.add(d,i) : Nat},+centred: {U32.to_nat(T.geo.off(g)) == Nat.add(base,Nat.add(d,i)) : Nat},
  +base_pos: N.le(1n,base),+edge: N.lt(1n+Nat.add(U32.to_nat(T.geo.off(g)),U32.to_nat(r)),limit),+capfit: N.le(limit,cap)) ->
  S.Cells(rev,g,r,diag(d,i),limit,1n+i):
  match i:
    case 0n: (space(rev,g,r,d,0n,base,limit,cap,pow,radius,centred,base_pos,edge,capfit),Unit{})
    case 1n+ +j:
      (space(rev,g,r,d,1n+j,base,limit,cap,pow,radius,centred,base_pos,edge,capfit),
        (%Equal.sym(U32,U32.add(diag(d,1n+j),2),diag(1n+d,j),I.advance(d,j)) : S.Cells(rev,g,r,_,limit,1n+j);
         cells(j,1n+d,rev,g,r,base,limit,cap,pow,
           (%advance_sum(d,j) : {U32.to_nat(r) == _ : Nat}; radius),
           (%advance_sum(d,j) : {U32.to_nat(T.geo.off(g)) == Nat.add(base,_) : Nat}; centred),base_pos,edge,capfit)))

def start(+rev: Bool,+g: T.Geo,+r: U32,+base: Nat,+limit: Nat,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},
  centred: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(r)) : Nat},base_pos: N.le(1n,base),
  +edge: N.lt(1n+Nat.add(U32.to_nat(T.geo.off(g)),U32.to_nat(r)),limit),+capfit: N.le(limit,cap)) ->
  S.Cells(rev,g,r,Round.first(r),limit,Round.width(r)):
  +n = U32.to_nat(r)
  +off = U32.to_nat(T.geo.off(g))
  +fit = N.lt_of_le_of_lt(1n+n,1n+Nat.add(off,n),limit,N.succ_le_succ(n,Nat.add(off,n),N.le_add_left(n,off)),edge)
  +w = L.u32_inc_nat(r,(%pow : N.lt(1n+n,_); N.lt_of_lt_of_le(1n+n,limit,cap,fit,capfit)))
  %L.u32_from_to_nat(r) : S.Cells(rev,g,r,U32.sub(0,_),limit,Round.width(r))
  %Equal.sym(U32,U32.add(r,1),U32.inc(r),L.u32_add_one(r)) : S.Cells(rev,g,r,diag(0n,n),limit,U32.to_nat(_))
  %Equal.sym(Nat,U32.to_nat(U32.inc(r)),1n+n,w) : S.Cells(rev,g,r,diag(0n,n),limit,_)
  cells(n,0n,rev,g,r,base,limit,cap,pow,{==},centred,base_pos,edge,capfit)
