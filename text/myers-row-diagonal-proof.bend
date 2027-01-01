import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-sweep-room-proof.bend as Room
import ./myers-sweep-index-proof.bend as Index
import ./myers-row-slots-proof.bend as Slots
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def width(+n: Nat,+cap: Nat,power: {cap == L.pow2(32n) : Nat},fit: N.lt(n,cap)) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  L.u32_to_from_nat(n,(%power : N.lt(n,_); fit))

def radius(+r: U32,+d: Nat,+i: Nat,+cap: Nat,
  +sum: {U32.to_nat(r) == Nat.add(d,i) : Nat},+power: {cap == L.pow2(32n) : Nat},+fit: N.lt(Nat.add(d,i),cap)) ->
  {r == U32.add(U32.from_nat(d),U32.from_nat(i)) : U32}:
  +dw = U32.from_nat(d)
  +iw = U32.from_nat(i)
  +n = Nat.add(d,i)
  +de = width(d,cap,power,N.lt_of_le_of_lt(d,n,cap,N.le_add_right(d,i),fit))
  +ie = width(i,cap,power,N.lt_of_le_of_lt(i,n,cap,N.le_add_left(i,d),fit))
  +narrow : N.lt(Nat.add(U32.to_nat(dw),U32.to_nat(iw)),L.pow2(32n)) = (
    %Equal.sym(Nat,U32.to_nat(dw),d,de) : N.lt(Nat.add(_,U32.to_nat(iw)),L.pow2(32n));
    %Equal.sym(Nat,U32.to_nat(iw),i,ie) : N.lt(Nat.add(d,_),L.pow2(32n)); %power : N.lt(n,_); fit)
  +image : {U32.to_nat(U32.add(dw,iw)) == n : Nat} = (
    %Equal.sym(Nat,U32.to_nat(U32.add(dw,iw)),Nat.add(U32.to_nat(dw),U32.to_nat(iw)),L.u32_add_nat(dw,iw,narrow)) : {_ == n : Nat};
    %Equal.sym(Nat,U32.to_nat(dw),d,de) : {Nat.add(_,U32.to_nat(iw)) == n : Nat};
    %Equal.sym(Nat,U32.to_nat(iw),i,ie) : {Nat.add(d,_) == n : Nat}; {==})
  L.u32_to_nat_inj(r,U32.add(dw,iw),Equal.trans(Nat,U32.to_nat(r),n,U32.to_nat(U32.add(dw,iw)),sum,Equal.sym(Nat,U32.to_nat(U32.add(dw,iw)),n,image)))

def twice_left(+d: Nat,+i: Nat,+cap: Nat,fit: N.lt(Nat.add(Nat.add(d,i),Nat.add(d,i)),cap)) -> N.lt(Nat.add(d,d),cap):
  N.lt_of_le_of_lt(Nat.add(d,d),Nat.add(Nat.add(d,i),Nat.add(d,i)),cap,N.add_le_add(d,d,Nat.add(d,i),Nat.add(d,i),N.le_add_right(d,i),N.le_add_right(d,i)),fit)

def twice_right(+d: Nat,+i: Nat,+cap: Nat,fit: N.lt(Nat.add(Nat.add(d,i),Nat.add(d,i)),cap)) -> N.lt(Nat.add(i,i),cap):
  N.lt_of_le_of_lt(Nat.add(i,i),Nat.add(Nat.add(d,i),Nat.add(d,i)),cap,N.add_le_add(i,i,Nat.add(d,i),Nat.add(d,i),N.le_add_left(i,d),N.le_add_left(i,d)),fit)

def lower(d: Nat,+i: Nat,+r: U32,+cap: Nat,
  eq: {r == U32.add(U32.from_nat(d),U32.from_nat(i)) : U32},+power: {cap == L.pow2(32n) : Nat},
  +fit: N.lt(Nat.add(Nat.add(d,i),Nat.add(d,i)),cap)) -> {U32.is_eq(Room.diag(d,i),U32.sub(0,r)) == Nat.is_eq(d,0n) : Bool}:
  match d:
    case 0n:
      %Equal.sym(U32,r,U32.add(0,U32.from_nat(i)),eq) : {U32.is_eq(Room.diag(0n,i),U32.sub(0,_)) == True{} : Bool}
      Index.lower_zero(U32.from_nat(i))
    case 1n+ +z:
      +c : Nat = 1n+z
      +dw = U32.from_nat(c)
      +iw = U32.from_nat(i)
      +twice = twice_left(c,i,cap,fit)
      +de = width(c,cap,power,N.lt_of_le_of_lt(c,Nat.add(c,c),cap,N.le_add_right(c,c),twice))
      %Equal.sym(U32,r,U32.add(dw,iw),eq) : {U32.is_eq(Room.diag(c,i),U32.sub(0,_)) == False{} : Bool}
      Index.lower_positive(U32.is_eq(Room.diag(c,i),U32.sub(0,U32.add(dw,iw))),dw,iw,cap,{==},
        (%Equal.sym(Nat,U32.to_nat(dw),c,de) : N.lt(0n,_); {==}),power,(%Equal.sym(Nat,U32.to_nat(dw),c,de) : N.lt(Nat.add(_,_),cap); twice))

def upper(+d: Nat,i: Nat,+r: U32,+cap: Nat,
  eq: {r == U32.add(U32.from_nat(d),U32.from_nat(i)) : U32},+power: {cap == L.pow2(32n) : Nat},
  +fit: N.lt(Nat.add(Nat.add(d,i),Nat.add(d,i)),cap)) -> {U32.is_ne(Room.diag(d,i),r) == Bool.not(Nat.is_eq(i,0n)) : Bool}:
  match i:
    case 0n:
      %Equal.sym(U32,r,U32.add(U32.from_nat(d),0),eq) : {U32.is_ne(Room.diag(d,0n),_) == False{} : Bool}
      Index.ne_of_eq(Room.diag(d,0n),U32.add(U32.from_nat(d),0),True{},Index.upper_zero(U32.from_nat(d)))
    case 1n+ +z:
      +c : Nat = 1n+z
      +dw = U32.from_nat(d)
      +iw = U32.from_nat(c)
      +twice = twice_right(d,c,cap,fit)
      +ie = width(c,cap,power,N.lt_of_le_of_lt(c,Nat.add(c,c),cap,N.le_add_right(c,c),twice))
      %Equal.sym(U32,r,U32.add(dw,iw),eq) : {U32.is_ne(Room.diag(d,c),_) == True{} : Bool}
      Index.ne_of_eq(Room.diag(d,c),U32.add(dw,iw),False{},Index.upper_positive(U32.is_eq(Room.diag(d,c),U32.add(dw,iw)),dw,iw,cap,{==},
        (%Equal.sym(Nat,U32.to_nat(iw),c,ie) : N.lt(0n,_); {==}),power,(%Equal.sym(Nat,U32.to_nat(iw),c,ie) : N.lt(Nat.add(_,_),cap); twice)))

def position(+g: T.Geo,+base: Nat,+d: Nat,+i: Nat,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},
  +centred: {U32.to_nat(T.geo.off(g)) == Nat.add(base,Nat.add(d,i)) : Nat},
  +edge: N.lt(Nat.add(Nat.add(base,Nat.add(d,i)),Nat.add(d,i)),cap)) -> {U32.to_nat(C.at(g,Room.diag(d,i))) == Slots.slot(base,d) : Nat}:
  +r = Nat.add(d,i)
  +lo = N.lt_of_le_of_lt(r,Nat.add(Nat.add(base,r),r),cap,N.le_add_left(r,Nat.add(base,r)),edge)
  +lim : N.lt(Nat.add(Slots.slot(base,d),i),cap) = (
    %Slots.run_sum(base,d,i) : N.lt(_,cap);
    N.lt_of_le_of_lt(Nat.add(Nat.add(base,r),d),Nat.add(Nat.add(base,r),r),cap,N.add_le_add_left(d,r,Nat.add(base,r),N.le_add_right(d,i)),edge))
  Slots.packed_pos(g,U32.from_nat(d),U32.from_nat(i),base,d,i,cap,
    width(d,cap,pow,N.lt_of_le_of_lt(d,r,cap,N.le_add_right(d,i),lo)),width(i,cap,pow,N.lt_of_le_of_lt(i,r,cap,N.le_add_left(i,d),lo)),centred,pow,lim)
