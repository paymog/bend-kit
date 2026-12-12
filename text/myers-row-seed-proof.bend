import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-coordinate-proof.bend as K
import ./myers-choice-proof.bend as Choice
import ./myers-frontier-proof.bend as F
import ./myers-row-diagonal-proof.bend as Diag
import ./myers-row-slots-proof.bend as Slots
import ./myers-sweep-room-proof.bend as Room
import ./myers-sweep-row-proof.bend as Row
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def value(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,+r: Nat,+d: Nat) -> U32:
  K.axis(U32.from_nat(d),F.best(~E,~probe,env,f,d,Nat.sub(r,d)))

def Ready(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,+g: T.Geo,+xs: C.Words(),+base: Nat,r: Nat) -> Data:
  match r:
    case 0n: {C.read(xs,C.right(g,0)) == 0 : U32}
    case 1n+k: Row.Entries(xs,1n+base,1n+k,d => value(~E,~probe,env,f,k,d))

def predecessor(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,+xs: C.Words(),+base: Nat,+r0: Nat,+d: Nat,+i: Nat,+w: U32,
  at: {U32.to_nat(w) == Slots.other(base,d) : Nat},+eq: {r0 == Nat.add(d,i) : Nat},
  old: Row.Entries(xs,1n+base,1n+r0,j => value(~E,~probe,env,f,r0,j))) ->
  {C.read(xs,w) == K.axis(U32.from_nat(d),F.best(~E,~probe,env,f,d,i)) : U32}:
  +fit = N.lt_of_le_of_lt(d,r0,1n+r0,(%Equal.sym(Nat,r0,Nat.add(d,i),eq) : N.le(d,_); N.le_add_right(d,i)),N.lt_succ_self(r0))
  %Equal.sym(Nat,U32.to_nat(w),Slots.other(base,d),at) : {Row.value(xs,_) == K.axis(U32.from_nat(d),F.best(~E,~probe,env,f,d,i)) : U32}
  +cut : {Nat.sub(r0,d) == i : Nat} = (%Equal.sym(Nat,r0,Nat.add(d,i),eq) : {Nat.sub(_,d) == i : Nat}; N.add_sub_cancel_left(d,i))
  %cut : {Row.value(xs,Slots.other(base,d)) == K.axis(U32.from_nat(d),F.best(~E,~probe,env,f,d,_)) : U32}
  Row.get(xs,1n+base,1n+r0,j => value(~E,~probe,env,f,r0,j),d,fit,old)

def scalar(+w: U32,+d: Nat,+s: Nat,+cap: Nat,eq: {w == K.axis(U32.from_nat(d),s) : U32},+pow: {cap == L.pow2(32n) : Nat},+fit: N.lt(Nat.add(d,s),cap)) ->
  {U32.to_nat(w) == Nat.add(d,s) : Nat}:
  %Equal.sym(U32,w,K.axis(U32.from_nat(d),s),eq) : {U32.to_nat(_) == Nat.add(d,s) : Nat}
  K.axis_value(U32.from_nat(d),s,d,cap,Diag.width(d,cap,pow,N.lt_of_le_of_lt(d,Nat.add(d,s),cap,N.le_add_right(d,s),fit)),pow,fit)

def room(+a: Nat,+b: Nat,+x: Nat,+y: Nat,+cap: Nat,ha: N.le(a,x),hb: N.le(b,y),fit: N.lt(Nat.add(x,y),cap)) -> N.lt(Nat.add(a,b),cap):
  N.lt_of_le_of_lt(Nat.add(a,b),Nat.add(x,y),cap,N.add_le_add(a,b,x,y,ha,hb),fit)

def inc(+x: U32,+n: Nat,+cap: Nat,+eq: {U32.to_nat(x) == n : Nat},pow: {cap == L.pow2(32n) : Nat},fit: N.lt(1n+n,cap)) ->
  {U32.to_nat(U32.add(x,1)) == 1n+U32.to_nat(x) : Nat}:
  %Equal.sym(U32,U32.add(x,1),U32.inc(x),L.u32_add_one(x)) : {U32.to_nat(_) == 1n+U32.to_nat(x) : Nat}
  L.u32_inc_nat(x,(%Equal.sym(Nat,U32.to_nat(x),n,eq) : N.lt(1n+_,L.pow2(32n)); %pow : N.lt(1n+n,_); fit))

def right_room(+base: Nat,+d: Nat,+i: Nat,+cap: Nat,edge: N.lt(1n+Nat.add(Nat.add(base,Nat.add(d,i)),Nat.add(d,i)),cap)) -> N.lt(Slots.other(base,d),cap):
  +s = Slots.slot(base,d)
  +r = Nat.add(d,i)
  +end = Nat.add(Nat.add(base,r),r)
  %Equal.sym(Nat,Slots.other(base,d),1n+s,Slots.right(base,d)) : N.lt(_,cap)
  N.lt_of_le_of_lt(1n+s,1n+end,cap,N.succ_le_succ(s,end,Room.at_le_top(base,d,i)),edge)

def Bounds(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,d: Nat,i: Nat) -> Data:
  match d i:
    case 1n+k 1n+j: +Sigma<N.le(F.best(~E,~probe,env,f,k,1n+j),f),_ => N.le(F.best(~E,~probe,env,f,1n+k,j),f)>
    case _ _: Unit

def middle(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,+g: T.Geo,+xs: C.Words(),+r: U32,+d: Nat,+i: Nat,+cap: Nat,
  +pow: {cap == L.pow2(32n) : Nat},+fit: N.lt(Nat.add(Nat.add(1n+d,1n+i),f),cap),
  +low: {U32.is_eq(Room.diag(1n+d,1n+i),U32.sub(0,r)) == False{} : Bool},high: {U32.is_ne(Room.diag(1n+d,1n+i),r) == True{} : Bool},
  left: {C.read(xs,C.left(g,Room.diag(1n+d,1n+i))) == K.axis(U32.from_nat(d),F.best(~E,~probe,env,f,d,1n+i)) : U32},
  right: {C.read(xs,C.right(g,Room.diag(1n+d,1n+i))) == K.axis(U32.from_nat(1n+d),F.best(~E,~probe,env,f,1n+d,i)) : U32},
  +bl: N.le(F.best(~E,~probe,env,f,d,1n+i),f),+br: N.le(F.best(~E,~probe,env,f,1n+d,i),f)) ->
  {C.start(xs,g,r,Room.diag(1n+d,1n+i)) == K.axis(U32.from_nat(1n+d),F.seed(~E,~probe,env,f,1n+d,1n+i)) : U32}:
  +r0 = Nat.add(1n+d,1n+i)
  +pl = F.best(~E,~probe,env,f,d,1n+i)
  +pr = F.best(~E,~probe,env,f,1n+d,i)
  +k = Room.diag(1n+d,1n+i)
  +lw = C.read(xs,C.left(g,k))
  +rw = C.read(xs,C.right(g,k))
  +le = N.le_add_right(1n+d,1n+i)
  +low_room = room(d,pl,r0,f,cap,N.le_trans(d,1n+d,r0,N.le_of_lt(d,1n+d,N.lt_succ_self(d)),le),bl,fit)
  +lo = scalar(lw,d,pl,cap,left,pow,low_room)
  +hi = scalar(rw,1n+d,pr,cap,right,pow,room(1n+d,pr,r0,f,cap,le,br,fit))
  Choice.seed_middle(~E,~probe,env,f,d,i,xs,g,r,k,cap,
    Diag.width(1n+d,cap,pow,N.lt_of_le_of_lt(1n+d,Nat.add(r0,f),cap,N.le_trans(1n+d,r0,Nat.add(r0,f),le,N.le_add_right(r0,f)),fit)),pow,
    room(1n+d,Nat.max(pl,pr),r0,f,cap,le,F.max_bound(pl,pr,f,bl,br),fit),lo,hi,
    inc(lw,Nat.add(d,pl),cap,lo,pow,room(1n+d,pl,r0,f,cap,le,bl,fit)),low,high)

def initial(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,+g: T.Geo,+xs: C.Words(),+r: U32,
  eq: {U32.to_nat(r) == 0n : Nat},ready: Ready(~E,~probe,env,f,g,xs,0n,0n)) ->
  {C.start(xs,g,r,Room.diag(0n,0n)) == K.axis(U32.from_nat(0n),F.seed(~E,~probe,env,f,0n,0n)) : U32}:
  %Equal.sym(U32,r,0,L.u32_to_nat_inj(r,0,eq)) : {C.start(xs,g,_,0) == 0 : U32}
  Choice.seed_origin(xs,g,ready)

def radius_fits(+r: U32,+d: Nat,+i: Nat,+cap: Nat,eq: {U32.to_nat(r) == Nat.add(d,i) : Nat},pow: {cap == L.pow2(32n) : Nat},fit: N.lt(Nat.add(Nat.add(d,i),Nat.add(d,i)),cap)) ->
  {r == U32.add(U32.from_nat(d),U32.from_nat(i)) : U32}:
  +n = Nat.add(d,i)
  Diag.radius(r,d,i,cap,eq,pow,N.lt_of_le_of_lt(n,Nat.add(n,n),cap,N.le_add_right(n,n),fit))

def seed(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,+g: T.Geo,+xs: C.Words(),+base: Nat,+r: U32,d: Nat,i: Nat,+cap: Nat,
  +sum: {U32.to_nat(r) == Nat.add(d,i) : Nat},+pow: {cap == L.pow2(32n) : Nat},+room_word: N.lt(Nat.add(Nat.add(d,i),f),cap),
  +twice: N.lt(Nat.add(Nat.add(d,i),Nat.add(d,i)),cap),+edge: N.lt(1n+Nat.add(Nat.add(base,Nat.add(d,i)),Nat.add(d,i)),cap),
  +pos: {U32.to_nat(C.at(g,Room.diag(d,i))) == Slots.slot(base,d) : Nat},+old: Ready(~E,~probe,env,f,g,xs,base,Nat.add(d,i)),
  bound: Bounds(~E,~probe,env,f,d,i)) ->
  {C.start(xs,g,r,Room.diag(d,i)) == K.axis(U32.from_nat(d),F.seed(~E,~probe,env,f,d,i)) : U32}:
  match d i:
    case 0n 0n: initial(~E,~probe,env,f,g,xs,r,sum,old)
    case 0n 1n+ +j:
      +k = Room.diag(0n,1n+j)
      +rq = radius_fits(r,0n,1n+j,cap,sum,pow,twice)
      Choice.seed_lower(~E,~probe,env,f,j,xs,g,r,k,Diag.lower(0n,1n+j,r,cap,rq,pow,twice),
        predecessor(~E,~probe,env,f,xs,base,j,0n,j,C.right(g,k),Slots.packed_right(g,k,base,0n,cap,pos,pow,right_room(base,0n,1n+j,cap,edge)),{==},old))
    case 1n+ +q 0n:
      +k = Room.diag(1n+q,0n)
      +rq = radius_fits(r,1n+q,0n,cap,sum,pow,twice)
      Choice.seed_upper(~E,~probe,env,f,q,xs,g,r,k,Diag.lower(1n+q,0n,r,cap,rq,pow,twice),Diag.upper(1n+q,0n,r,cap,rq,pow,twice),
        predecessor(~E,~probe,env,f,xs,base,Nat.add(q,0n),q,0n,C.left(g,k),Slots.packed_left(g,k,base,q,pos),{==},old))
    case 1n+ +q 1n+ +j:
      (bl,br) = bound
      +d0 : Nat = 1n+q
      +i0 : Nat = 1n+j
      +k = Room.diag(d0,i0)
      +r0 = Nat.add(q,i0)
      +rq = radius_fits(r,d0,i0,cap,sum,pow,twice)
      middle(~E,~probe,env,f,g,xs,r,q,j,cap,pow,room_word,Diag.lower(d0,i0,r,cap,rq,pow,twice),Diag.upper(d0,i0,r,cap,rq,pow,twice),
        predecessor(~E,~probe,env,f,xs,base,r0,q,i0,C.left(g,k),Slots.packed_left(g,k,base,q,pos),{==},old),
        predecessor(~E,~probe,env,f,xs,base,r0,d0,j,C.right(g,k),Slots.packed_right(g,k,base,d0,cap,pos,pow,right_room(base,d0,i0,cap,edge)),N.add_succ(q,j),old),
        bl,br)
