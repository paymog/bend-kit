import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-coordinate-proof.bend as K
import ./myers-frontier-proof.bend as F
import ./myers-reach-proof.bend as R
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def max_left(+a: Nat,+b: Nat,h: N.le(b,a)) -> {Nat.max(a,b) == a : Nat}:
  N.le_antisymm(Nat.max(a,b),a,F.max_bound(a,b,a,N.le_refl(a),h),N.le_max_left(a,b))

def max_right(+a: Nat,+b: Nat,h: N.le(a,b)) -> {Nat.max(a,b) == b : Nat}:
  N.le_antisymm(Nat.max(a,b),b,F.max_bound(a,b,b,h,N.le_refl(b)),N.le_max_right(a,b))

def chosen(down: Bool,+lo: Nat,+hi: Nat,e: {Nat.is_lt(lo,hi) == down : Bool}) ->
  {R.start(down,lo,hi) == Nat.max(1n+lo,hi) : Nat}:
  match down:
    case True{}: Equal.sym(Nat,Nat.max(1n+lo,hi),hi,max_right(1n+lo,hi,N.succ_le_of_lt(lo,hi,e)))
    case False{}:
      +h = N.le_trans(hi,lo,1n+lo,N.le_of_not_lt(lo,hi,e),N.le_of_lt(lo,1n+lo,N.lt_succ_self(lo)))
      Equal.sym(Nat,Nat.max(1n+lo,hi),1n+lo,max_left(1n+lo,hi,h))

def shift_at(lt: Bool,+n: Nat,+l: Nat,+r: Nat,e: {Nat.is_lt(l,r) == lt : Bool}) ->
  {Nat.max(Nat.add(n,l),Nat.add(n,r)) == Nat.add(n,Nat.max(l,r)) : Nat}:
  match lt:
    case True{}:
      +h = N.le_of_lt(l,r,e)
      %Equal.sym(Nat,Nat.max(l,r),r,max_right(l,r,h)) : {Nat.max(Nat.add(n,l),Nat.add(n,r)) == Nat.add(n,_) : Nat}
      max_right(Nat.add(n,l),Nat.add(n,r),N.add_le_add_left(l,r,n,h))
    case False{}:
      +h = N.le_of_not_lt(l,r,e)
      %Equal.sym(Nat,Nat.max(l,r),l,max_left(l,r,h)) : {Nat.max(Nat.add(n,l),Nat.add(n,r)) == Nat.add(n,_) : Nat}
      max_left(Nat.add(n,l),Nat.add(n,r),N.add_le_add_left(r,l,n,h))

def pick_word(k: Bool,+lo: U32,+hi: U32,inc: {U32.to_nat(U32.add(lo,1)) == 1n+U32.to_nat(lo) : Nat}) ->
  {U32.to_nat(Bool.pick(U32,k,hi,U32.add(lo,1))) == R.start(k,U32.to_nat(lo),U32.to_nat(hi)) : Nat}:
  match k:
    case True{}: {==}
    case False{}: inc

def interior(+lo: U32,+hi: U32,+d: U32,+k: U32,
  left: {U32.is_eq(k,U32.sub(0,d)) == False{} : Bool},right: {U32.is_ne(k,d) == True{} : Bool},
  inc: {U32.to_nat(U32.add(lo,1)) == 1n+U32.to_nat(lo) : Nat}) ->
  {U32.to_nat(C.choose(lo,hi,d,k)) == Nat.max(1n+U32.to_nat(lo),U32.to_nat(hi)) : Nat}:
  %Equal.sym(Bool,U32.is_eq(k,U32.sub(0,d)),False{},left) :
    {U32.to_nat(Bool.pick(U32,Bool.or(_,Bool.and(U32.is_ne(k,d),U32.is_lt(lo,hi))),hi,U32.add(lo,1))) == Nat.max(1n+U32.to_nat(lo),U32.to_nat(hi)) : Nat}
  %Equal.sym(Bool,U32.is_ne(k,d),True{},right) :
    {U32.to_nat(Bool.pick(U32,Bool.and(_,U32.is_lt(lo,hi)),hi,U32.add(lo,1))) == Nat.max(1n+U32.to_nat(lo),U32.to_nat(hi)) : Nat}
  %Equal.sym(Bool,U32.is_lt(lo,hi),Nat.is_lt(U32.to_nat(lo),U32.to_nat(hi)),L.u32_is_lt_nat(lo,hi)) :
    {U32.to_nat(Bool.pick(U32,_,hi,U32.add(lo,1))) == Nat.max(1n+U32.to_nat(lo),U32.to_nat(hi)) : Nat}
  +b = Nat.is_lt(U32.to_nat(lo),U32.to_nat(hi))
  Equal.trans(Nat,U32.to_nat(Bool.pick(U32,b,hi,U32.add(lo,1))),R.start(b,U32.to_nat(lo),U32.to_nat(hi)),Nat.max(1n+U32.to_nat(lo),U32.to_nat(hi)),
    pick_word(b,lo,hi,inc),chosen(b,U32.to_nat(lo),U32.to_nat(hi),{==}))

def decode(+lo: U32,+hi: U32,+d: U32,+k: U32,+p: Nat,+l: Nat,+r: Nat,
  el: {U32.to_nat(lo) == Nat.add(p,l) : Nat},eh: {U32.to_nat(hi) == Nat.add(1n+p,r) : Nat},
  inc: {U32.to_nat(U32.add(lo,1)) == 1n+U32.to_nat(lo) : Nat},
  left: {U32.is_eq(k,U32.sub(0,d)) == False{} : Bool},right: {U32.is_ne(k,d) == True{} : Bool}) ->
  {U32.to_nat(C.choose(lo,hi,d,k)) == Nat.add(1n+p,Nat.max(l,r)) : Nat}:
  +e = interior(lo,hi,d,k,left,right,inc)
  +z = U32.to_nat(C.choose(lo,hi,d,k))
  %shift_at(Nat.is_lt(l,r),1n+p,l,r,{==}) : {z == _ : Nat}
  %eh : {z == Nat.max(Nat.add(1n+p,l),_) : Nat}
  %el : {z == Nat.max(1n+_,U32.to_nat(hi)) : Nat}
  e

def lower_edge(+lo: U32,+hi: U32,+d: U32,+k: U32,edge: {U32.is_eq(k,U32.sub(0,d)) == True{} : Bool}) ->
  {C.choose(lo,hi,d,k) == hi : U32}:
  %Equal.sym(Bool,U32.is_eq(k,U32.sub(0,d)),True{},edge) :
    {Bool.pick(U32,Bool.or(_,Bool.and(U32.is_ne(k,d),U32.is_lt(lo,hi))),hi,U32.add(lo,1)) == hi : U32}
  {==}

def upper_edge(+lo: U32,+hi: U32,+d: U32,+k: U32,low: {U32.is_eq(k,U32.sub(0,d)) == False{} : Bool},high: {U32.is_ne(k,d) == False{} : Bool}) ->
  {C.choose(lo,hi,d,k) == U32.add(lo,1) : U32}:
  %Equal.sym(Bool,U32.is_eq(k,U32.sub(0,d)),False{},low) :
    {Bool.pick(U32,Bool.or(_,Bool.and(U32.is_ne(k,d),U32.is_lt(lo,hi))),hi,U32.add(lo,1)) == U32.add(lo,1) : U32}
  %Equal.sym(Bool,U32.is_ne(k,d),False{},high) :
    {Bool.pick(U32,Bool.and(_,U32.is_lt(lo,hi)),hi,U32.add(lo,1)) == U32.add(lo,1) : U32}
  {==}

def middle_word(+lo: U32,+hi: U32,+d: U32,+k: U32,+dp: U32,+p: Nat,+l: Nat,+r: Nat,+cap: Nat,
  pd: {U32.to_nat(dp) == 1n+p : Nat},cap_word: {cap == L.pow2(32n) : Nat},fit: N.lt(Nat.add(1n+p,Nat.max(l,r)),cap),
  el: {U32.to_nat(lo) == Nat.add(p,l) : Nat},eh: {U32.to_nat(hi) == Nat.add(1n+p,r) : Nat},
  inc: {U32.to_nat(U32.add(lo,1)) == 1n+U32.to_nat(lo) : Nat},
  left: {U32.is_eq(k,U32.sub(0,d)) == False{} : Bool},right: {U32.is_ne(k,d) == True{} : Bool}) ->
  {C.choose(lo,hi,d,k) == K.axis(dp,Nat.max(l,r)) : U32}:
  +x = C.choose(lo,hi,d,k)
  +y = K.axis(dp,Nat.max(l,r))
  +n = Nat.add(1n+p,Nat.max(l,r))
  L.u32_to_nat_inj(x,y,Equal.trans(Nat,U32.to_nat(x),n,U32.to_nat(y),decode(lo,hi,d,k,p,l,r,el,eh,inc,left,right),
    Equal.sym(Nat,U32.to_nat(y),n,K.axis_value(dp,Nat.max(l,r),1n+p,cap,pd,cap_word,fit))))

def upper_word(+lo: U32,+hi: U32,+d: U32,+k: U32,+dp: Nat,+s: Nat,lo_eq: {lo == K.axis(U32.from_nat(dp),s) : U32},
  low: {U32.is_eq(k,U32.sub(0,d)) == False{} : Bool},high: {U32.is_ne(k,d) == False{} : Bool}) ->
  {C.choose(lo,hi,d,k) == K.axis(U32.from_nat(1n+dp),s) : U32}:
  +base = U32.from_nat(dp)
  %Equal.sym(U32,C.choose(lo,hi,d,k),U32.add(lo,1),upper_edge(lo,hi,d,k,low,high)) : {_ == K.axis(U32.from_nat(1n+dp),s) : U32}
  %Equal.sym(U32,lo,K.axis(base,s),lo_eq) : {U32.add(_,1) == K.axis(U32.from_nat(1n+dp),s) : U32}
  %L.u32_add_one(base) : {U32.add(K.axis(base,s),1) == K.axis(_,s) : U32}
  K.axis_shift(base,s)

def seed_origin(+xs: C.Words(),+g: T.Geo,initial: {C.read(xs,C.right(g,0)) == 0 : U32}) ->
  {C.start(xs,g,0,0) == 0 : U32}:
  +l = C.read(xs,C.left(g,0))
  +r = C.read(xs,C.right(g,0))
  Equal.trans(U32,C.choose(l,r,0,0),r,0,lower_edge(l,r,0,0,{==}),initial)

def seed_lower(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,+i: Nat,+xs: C.Words(),+g: T.Geo,+depth: U32,+k: U32,
  edge: {U32.is_eq(k,U32.sub(0,depth)) == True{} : Bool},
  prior: {C.read(xs,C.right(g,k)) == K.axis(0,F.best(~E,~probe,env,f,0n,i)) : U32}) ->
  {C.start(xs,g,depth,k) == K.axis(0,F.seed(~E,~probe,env,f,0n,1n+i)) : U32}:
  +lo = C.read(xs,C.left(g,k))
  +hi = C.read(xs,C.right(g,k))
  Equal.trans(U32,C.choose(lo,hi,depth,k),hi,K.axis(0,F.best(~E,~probe,env,f,0n,i)),lower_edge(lo,hi,depth,k,edge),prior)

def seed_upper(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,+d: Nat,+xs: C.Words(),+g: T.Geo,+depth: U32,+k: U32,
  low: {U32.is_eq(k,U32.sub(0,depth)) == False{} : Bool},high: {U32.is_ne(k,depth) == False{} : Bool},
  prior: {C.read(xs,C.left(g,k)) == K.axis(U32.from_nat(d),F.best(~E,~probe,env,f,d,0n)) : U32}) ->
  {C.start(xs,g,depth,k) == K.axis(U32.from_nat(1n+d),F.seed(~E,~probe,env,f,1n+d,0n)) : U32}:
  upper_word(C.read(xs,C.left(g,k)),C.read(xs,C.right(g,k)),depth,k,d,F.best(~E,~probe,env,f,d,0n),prior,low,high)

def seed_middle(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,+d: Nat,+i: Nat,+xs: C.Words(),+g: T.Geo,+depth: U32,+k: U32,+cap: Nat,
  pd: {U32.to_nat(U32.from_nat(1n+d)) == 1n+d : Nat},cap_word: {cap == L.pow2(32n) : Nat},
  fit: N.lt(Nat.add(1n+d,Nat.max(F.best(~E,~probe,env,f,d,1n+i),F.best(~E,~probe,env,f,1n+d,i))),cap),
  lo: {U32.to_nat(C.read(xs,C.left(g,k))) == Nat.add(d,F.best(~E,~probe,env,f,d,1n+i)) : Nat},
  hi: {U32.to_nat(C.read(xs,C.right(g,k))) == Nat.add(1n+d,F.best(~E,~probe,env,f,1n+d,i)) : Nat},
  inc: {U32.to_nat(U32.add(C.read(xs,C.left(g,k)),1)) == 1n+U32.to_nat(C.read(xs,C.left(g,k))) : Nat},
  low: {U32.is_eq(k,U32.sub(0,depth)) == False{} : Bool},high: {U32.is_ne(k,depth) == True{} : Bool}) ->
  {C.start(xs,g,depth,k) == K.axis(U32.from_nat(1n+d),F.seed(~E,~probe,env,f,1n+d,1n+i)) : U32}:
  middle_word(C.read(xs,C.left(g,k)),C.read(xs,C.right(g,k)),depth,k,U32.from_nat(1n+d),d,
    F.best(~E,~probe,env,f,d,1n+i),F.best(~E,~probe,env,f,1n+d,i),cap,pd,cap_word,fit,lo,hi,inc,low,high)
