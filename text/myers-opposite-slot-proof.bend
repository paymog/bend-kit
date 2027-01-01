import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-coordinate-proof.bend as K
import ../lemmas/perfect.bend as Z
import ./myers-opposite-guard-proof.bend as G
import ../lemmas/word-arithmetic-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def translate(+off: U32,+k: U32,+delta: U32,+p: U32) ->
  {U32.add(off,U32.sub(delta,k)) == U32.sub(U32.add(off,p),U32.add(U32.sub(k,delta),p)) : U32}:
  +opp = U32.sub(delta,k)
  +num = U32.add(U32.sub(k,delta),p)
  +a = U32.add(off,opp)
  +b = U32.add(off,p)
  +e = K.restore(a,b,num,(%Equal.sym(U32,num,U32.sub(p,opp),G.numerator(k,delta,p)) : {U32.add(a,_) == b : U32};
    %Equal.sym(U32,U32.add(a,U32.sub(p,opp)),U32.add(off,U32.add(opp,U32.sub(p,opp))),W.u32_assoc(off,opp,U32.sub(p,opp))) : {_ == b : U32};
    %Equal.sym(U32,U32.add(opp,U32.sub(p,opp)),p,
      Equal.trans(U32,U32.add(opp,U32.sub(p,opp)),U32.add(U32.sub(p,opp),opp),p,U32.add_comm(opp,U32.sub(p,opp)),W.u32_sub_add(p,opp))) : {U32.add(off,_) == b : U32};
    {==}))
  Equal.sym(U32,U32.sub(b,num),a,e)

def physical(+g: T.Geo,+k: U32,+p: U32) ->
  {C.opposite(g,k) == U32.sub(U32.add(T.geo.off(g),p),U32.add(U32.sub(k,U32.sub(T.geo.n(g),T.geo.m(g))),p)) : U32}:
  +off = T.geo.off(g)
  +n = T.geo.n(g)
  +m = T.geo.m(g)
  +delta = U32.sub(n,m)
  +end = U32.sub(U32.add(off,p),U32.add(U32.sub(k,delta),p))
  %K.bias(off,n,m) : {U32.sub(_,k) == end : U32}
  %K.bias(off,delta,k) : {_ == end : U32}
  translate(off,k,delta,p)

def word_room(+end: U32,+back: U32,+limit: Nat,le: N.le(U32.to_nat(back),U32.to_nat(end)),room: N.lt(U32.to_nat(end),limit)) ->
  N.lt(U32.to_nat(U32.sub(end,back)),limit):
  +a = U32.to_nat(end)
  +b = U32.to_nat(back)
  %Equal.sym(Nat,U32.to_nat(U32.sub(end,back)),Nat.sub(a,b),L.u32_sub_nat(end,back,le)) : N.lt(_,limit)
  N.lt_of_le_of_lt(Nat.sub(a,b),a,limit,N.sub_le(a,b),room)

def room(+g: T.Geo,+k: U32,+p: U32,+limit: Nat,+c: Nat,cap: {c == L.pow2(32n) : Nat},
  +centre: N.le(U32.to_nat(p),U32.to_nat(T.geo.off(g))),+fit: N.lt(Nat.add(U32.to_nat(T.geo.off(g)),U32.to_nat(p)),c),
  edge: N.lt(Nat.add(U32.to_nat(T.geo.off(g)),U32.to_nat(p)),limit),
  gate: {U32.is_le(U32.add(U32.sub(k,U32.sub(T.geo.n(g),T.geo.m(g))),p),U32.add(p,p)) == True{} : Bool}) -> N.lt(U32.to_nat(C.opposite(g,k)),limit):
  +off = T.geo.off(g)
  +a = U32.to_nat(off)
  +b = U32.to_nat(p)
  +top = U32.add(off,p)
  +bound = Nat.add(a,b)
  +twice = Nat.add(b,b)
  +num = U32.add(U32.sub(k,U32.sub(T.geo.n(g),T.geo.m(g))),p)
  +lo = N.add_le_add_right(b,a,b,centre)
  +legal : N.lt(bound,L.pow2(32n)) = (%cap : N.lt(bound,_); fit)
  +top_at = L.u32_add_nat(off,p,legal)
  +num_bound : N.le(U32.to_nat(num),twice) = (
    %L.u32_add_nat(p,p,N.lt_of_le_of_lt(twice,bound,L.pow2(32n),lo,legal)) : N.le(U32.to_nat(num),_);
    %L.u32_is_le_nat(num,U32.add(p,p)) : {_ == True{} : Bool}; gate)
  +low : N.le(U32.to_nat(num),U32.to_nat(top)) = (
    %Equal.sym(Nat,U32.to_nat(top),bound,top_at) : N.le(U32.to_nat(num),_);
    N.le_trans(U32.to_nat(num),twice,bound,num_bound,lo))
  %Equal.sym(U32,C.opposite(g,k),U32.sub(top,num),physical(g,k,p)) : N.lt(U32.to_nat(_),limit)
  word_room(top,num,limit,low,(%Equal.sym(Nat,U32.to_nat(top),bound,top_at) : N.lt(_,limit); edge))

def right(a: Bool,b: Bool,h: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}: Empty.absurd({b == True{} : Bool},Z.ft(h))
    case True{}: h

def left(a: Bool,b: Bool,h: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}: h
    case True{}: {==}

def nonzero(fit: Bool,+d: U32,e: {Nat.is_le(1n,U32.to_nat(d)) == fit : Bool},nz: {U32.is_ne(d,0) == True{} : Bool}) -> N.le(1n,U32.to_nat(d)):
  match fit:
    case True{}: e
    case False{}:
      +n = U32.to_nat(d)
      +zero = N.le_antisymm(n,0n,N.le_of_lt_succ(n,0n,N.lt_of_not_le(1n,n,e)),N.zero_le(n))
      +word = L.u32_to_nat_inj(d,0,zero)
      Empty.absurd(N.le(1n,n),Z.ft(Equal.trans(Bool,False{},U32.is_ne(d,0),True{},
        Equal.cong(U32,Bool,x => U32.is_ne(x,0),0,d,Equal.sym(U32,d,0,word)),nz)))

def radius(rev: Bool,+d: U32) -> U32:
  match rev:
    case False{}: U32.sub(d,1)
    case True{}: d

def within(+g: T.Geo,+k: U32,+p: U32) -> Bool:
  U32.is_le(U32.add(U32.sub(k,U32.sub(T.geo.n(g),T.geo.m(g))),p),U32.add(p,p))

type Range<-r: U32,-d: U32,-g: T.Geo,-k: U32> is Data:
  Range{fits: N.le(U32.to_nat(r),U32.to_nat(d)),active: {within(g,k,r) == True{} : Bool}}

def forward_range(+g: T.Geo,+d: U32,+k: U32,raw: {U32.is_le(U32.sub(U32.add(U32.sub(k,U32.sub(T.geo.n(g),T.geo.m(g))),d),1),U32.sub(U32.add(d,d),2)) == True{} : Bool}) ->
  {within(g,k,U32.sub(d,1)) == True{} : Bool}:
  +kd = U32.sub(k,U32.sub(T.geo.n(g),T.geo.m(g)))
  +p = U32.sub(d,1)
  %G.double_pred(d) : {U32.is_le(U32.add(kd,p),_) == True{} : Bool}
  %Equal.sym(U32,U32.add(kd,p),U32.sub(U32.add(kd,d),1),K.bias(kd,d,1)) : {U32.is_le(_,U32.sub(U32.add(d,d),2)) == True{} : Bool}
  raw

def before(+d: U32,valid: N.le(1n,U32.to_nat(d))) -> N.le(U32.to_nat(U32.sub(d,1)),U32.to_nat(d)):
  %Equal.sym(Nat,U32.to_nat(U32.sub(d,1)),Nat.sub(U32.to_nat(d),1n),L.u32_sub_nat(d,1,valid)) : N.le(_,U32.to_nat(d))
  N.sub_le(U32.to_nat(d),1n)

def active(rev: Bool,+g: T.Geo,+d: U32,+k: U32,+h: {C.on(rev,g,d,k) == True{} : Bool}) -> Range<radius(rev,d),d,g,k>:
  match rev:
    case True{}: Range{N.le_refl(U32.to_nat(d)),right(Bool.not(G.parity(g)),within(g,k,d),h)}
    case False{}:
      +nz = U32.is_ne(d,0)
      +odd = G.parity(g)
      +delta = U32.sub(T.geo.n(g),T.geo.m(g))
      +gate = U32.is_le(U32.sub(U32.add(U32.sub(k,delta),d),1),U32.sub(U32.add(d,d),2))
      +z = right(odd,nz,left(Bool.and(odd,nz),gate,h))
      Range{before(d,nonzero(Nat.is_le(1n,U32.to_nat(d)),d,{==},z)),forward_range(g,d,k,right(Bool.and(odd,nz),gate,h))}

def range_room(+rev: Bool,+g: T.Geo,+d: U32,+k: U32,+limit: Nat,+cap: Nat,c: {cap == L.pow2(32n) : Nat},
  +centre: N.le(U32.to_nat(d),U32.to_nat(T.geo.off(g))),fit: N.lt(Nat.add(U32.to_nat(T.geo.off(g)),U32.to_nat(d)),cap),
  edge: N.lt(Nat.add(U32.to_nat(T.geo.off(g)),U32.to_nat(d)),limit),range: Range<radius(rev,d),d,g,k>) ->
  N.lt(U32.to_nat(C.opposite(g,k)),limit):
  Range{+bounded,test} = range
  +p = radius(rev,d)
  +a = U32.to_nat(T.geo.off(g))
  +n = U32.to_nat(d)
  +b = U32.to_nat(p)
  +short = N.add_le_add_left(b,n,a,bounded)
  room(g,k,p,limit,cap,c,N.le_trans(b,n,a,bounded,centre),N.lt_of_le_of_lt(Nat.add(a,b),Nat.add(a,n),cap,short,fit),
    N.lt_of_le_of_lt(Nat.add(a,b),Nat.add(a,n),limit,short,edge),test)

def active_room(+rev: Bool,+g: T.Geo,+d: U32,+k: U32,+limit: Nat,+cap: Nat,c: {cap == L.pow2(32n) : Nat},
  centre: N.le(U32.to_nat(d),U32.to_nat(T.geo.off(g))),fit: N.lt(Nat.add(U32.to_nat(T.geo.off(g)),U32.to_nat(d)),cap),
  edge: N.lt(Nat.add(U32.to_nat(T.geo.off(g)),U32.to_nat(d)),limit),h: {C.on(rev,g,d,k) == True{} : Bool}) ->
  N.lt(U32.to_nat(C.opposite(g,k)),limit):
  range_room(rev,g,d,k,limit,cap,c,centre,fit,edge,active(rev,g,d,k,h))
