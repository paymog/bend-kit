import Base
import ./text.bend as T
import ./myers-clip-proof.bend as C
import ./myers-match-proof.bend as M
import ./myers-index-probe-proof.bend as I
import ./myers-diagonal-proof.bend as D
import ./myers-coordinate-proof.bend as K
import ./myers-segment-proof.bend as G
import ./myers-segment-word-proof.bend as Word
import ./myers-probe-bridge.bend as B
import ./myers-frontier-proof.bend as F
import ./myers-frontier-congr-proof.bend as Agree
import ./myers-reach-limit-proof.bend as Limit
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def get(~whole: C.Chars(),~seed: Char,w: U32) -> Char:
  G.get(seed,whole,U32.to_nat(w))

type Oracle<-g: T.Geo,-rev: Bool,-left: C.Chars(),-right: C.Chars(),-e: M.Inputs,-md: Nat,-mi: Nat,-cap: Nat> is Data:
  Oracle{a: C.Chars(), b: C.Chars(), machine: Nat,
    input: {e == M.Inputs{G.orient(rev,a),G.orient(rev,b)} : M.Inputs},
    sa: Word.Slice<T.geo.os(g),T.geo.n(g),machine,left,a>, sb: Word.Slice<T.geo.ns(g),T.geo.m(g),machine,right,b>,
    pow: {machine == L.pow2(32n) : Nat}, bound: {cap == I.width(a) : Nat},
    fit_a: N.lt(Nat.add(md,cap),machine),fit_b: N.lt(Nat.add(mi,cap),machine)}

def relation(~g: T.Geo,~rev: Bool,~left: C.Chars(),~right: C.Chars(),e: M.Inputs,_u: Unit,md: Nat,mi: Nat,cap: Nat) -> Data:
  Oracle<g,rev,left,right,e,md,mi,cap>

def cast(+d: Nat,+p: Nat,+machine: Nat,+pow: {machine == L.pow2(32n) : Nat},+fit: N.lt(Nat.add(d,p),machine)) ->
  {U32.to_nat(K.axis(U32.from_nat(d),p)) == Nat.add(d,p) : Nat}:
  +small : N.lt(d,L.pow2(32n)) = (%pow : N.lt(d,_); N.lt_of_le_of_lt(d,Nat.add(d,p),machine,N.le_add_right(d,p),fit))
  K.axis_value(U32.from_nat(d),p,d,machine,L.u32_to_from_nat(d,small),pow,fit)

def local_length(+base: U32,+width: U32,+machine: Nat,+source: C.Chars(),+part: C.Chars(),+rev: Bool,
  view: Word.Slice<base,width,machine,source,part>) -> {U32.to_nat(width) == I.width(G.orient(rev,part)) : Nat}:
  Word.Slice{_,_,_,_,e,_} = view
  Equal.trans(Nat,U32.to_nat(width),I.width(part),I.width(G.orient(rev,part)),e,Equal.sym(Nat,I.width(G.orient(rev,part)),I.width(part),G.orient_width(rev,part)))

def fits_local(+rev: Bool,+xs: C.Chars(),+p: Nat,h: N.lt(p,I.width(G.orient(rev,xs)))) -> N.lt(p,I.width(xs)):
  %G.orient_width(rev,xs) : N.lt(p,_)
  h

def point_at(~g: T.Geo,~rev: Bool,~left: C.Chars(),~right: C.Chars(),~seed: Char,+e: M.Inputs,+_u: Unit,+md: Nat,+mi: Nat,+cap: Nat,+d: Nat,+i: Nat,+p: Nat,
  linked: relation(~g,~rev,~left,~right,e,_u,md,mi,cap),hd: N.le(d,md),hi: N.le(i,mi),+hp: N.le(p,cap)) ->
  {M.probe(e,d,i,p) == D.hit(~Char,~Char.is_eq,~get(~left,~seed),~get(~right,~seed),rev,g,_u,d,i,p) : Bool}:
  Oracle{+a,+b,+machine,input,+sa,+sb,+pow,_,fa,fb} = linked
  +x = Nat.add(d,p)
  +y = Nat.add(i,p)
  +wx = K.axis(U32.from_nat(d),p)
  +wy = K.axis(U32.from_nat(i),p)
  +ax = cast(d,p,machine,pow,N.lt_of_le_of_lt(x,Nat.add(md,cap),machine,N.add_le_add(d,p,md,cap,hd,hp),fa))
  +ay = cast(i,p,machine,pow,N.lt_of_le_of_lt(y,Nat.add(mi,cap),machine,N.add_le_add(i,p,mi,cap,hi,hp),fb))
  %Equal.sym(M.Inputs,e,M.Inputs{G.orient(rev,a),G.orient(rev,b)},input) :
    {M.probe(_,d,i,p) == D.hit(~Char,~Char.is_eq,~get(~left,~seed),~get(~right,~seed),rev,g,_u,d,i,p) : Bool}
  Equal.sym(Bool,D.hit(~Char,~Char.is_eq,~get(~left,~seed),~get(~right,~seed),rev,g,_u,d,i,p),M.test(G.orient(rev,a),G.orient(rev,b),d,i,p),
    B.point(~get(~left,~seed),~get(~right,~seed),g,rev,G.orient(rev,a),G.orient(rev,b),d,i,p,seed,ax,ay,
      local_length(T.geo.os(g),T.geo.n(g),machine,left,a,rev,sa),local_length(T.geo.ns(g),T.geo.m(g),machine,right,b,rev,sb),
      h => Word.lookup(rev,T.geo.os(g),T.geo.n(g),wx,x,machine,left,a,seed,sa,ax,pow,fits_local(rev,a,x,h)),
      h => Word.lookup(rev,T.geo.ns(g),T.geo.m(g),wy,y,machine,right,b,seed,sb,ay,pow,fits_local(rev,b,y,h))))

def stop_at(~g: T.Geo,~rev: Bool,~left: C.Chars(),~right: C.Chars(),+e: M.Inputs,+_u: Unit,+md: Nat,+mi: Nat,+cap: Nat,+d: Nat,+i: Nat,
  linked: relation(~g,~rev,~left,~right,e,_u,md,mi,cap),hd: N.le(d,md),hi: N.le(i,mi)) -> {M.probe(e,d,i,cap) == False{} : Bool}:
  Oracle{+a,+b,machine,input,_,_,_,bound,_,_} = linked
  +x = Nat.add(d,cap)
  +old = G.orient(rev,a)
  +new = G.orient(rev,b)
  %Equal.sym(M.Inputs,e,M.Inputs{old,new},input) : {M.probe(_,d,i,cap) == False{} : Bool}
  %Equal.sym(Bool,M.test(old,new,d,i,cap),
    Bool.and(Bool.and(Nat.is_lt(x,I.width(old)),Nat.is_lt(Nat.add(i,cap),I.width(new))),Char.is_eq(G.get('a',old,x),G.get('a',new,Nat.add(i,cap)))),
    I.probe(old,new,d,i,cap,'a')) : {_ == False{} : Bool}
  %Equal.sym(Nat,I.width(old),I.width(a),G.orient_width(rev,a)) :
    {Bool.and(Bool.and(Nat.is_lt(x,_),Nat.is_lt(Nat.add(i,cap),I.width(new))),Char.is_eq(G.get('a',old,x),G.get('a',new,Nat.add(i,cap)))) == False{} : Bool}
  %bound : {Bool.and(Bool.and(Nat.is_lt(x,_),Nat.is_lt(Nat.add(i,cap),I.width(new))),Char.is_eq(G.get('a',old,x),G.get('a',new,Nat.add(i,cap)))) == False{} : Bool}
  %Equal.sym(Bool,Nat.is_lt(x,cap),False{},N.not_lt_of_le(cap,x,N.le_add_left(cap,d))) :
    {Bool.and(Bool.and(_,Nat.is_lt(Nat.add(i,cap),I.width(new))),Char.is_eq(G.get('a',old,x),G.get('a',new,Nat.add(i,cap)))) == False{} : Bool}
  {==}

def best(~g: T.Geo,~rev: Bool,~left: C.Chars(),~right: C.Chars(),~seed: Char,+e: M.Inputs,+md: Nat,+mi: Nat,+cap: Nat,
  +fuel: Nat,+d: Nat,+i: Nat,linked: Oracle<g,rev,left,right,e,md,mi,cap>,hd: N.le(d,md),hi: N.le(i,mi)) ->
  Limit.Ends<F.best(~M.Inputs,~M.probe,e,fuel,d,i),
    F.best(~Unit,~D.hit(~Char,~Char.is_eq,~get(~left,~seed),~get(~right,~seed),rev,g),Unit{},fuel,d,i),cap>:
  Agree.best(~M.Inputs,~Unit,~M.probe,~D.hit(~Char,~Char.is_eq,~get(~left,~seed),~get(~right,~seed),rev,g),
    ~relation(~g,~rev,~left,~right),~point_at(~g,~rev,~left,~right,~seed),~stop_at(~g,~rev,~left,~right),
    e,Unit{},md,mi,cap,linked,fuel,d,i,hd,hi)
