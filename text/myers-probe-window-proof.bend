import Base
import ./text.bend as T
import ./myers-clip-proof.bend as C
import ./myers-match-proof.bend as M
import ./myers-index-probe-proof.bend as I
import ./myers-diagonal-proof.bend as D
import ./myers-snake-proof.bend as Snake
import ./myers-coordinate-proof.bend as K
import ./myers-segment-proof.bend as G
import ./myers-segment-word-proof.bend as Word
import ./myers-probe-bridge.bend as B
import ./myers-frontier-proof.bend as F
import ./myers-frontier-congr-proof.bend as Agree
import ./myers-reach-limit-proof.bend as Limit
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def lookup(+whole: C.Chars(),+seed: Char,w: U32) -> Char:
  G.get(seed,whole,U32.to_nat(w))

type Reads is Data:
  Reads{left: C.Chars(),right: C.Chars(),seed: Char}

def old_at(reads: Reads,w: U32) -> Char:
  Reads{xs,_,seed} = reads
  lookup(xs,seed,w)

def new_at(reads: Reads,w: U32) -> Char:
  Reads{_,xs,seed} = reads
  lookup(xs,seed,w)

type Oracle<-g: T.Geo,-rev: Bool,-left: C.Chars(),-right: C.Chars(),-e: M.Inputs,-md: Nat,-mi: Nat,-cap: Nat> is Data:
  Oracle{a: C.Chars(), b: C.Chars(), machine: Nat,
    input: {e == M.Inputs{G.orient(rev,a),G.orient(rev,b)} : M.Inputs},
    sa: Word.Slice<T.geo.os(g),T.geo.n(g),machine,left,a>, sb: Word.Slice<T.geo.ns(g),T.geo.m(g),machine,right,b>,
    pow: {machine == L.pow2(32n) : Nat}, bound: {cap == I.width(a) : Nat},
    fit_a: N.lt(Nat.add(md,cap),machine),fit_b: N.lt(Nat.add(mi,cap),machine)}

def relation(e: M.Inputs,env: D.Env<Reads>,md: Nat,mi: Nat,cap: Nat) -> Data:
  D.Env{Reads{left,right,_},rev,g} = env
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

def agreeing(a: Bool,b: Bool,+x: Char,+y: Char,+u: Char,+v: Char,
  ea: {a == True{} : Bool} -> {x == u : Char},eb: {b == True{} : Bool} -> {y == v : Char}) ->
  {Bool.and(Bool.and(a,b),Char.is_eq(x,y)) == Bool.and(Bool.and(a,b),Char.is_eq(u,v)) : Bool}:
  match a b:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      %Equal.sym(Char,x,u,ea({==})) : {Char.is_eq(_,y) == Char.is_eq(u,v) : Bool}
      %Equal.sym(Char,y,v,eb({==})) : {Char.is_eq(u,_) == Char.is_eq(u,v) : Bool}
      {==}

def hit_bool(ok: Bool,+reads: Reads,+rev: Bool,+g: T.Geo,+x: U32,+y: U32) ->
  {Snake.hit(~Reads,~Char,~Char.is_eq,ok,old_at,new_at,reads,rev,g,x,y) ==
    Bool.and(ok,Char.is_eq(old_at(reads,Snake.old_at(rev,g,x)),new_at(reads,Snake.new_at(rev,g,y)))) : Bool}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def point_at(+e: M.Inputs,+env: D.Env<Reads>,+md: Nat,+mi: Nat,+cap: Nat,+d: Nat,+i: Nat,+p: Nat,
  linked: relation(e,env,md,mi,cap),hd: N.le(d,md),hi: N.le(i,mi),+hp: N.le(p,cap)) ->
  {M.probe(e,d,i,p) == D.probe(~Reads,~Char,~Char.is_eq,~old_at,~new_at,env,d,i,p) : Bool}:
  D.Env{Reads{+left,+right,+seed},+rev,+g} = env
  Oracle{+a,+b,+machine,input,+sa,+sb,+pow,_,fa,fb} = linked
  +x = Nat.add(d,p)
  +y = Nat.add(i,p)
  +wx = K.axis(U32.from_nat(d),p)
  +wy = K.axis(U32.from_nat(i),p)
  +ax = cast(d,p,machine,pow,N.lt_of_le_of_lt(x,Nat.add(md,cap),machine,N.add_le_add(d,p,md,cap,hd,hp),fa))
  +ay = cast(i,p,machine,pow,N.lt_of_le_of_lt(y,Nat.add(mi,cap),machine,N.add_le_add(i,p,mi,cap,hi,hp),fb))
  +old = G.orient(rev,a)
  +new = G.orient(rev,b)
  +an = Nat.is_lt(x,I.width(old))
  +bn = Nat.is_lt(y,I.width(new))
  +o = lookup(left,seed,Snake.old_at(rev,g,wx))
  +n = lookup(right,seed,Snake.new_at(rev,g,wy))
  +before = G.get(seed,old,x)
  +after = G.get(seed,new,y)
  +ae = B.word_lt(wx,T.geo.n(g),x,I.width(old),ax,local_length(T.geo.os(g),T.geo.n(g),machine,left,a,rev,sa))
  +be = B.word_lt(wy,T.geo.m(g),y,I.width(new),ay,local_length(T.geo.ns(g),T.geo.m(g),machine,right,b,rev,sb))
  +reads : Reads = Reads{left,right,seed}
  +hit = Snake.hit(~Reads,~Char,~Char.is_eq,Snake.inside(g,wx,wy),old_at,new_at,reads,rev,g,wx,wy)
  %Equal.sym(Bool,hit,Bool.and(Snake.inside(g,wx,wy),Char.is_eq(o,n)),hit_bool(Snake.inside(g,wx,wy),reads,rev,g,wx,wy)) : {M.probe(e,d,i,p) == _ : Bool}
  %Equal.sym(M.Inputs,e,M.Inputs{old,new},input) : {M.probe(_,d,i,p) == Bool.and(Snake.inside(g,wx,wy),Char.is_eq(o,n)) : Bool}
  %Equal.sym(Bool,M.test(old,new,d,i,p),Bool.and(Bool.and(an,bn),Char.is_eq(before,after)),I.probe(old,new,d,i,p,seed)) :
    {_ == Bool.and(Snake.inside(g,wx,wy),Char.is_eq(o,n)) : Bool}
  %Equal.sym(Bool,U32.is_lt(wx,T.geo.n(g)),an,ae) : {Bool.and(Bool.and(an,bn),Char.is_eq(before,after)) ==
    Bool.and(Bool.and(_,U32.is_lt(wy,T.geo.m(g))),Char.is_eq(o,n)) : Bool}
  %Equal.sym(Bool,U32.is_lt(wy,T.geo.m(g)),bn,be) : {Bool.and(Bool.and(an,bn),Char.is_eq(before,after)) == Bool.and(Bool.and(an,_),Char.is_eq(o,n)) : Bool}
  Equal.sym(Bool,Bool.and(Bool.and(an,bn),Char.is_eq(o,n)),Bool.and(Bool.and(an,bn),Char.is_eq(before,after)),
    agreeing(an,bn,o,n,before,after,
      h => Word.lookup(rev,T.geo.os(g),T.geo.n(g),wx,x,machine,left,a,seed,sa,ax,pow,fits_local(rev,a,x,h)),
      h => Word.lookup(rev,T.geo.ns(g),T.geo.m(g),wy,y,machine,right,b,seed,sb,ay,pow,fits_local(rev,b,y,h))))

def stop_at(+e: M.Inputs,+env: D.Env<Reads>,+md: Nat,+mi: Nat,+cap: Nat,+d: Nat,+i: Nat,
  linked: relation(e,env,md,mi,cap),hd: N.le(d,md),hi: N.le(i,mi)) -> {M.probe(e,d,i,cap) == False{} : Bool}:
  D.Env{Reads{_,_,_},+rev,_} = env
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

def best(+e: M.Inputs,+env: D.Env<Reads>,+md: Nat,+mi: Nat,+cap: Nat,+fuel: Nat,+d: Nat,+i: Nat,
  linked: relation(e,env,md,mi,cap),hd: N.le(d,md),hi: N.le(i,mi)) ->
  Limit.Ends<F.best(~M.Inputs,~M.probe,e,fuel,d,i),F.best(~D.Env<Reads>,~D.probe(~Reads,~Char,~Char.is_eq,~old_at,~new_at),env,fuel,d,i),cap>:
  Agree.best(~M.Inputs,~D.Env<Reads>,~M.probe,~D.probe(~Reads,~Char,~Char.is_eq,~old_at,~new_at),~relation,~point_at,~stop_at,e,env,md,mi,cap,linked,fuel,d,i,hd,hi)

def seed(+e: M.Inputs,+env: D.Env<Reads>,+md: Nat,+mi: Nat,+cap: Nat,+fuel: Nat,d: Nat,i: Nat,
  +linked: relation(e,env,md,mi,cap),+hd: N.le(d,md),+hi: N.le(i,mi)) ->
  Limit.Ends<F.seed(~M.Inputs,~M.probe,e,fuel,d,i),F.seed(~D.Env<Reads>,~D.probe(~Reads,~Char,~Char.is_eq,~old_at,~new_at),env,fuel,d,i),cap>:
  match d i:
    case 0n 0n: Limit.Both{{==},N.zero_le(cap)}
    case 1n+ +j 0n: best(e,env,md,mi,cap,fuel,j,0n,linked,Agree.prior(j,md,hd),hi)
    case 0n 1n+ +k: best(e,env,md,mi,cap,fuel,0n,k,linked,hd,Agree.prior(k,mi,hi))
    case 1n+ +j 1n+ +k:
      +u = F.best(~M.Inputs,~M.probe,e,fuel,j,1n+k)
      +v = F.best(~M.Inputs,~M.probe,e,fuel,1n+j,k)
      +w = F.best(~D.Env<Reads>,~D.probe(~Reads,~Char,~Char.is_eq,~old_at,~new_at),env,fuel,j,1n+k)
      +z = F.best(~D.Env<Reads>,~D.probe(~Reads,~Char,~Char.is_eq,~old_at,~new_at),env,fuel,1n+j,k)
      Agree.max_result(u,v,w,z,cap,best(e,env,md,mi,cap,fuel,j,1n+k,linked,Agree.prior(j,md,hd),hi),
        best(e,env,md,mi,cap,fuel,1n+j,k,linked,hd,Agree.prior(k,mi,hi)))
