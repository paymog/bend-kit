import Base
import ./stats.bend as S
import ./histogram-search-proof.bend as H
import ./histogram-mass-proof.bend as M
import ../lemmas/array.bend as A
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L
import bend-kit-f64@0.1.4.0/f64.bend as F
import bend-mathlib@0.8.0.0/nat.bend as N

def n(+x: U32) -> Nat: U32.to_nat(x)
def cap(+d: Nat) -> Nat: Nat.pow(2n, d)
def build(+d: Nat, c: List<&2, U32>) -> Array<U32>: P.build(U32, 0, d, c)
def room(+k: U32, +c: List<&2, U32>, +xs: List<&2, F.F64>, +limit: Nat) -> Data:
  N.lt(Nat.add(M.prefix(n(k), c), List.length(&2, F.F64, xs)), limit)

def in_range(+lo: F.F64, +hi: F.F64, +x: F.F64) -> Bool:
  Bool.and(F.F64.is_le(lo, x), F.F64.is_le(x, hi))

def credit(ok: Bool, +x: Nat) -> Nat:
  match ok:
    case False{}: x
    case True{}: 1n+x

def arrivals(xs: List<&2, F.F64>, +lo: F.F64, +hi: F.F64) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{+x, t}: credit(in_range(lo, hi, x), arrivals(t, lo, hi))

def previous(+j: U32, +p: Nat, +e: {n(j) == 1n+p : Nat}) -> {n(U32.sub(j,1)) == p : Nat}:
  +fits : N.le(1n, n(j)) = (%Equal.sym(Nat, n(j), 1n+p, e) : N.le(1n, _); N.zero_le(p))
  +d = Nat.sub(n(j),1n)
  Equal.trans(Nat,n(U32.sub(j,1)),d,p,L.u32_sub_nat(j,1,fits),
    Equal.trans(Nat,d,Nat.sub(1n+p,1n),p,Equal.cong(Nat,Nat,x => Nat.sub(x,1n),n(j),1n+p,e),
      Equal.trans(Nat,Nat.sub(1n+p,1n),Nat.sub(p,0n),p,N.succ_sub_succ(p,0n),N.sub_zero(p))))

def previous_lt(+j: U32, +k: U32, +v: Nat, +e: {n(j) == v : Nat}, lo: H.le(1,j), hi: H.le(j,k)) -> N.lt(n(U32.sub(j,1)), n(k)):
  match v:
    case 0n:
      +bad : N.le(1n, 0n) = (%e : N.le(1n, _); lo)
      Empty.absurd(N.lt(n(U32.sub(j,1)), n(k)), P.ft(bad))
    case 1n+p:
      %Equal.sym(Nat, n(U32.sub(j,1)), p, previous(j,p,e)) : N.lt(_, n(k))
      N.lt_of_lt_of_le(p, 1n+p, n(k), N.lt_succ_self(p), (%e : N.le(_, n(k)); hi))

def move(+j: U32, +k: U32, lo: H.le(1,j), hi: H.le(j,k)) -> N.lt(n(U32.sub(j,1)), n(k)):
  previous_lt(j,k,n(j),{==},lo,hi)

def Step(+ok: Bool, +k: U32, +d: Nat, +t: A.Tree<F.F64>, +c: List<&2, U32>, out: Array<F.F64> & Array<U32>) -> Type:
  &next: List<&2, U32> -> {out == (A.reify(F.F64, t), build(d, next)) : Array<F.F64> & Array<U32>} &
    {M.len(next) == M.len(c) : Nat} & {M.prefix(n(k), next) == credit(ok, M.prefix(n(k), c)) : Nat}

def increment(+i: U32, +k: U32, +d: Nat, +t: A.Tree<F.F64>, +c: List<&2, U32>,
  +hd: P.lt(d,32n), +hk: N.lt(n(k), cap(d)), +hl: N.le(cap(d),M.len(c)), +hi: N.lt(n(i),n(k)),
  budget: N.lt(1n+M.prefix(n(k),c),L.pow2(32n))) ->
  Step(True{},k,d,t,c,S.Stats.histogram.store(A.reify(F.F64,t),i,Array.get(U32,build(d,c),i))):
  +fits = N.lt_trans(n(i),n(k),cap(d),hi,hk)
  +v = U32.add(M.at(c,n(i)),1)
  +next = M.inc(c,n(i))
  %P.get_r(U32,0,d,c,i,hd,fits) : Step(True{},k,d,t,c,S.Stats.histogram.store(A.reify(F.F64,t),i,_))
  %P.set_r(U32,0,d,c,i,v,hd,fits,hl) : Step(True{},k,d,t,c,(A.reify(F.F64,t),_))
  (next,({==},(P.len_upd(U32,0,c,n(i),v),M.inc_prefix(n(k),n(i),c,L.pow2(32n),{==},hi,
    N.le_trans(n(k),cap(d),M.len(c),N.le_of_lt(n(k),cap(d),hk),hl),budget))))

def hit_found(+x: F.F64, +k: U32, +d: Nat, +t: A.Tree<F.F64>, +c: List<&2, U32>,
  hd: P.lt(d,32n), hk: N.lt(n(k),cap(d)), hl: N.le(cap(d),M.len(c)), budget: N.lt(1n+M.prefix(n(k),c),L.pow2(32n)),
  found: H.SearchResult(t,k,S.Stats.histogram.search(32n,U32.is_lt(1,k),1,k,H.mid(1,k),x,
    S.Stats.histogram.probe(U32.is_lt(1,k),A.reify(F.F64,t),H.mid(1,k))))) ->
  Step(True{},k,d,t,c,S.Stats.histogram.hit(True{},k,x,A.reify(F.F64,t),build(d,c))):
  match found:
    case Tuple{+j,Tuple{eq,Tuple{lo,hi}}}:
      +mid = H.mid(1,k)
      +on = U32.is_lt(1,k)
      %Equal.sym(Array<F.F64> & U32,S.Stats.histogram.search(32n,on,1,k,mid,x,S.Stats.histogram.probe(on,A.reify(F.F64,t),mid)),(A.reify(F.F64,t),j),eq) :
        Step(True{},k,d,t,c,S.Stats.histogram.increment(build(d,c),_))
      increment(U32.sub(j,1),k,d,t,c,hd,hk,hl,move(j,k,lo,hi),budget)

def hit(ok: Bool, +x: F.F64, +k: U32, +d: Nat, +t: A.Tree<F.F64>, +c: List<&2, U32>,
  hd: P.lt(d,32n), hk: N.lt(n(k),cap(d)), positive: H.le(1,k), hl: N.le(cap(d),M.len(c)), budget: N.lt(1n+M.prefix(n(k),c),L.pow2(32n))) ->
  Step(ok,k,d,t,c,S.Stats.histogram.hit(ok,k,x,A.reify(F.F64,t),build(d,c))):
  match ok:
    case False{}: (c,({==},({==},{==})))
    case True{}: hit_found(x,k,d,t,c,hd,hk,hl,budget,H.search(k,t,x,positive))

def Counted(+k: U32,+d: Nat,+c: List<&2,U32>,+count: Nat,out: Array<U32>) -> Type:
  &end: List<&2,U32> -> {out == build(d,end) : Array<U32>} & {M.prefix(n(k),end) == Nat.add(M.prefix(n(k),c),count) : Nat}

def room_step(ok: Bool,+start: Nat,+next: Nat,+input: Nat,+limit: Nat,e: {next == credit(ok,start) : Nat},h: N.lt(Nat.add(start,1n+input),limit)) ->
  N.lt(Nat.add(next,input),limit):
  match ok:
    case False{}:
      %Equal.sym(Nat,next,start,e) : N.lt(Nat.add(_,input),limit)
      N.lt_of_le_of_lt(Nat.add(start,input),Nat.add(start,1n+input),limit,N.add_le_add_left(input,1n+input,start,N.le_succ(input)),h)
    case True{}:
      %Equal.sym(Nat,next,1n+start,e) : N.lt(Nat.add(_,input),limit)
      %N.add_succ(start,input) : N.lt(_,limit)
      h

def keep_total(ok: Bool,+start: Nat,+next: Nat,+tail: Nat,e: {next == credit(ok,start) : Nat}) ->
  {Nat.add(next,tail) == Nat.add(start,credit(ok,tail)) : Nat}:
  match ok:
    case False{}: Equal.cong(Nat,Nat,x => Nat.add(x,tail),next,start,e)
    case True{}:
      %Equal.sym(Nat,next,1n+start,e) : {Nat.add(_,tail) == Nat.add(start,1n+tail) : Nat}
      Equal.sym(Nat,Nat.add(start,1n+tail),1n+Nat.add(start,tail),N.add_succ(start,tail))

def transfer(+d: Nat,+k: U32,+from: List<&2,U32>,+next: List<&2,U32>,+count: Nat,ok: Bool,
  eq: {M.prefix(n(k),next) == credit(ok,M.prefix(n(k),from)) : Nat},-out: Array<U32>,r: Counted(k,d,next,count,out)) ->
  Counted(k,d,from,credit(ok,count),out):
  match r:
    case Tuple{+end,Tuple{a,b}}:
      (end,(a,Equal.trans(Nat,M.prefix(n(k),end),Nat.add(M.prefix(n(k),next),count),Nat.add(M.prefix(n(k),from),credit(ok,count)),b,
        keep_total(ok,M.prefix(n(k),from),M.prefix(n(k),next),count,eq))))

def count_step(+xs: List<&2,F.F64>,+lo: F.F64,+hi: F.F64,+k: U32,+d: Nat,+t: A.Tree<F.F64>,+c: List<&2,U32>,+ok: Bool,
  -state: Array<F.F64> & Array<U32>, +limit: Nat, hl: N.le(cap(d),M.len(c)),
  h: N.lt(Nat.add(M.prefix(n(k),c),1n+List.length(&2,F.F64,xs)),limit),r: Step(ok,k,d,t,c,state),
  more: @+next: List<&2,U32> -> N.le(cap(d),M.len(next)) -> room(k,next,xs,limit) ->
    Counted(k,d,next,arrivals(xs,lo,hi),S.Stats.histogram.count(xs,k,lo,hi,(A.reify(F.F64,t),build(d,next))))) ->
  Counted(k,d,c,credit(ok,arrivals(xs,lo,hi)),S.Stats.histogram.count(xs,k,lo,hi,state)):
  match r:
    case Tuple{+next,Tuple{eq,Tuple{len,mass}}}:
      +arrived = arrivals(xs,lo,hi)
      +ep : {M.prefix(n(k),next) == credit(ok,M.prefix(n(k),c)) : Nat} = mass
      out = S.Stats.histogram.count(xs,k,lo,hi,(A.reify(F.F64,t),build(d,next)))
      %Equal.sym(Array<F.F64> & Array<U32>,state,(A.reify(F.F64,t),build(d,next)),eq) :
        Counted(k,d,c,credit(ok,arrived),S.Stats.histogram.count(xs,k,lo,hi,_))
      transfer(d,k,c,next,arrived,ok,ep,out,more(next,(%Equal.sym(Nat,M.len(next),M.len(c),len) : N.le(cap(d),_); hl),
        room_step(ok,M.prefix(n(k),c),M.prefix(n(k),next),List.length(&2,F.F64,xs),limit,ep,h)))

def one_left(+current: Nat,+tail: Nat,+limit: Nat,h: N.lt(Nat.add(current,1n+tail),limit)) -> N.lt(1n+current,limit):
  N.lt_of_le_of_lt(1n+current,1n+Nat.add(current,tail),limit,
    N.succ_le_succ(current,Nat.add(current,tail),N.le_add_right(current,tail)),
    (%N.add_succ(current,tail) : N.lt(_,limit); h))

def count(+xs: List<&2,F.F64>,+lo: F.F64,+hi: F.F64,+k: U32,+d: Nat,+t: A.Tree<F.F64>,+c: List<&2,U32>,
  +limit: Nat, +word_limit: {limit == L.pow2(32n) : Nat},
  +hd: P.lt(d,32n),+hk: N.lt(n(k),cap(d)),+hp: H.le(1,k),+hl: N.le(cap(d),M.len(c)),+h: room(k,c,xs,limit)) ->
  Counted(k,d,c,arrivals(xs,lo,hi),S.Stats.histogram.count(xs,k,lo,hi,(A.reify(F.F64,t),build(d,c)))):
  match xs:
    case Nil{}: (c,({==},N.add_zero_sym(M.prefix(n(k),c))))
    case Con{+x,+rest}:
      +ok = in_range(lo,hi,x)
      +current = M.prefix(n(k),c)
      +left = List.length(&2,F.F64,rest)
      enough : N.lt(1n+current,L.pow2(32n)) =
        (%word_limit : N.lt(1n+current,_); one_left(current,left,limit,h))
      count_step(rest,lo,hi,k,d,t,c,ok,S.Stats.histogram.hit(ok,k,x,A.reify(F.F64,t),build(d,c)),limit,hl,h,
        hit(ok,x,k,d,t,c,hd,hk,hp,hl,enough),
        next => long => rem => count(rest,lo,hi,k,d,t,next,limit,word_limit,hd,hk,hp,long,rem))
