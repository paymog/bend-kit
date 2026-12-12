import Base
import ./text.bend as T
import ./myers-middle-replay-proof.bend as M
import ./myers-sweep-room-proof.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type BaseAt<-r: Nat,-off: Nat> is Data:
  BaseAt{base: Nat,origin: {off == Nat.add(base,r) : Nat},nonempty: N.le(1n,base)}

def base(+r: Nat,+off: Nat,fit: N.le(1n+r,off)) -> BaseAt<r,off>:
  +x = Nat.sub(off,1n+r)
  +e = N.sub_add_cancel(off,1n+r,fit)
  BaseAt{1n+x,Equal.trans(Nat,off,Nat.add(x,1n+r),Nat.add(1n+x,r),
    Equal.sym(Nat,Nat.add(x,1n+r),off,e),N.add_succ(x,r)),N.succ_le_succ(0n,x,N.zero_le(x))}

def expand(+f: Nat,+g: T.Geo,+d: U32,+limit: Nat,+cap: Nat,+power: {cap == L.pow2(32n) : Nat},
  v: BaseAt<U32.to_nat(d),U32.to_nat(T.geo.off(g))>,+room: N.lt(1n+Nat.add(U32.to_nat(T.geo.off(g)),U32.to_nat(d)),limit),+fits: N.le(limit,cap),
  tail: M.Spaces(g,U32.add(d,1),limit,f)) -> M.Spaces(g,d,limit,1n+f):
  BaseAt{+b,+at,+pos} = v
  (S.start(False{},g,d,b,limit,cap,power,at,pos,room,fits),(S.start(True{},g,d,b,limit,cap,power,at,pos,room,fits),tail))

def successor(+d: U32,+cap: Nat,e: {cap == L.pow2(32n) : Nat},h: N.lt(1n+U32.to_nat(d),cap)) -> {U32.to_nat(U32.add(d,1)) == 1n+U32.to_nat(d) : Nat}:
  %Equal.sym(U32,U32.add(d,1),U32.inc(d),L.u32_add_one(d)) : {U32.to_nat(_) == 1n+U32.to_nat(d) : Nat}
  L.u32_inc_nat(d,(%e : N.lt(1n+U32.to_nat(d),_); h))

def step_edge(+a: Nat,+b: Nat) -> {1n+Nat.add(a,b) == Nat.add(a,1n+b) : Nat}:
  Equal.sym(Nat,Nat.add(a,1n+b),1n+Nat.add(a,b),N.add_succ(a,b))

def slots(fuel: Nat,+g: T.Geo,+d: U32,+limit: Nat,+cap: Nat,+power: {cap == L.pow2(32n) : Nat},+capfit: N.le(limit,cap),
  +start_ok: N.le(Nat.add(U32.to_nat(d),fuel),U32.to_nat(T.geo.off(g))),
  +end_ok: N.lt(Nat.add(U32.to_nat(T.geo.off(g)),Nat.add(U32.to_nat(d),fuel)),limit)) -> M.Spaces(g,d,limit,fuel):
  match fuel:
    case 0n: Unit{}
    case 1n+ +f:
      +off = U32.to_nat(T.geo.off(g))
      +n = U32.to_nat(d)
      +last = Nat.add(n,1n+f)
      +small = N.succ_le_succ(n,Nat.add(n,f),N.le_add_right(n,f))
      +le : N.le(1n+n,last) = (%step_edge(n,f) : N.le(1n+n,_); small)
      +p = N.le_trans(1n+n,last,off,le,start_ok)
      +sum = Nat.add(off,1n+n)
      +r = N.lt_of_le_of_lt(sum,Nat.add(off,last),limit,N.add_le_add_left(1n+n,last,off,le),end_ok)
      +room : N.lt(1n+Nat.add(off,n),limit) = (%Equal.sym(Nat,1n+Nat.add(off,n),sum,step_edge(off,n)) : N.lt(_,limit); r)
      +z = N.lt_of_le_of_lt(1n+n,sum,limit,N.le_add_left(1n+n,off),r)
      +next = U32.add(d,1)
      +next_size = successor(d,cap,power,N.lt_of_lt_of_le(1n+n,limit,cap,z,capfit))
      +advance = Equal.trans(Nat,Nat.add(U32.to_nat(next),f),1n+Nat.add(n,f),last,
        Equal.cong(Nat,Nat,x => Nat.add(x,f),U32.to_nat(next),1n+n,next_size),step_edge(n,f))
      expand(f,g,d,limit,cap,power,base(n,off,p),room,capfit,
        slots(f,g,next,limit,cap,power,capfit,(%Equal.sym(Nat,Nat.add(U32.to_nat(next),f),last,advance) : N.le(_,off); start_ok),
          (%Equal.sym(Nat,Nat.add(U32.to_nat(next),f),last,advance) : N.lt(Nat.add(off,_),limit); end_ok)))
