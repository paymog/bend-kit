import Base
import ./stats.bend as S
import ./histogram-count-proof.bend as C
import ./histogram-mass-proof.bend as M
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def rotate(+a: Nat,+b: Nat,+c: Nat) -> {Nat.add(a,Nat.add(b,c)) == Nat.add(Nat.add(b,a),c) : Nat}:
  Equal.trans(Nat,Nat.add(a,Nat.add(b,c)),Nat.add(b,Nat.add(a,c)),Nat.add(Nat.add(b,a),c),M.add_swap(a,b,c),N.add_assoc_sym(b,a,c))

def observe(+i: Nat,+word: U32,+d: Nat,+counts: List<&2,U32>,+hd: P.lt(d,32n),
  +eq: {C.n(word) == i : Nat},inside: N.lt(i,C.cap(d))) ->
  {(C.build(d,counts),M.at(counts,i)) == Array.get(U32,C.build(d,counts),word) : Array<U32> & U32}:
  +fits : P.lt(C.n(word),C.cap(d)) = (%Equal.sym(Nat,C.n(word),i,eq) : P.lt(_,C.cap(d)); inside)
  %eq : {(C.build(d,counts),M.at(counts,_)) == Array.get(U32,C.build(d,counts),word) : Array<U32> & U32}
  P.get_r(U32,0,d,counts,word,hd,fits)

def read(+i: Nat,+word: U32,+d: Nat,+counts: List<&2,U32>,+acc: List<&2,U32>,
  +hd: P.lt(d,32n),+eq: {C.n(word) == i : Nat},+inside: N.lt(i,C.cap(d))) ->
  {M.mass(S.Stats.histogram.list(1n+i,word,Array.get(U32,C.build(d,counts),word),acc)) == Nat.add(M.prefix(1n+i,counts),M.mass(acc)) : Nat}:
  match i:
    case 0n:
      %observe(0n,word,d,counts,hd,eq,inside) :
        {M.mass(S.Stats.histogram.list(1n,word,_,acc)) == Nat.add(M.prefix(1n,counts),M.mass(acc)) : Nat}
      +a = C.n(M.at(counts,0n))
      %Equal.sym(Nat,M.prefix(1n,counts),Nat.add(a,0n),M.prefix_last(0n,counts)) :
        {Nat.add(a,M.mass(acc)) == Nat.add(_,M.mass(acc)) : Nat}
      %N.add_zero_sym(a) : {Nat.add(a,M.mass(acc)) == Nat.add(_,M.mass(acc)) : Nat}
      {==}
    case 1n+p:
      +a = C.n(M.at(counts,1n+p))
      %observe(1n+p,word,d,counts,hd,eq,inside) :
        {M.mass(S.Stats.histogram.list(2n+p,word,_,acc)) == Nat.add(M.prefix(2n+p,counts),M.mass(acc)) : Nat}
      +pre = M.prefix(1n+p,counts)
      +j = U32.sub(word,1)
      +next : List<&2,U32> = M.at(counts,1n+p) <> acc
      +sum = Nat.add(pre,Nat.add(a,M.mass(acc)))
      %Equal.sym(Nat,M.prefix(2n+p,counts),Nat.add(a,pre),M.prefix_last(1n+p,counts)) :
        {M.mass(S.Stats.histogram.list(1n+p,j,Array.get(U32,C.build(d,counts),j),next)) == Nat.add(_,M.mass(acc)) : Nat}
      Equal.trans(Nat,M.mass(S.Stats.histogram.list(1n+p,j,Array.get(U32,C.build(d,counts),j),next)),sum,Nat.add(Nat.add(a,pre),M.mass(acc)),
        read(p,j,d,counts,next,hd,C.previous(word,p,eq),N.lt_trans(p,1n+p,C.cap(d),N.lt_succ_self(p),inside)),rotate(pre,a,M.mass(acc)))

def finish_at(+i: Nat,+word: U32,+d: Nat,+counts: List<&2,U32>,+hd: P.lt(d,32n),+eq: {C.n(word) == i : Nat},+inside: N.lt(i,C.cap(d))) ->
  {M.mass(S.Stats.histogram.finish(word,C.build(d,counts))) == M.prefix(i,counts) : Nat}:
  match i:
    case 0n:
      %Equal.sym(Nat,C.n(word),0n,eq) : {M.mass(S.Stats.histogram.list(_,U32.sub(word,1),Array.get(U32,C.build(d,counts),U32.sub(word,1)),Nil{})) == 0n : Nat}
      {==}
    case 1n+p:
      +j = U32.sub(word,1)
      +pre = M.prefix(1n+p,counts)
      %Equal.sym(Nat,C.n(word),1n+p,eq) :
        {M.mass(S.Stats.histogram.list(_,j,Array.get(U32,C.build(d,counts),j),Nil{})) == pre : Nat}
      %N.add_zero(pre) :
        {M.mass(S.Stats.histogram.list(1n+p,j,Array.get(U32,C.build(d,counts),j),Nil{})) == _ : Nat}
      read(p,j,d,counts,Nil{},hd,C.previous(word,p,eq),N.lt_trans(p,1n+p,C.cap(d),N.lt_succ_self(p),inside))

def finish(+k: U32,+d: Nat,+counts: List<&2,U32>,hd: P.lt(d,32n),inside: N.lt(C.n(k),C.cap(d))) ->
  {M.mass(S.Stats.histogram.finish(k,C.build(d,counts))) == M.prefix(C.n(k),counts) : Nat}:
  finish_at(C.n(k),k,d,counts,hd,{==},inside)
