import Base
import ./parse.bend as P
import ./json-hex-proof.bend as Hex
import ./json-unicode-unit-proof.bend as U
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def sum_word(+o: U32,+d: U32,+k: Nat,+ed: {U32.to_nat(d) == k : Nat},h: N.lt(Nat.add(U32.to_nat(o),k),L.pow2(32n))) ->
    {U32.to_nat(U32.add(o,d)) == Nat.add(U32.to_nat(o),k) : Nat}:
  %ed : {U32.to_nat(U32.add(o,d)) == Nat.add(U32.to_nat(o),_) : Nat}
  L.u32_add_nat(o,d,(%Equal.sym(Nat,U32.to_nat(d),k,ed) : N.lt(Nat.add(U32.to_nat(o),_),L.pow2(32n)); h))

def width(+q: U.Quad) -> {String.length(U.text(q)) == 4n : Nat}:
  U.Quad{a,b,c,d} = q
  {==}

def post_prefix(+o: U32,+w: Nat,+limit: Nat,+fits: N.le(limit,L.pow2(32n)),
    +h: N.lt(Nat.add(U32.to_nat(o),Nat.add(2n,w)),limit)) ->
    {U32.to_nat(U32.add(o,2)) == Nat.add(U32.to_nat(o),2n) : Nat} & N.lt(Nat.add(U32.to_nat(U32.add(o,2)),w),limit):
  +x = U32.to_nat(o)
  +whole = Nat.add(2n,w)
  +short = Nat.add(x,2n)
  +bounded = N.lt_of_le_of_lt(short,Nat.add(x,whole),limit,N.add_le_add_left(2n,whole,x,N.le_add_right(2n,w)),h)
  +exact = sum_word(o,2,2n,{==},N.lt_of_lt_of_le(short,limit,L.pow2(32n),bounded,fits))
  (exact,
    %Equal.sym(Nat,U32.to_nat(U32.add(o,2)),short,exact) : N.lt(Nat.add(_,w),limit)
    %Equal.sym(Nat,Nat.add(short,w),Nat.add(x,whole),N.add_assoc(x,2n,w)) : N.lt(_,limit)
    h)

def finish(+q: U.Quad,+s: String,+o: U32,+n: Nat,+limit: Nat,+fits: N.le(limit,L.pow2(32n)),
    tied: {U32.to_nat(U32.add(o,2)) == Nat.add(U32.to_nat(o),2n) : Nat} & N.lt(Nat.add(U32.to_nat(U32.add(o,2)),String.length(U.text(q))),limit)) ->
    {U32.to_nat(P.off(U.end_at(q,s,o,n))) == Nat.add(U32.to_nat(o),Nat.add(2n,String.length(U.text(q)))) : Nat}:
  (+exact,+h) = tied
  +w = U.text(q)
  +k = String.length(w)
  +j = U32.add(o,2)
  +f = Nat.sub(n,2n)
  +x = U32.to_nat(o)
  +y = U32.to_nat(j)
  +total : N.lt(Nat.add(k,y),limit) = (%N.add_comm(y,k) : N.lt(_,limit); h)
  %N.add_assoc(x,2n,k) :
    {U32.to_nat(P.off(U.end_at(q,s,o,n))) == _ : Nat}
  %exact : {U32.to_nat(P.off(U.end_at(q,s,o,n))) == Nat.add(_,k) : Nat}
  %N.add_comm(k,y) : {U32.to_nat(P.off(U.end_at(q,s,o,n))) == _ : Nat}
  Hex.advance_nat(w,s,j,f,limit,fits,total)

def exact(+q: U.Quad,+s: String,+o: U32,+n: Nat,+limit: Nat,+fits: N.le(limit,L.pow2(32n)),
    +h: N.lt(Nat.add(U32.to_nat(o),Nat.add(2n,String.length(U.text(q)))),limit)) ->
    {P.off(U.end_at(q,s,o,n)) == U32.add(o,6) : U32}:
  +k = String.length(U.text(q))
  +len : {Nat.add(2n,k) == 6n : Nat} = Equal.cong(Nat,Nat,p => Nat.add(2n,p),k,4n,width(q))
  +full : N.lt(Nat.add(U32.to_nat(o),6n),limit) = (%len : N.lt(Nat.add(U32.to_nat(o),_),limit); h)
  +wanted = sum_word(o,6,6n,{==},N.lt_of_lt_of_le(Nat.add(U32.to_nat(o),6n),limit,L.pow2(32n),full,fits))
  +actual = finish(q,s,o,n,limit,fits,post_prefix(o,k,limit,fits,h))
  +j = P.off(U.end_at(q,s,o,n))
  +x = U32.to_nat(o)
  L.u32_to_nat_inj(j,U32.add(o,6),(
    %Equal.sym(Nat,U32.to_nat(U32.add(o,6)),Nat.add(x,6n),wanted) : {U32.to_nat(j) == _ : Nat}
    %len : {U32.to_nat(j) == Nat.add(x,_) : Nat}
    actual))
