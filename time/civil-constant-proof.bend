import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

# Keep closed literal reductions bounded (bendlang/bend#1071).
def stretch(+x: Nat,+dx: Nat,+n: Nat,+dn: Nat,+s: Nat,+ds: Nat,
  xdouble: {Nat.double(x) == dx : Nat}, ndouble: {Nat.double(n) == dn : Nat},
  sum: {Nat.add(n,x) == s : Nat}, dsum: {Nat.add(dn,dx) == ds : Nat}) -> {Nat.double(s) == ds : Nat}:
  +a = Nat.add(n,x)
  +b = Nat.add(Nat.double(n),Nat.double(x))
  +c = Nat.add(dn,dx)
  Equal.trans(Nat,Nat.double(s),Nat.double(a),ds,Equal.cong(Nat,Nat,Nat.double,s,a,Equal.sym(Nat,a,s,sum)),
    Equal.trans(Nat,Nat.double(a),b,ds,N.double_add(n,x),
      Equal.trans(Nat,b,Nat.add(dn,Nat.double(x)),ds,Equal.cong(Nat,Nat,v => Nat.add(v,Nat.double(x)),Nat.double(n),dn,ndouble),
        Equal.trans(Nat,Nat.add(dn,Nat.double(x)),c,ds,Equal.cong(Nat,Nat,v => Nat.add(dn,v),Nat.double(x),dx,xdouble),dsum))))

def even(+n: Nat,+w: Word(n),+x: Nat,+y: Nat,e: {Word.to_nat(n,w) == x : Nat},d: {Nat.double(x) == y : Nat}) ->
  {Word.to_nat(1n+n,WCon{False{},w}) == y : Nat}:
  Equal.trans(Nat,Nat.double(Word.to_nat(n,w)),Nat.double(x),y,Equal.cong(Nat,Nat,Nat.double,Word.to_nat(n,w),x,e),d)

def odd(+n: Nat,+w: Word(n),+x: Nat,+y: Nat,e: {Word.to_nat(n,w) == x : Nat},d: {Nat.double(x) == y : Nat}) ->
  {Word.to_nat(1n+n,WCon{True{},w}) == 1n+y : Nat}:
  +a = Nat.double(Word.to_nat(n,w))
  +r = even(n,w,x,y,e,d)
  Equal.cong(Nat,Nat,v => 1n+v,a,y,r)

def value(+u: U32,+w: Word(32n),+x: Nat,e: {u == U32{w} : U32},h: {Word.to_nat(32n,w) == x : Nat}) -> {U32.to_nat(u) == x : Nat}:
  Equal.trans(Nat,U32.to_nat(u),U32.to_nat(U32{w}),x,Equal.cong(U32,Nat,U32.to_nat,u,U32{w},e),
    Equal.trans(Nat,U32.to_nat(U32{w}),Word.to_nat(32n,w),x,Equal.sym(Nat,Word.to_nat(32n,w),U32.to_nat(U32{w}),L.u32_to_nat_word(w)),h))
