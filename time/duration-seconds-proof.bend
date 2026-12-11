import Base
import bend-kit-int@0.2.0.0/int.bend as I
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def assoc.mod(+x: Nat,+y: Nat,+z: Nat,+p: Nat) ->
  {Nat.mod(Nat.add(Nat.mod(Nat.add(x,y),p),z),p) == Nat.mod(Nat.add(x,Nat.mod(Nat.add(y,z),p)),p) : Nat}:
  +l = Nat.mod(Nat.add(Nat.mod(Nat.add(x,y),p),z),p)
  +r = Nat.mod(Nat.add(x,Nat.mod(Nat.add(y,z),p)),p)
  +ll = Nat.mod(Nat.add(Nat.add(x,y),z),p)
  +rr = Nat.mod(Nat.add(x,Nat.add(y,z)),p)
  Equal.trans(Nat,l,ll,r,L.mod_add_left(Nat.add(x,y),z,p),
    Equal.trans(Nat,ll,rr,r,Equal.cong(Nat,Nat,n => Nat.mod(n,p),Nat.add(Nat.add(x,y),z),Nat.add(x,Nat.add(y,z)),N.add_assoc(x,y,z)),
      Equal.sym(Nat,r,rr,L.mod_add_right(x,Nat.add(y,z),p))))

def assoc.word(+n: Nat,+a: Word(n),+b: Word(n),+c: Word(n)) ->
  {Word.add(n,Word.add(n,a,b),c) == Word.add(n,a,Word.add(n,b,c)) : Word(n)}:
  +ab = Word.add(n,a,b)
  +bc = Word.add(n,b,c)
  +l = Word.add(n,ab,c)
  +r = Word.add(n,a,bc)
  +p = L.pow2(n)
  +x = Word.to_nat(n,a)
  +y = Word.to_nat(n,b)
  +z = Word.to_nat(n,c)
  +f = Nat.mod(Nat.add(Nat.mod(Nat.add(x,y),p),z),p)
  +g = Nat.mod(Nat.add(x,Nat.mod(Nat.add(y,z),p)),p)
  +el = Equal.trans(Nat,Word.to_nat(n,l),Nat.mod(Nat.add(Word.to_nat(n,ab),z),p),f,L.word_add_mod(n,ab,c),
    Equal.cong(Nat,Nat,j => Nat.mod(Nat.add(j,z),p),Word.to_nat(n,ab),Nat.mod(Nat.add(x,y),p),L.word_add_mod(n,a,b)))
  +er = Equal.trans(Nat,Word.to_nat(n,r),Nat.mod(Nat.add(x,Word.to_nat(n,bc)),p),g,L.word_add_mod(n,a,bc),
    Equal.cong(Nat,Nat,j => Nat.mod(Nat.add(x,j),p),Word.to_nat(n,bc),Nat.mod(Nat.add(y,z),p),L.word_add_mod(n,b,c)))
  L.word_to_nat_inj(n,l,r,Equal.trans(Nat,Word.to_nat(n,l),f,Word.to_nat(n,r),el,
    Equal.trans(Nat,f,g,Word.to_nat(n,r),assoc.mod(x,y,z,p),Equal.sym(Nat,Word.to_nat(n,r),g,er))))

def comm.word(+n: Nat,+a: Word(n),+b: Word(n)) -> {Word.add(n,a,b) == Word.add(n,b,a) : Word(n)}:
  +l = Word.add(n,a,b)
  +r = Word.add(n,b,a)
  +p = L.pow2(n)
  +x = Word.to_nat(n,a)
  +y = Word.to_nat(n,b)
  L.word_to_nat_inj(n,l,r,Equal.trans(Nat,Word.to_nat(n,l),Nat.mod(Nat.add(x,y),p),Word.to_nat(n,r),L.word_add_mod(n,a,b),
    Equal.trans(Nat,Nat.mod(Nat.add(x,y),p),Nat.mod(Nat.add(y,x),p),Word.to_nat(n,r),
      Equal.cong(Nat,Nat,v => Nat.mod(v,p),Nat.add(x,y),Nat.add(y,x),N.add_comm(x,y)),
      Equal.sym(Nat,Word.to_nat(n,r),Nat.mod(Nat.add(y,x),p),L.word_add_mod(n,b,a)))))

def assoc(+a: I.I64,+b: I.I64,+c: I.I64) -> {I.I64.add(I.I64.add(a,b),c) == I.I64.add(a,I.I64.add(b,c)) : I.I64}:
  match a b c:
    case I.I64{+x} I.I64{+y} I.I64{+z}:
      Equal.cong(Word(64n),I.I64,v => I.I64{v},Word.add(64n,Word.add(64n,x,y),z),Word.add(64n,x,Word.add(64n,y,z)),assoc.word(64n,x,y,z))

def comm(+a: I.I64,+b: I.I64) -> {I.I64.add(a,b) == I.I64.add(b,a) : I.I64}:
  match a b:
    case I.I64{+x} I.I64{+y}:
      Equal.cong(Word(64n),I.I64,v => I.I64{v},Word.add(64n,x,y),Word.add(64n,y,x),comm.word(64n,x,y))
