import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def mod_mul_right(+a: Nat,+b: Nat,+p: Nat) ->
  {Nat.mod(Nat.mul(a,Nat.mod(b,p)),p) == Nat.mod(Nat.mul(a,b),p) : Nat}:
  L.mod_add_product(0n,a,b,p)

def mod_mul_left(+a: Nat,+b: Nat,+p: Nat) ->
  {Nat.mod(Nat.mul(Nat.mod(a,p),b),p) == Nat.mod(Nat.mul(a,b),p) : Nat}:
  %N.mul_comm(b,Nat.mod(a,p)) : {Nat.mod(_,p) == Nat.mod(Nat.mul(a,b),p) : Nat}
  %N.mul_comm(b,a) : {Nat.mod(Nat.mul(b,Nat.mod(a,p)),p) == Nat.mod(_,p) : Nat}
  mod_mul_right(b,a,p)

def left_product(+n: Nat,+a: Word(n),+b: Word(n),+c: Word(n)) ->
  {Word.to_nat(n,Word.mul(n,Word.mul(n,a,b),c)) == Nat.mod(Nat.mul(Nat.mul(Word.to_nat(n,a),Word.to_nat(n,b)),Word.to_nat(n,c)),L.pow2(n)) : Nat}:
  +ab = Word.mul(n,a,b)
  +p = L.pow2(n)
  +x = Nat.mul(Word.to_nat(n,a),Word.to_nat(n,b))
  +z = Word.to_nat(n,c)
  +o = Word.to_nat(n,Word.mul(n,ab,c))
  Equal.trans(Nat,o,Nat.mod(Nat.mul(Word.to_nat(n,ab),z),p),Nat.mod(Nat.mul(x,z),p),L.word_mul_mod(n,ab,c),
    (%Equal.sym(Nat,Word.to_nat(n,ab),Nat.mod(x,p),L.word_mul_mod(n,a,b)) : {Nat.mod(Nat.mul(_,z),p) == Nat.mod(Nat.mul(x,z),p) : Nat}; mod_mul_left(x,z,p)))

def right_product(+n: Nat,+a: Word(n),+b: Word(n),+c: Word(n)) ->
  {Word.to_nat(n,Word.mul(n,a,Word.mul(n,b,c))) == Nat.mod(Nat.mul(Word.to_nat(n,a),Nat.mul(Word.to_nat(n,b),Word.to_nat(n,c))),L.pow2(n)) : Nat}:
  +bc = Word.mul(n,b,c)
  +p = L.pow2(n)
  +yz = Nat.mul(Word.to_nat(n,b),Word.to_nat(n,c))
  +x = Word.to_nat(n,a)
  +o = Word.to_nat(n,Word.mul(n,a,bc))
  Equal.trans(Nat,o,Nat.mod(Nat.mul(x,Word.to_nat(n,bc)),p),Nat.mod(Nat.mul(x,yz),p),L.word_mul_mod(n,a,bc),
    (%Equal.sym(Nat,Word.to_nat(n,bc),Nat.mod(yz,p),L.word_mul_mod(n,b,c)) : {Nat.mod(Nat.mul(x,_),p) == Nat.mod(Nat.mul(x,yz),p) : Nat}; mod_mul_right(x,yz,p)))

def assoc(+n: Nat,+a: Word(n),+b: Word(n),+c: Word(n)) -> {Word.mul(n,Word.mul(n,a,b),c) == Word.mul(n,a,Word.mul(n,b,c)) : Word(n)}:
  +l = Word.mul(n,Word.mul(n,a,b),c)
  +r = Word.mul(n,a,Word.mul(n,b,c))
  +x = Word.to_nat(n,a)
  +y = Word.to_nat(n,b)
  +z = Word.to_nat(n,c)
  +p = L.pow2(n)
  +lm = Nat.mod(Nat.mul(Nat.mul(x,y),z),p)
  +rm = Nat.mod(Nat.mul(x,Nat.mul(y,z)),p)
  L.word_to_nat_inj(n,l,r,Equal.trans(Nat,Word.to_nat(n,l),lm,Word.to_nat(n,r),left_product(n,a,b,c),
    Equal.trans(Nat,lm,rm,Word.to_nat(n,r),Equal.cong(Nat,Nat,v => Nat.mod(v,p),Nat.mul(Nat.mul(x,y),z),Nat.mul(x,Nat.mul(y,z)),N.mul_assoc(x,y,z)),
      Equal.sym(Nat,Word.to_nat(n,r),rm,right_product(n,a,b,c)))))

def product_sum(+n: Nat,+a: Word(n),+b: Word(n),+c: Word(n)) ->
  {Word.to_nat(n,Word.mul(n,Word.add(n,a,b),c)) == Nat.mod(Nat.mul(Nat.add(Word.to_nat(n,a),Word.to_nat(n,b)),Word.to_nat(n,c)),L.pow2(n)) : Nat}:
  +ab = Word.add(n,a,b)
  +p = L.pow2(n)
  +xy = Nat.add(Word.to_nat(n,a),Word.to_nat(n,b))
  +z = Word.to_nat(n,c)
  Equal.trans(Nat,Word.to_nat(n,Word.mul(n,ab,c)),Nat.mod(Nat.mul(Word.to_nat(n,ab),z),p),Nat.mod(Nat.mul(xy,z),p),L.word_mul_mod(n,ab,c),
    (%Equal.sym(Nat,Word.to_nat(n,ab),Nat.mod(xy,p),L.word_add_mod(n,a,b)) : {Nat.mod(Nat.mul(_,z),p) == Nat.mod(Nat.mul(xy,z),p) : Nat}; mod_mul_left(xy,z,p)))

def sum_products(+n: Nat,+a: Word(n),+b: Word(n),+c: Word(n)) ->
  {Word.to_nat(n,Word.add(n,Word.mul(n,a,c),Word.mul(n,b,c))) == Nat.mod(Nat.add(Nat.mul(Word.to_nat(n,a),Word.to_nat(n,c)),Nat.mul(Word.to_nat(n,b),Word.to_nat(n,c))),L.pow2(n)) : Nat}:
  +u = Word.mul(n,a,c)
  +v = Word.mul(n,b,c)
  +p = L.pow2(n)
  +xz = Nat.mul(Word.to_nat(n,a),Word.to_nat(n,c))
  +yz = Nat.mul(Word.to_nat(n,b),Word.to_nat(n,c))
  +out = Nat.mod(Nat.add(xz,yz),p)
  Equal.trans(Nat,Word.to_nat(n,Word.add(n,u,v)),Nat.mod(Nat.add(Word.to_nat(n,u),Word.to_nat(n,v)),p),out,L.word_add_mod(n,u,v),
    (%Equal.sym(Nat,Word.to_nat(n,u),Nat.mod(xz,p),L.word_mul_mod(n,a,c)) : {Nat.mod(Nat.add(_,Word.to_nat(n,v)),p) == out : Nat};
     %Equal.sym(Nat,Word.to_nat(n,v),Nat.mod(yz,p),L.word_mul_mod(n,b,c)) : {Nat.mod(Nat.add(Nat.mod(xz,p),_),p) == out : Nat};
     Equal.trans(Nat,Nat.mod(Nat.add(Nat.mod(xz,p),Nat.mod(yz,p)),p),Nat.mod(Nat.add(xz,Nat.mod(yz,p)),p),out,
       L.mod_add_left(xz,Nat.mod(yz,p),p),L.mod_add_right(xz,yz,p))))

def distrib(+n: Nat,+a: Word(n),+b: Word(n),+c: Word(n)) -> {Word.mul(n,Word.add(n,a,b),c) == Word.add(n,Word.mul(n,a,c),Word.mul(n,b,c)) : Word(n)}:
  +l = Word.mul(n,Word.add(n,a,b),c)
  +r = Word.add(n,Word.mul(n,a,c),Word.mul(n,b,c))
  +x = Word.to_nat(n,a)
  +y = Word.to_nat(n,b)
  +z = Word.to_nat(n,c)
  +p = L.pow2(n)
  +lm = Nat.mod(Nat.mul(Nat.add(x,y),z),p)
  +rm = Nat.mod(Nat.add(Nat.mul(x,z),Nat.mul(y,z)),p)
  L.word_to_nat_inj(n,l,r,Equal.trans(Nat,Word.to_nat(n,l),lm,Word.to_nat(n,r),product_sum(n,a,b,c),
    Equal.trans(Nat,lm,rm,Word.to_nat(n,r),Equal.cong(Nat,Nat,v => Nat.mod(v,p),Nat.mul(Nat.add(x,y),z),Nat.add(Nat.mul(x,z),Nat.mul(y,z)),N.add_mul(x,y,z)),
      Equal.sym(Nat,Word.to_nat(n,r),rm,sum_products(n,a,b,c)))))

def assoc32(+a: U32,+b: U32,+c: U32) -> {U32.mul(U32.mul(a,b),c) == U32.mul(a,U32.mul(b,c)) : U32}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(32n),U32,v => U32{v},Word.mul(32n,Word.mul(32n,x,y),z),Word.mul(32n,x,Word.mul(32n,y,z)),assoc(32n,x,y,z))

def distrib32(+a: U32,+b: U32,+c: U32) -> {U32.mul(U32.add(a,b),c) == U32.add(U32.mul(a,c),U32.mul(b,c)) : U32}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(32n),U32,v => U32{v},Word.mul(32n,Word.add(32n,x,y),z),Word.add(32n,Word.mul(32n,x,z),Word.mul(32n,y,z)),distrib(32n,x,y,z))
