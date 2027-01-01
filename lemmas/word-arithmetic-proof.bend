import Base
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

def restore.plus(n: Nat,+a: Word(n),+b: Word(n),c: Bool) ->
  {Word.adc(n,Word.adc(n,a,b,True{},c),b,False{},Bool.not(c)) == a : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}: {==}
    case 1n+ +p:
      match a b c:
        case WCon{False{},+x} WCon{False{},+y} False{}:
          Equal.cong(Word(p),Word(1n+p),v => WCon{False{},v},Word.adc(p,Word.adc(p,x,y,True{},False{}),y,False{},True{}),x,restore.plus(p,x,y,False{}))
        case WCon{False{},+x} WCon{False{},+y} True{}:
          Equal.cong(Word(p),Word(1n+p),v => WCon{False{},v},Word.adc(p,Word.adc(p,x,y,True{},True{}),y,False{},False{}),x,restore.plus(p,x,y,True{}))
        case WCon{False{},+x} WCon{True{},+y} False{}:
          Equal.cong(Word(p),Word(1n+p),v => WCon{False{},v},Word.adc(p,Word.adc(p,x,y,True{},False{}),y,False{},True{}),x,restore.plus(p,x,y,False{}))
        case WCon{False{},+x} WCon{True{},+y} True{}:
          Equal.cong(Word(p),Word(1n+p),v => WCon{False{},v},Word.adc(p,Word.adc(p,x,y,True{},False{}),y,False{},True{}),x,restore.plus(p,x,y,False{}))
        case WCon{True{},+x} WCon{False{},+y} False{}:
          Equal.cong(Word(p),Word(1n+p),v => WCon{True{},v},Word.adc(p,Word.adc(p,x,y,True{},True{}),y,False{},False{}),x,restore.plus(p,x,y,True{}))
        case WCon{True{},+x} WCon{False{},+y} True{}:
          Equal.cong(Word(p),Word(1n+p),v => WCon{True{},v},Word.adc(p,Word.adc(p,x,y,True{},True{}),y,False{},False{}),x,restore.plus(p,x,y,True{}))
        case WCon{True{},+x} WCon{True{},+y} False{}:
          Equal.cong(Word(p),Word(1n+p),v => WCon{True{},v},Word.adc(p,Word.adc(p,x,y,True{},False{}),y,False{},True{}),x,restore.plus(p,x,y,False{}))
        case WCon{True{},+x} WCon{True{},+y} True{}:
          Equal.cong(Word(p),Word(1n+p),v => WCon{True{},v},Word.adc(p,Word.adc(p,x,y,True{},True{}),y,False{},False{}),x,restore.plus(p,x,y,True{}))

def restore.minus.step(+n: Nat,+a: Word(n),+b: Word(n),+d: Bool,+c: Bool,
  e: {Word.adc(n,Word.adc(n,a,b,False{},c),b,True{},Bool.not(c)) == a : Word(n)}) ->
  {WCon{d,Word.adc(n,Word.adc(n,a,b,False{},c),b,True{},Bool.not(c))} == WCon{d,a} : Word(1n+n)}:
  Equal.cong(Word(n),Word(1n+n),v => WCon{d,v},Word.adc(n,Word.adc(n,a,b,False{},c),b,True{},Bool.not(c)),a,e)

def restore.minus(n: Nat,+a: Word(n),+b: Word(n),c: Bool) ->
  {Word.adc(n,Word.adc(n,a,b,False{},c),b,True{},Bool.not(c)) == a : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}: {==}
    case 1n+ +p:
      match a b c:
        case WCon{False{},+a1} WCon{False{},+b1} False{}:
          restore.minus.step(p,a1,b1,False{},False{},restore.minus(p,a1,b1,False{}))
        case WCon{False{},+a1} WCon{False{},+b1} True{}:
          restore.minus.step(p,a1,b1,False{},False{},restore.minus(p,a1,b1,False{}))
        case WCon{False{},+a1} WCon{True{},+b1} False{}:
          restore.minus.step(p,a1,b1,False{},False{},restore.minus(p,a1,b1,False{}))
        case WCon{False{},+a1} WCon{True{},+b1} True{}:
          restore.minus.step(p,a1,b1,False{},True{},restore.minus(p,a1,b1,True{}))
        case WCon{True{},+a1} WCon{False{},+b1} False{}:
          restore.minus.step(p,a1,b1,True{},False{},restore.minus(p,a1,b1,False{}))
        case WCon{True{},+a1} WCon{False{},+b1} True{}:
          restore.minus.step(p,a1,b1,True{},True{},restore.minus(p,a1,b1,True{}))
        case WCon{True{},+a1} WCon{True{},+b1} False{}:
          restore.minus.step(p,a1,b1,True{},True{},restore.minus(p,a1,b1,True{}))
        case WCon{True{},+a1} WCon{True{},+b1} True{}:
          restore.minus.step(p,a1,b1,True{},True{},restore.minus(p,a1,b1,True{}))

def u32_assoc(+a: U32,+b: U32,+c: U32) -> {U32.add(U32.add(a,b),c) == U32.add(a,U32.add(b,c)) : U32}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(32n),U32,v => U32{v},Word.add(32n,Word.add(32n,x,y),z),Word.add(32n,x,Word.add(32n,y,z)),assoc.word(32n,x,y,z))

def u32_add_sub(+a: U32,+b: U32) -> {U32.sub(U32.add(a,b),b) == a : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n),U32,v => U32{v},Word.sub(32n,Word.add(32n,x,y),y),x,restore.minus(32n,x,y,False{}))

def u32_sub_add(+a: U32,+b: U32) -> {U32.add(U32.sub(a,b),b) == a : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n),U32,v => U32{v},Word.add(32n,Word.sub(32n,x,y),y),x,restore.plus(32n,x,y,True{}))
