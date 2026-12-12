import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-sub-proof.bend as Sub
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def ScaledOut(+base: Nat,+a: List<&2,U32>,+m: U32,+c: U32,+r: List<&2,U32>) -> Type:
  {Big.value(base,r) == Nat.add(Nat.mul(Big.value(base,a),U32.to_nat(m)),U32.to_nat(c)) : Nat} & Canon.canonical(r,base)

def Scaled(+base: Nat,+a: List<&2,U32>,+m: U32,+c: U32) -> Type:
  ScaledOut(base,a,m,c,F.Big.mul1(a,m,c))

def small_product(+x: Nat,+m: Nat,+c: Nat,xp: N.lt(0n,x),mp: N.lt(0n,m)) -> N.lt(0n,Nat.add(Nat.mul(x,m),c)):
  +p = Nat.mul(x,m)
  +le : N.le(x,p) = (%N.mul_one(x) : N.le(_,p); N.mul_le_mul_left(1n,m,x,N.succ_le_of_lt(0n,m,mp)))
  N.lt_of_lt_of_le(0n,x,Nat.add(p,c),xp,N.le_trans(x,p,Nat.add(p,c),le,N.le_add_right(p,c)))

def empty(+base: Nat,+m: U32,+c: U32,cd: N.lt(U32.to_nat(c),base)) -> Scaled(base,Nil{},m,c):
  +v = U32.to_nat(c)
  +p = F.Big.lone(U32.is_zero(c),c)
  ((%Equal.sym(Nat,Nat.mul(0n,U32.to_nat(m)),0n,N.zero_mul(U32.to_nat(m))) :
      {Big.value(base,p) == Nat.add(_,v) : Nat}; Big.lone(U32.is_zero(c),base,c,{==})),
    Canon.lone_canonical(U32.is_zero(c),base,c,{==},cd))

def scaled_cons(+base: Nat,+x: U32,+xs: List<&2,U32>,+m: U32,+c: U32,+w: U32,
    word: {w == U32.add(U32.mul(x,m),c) : U32},+pos: N.lt(0n,Big.value(base,Con{x,xs})),mp: N.lt(0n,U32.to_nat(m)),
    fit: N.lt(U32.to_nat(U32.and(w,65535)),base),
    low: {Nat.add(Nat.mul(U32.to_nat(U32.shrn(w,16n)),base),U32.to_nat(U32.and(w,65535))) ==
      Nat.add(Nat.mul(U32.to_nat(x),U32.to_nat(m)),U32.to_nat(c)) : Nat},
    next: Scaled(base,xs,m,U32.shrn(w,16n))) -> Scaled(base,Con{x,xs},m,c):
  (+eq,tail) = next
  +p = U32.and(w,65535)
  +k = U32.shrn(w,16n)
  +result = F.Big.mul1(xs,m,k)
  +t = Big.value(base,xs)
  +factor = U32.to_nat(m)
  +carry = U32.to_nat(c)
  +u = Big.value(base,Con{x,xs})
  +v = Big.value(base,Con{p,result})
  +raw = Nat.add(Nat.mul(u,factor),carry)
  +exact : {v == raw : Nat} =
    (%Equal.sym(Nat,Big.value(base,result),Nat.add(Nat.mul(t,factor),U32.to_nat(k)),eq) : {Nat.add(Nat.mul(_,base),U32.to_nat(p)) == raw : Nat};
     Big.fold_product(t,base,factor,U32.to_nat(k),U32.to_nat(p),U32.to_nat(x),carry,low))
  +alive : N.lt(0n,v) = (%Equal.sym(Nat,v,raw,exact) : N.lt(0n,_); small_product(u,factor,carry,pos,mp))
  %word : ScaledOut(base,Con{x,xs},m,c,Con{U32.and(_,65535),F.Big.mul1(xs,m,U32.shrn(_,16n))})
  (exact,(fit,alive,tail))

def mul1(a: List<&2,U32>,+m: U32,+c: U32,+base: Nat,+cap: Nat,+radix: {L.pow2(16n) == base : Nat},
    +word: {L.pow2(32n) == cap : Nat},+square: {cap == Nat.mul(base,base) : Nat},
    +mp: N.lt(0n,U32.to_nat(m)),+md: N.le(U32.to_nat(m),base),+cd: N.lt(U32.to_nat(c),base),
    valid: Canon.canonical(a,base)) -> Scaled(base,a,m,c):
  match a:
    case Nil{}: empty(base,m,c,cd)
    case Con{+x,+xs}:
      (xd,pos,tail) = valid
      +t = U32.add(U32.mul(x,m),c)
      +q = U32.to_nat(U32.shrn(t,16n))
      +r = U32.to_nat(U32.and(t,65535))
      +p = Nat.add(Nat.mul(q,base),r)
      +by = Nat.add(Nat.mul(U32.to_nat(x),U32.to_nat(m)),U32.to_nat(c))
      +sum_bound : N.lt(by,cap) = (%Equal.sym(Nat,cap,Nat.mul(base,base),square) : N.lt(by,_);
        Big.mul_add_bound(U32.to_nat(x),U32.to_nat(m),U32.to_nat(c),base,xd,md,cd))
      +split : {p == U32.to_nat(t) : Nat} = (%radix : {Nat.add(Nat.mul(q,_),r) == U32.to_nat(t) : Nat}; Big.split16(t))
      +now = Equal.trans(Nat,p,U32.to_nat(t),by,split,Big.mul_add_at(x,m,c,cap,word,sum_bound))
      +carry = Big.carry_bound(t,base,cap,q,r,split,word,square)
      scaled_cons(base,x,xs,m,c,t,{==},pos,mp,
        (%radix : N.lt(r,_); Big.low_bound(t,16,16n,65535,{==},{==})),now,
        mul1(xs,m,U32.shrn(t,16n),base,cap,radix,word,square,mp,md,carry,tail))

def by_two(+n: Nat) -> {Nat.mul(n,2n) == Nat.double(n) : Nat}:
  Equal.trans(Nat,Nat.mul(n,2n),Nat.mul(2n,n),Nat.double(n),N.mul_comm(n,2n),
    Equal.trans(Nat,Nat.mul(2n,n),Nat.add(Nat.mul(1n,n),n),Nat.double(n),N.succ_mul(1n,n),
      (%Equal.sym(Nat,Nat.mul(1n,n),n,N.one_mul(n)) : {Nat.add(_,n) == Nat.double(n) : Nat}; N.double_eq_add_sym(n))))

def doubled_out(+a: List<&2,U32>,+base: Nat,out: Scaled(base,a,2,0)) ->
    {Big.value(base,F.Big.mul1(a,2,0)) == Nat.double(Big.value(base,a)) : Nat} & Canon.canonical(F.Big.mul1(a,2,0),base):
  (e,canonical) = out
  +v = Big.value(base,a)
  +p = Nat.mul(v,2n)
  (Equal.trans(Nat,Big.value(base,F.Big.mul1(a,2,0)),Nat.add(p,0n),Nat.double(v),e,
    Equal.trans(Nat,Nat.add(p,0n),p,Nat.double(v),N.add_zero(p),by_two(v))),canonical)

def doubled(+a: List<&2,U32>,+base: Nat,+cap: Nat,radix: Sub.Radix<base,cap>,valid: Canon.canonical(a,base)) ->
    {Big.value(base,F.Big.mul1(a,2,0)) == Nat.double(Big.value(base,a)) : Nat} & Canon.canonical(F.Big.mul1(a,2,0),base):
  Sub.Radix{+width,concrete,+word,fit,pos} = radix
  +two : N.le(U32.to_nat(2),base) =
    (%width : N.le(2n,_);
     N.le_of_lt(2n,L.pow2(16n),Field.pow2_lt(1n,16n,{==})))
  +square : {cap == Nat.mul(base,base) : Nat} =
    (%width : {cap == Nat.mul(_,_) : Nat};
     Equal.trans(Nat,cap,L.pow2(32n),Nat.mul(L.pow2(16n),L.pow2(16n)),
       Equal.sym(Nat,L.pow2(32n),cap,word),Big.radix_square(16n,32n,{==})))
  doubled_out(a,base,mul1(a,2,0,base,cap,width,word,square,{==},two,pos,valid))

def product_canonical(+base: Nat,+a: List<&2,U32>,+m: U32,+c: U32,scaled: Scaled(base,a,m,c)) ->
    Canon.canonical(F.Big.mul1(a,m,c),base):
  (exact,canonical) = scaled
  canonical

def times(f: Nat,+m: U32,+a: List<&2,U32>,+base: Nat,+cap: Nat,+radix: {L.pow2(16n) == base : Nat},
    +word: {L.pow2(32n) == cap : Nat},+square: {cap == Nat.mul(base,base) : Nat},
    +mp: N.lt(0n,U32.to_nat(m)),+md: N.le(U32.to_nat(m),base),+pos: N.lt(U32.to_nat(0),base),
    valid: Canon.canonical(a,base)) -> Canon.canonical(F.Big.times(f,m,a),base):
  match f:
    case 0n: valid
    case 1n+p:
      times(p,m,F.Big.mul1(a,m,0),base,cap,radix,word,square,mp,md,pos,
        product_canonical(base,a,m,0,mul1(a,m,0,base,cap,radix,word,square,mp,md,pos,valid)))

def prepend_zero(+a: List<&2,U32>,+base: Nat,+bp: N.lt(0n,base),
    p: N.lt(0n,Big.value(base,a)),c: Canon.canonical(a,base)) -> N.lt(0n,Big.value(base,Con{0,a})) & Canon.canonical(Con{0,a},base):
  +pos : N.lt(0n,Big.value(base,Con{0,a})) = small_product(Big.value(base,a),base,0n,p,bp)
  (pos,(bp,pos,c))

def pad_step(+f: Nat,+a: List<&2,U32>,+base: Nat,bp: N.lt(0n,base),
    shifted: N.lt(0n,Big.value(base,F.Big.zeros(f,a))) & Canon.canonical(F.Big.zeros(f,a),base)) ->
    N.lt(0n,Big.value(base,F.Big.zeros(1n+f,a))) & Canon.canonical(F.Big.zeros(1n+f,a),base):
  (pos,canonical) = shifted
  prepend_zero(F.Big.zeros(f,a),base,bp,pos,canonical)

def pad(f: Nat,+a: List<&2,U32>,+base: Nat,+bp: N.lt(0n,base),pos: N.lt(0n,Big.value(base,a)),c: Canon.canonical(a,base)) ->
    N.lt(0n,Big.value(base,F.Big.zeros(f,a))) & Canon.canonical(F.Big.zeros(f,a),base):
  match f:
    case 0n: (pos,c)
    case 1n+ +p: pad_step(p,a,base,bp,pad(p,a,base,bp,pos,c))

def shifted_canonical(+a: List<&2,U32>,+m: U32,+f: Nat,+base: Nat,bp: N.lt(0n,base),
    ap: N.lt(0n,Big.value(base,a)),mp: N.lt(0n,U32.to_nat(m)),scaled: Scaled(base,a,m,0)) ->
    Canon.canonical(F.Big.zeros(f,F.Big.mul1(a,m,0)),base):
  (exact,canonical) = scaled
  +r = F.Big.mul1(a,m,0)
  +p : N.lt(0n,Big.value(base,r)) =
    (%Equal.sym(Nat,Big.value(base,r),Nat.add(Nat.mul(Big.value(base,a),U32.to_nat(m)),0n),exact) : N.lt(0n,_);
     small_product(Big.value(base,a),U32.to_nat(m),0n,ap,mp))
  Pair.snd(N.lt(0n,Big.value(base,F.Big.zeros(f,r))),Canon.canonical(F.Big.zeros(f,r),base),pad(f,r,base,bp,p,canonical))

def shl(+a: List<&2,U32>,+k: U32,+base: Nat,+cap: Nat,+radix: {L.pow2(16n) == base : Nat},
    word: {L.pow2(32n) == cap : Nat},square: {cap == Nat.mul(base,base) : Nat},+bp: N.lt(0n,base),valid: Canon.canonical(a,base)) ->
    Canon.canonical(F.Big.shl(a,k),base):
  match a:
    case Nil{}: Unit{}
    case Con{+x,+xs}:
      (digit,+pos,tail) = valid
      +s : List<&2,U32> = Con{x,xs}
      +q = U32.to_nat(U32.shrn(k,4n))
      +r = U32.to_nat(U32.and(k,15))
      +m = U32.shln(1,r)
      +small = Big.low_bound(k,4,4n,15,{==},{==})
      +exact = Field.shln_one_nat(r,N.lt_trans(r,16n,32n,small,{==}))
      +mp : N.lt(0n,U32.to_nat(m)) =
        (%Equal.sym(Nat,U32.to_nat(m),L.pow2(r),exact) : N.lt(0n,_); Field.pow2_pos(r))
      +md : N.le(U32.to_nat(m),base) =
        (%Equal.sym(Nat,U32.to_nat(m),L.pow2(r),exact) : N.le(_,base);
         %radix : N.le(L.pow2(r),_); N.le_of_lt(L.pow2(r),L.pow2(16n),Field.pow2_lt(r,16n,small)))
      shifted_canonical(s,m,q,base,bp,pos,mp,mul1(s,m,0,base,cap,radix,word,square,mp,md,bp,(digit,pos,tail)))
