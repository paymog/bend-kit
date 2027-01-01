import Base
import ./f64.bend as F
import ../bits/bits.bend as Bits
import ../bits/field-proof.bend as Field
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def value(+base: Nat, limbs: List<&2,U32>) -> Nat:
  match limbs:
    case Nil{}: 0n
    case Con{x,t}: Nat.add(Nat.mul(value(base,t),base),U32.to_nat(x))

def limb(+base: Nat,+x: U32) -> {value(base,Con{x,Nil{}}) == U32.to_nat(x) : Nat}:
  {==}

def lone(b: Bool,+base: Nat,+x: U32,z: {U32.is_zero(x) == b : Bool}) ->
    {value(base,F.Big.lone(b,x)) == U32.to_nat(x) : Nat}:
  match b:
    case False{}: limb(base,x)
    case True{}:
      %Equal.sym(U32,x,0,Packed.u32_eq_true(x,0,z)) : {0n == U32.to_nat(_) : Nat}
      {==}

def cons(r: List<&2,U32>,+base: Nat,+x: U32) ->
    {value(base,F.Big.cons(x,r)) == Nat.add(Nat.mul(value(base,r),base),U32.to_nat(x)) : Nat}:
  match r:
    case Nil{}: lone(U32.is_zero(x),base,x,{==})
    case Con{a,t}: {==}

def norm(limbs: List<&2,U32>,+base: Nat) -> {value(base,F.Big.norm(limbs)) == value(base,limbs) : Nat}:
  match limbs:
    case Nil{}: {==}
    case Con{+x,+t}:
      +r = F.Big.norm(t)
      +u = U32.to_nat(x)
      %Equal.sym(Nat,value(base,F.Big.cons(x,r)),Nat.add(Nat.mul(value(base,r),base),u),cons(r,base,x)) :
        {_ == Nat.add(Nat.mul(value(base,t),base),u) : Nat}
      Equal.cong(Nat,Nat,y => Nat.add(Nat.mul(y,base),u),value(base,r),value(base,t),norm(t,base))

def word_split(+x: U32,+n: U32) ->
    {Nat.add(Nat.mul(U32.to_nat(U32.shrn(x,U32.to_nat(n))),L.pow2(U32.to_nat(n))),U32.to_nat(U32.and(x,Bits.mask(n)))) == U32.to_nat(x) : Nat}:
  U32{+w} = x
  +v : U32 = U32{w}
  +k = U32.to_nat(n)
  +hi = Field.high(32n,k,w)
  +lo = Field.low(32n,k,w)
  %Equal.sym(U32,U32.and(v,Bits.mask(n)),U32{lo},Field.and_mask_word(v,n)) :
    {Nat.add(Nat.mul(U32.to_nat(U32.shrn(v,k)),L.pow2(k)),U32.to_nat(_)) == U32.to_nat(v) : Nat}
  %Equal.sym(Nat,U32.to_nat(U32.shrn(v,k)),hi,Field.shrn_high(k,v)) :
    {Nat.add(Nat.mul(_,L.pow2(k)),U32.to_nat(U32{lo})) == U32.to_nat(v) : Nat}
  Field.low_high(32n,k,w)

def mask_split(+x: U32,+n: U32,+k: Nat,+lim: U32,width: {U32.to_nat(n) == k : Nat},mask: {Bits.mask(n) == lim : U32}) ->
    {Nat.add(Nat.mul(U32.to_nat(U32.shrn(x,k)),L.pow2(k)),U32.to_nat(U32.and(x,lim))) == U32.to_nat(x) : Nat}:
  %width : {Nat.add(Nat.mul(U32.to_nat(U32.shrn(x,_)),L.pow2(_)),U32.to_nat(U32.and(x,lim))) == U32.to_nat(x) : Nat}
  %mask : {Nat.add(Nat.mul(U32.to_nat(U32.shrn(x,U32.to_nat(n))),L.pow2(U32.to_nat(n))),U32.to_nat(U32.and(x,_))) == U32.to_nat(x) : Nat}
  word_split(x,n)

def split16(+x: U32) ->
    {Nat.add(Nat.mul(U32.to_nat(U32.shrn(x,16n)),L.pow2(16n)),U32.to_nat(U32.and(x,65535))) == U32.to_nat(x) : Nat}:
  mask_split(x,16,16n,65535,{==},{==})

def mul_add_bound(+x: Nat,+m: Nat,+c: Nat,+base: Nat,xd: N.lt(x,base),md: N.le(m,base),cd: N.lt(c,base)) ->
    N.lt(Nat.add(Nat.mul(x,m),c),Nat.mul(base,base)):
  +p = Nat.mul(x,m)
  +q = Nat.mul(x,base)
  +next = Nat.mul(1n+x,base)
  +lt : N.lt(Nat.add(q,c),next) =
    (%Equal.sym(Nat,next,Nat.add(q,base),N.succ_mul(x,base)) : N.lt(Nat.add(q,c),_); N.add_lt_add_left(c,base,q,cd))
  +le = N.add_le_add_right(p,q,c,N.mul_le_mul_left(m,base,x,md))
  N.lt_of_lt_of_le(Nat.add(p,c),next,Nat.mul(base,base),
    N.lt_of_le_of_lt(Nat.add(p,c),Nat.add(q,c),next,le,lt),N.mul_le_mul_right(1n+x,base,base,N.succ_le_of_lt(x,base,xd)))

def below_word(+n: Nat,+cap: Nat,eq: {L.pow2(32n) == cap : Nat},bound: N.lt(n,cap)) ->
    N.lt(n,L.pow2(32n)):
  %Equal.sym(Nat,L.pow2(32n),cap,eq) : N.lt(n,_)
  bound

def mul_add_at(+x: U32,+m: U32,+c: U32,+cap: Nat,+cap_eq: {L.pow2(32n) == cap : Nat},
    +bound: N.lt(Nat.add(Nat.mul(U32.to_nat(x),U32.to_nat(m)),U32.to_nat(c)),cap)) ->
    {U32.to_nat(U32.add(U32.mul(x,m),c)) == Nat.add(Nat.mul(U32.to_nat(x),U32.to_nat(m)),U32.to_nat(c)) : Nat}:
  +p = Nat.mul(U32.to_nat(x),U32.to_nat(m))
  +k = U32.to_nat(c)
  +sum = Nat.add(p,k)
  +product_bound = N.lt_of_le_of_lt(p,sum,cap,N.le_add_right(p,k),bound)
  +eq = L.u32_mul_nat(x,m,below_word(p,cap,cap_eq,product_bound))
  +add_fits : N.lt(Nat.add(U32.to_nat(U32.mul(x,m)),k),cap) =
    (%Equal.sym(Nat,U32.to_nat(U32.mul(x,m)),p,eq) : N.lt(Nat.add(_,k),cap); bound)
  Equal.trans(Nat,U32.to_nat(U32.add(U32.mul(x,m),c)),Nat.add(U32.to_nat(U32.mul(x,m)),k),sum,
    L.u32_add_nat(U32.mul(x,m),c,below_word(Nat.add(U32.to_nat(U32.mul(x,m)),k),cap,cap_eq,add_fits)),
    Equal.cong(Nat,Nat,y => Nat.add(y,k),U32.to_nat(U32.mul(x,m)),p,eq))

def carry_bound(+t: U32,+base: Nat,+cap: Nat,+q: Nat,+r: Nat,e: {Nat.add(Nat.mul(q,base),r) == U32.to_nat(t) : Nat},
    word_cap: {L.pow2(32n) == cap : Nat},product: {cap == Nat.mul(base,base) : Nat}) -> N.lt(q,base):
  +p = Nat.mul(q,base)
  +word = U32.to_nat(t)
  +room : N.lt(word,cap) = (%word_cap : N.lt(word,_); L.u32_to_nat_lt(t))
  +min : N.le(p,word) = (%e : N.le(p,_); N.le_add_right(p,r))
  N.lt_of_mul_lt_mul_right(q,base,base,
    (%product : N.lt(p,_); N.lt_of_le_of_lt(p,word,cap,min,room)))

def product_order(+v: Nat,+base: Nat,+m: Nat) ->
    {Nat.mul(Nat.mul(v,base),m) == Nat.mul(Nat.mul(v,m),base) : Nat}:
  %Equal.sym(Nat,Nat.mul(Nat.mul(v,base),m),Nat.mul(v,Nat.mul(base,m)),N.mul_assoc(v,base,m)) :
    {_ == Nat.mul(Nat.mul(v,m),base) : Nat}
  %Equal.sym(Nat,Nat.mul(base,m),Nat.mul(m,base),N.mul_comm(base,m)) :
    {Nat.mul(v,_) == Nat.mul(Nat.mul(v,m),base) : Nat}
  Equal.sym(Nat,Nat.mul(Nat.mul(v,m),base),Nat.mul(v,Nat.mul(m,base)),N.mul_assoc(v,m,base))

def fold_product(+v: Nat,+base: Nat,+m: Nat,+q: Nat,+r: Nat,+x: Nat,+c: Nat,
    split: {Nat.add(Nat.mul(q,base),r) == Nat.add(Nat.mul(x,m),c) : Nat}) ->
    {Nat.add(Nat.mul(Nat.add(Nat.mul(v,m),q),base),r) == Nat.add(Nat.mul(Nat.add(Nat.mul(v,base),x),m),c) : Nat}:
  +a = Nat.mul(Nat.mul(v,m),base)
  +b = Nat.mul(q,base)
  +d = Nat.mul(x,m)
  +goal = Nat.add(Nat.mul(Nat.add(Nat.mul(v,base),x),m),c)
  %Equal.sym(Nat,Nat.mul(Nat.add(Nat.mul(v,m),q),base),Nat.add(a,b),N.add_mul(Nat.mul(v,m),q,base)) :
    {Nat.add(_,r) == goal : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(a,b),r),Nat.add(a,Nat.add(b,r)),N.add_assoc(a,b,r)) : {_ == goal : Nat}
  %Equal.sym(Nat,Nat.add(b,r),Nat.add(d,c),split) : {Nat.add(a,_) == goal : Nat}
  %N.add_assoc(a,d,c) : {_ == goal : Nat}
  %product_order(v,base,m) : {Nat.add(Nat.add(_,d),c) == goal : Nat}
  %N.add_mul(Nat.mul(v,base),x,m) : {Nat.add(_,c) == goal : Nat}
  {==}

def limbs(xs: List<&2,U32>,+base: Nat) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{x,t}: N.lt(U32.to_nat(x),base) & limbs(t,base)

def low_bound(+x: U32,+n: U32,+k: Nat,+mask: U32,width: {U32.to_nat(n) == k : Nat},bits: {Bits.mask(n) == mask : U32}) ->
    N.lt(U32.to_nat(U32.and(x,mask)),L.pow2(k)):
  U32{+w} = x
  +x : U32 = U32{w}
  %bits : N.lt(U32.to_nat(U32.and(x,_)),L.pow2(k))
  %width : N.lt(U32.to_nat(U32.and(x,Bits.mask(n))),L.pow2(_))
  %Equal.sym(U32,U32.and(U32{w},Bits.mask(n)),U32{Field.low(32n,U32.to_nat(n),w)},Field.and_mask_word(U32{w},n)) :
    N.lt(U32.to_nat(_),L.pow2(U32.to_nat(n)))
  Field.low_lt(32n,U32.to_nat(n),w)

def mul1_empty(z: Bool,+base: Nat,+c: U32,zero: {U32.is_zero(c) == z : Bool},cd: N.lt(U32.to_nat(c),base)) ->
    {value(base,F.Big.lone(z,c)) == U32.to_nat(c) : Nat} & limbs(F.Big.lone(z,c),base):
  match z:
    case True{}: (lone(True{},base,c,zero),Unit{})
    case False{}: (limb(base,c),(cd,Unit{}))

def mul1_join(+xs: List<&2,U32>,+x: U32,+m: U32,+c: U32,+t: U32,+base: Nat,
    split: {Nat.add(Nat.mul(U32.to_nat(U32.shrn(t,16n)),base),U32.to_nat(U32.and(t,65535))) ==
      Nat.add(Nat.mul(U32.to_nat(x),U32.to_nat(m)),U32.to_nat(c)) : Nat},
    low_ok: N.lt(U32.to_nat(U32.and(t,65535)),base),
    next: {value(base,F.Big.mul1(xs,m,U32.shrn(t,16n))) ==
        Nat.add(Nat.mul(value(base,xs),U32.to_nat(m)),U32.to_nat(U32.shrn(t,16n))) : Nat} &
      limbs(F.Big.mul1(xs,m,U32.shrn(t,16n)),base)) ->
    {value(base,Con{U32.and(t,65535),F.Big.mul1(xs,m,U32.shrn(t,16n))}) ==
        Nat.add(Nat.mul(value(base,Con{x,xs}),U32.to_nat(m)),U32.to_nat(c)) : Nat} &
      limbs(Con{U32.and(t,65535),F.Big.mul1(xs,m,U32.shrn(t,16n))},base):
  (eq,rest) = next
  +q = U32.to_nat(U32.shrn(t,16n))
  +r = U32.to_nat(U32.and(t,65535))
  +v = value(base,xs)
  +out = F.Big.mul1(xs,m,U32.shrn(t,16n))
  +right = Nat.add(Nat.mul(value(base,Con{x,xs}),U32.to_nat(m)),U32.to_nat(c))
  ((%Equal.sym(Nat,value(base,out),Nat.add(Nat.mul(v,U32.to_nat(m)),q),eq) :
      {Nat.add(Nat.mul(_,base),r) == right : Nat};
    fold_product(v,base,U32.to_nat(m),q,r,U32.to_nat(x),U32.to_nat(c),split)),(low_ok,rest))

def mul1_at(+a: List<&2,U32>,+m: U32,+c: U32,+base: Nat,+cap: Nat,+radix: {L.pow2(16n) == base : Nat},
    +word: {L.pow2(32n) == cap : Nat},+square: {cap == Nat.mul(base,base) : Nat},
    +md: N.le(U32.to_nat(m),base),+cd: N.lt(U32.to_nat(c),base),valid: limbs(a,base)) ->
    {value(base,F.Big.mul1(a,m,c)) == Nat.add(Nat.mul(value(base,a),U32.to_nat(m)),U32.to_nat(c)) : Nat} & limbs(F.Big.mul1(a,m,c),base):
  match a:
    case Nil{}: mul1_empty(U32.is_zero(c),base,c,{==},cd)
    case Con{+x,+xs}:
      (xd,xt) = valid
      +t = U32.add(U32.mul(x,m),c)
      +carry = U32.shrn(t,16n)
      +low = U32.and(t,65535)
      +q = U32.to_nat(carry)
      +r = U32.to_nat(low)
      +p = Nat.add(Nat.mul(q,base),r)
      +by = Nat.add(Nat.mul(U32.to_nat(x),U32.to_nat(m)),U32.to_nat(c))
      +sum_bound : N.lt(by,cap) =
        (%Equal.sym(Nat,cap,Nat.mul(base,base),square) : N.lt(by,_);
          mul_add_bound(U32.to_nat(x),U32.to_nat(m),U32.to_nat(c),base,xd,md,cd))
      +split : {p == U32.to_nat(t) : Nat} = (%radix : {Nat.add(Nat.mul(q,_),r) == U32.to_nat(t) : Nat}; split16(t))
      +now = Equal.trans(Nat,p,U32.to_nat(t),by,split,mul_add_at(x,m,c,cap,word,sum_bound))
      low_ok : N.lt(r,base) = (%radix : N.lt(r,_); low_bound(t,16,16n,65535,{==},{==}))
      mul1_join(xs,x,m,c,t,base,now,low_ok,
        mul1_at(xs,m,carry,base,cap,radix,word,square,md,carry_bound(t,base,cap,q,r,split,word,square),xt))

def radix_square(+k: Nat,+n: Nat,e: {n == Nat.add(k,k) : Nat}) -> {L.pow2(n) == Nat.mul(L.pow2(k),L.pow2(k)) : Nat}:
  Equal.trans(Nat,L.pow2(n),L.pow2(Nat.add(k,k)),Nat.mul(L.pow2(k),L.pow2(k)),
    Equal.cong(Nat,Nat,L.pow2,n,Nat.add(k,k),e),Field.pow2_add(k,k))

def mul1(+a: List<&2,U32>,+m: U32,+c: U32,md: N.le(U32.to_nat(m),L.pow2(16n)),
    cd: N.lt(U32.to_nat(c),L.pow2(16n)),valid: limbs(a,L.pow2(16n))) ->
    {value(L.pow2(16n),F.Big.mul1(a,m,c)) ==
      Nat.add(Nat.mul(value(L.pow2(16n),a),U32.to_nat(m)),U32.to_nat(c)) : Nat} & limbs(F.Big.mul1(a,m,c),L.pow2(16n)):
  mul1_at(a,m,c,L.pow2(16n),L.pow2(32n),{==},{==},radix_square(16n,32n,{==}),md,cd,valid)

def Times(+f: Nat,+m: U32,+a: List<&2,U32>,+base: Nat) -> Type:
  {value(base,F.Big.times(f,m,a)) == Nat.mul(value(base,a),Nat.pow(U32.to_nat(m),f)) : Nat} &
    limbs(F.Big.times(f,m,a),base)

def times_join(+f: Nat,+m: U32,+a: List<&2,U32>,+base: Nat,
    mul: {value(base,F.Big.mul1(a,m,0)) == Nat.add(Nat.mul(value(base,a),U32.to_nat(m)),U32.to_nat(0)) : Nat},
    go: Times(f,m,F.Big.mul1(a,m,0),base)) -> Times(1n+f,m,a,base):
  (eq,valid) = go
  +v = value(base,a)
  +p = Nat.pow(U32.to_nat(m),f)
  +out = value(base,F.Big.times(f,m,F.Big.mul1(a,m,0)))
  +multiplied = value(base,F.Big.mul1(a,m,0))
  +product = Nat.mul(v,U32.to_nat(m))
  +exact = Equal.trans(Nat,multiplied,Nat.add(product,0n),product,mul,N.add_zero(product))
  ((%Equal.sym(Nat,out,Nat.mul(multiplied,p),eq) : {_ == Nat.mul(v,Nat.mul(U32.to_nat(m),p)) : Nat}
    %Equal.sym(Nat,multiplied,product,exact) : {Nat.mul(_,p) == Nat.mul(v,Nat.mul(U32.to_nat(m),p)) : Nat}
    N.mul_assoc(v,U32.to_nat(m),p)),valid)

def times_cons(+f: Nat,+m: U32,+a: List<&2,U32>,+base: Nat,
    mul: {value(base,F.Big.mul1(a,m,0)) == Nat.add(Nat.mul(value(base,a),U32.to_nat(m)),U32.to_nat(0)) : Nat} &
      limbs(F.Big.mul1(a,m,0),base),
    go: limbs(F.Big.mul1(a,m,0),base) -> Times(f,m,F.Big.mul1(a,m,0),base)) ->
    Times(1n+f,m,a,base):
  (eq,valid) = mul
  times_join(f,m,a,base,eq,go(valid))

def times(+f: Nat,+m: U32,+a: List<&2,U32>,+base: Nat,+cap: Nat,+radix: {L.pow2(16n) == base : Nat},
    +word: {L.pow2(32n) == cap : Nat},+square: {cap == Nat.mul(base,base) : Nat},
    +md: N.le(U32.to_nat(m),base),+pos: N.lt(U32.to_nat(0),base),valid: limbs(a,base)) -> Times(f,m,a,base):
  match f:
    case 0n: (Equal.sym(Nat,Nat.mul(value(base,a),1n),value(base,a),N.mul_one(value(base,a))),valid)
    case 1n+ +p:
      times_cons(p,m,a,base,mul1_at(a,m,0,base,cap,radix,word,square,md,pos,valid),
        next => times(p,m,F.Big.mul1(a,m,0),base,cap,radix,word,square,md,pos,next))

def zeros_limb(+f: Nat,+a: List<&2,U32>,+base: Nat,
    padded: {value(base,F.Big.zeros(f,a)) == Nat.mul(value(base,a),Nat.pow(base,f)) : Nat} &
      limbs(F.Big.zeros(f,a),base),pos: N.lt(U32.to_nat(0),base)) ->
    {value(base,F.Big.zeros(1n+f,a)) == Nat.mul(value(base,a),Nat.pow(base,1n+f)) : Nat} &
      limbs(F.Big.zeros(1n+f,a),base):
  (eq,valid) = padded
  +v = value(base,a)
  +p = Nat.pow(base,f)
  +k = value(base,F.Big.zeros(f,a))
  ((%Equal.sym(Nat,Nat.add(Nat.mul(k,base),0n),Nat.mul(k,base),N.add_zero(Nat.mul(k,base))) : {_ == Nat.mul(v,Nat.mul(base,p)) : Nat}
    %Equal.sym(Nat,k,Nat.mul(v,p),eq) : {Nat.mul(_,base) == Nat.mul(v,Nat.mul(base,p)) : Nat}
    Equal.trans(Nat,Nat.mul(Nat.mul(v,p),base),Nat.mul(v,Nat.mul(p,base)),Nat.mul(v,Nat.mul(base,p)),
      N.mul_assoc(v,p,base),Equal.cong(Nat,Nat,m => Nat.mul(v,m),Nat.mul(p,base),Nat.mul(base,p),N.mul_comm(p,base)))),
   (pos,valid))

def zeros(+f: Nat,+a: List<&2,U32>,+base: Nat,+pos: N.lt(U32.to_nat(0),base),valid: limbs(a,base)) ->
    {value(base,F.Big.zeros(f,a)) == Nat.mul(value(base,a),Nat.pow(base,f)) : Nat} & limbs(F.Big.zeros(f,a),base):
  match f:
    case 0n: (Equal.sym(Nat,Nat.mul(value(base,a),1n),value(base,a),N.mul_one(value(base,a))),valid)
    case 1n+ +n: zeros_limb(n,a,base,zeros(n,a,base,pos,valid),pos)

def block_power(+f: Nat,+w: Nat) -> {Nat.pow(L.pow2(w),f) == L.pow2(Nat.mul(f,w)) : Nat}:
  match f:
    case 0n: {==}
    case 1n+ +n:
      +k = Nat.mul(n,w)
      %Equal.sym(Nat,Nat.pow(L.pow2(w),n),L.pow2(k),block_power(n,w)) :
        {Nat.mul(L.pow2(w),_) == L.pow2(Nat.mul(1n+n,w)) : Nat}
      %Equal.sym(Nat,Nat.mul(1n+n,w),Nat.add(k,w),N.succ_mul(n,w)) :
        {Nat.mul(L.pow2(w),L.pow2(k)) == L.pow2(_) : Nat}
      %Equal.sym(Nat,Nat.add(k,w),Nat.add(w,k),N.add_comm(k,w)) :
        {Nat.mul(L.pow2(w),L.pow2(k)) == L.pow2(_) : Nat}
      Equal.sym(Nat,L.pow2(Nat.add(w,k)),Nat.mul(L.pow2(w),L.pow2(k)),Field.pow2_add(w,k))

def shift_factor(+base: Nat,+w: Nat,+q: Nat,+r: Nat,+k: Nat,radix: {L.pow2(w) == base : Nat},
    split: {Nat.add(Nat.mul(q,w),r) == k : Nat}) ->
    {Nat.mul(L.pow2(r),Nat.pow(base,q)) == L.pow2(k) : Nat}:
  +high = Nat.mul(q,w)
  %radix : {Nat.mul(L.pow2(r),Nat.pow(_,q)) == L.pow2(k) : Nat}
  %Equal.sym(Nat,Nat.pow(L.pow2(w),q),L.pow2(high),block_power(q,w)) :
    {Nat.mul(L.pow2(r),_) == L.pow2(k) : Nat}
  %split : {Nat.mul(L.pow2(r),L.pow2(high)) == L.pow2(_) : Nat}
  %Equal.sym(Nat,Nat.add(high,r),Nat.add(r,high),N.add_comm(high,r)) :
    {Nat.mul(L.pow2(r),L.pow2(high)) == L.pow2(_) : Nat}
  Equal.sym(Nat,L.pow2(Nat.add(r,high)),Nat.mul(L.pow2(r),L.pow2(high)),Field.pow2_add(r,high))

def shift_join(+a: List<&2,U32>,+base: Nat,+m: U32,+q: Nat,+r: Nat,+k: Nat,
    word: {U32.to_nat(m) == L.pow2(r) : Nat},
    factor: {Nat.mul(L.pow2(r),Nat.pow(base,q)) == L.pow2(k) : Nat},
    mul: {value(base,F.Big.mul1(a,m,0)) == Nat.add(Nat.mul(value(base,a),U32.to_nat(m)),U32.to_nat(0)) : Nat},
    padded: {value(base,F.Big.zeros(q,F.Big.mul1(a,m,0))) == Nat.mul(value(base,F.Big.mul1(a,m,0)),Nat.pow(base,q)) : Nat} &
      limbs(F.Big.zeros(q,F.Big.mul1(a,m,0)),base)) ->
    {value(base,F.Big.zeros(q,F.Big.mul1(a,m,0))) == Nat.mul(value(base,a),L.pow2(k)) : Nat} &
      limbs(F.Big.zeros(q,F.Big.mul1(a,m,0)),base):
  (eq,valid) = padded
  +v = value(base,a)
  +p = Nat.pow(base,q)
  +product = Nat.mul(v,U32.to_nat(m))
  +grown = value(base,F.Big.mul1(a,m,0))
  +out = value(base,F.Big.zeros(q,F.Big.mul1(a,m,0)))
  +exact = Equal.trans(Nat,grown,Nat.add(product,0n),product,mul,N.add_zero(product))
  ((%Equal.sym(Nat,out,Nat.mul(grown,p),eq) : {_ == Nat.mul(v,L.pow2(k)) : Nat}
    %Equal.sym(Nat,grown,product,exact) : {Nat.mul(_,p) == Nat.mul(v,L.pow2(k)) : Nat}
    %Equal.sym(Nat,U32.to_nat(m),L.pow2(r),word) : {Nat.mul(Nat.mul(v,_),p) == Nat.mul(v,L.pow2(k)) : Nat}
    %factor : {Nat.mul(Nat.mul(v,L.pow2(r)),p) == Nat.mul(v,_) : Nat}
    N.mul_assoc(v,L.pow2(r),p)),valid)

def shift_pad(+a: List<&2,U32>,+base: Nat,+m: U32,+q: Nat,+r: Nat,+k: Nat,pos: N.lt(U32.to_nat(0),base),
    word: {U32.to_nat(m) == L.pow2(r) : Nat},factor: {Nat.mul(L.pow2(r),Nat.pow(base,q)) == L.pow2(k) : Nat},
    mul: {value(base,F.Big.mul1(a,m,0)) == Nat.add(Nat.mul(value(base,a),U32.to_nat(m)),U32.to_nat(0)) : Nat} &
      limbs(F.Big.mul1(a,m,0),base)) ->
    {value(base,F.Big.zeros(q,F.Big.mul1(a,m,0))) == Nat.mul(value(base,a),L.pow2(k)) : Nat} &
      limbs(F.Big.zeros(q,F.Big.mul1(a,m,0)),base):
  (eq,valid) = mul
  shift_join(a,base,m,q,r,k,word,factor,eq,zeros(q,F.Big.mul1(a,m,0),base,pos,valid))

def shift_nonempty(+a: List<&2,U32>,+base: Nat,+cap: Nat,+k: U32,+radix: {L.pow2(16n) == base : Nat},
    word: {L.pow2(32n) == cap : Nat},square: {cap == Nat.mul(base,base) : Nat},+pos: N.lt(U32.to_nat(0),base),valid: limbs(a,base)) ->
    {value(base,F.Big.zeros(U32.to_nat(U32.shrn(k,4n)),F.Big.mul1(a,U32.shln(1,U32.to_nat(U32.and(k,15))),0))) ==
      Nat.mul(value(base,a),L.pow2(U32.to_nat(k))) : Nat} &
    limbs(F.Big.zeros(U32.to_nat(U32.shrn(k,4n)),F.Big.mul1(a,U32.shln(1,U32.to_nat(U32.and(k,15))),0)),base):
  +q = U32.to_nat(U32.shrn(k,4n))
  +r = U32.to_nat(U32.and(k,15))
  +m = U32.shln(1,r)
  +small : N.lt(r,16n) = low_bound(k,4,4n,15,{==},{==})
  +factor = shift_factor(base,16n,q,r,U32.to_nat(k),radix,mask_split(k,4,4n,15,{==},{==}))
  +exact = Field.shln_one_nat(r,N.lt_trans(r,16n,32n,small,{==}))
  md : N.le(U32.to_nat(m),base) =
    (%Equal.sym(Nat,U32.to_nat(m),L.pow2(r),exact) : N.le(_,base)
     %radix : N.le(L.pow2(r),_)
     N.le_of_lt(L.pow2(r),L.pow2(16n),Field.pow2_lt(r,16n,small)))
  shift_pad(a,base,m,q,r,U32.to_nat(k),pos,exact,factor,mul1_at(a,m,0,base,cap,radix,word,square,md,pos,valid))

def shl(+a: List<&2,U32>,+k: U32,+base: Nat,+cap: Nat,radix: {L.pow2(16n) == base : Nat},
    word: {L.pow2(32n) == cap : Nat},square: {cap == Nat.mul(base,base) : Nat},pos: N.lt(U32.to_nat(0),base),valid: limbs(a,base)) ->
    {value(base,F.Big.shl(a,k)) == Nat.mul(value(base,a),L.pow2(U32.to_nat(k))) : Nat} & limbs(F.Big.shl(a,k),base):
  match a:
    case Nil{}: (Equal.sym(Nat,Nat.mul(0n,L.pow2(U32.to_nat(k))),0n,N.zero_mul(L.pow2(U32.to_nat(k)))),Unit{})
    case Con{x,xs}: shift_nonempty(Con{x,xs},base,cap,k,radix,word,square,pos,valid)
