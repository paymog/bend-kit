import Base
import ../int/int.bend as Local
import bend-kit-int@0.2.0.0/int.bend as Hub

def msb_go(n: Nat, b: Bool, w: Word(n)) ->
    {Hub.Int.msb.go(n,b,w) == Local.Int.msb.go(n,b,w) : Bool}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+k WCon{h,t}: msb_go(k,h,t)

def put_bit(n: Nat, s: Bool, b: Bool) -> {Hub.Int.put_msb.bit(n,s,b) == Local.Int.put_msb.bit(n,s,b) : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def put_msb(+n: Nat, +s: Bool, w: Word(n)) ->
    {Hub.Int.put_msb(n,s,w) == Local.Int.put_msb(n,s,w) : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+ +k WCon{+b,+t}:
      %put_bit(k,s,b) : {WCon{Hub.Int.put_msb.bit(k,s,b),Hub.Int.put_msb(k,s,t)} == WCon{_,Local.Int.put_msb(k,s,t)} : Word(1n+k)}
      %put_msb(k,s,t) : {WCon{Hub.Int.put_msb.bit(k,s,b),Hub.Int.put_msb(k,s,t)} == WCon{Hub.Int.put_msb.bit(k,s,b),_} : Word(1n+k)}
      {==}

def ext(m: Nat, n: Nat, +f: Bool, w: Word(n)) ->
    {Hub.Int.ext(m,n,f,w) == Local.Int.ext(m,n,f,w) : Word(m)}:
  match m n w:
    case 0n _ _: {==}
    case 1n+ +p 0n WNil{}:
      Equal.cong(Word(p),Word(1n+p),x => WCon{f,x},Hub.Int.ext(p,0n,f,WNil{}),Local.Int.ext(p,0n,f,WNil{}),ext(p,0n,f,WNil{}))
    case 1n+ +p 1n+ +q WCon{+h,+t}:
      Equal.cong(Word(p),Word(1n+p),x => WCon{h,x},Hub.Int.ext(p,q,f,t),Local.Int.ext(p,q,f,t),ext(p,q,f,t))

def bits_go(n: Nat, qr: Nat & Nat) -> {Hub.Int.bits.go(n,qr) == Local.Int.bits.go(n,qr) : Word(n)}:
  match n qr:
    case 0n _: {==}
    case 1n+ +p Tuple{+q,+r}:
      Equal.cong(Word(p),Word(1n+p),x => WCon{Nat.is_eq(r,1n),x},Hub.Int.bits.go(p,Nat.divmod(q,2n)),Local.Int.bits.go(p,Nat.divmod(q,2n)),bits_go(p,Nat.divmod(q,2n)))

def div_fin(g: Bool, +p: Nat, +q: Word(p), +n: Nat, +s: Word(n), b: Word(n)) ->
    {Hub.Int.udivmod.fin(p,q,n,s,b,g) == Local.Int.udivmod.fin(p,q,n,s,b,g) : Word(1n+p) & Word(n)}:
  match g:
    case True{}: {==}
    case False{}: {==}

def div_shl(+p: Nat, +q: Word(p), +n: Nat, +b: Word(n), ts: Bool & Word(n)) ->
    {Hub.Int.udivmod.shl(p,q,n,b,ts) == Local.Int.udivmod.shl(p,q,n,b,ts) : Word(1n+p) & Word(n)}:
  (+t,+s) = ts
  div_fin(Bool.or(t,Cmp.is_ge(Word.cmp(n,s,b))),p,q,n,s,b)

def div_rec(+p: Nat, +a0: Bool, +n: Nat, +b: Word(n), qr: Word(p) & Word(n)) ->
    {Hub.Int.udivmod.rec(p,a0,n,b,qr) == Local.Int.udivmod.rec(p,a0,n,b,qr) : Word(1n+p) & Word(n)}:
  (q,r) = qr
  div_shl(p,q,n,b,Word.shl.out(n,a0,r))

def div_go(m: Nat, a: Word(m), +n: Nat, +b: Word(n)) ->
    {Hub.Int.udivmod.go(m,a,n,b) == Local.Int.udivmod.go(m,a,n,b) : Word(m) & Word(n)}:
  match m a:
    case 0n WNil{}: {==}
    case 1n+ +p WCon{+h,+t}:
      %div_go(p,t,n,b) : {Hub.Int.udivmod.rec(p,h,n,b,Hub.Int.udivmod.go(p,t,n,b)) == Local.Int.udivmod.rec(p,h,n,b,_) : Word(1n+p) & Word(n)}
      div_rec(p,h,n,b,Hub.Int.udivmod.go(p,t,n,b))

def show_digit(small: Bool, d: U32) -> {Hub.Radix.digit.if(small,d) == Local.Radix.digit.if(small,d) : Char}:
  match small:
    case True{}: {==}
    case False{}: {==}

def show_go(f: Nat, z: Bool, +n: Nat, +b: Word(n), +acc: String, qr: Word(n) & Word(n)) ->
    {Hub.Int.show.go(f,n,b,acc,z,qr) == Local.Int.show.go(f,n,b,acc,z,qr) : String}:
  match f z:
    case 0n _: {==}
    case 1n+p True{}: {==}
    case 1n+ +p False{}:
      (+q,+r) = qr
      +d = U32.from_nat(Word.to_nat(n,r))
      +hit = Hub.Int.is_zero(n,q)
      +cd = Hub.Radix.digit(d)
      +nd : String = SCon{cd,acc}
      %show_digit(U32.is_lt(d,10),d) :
        {Hub.Int.show.go(p,n,b,nd,hit,Hub.Int.udivmod.go(n,q,n,b)) == Local.Int.show.go(p,n,b,SCon{_,acc},hit,Local.Int.udivmod.go(n,q,n,b)) : String}
      %div_go(n,q,n,b) :
        {Hub.Int.show.go(p,n,b,nd,hit,Hub.Int.udivmod.go(n,q,n,b)) == Local.Int.show.go(p,n,b,nd,hit,_) : String}
      show_go(p,hit,n,b,nd,Hub.Int.udivmod.go(n,q,n,b))

def show_u(+n: Nat, +b: Word(n), +w: Word(n)) -> {Hub.Int.show.u(n,b,w) == Local.Int.show.u(n,b,w) : String}:
  %div_go(n,w,n,b) : {Hub.Int.show.u(n,b,w) == Local.Int.show.go(n,n,b,SNil{},False{},_) : String}
  show_go(n,False{},n,b,SNil{},Hub.Int.udivmod.go(n,w,n,b))

def show_sign(s: Bool, +n: Nat, +b: Word(n), +w: Word(n)) ->
    {Hub.Int.show.if(s,n,b,w) == Local.Int.show.if(s,n,b,w) : String}:
  match s:
    case True{}:
      +x = Word.sub(n,Word.zero(n),w)
      Equal.cong(String,String,t => SCon{Chr{45},t},Hub.Int.show.u(n,b,x),Local.Int.show.u(n,b,x),show_u(n,b,x))
    case False{}: show_u(n,b,w)

def decimal_show(+w: Word(64n)) -> {Hub.I64.show(Hub.I64{w}) == Local.I64.show(Local.I64{w}) : String}:
  +b = Hub.Int.bits(64n,10n)
  +s = Hub.Int.msb(64n,w)
  %msb_go(64n,False{},w) : {Hub.Int.show.if(s,64n,b,w) == Local.Int.show.if(_,64n,b,w) : String}
  show_sign(s,64n,b,w)

def fst(+n: Nat, qr: Word(n) & Word(n)) -> {Hub.Int.fst(n,qr) == Local.Int.fst(n,qr) : Word(n)}:
  (q,r) = qr
  {==}

def unsigned_quotient(z: Bool, +n: Nat, +x: Word(n), +b: Word(n)) ->
    {Hub.Int.fst(n,Hub.Int.divmod.if(z,False{},n,x,b)) ==
      Local.Int.fst(n,Local.Int.divmod.if(z,False{},n,x,b)) : Word(n)}:
  match z:
    case True{}: {==}
    case False{}:
      %div_go(n,x,n,b) :
        {Hub.Int.fst(n,Hub.Int.udivmod.go(n,x,n,b)) == Local.Int.fst(n,_) : Word(n)}
      fst(n,Hub.Int.udivmod.go(n,x,n,b))

def unsigned_mul(+n: Nat, +a: Word(n), +b: Word(n), +r: Word(n)) ->
    {Hub.Int.mul_ov.go(n,False{},a,b,r) == Local.Int.mul_ov.go(n,False{},a,b,r) : Bool & Word(n)}:
  %unsigned_quotient(Hub.Int.is_zero(n,b),n,r,b) :
    {Hub.Int.mul_ov.go(n,False{},a,b,r) ==
      (Bool.or(Bool.and(Bool.not(Hub.Int.is_zero(n,b)),Bool.not(Hub.Int.is_eq(n,_,a))),False{}),r) : Bool & Word(n)}
  {==}

def checked(s: Bool, -n: Nat, w: Word(n)) ->
    {Hub.Int.checked(n,(s,w)) == Local.Int.checked(n,(s,w)) : Maybe<&2,Word(n)>}:
  match s:
    case True{}: {==}
    case False{}: {==}

def add_unsigned(+n: Nat, d: Word(n), o: Bool & Word(n)) ->
    {Hub.Int.read.add(n,d,o) == Local.Int.read.add(n,d,o) : Maybe<&2,Word(n)>}:
  match o:
    case Tuple{True{},bad}: {==}
    case Tuple{False{},+m}:
      +r = Word.add(n,m,d)
      checked(Cmp.is_lt(Word.cmp(n,r,m)),n,r)

def read_digit(ok: Bool, +n: Nat, +b: Word(n), +a: Word(n), +d: U32) ->
    {Hub.Int.read.dig(ok,n,b,a,d) == Local.Int.read.dig(ok,n,b,a,d) : Maybe<&2,Word(n)>}:
  match ok:
    case False{}: {==}
    case True{}:
      +bits = Hub.Int.bits(n,U32.to_nat(d))
      +prod = Word.mul(n,a,b)
      %bits_go(n,Nat.divmod(U32.to_nat(d),2n)) :
        {Hub.Int.read.dig(True{},n,b,a,d) == Local.Int.read.add(n,_,Local.Int.mul_ov(n,False{},a,b)) : Maybe<&2,Word(n)>}
      %unsigned_mul(n,a,b,prod) :
        {Hub.Int.read.dig(True{},n,b,a,d) == Local.Int.read.add(n,bits,_) : Maybe<&2,Word(n)>}
      add_unsigned(n,bits,Hub.Int.mul_ov(n,False{},a,b))

def value_lower(ok: Bool, c: U32) -> {Hub.Radix.value.lower(ok,c) == Local.Radix.value.lower(ok,c) : U32}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def value_upper(ok: Bool, +c: U32) -> {Hub.Radix.value.upper(ok,c) == Local.Radix.value.upper(ok,c) : U32}:
  match ok:
    case True{}: {==}
    case False{}: value_lower(Hub.Radix.in(c,97,122),c)

def value_if(ok: Bool, +c: U32) -> {Hub.Radix.value.if(ok,c) == Local.Radix.value.if(ok,c) : U32}:
  match ok:
    case True{}: {==}
    case False{}: value_upper(Hub.Radix.in(c,65,90),c)

def read_step(+n: Nat, +b: Word(n), +r: U32, st: Maybe<&2,Word(n)>, +c: U32) ->
    {Hub.Int.read.step(n,b,r,st,c) == Local.Int.read.step(n,b,r,st,c) : Maybe<&2,Word(n)>}:
  match st:
    case None{}: {==}
    case Some{+acc}:
      +d = Hub.Radix.value(c)
      %value_if(Hub.Radix.in(c,48,57),c) :
        {Hub.Int.read.step(n,b,r,Some{acc},c) == Local.Int.read.dig(U32.is_lt(_,r),n,b,acc,_) : Maybe<&2,Word(n)>}
      read_digit(U32.is_lt(d,r),n,b,acc,d)

def read_go(s: String, +n: Nat, +b: Word(n), +r: U32, +st: Maybe<&2,Word(n)>) ->
    {Hub.Int.read.go(s,n,b,r,st) == Local.Int.read.go(s,n,b,r,st) : Maybe<&2,Word(n)>}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c},+tail}:
      %read_step(n,b,r,st,c) :
        {Hub.Int.read.go(tail,n,b,r,Hub.Int.read.step(n,b,r,st,c)) == Local.Int.read.go(tail,n,b,r,_) : Maybe<&2,Word(n)>}
      read_go(tail,n,b,r,Hub.Int.read.step(n,b,r,st,c))

def read_u(s: String, +n: Nat, +b: Word(n), +r: U32) ->
    {Hub.Int.read.u(n,b,r,s) == Local.Int.read.u(n,b,r,s) : Maybe<&2,Word(n)>}:
  match s:
    case SNil{}: {==}
    case SCon{h,t}: read_go(SCon{h,t},n,b,r,Some{Word.zero(n)})

def read_fit(bad: Bool, -n: Nat, w: Word(n)) ->
    {Hub.Int.read.fit(bad,n,w) == Local.Int.read.fit(bad,n,w) : Maybe<&2,Word(n)>}:
  match bad:
    case True{}: {==}
    case False{}: {==}

def read_pos(+n: Nat, m: Maybe<&2,Word(n)>) ->
    {Hub.Int.read.pos(n,m) == Local.Int.read.pos(n,m) : Maybe<&2,Word(n)>}:
  match m:
    case None{}: {==}
    case Some{+w}:
      %msb_go(n,False{},w) : {Hub.Int.read.pos(n,Some{w}) == Local.Int.read.fit(_,n,w) : Maybe<&2,Word(n)>}
      read_fit(Hub.Int.msb(n,w),n,w)

def read_neg(+n: Nat, m: Maybe<&2,Word(n)>) ->
    {Hub.Int.read.neg(n,m) == Local.Int.read.neg(n,m) : Maybe<&2,Word(n)>}:
  match m:
    case None{}: {==}
    case Some{+w}:
      %put_msb(n,True{},Word.zero(n)) :
        {Hub.Int.read.neg(n,Some{w}) == Local.Int.read.fit(Cmp.is_gt(Word.cmp(n,w,_)),n,Local.Int.neg(n,w)) : Maybe<&2,Word(n)>}
      read_fit(Cmp.is_gt(Word.cmp(n,w,Hub.Int.min(n,True{}))),n,Hub.Int.neg(n,w))

def read_signed(neg: Bool, +n: Nat, +b: Word(n), +r: U32, +s: String) ->
    {Hub.Int.read.sign(True{},neg,n,b,r,s) == Local.Int.read.sign(True{},neg,n,b,r,s) : Maybe<&2,Word(n)>}:
  match neg:
    case False{}:
      %read_u(s,n,b,r) : {Hub.Int.read.pos(n,Hub.Int.read.u(n,b,r,s)) == Local.Int.read.pos(n,_) : Maybe<&2,Word(n)>}
      read_pos(n,Hub.Int.read.u(n,b,r,s))
    case True{}:
      %read_u(s,n,b,r) : {Hub.Int.read.neg(n,Hub.Int.read.u(n,b,r,s)) == Local.Int.read.neg(n,_) : Maybe<&2,Word(n)>}
      read_neg(n,Hub.Int.read.u(n,b,r,s))

def sign_if(neg: Bool, pos: Bool, c: Char, t: String) ->
    {Hub.Radix.sign.if(neg,pos,c,t) == Local.Radix.sign.if(neg,pos,c,t) : Bool & String}:
  match neg pos:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def sign(s: String) -> {Hub.Radix.sign(s) == Local.Radix.sign(s) : Bool & String}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+x},t}: sign_if(U32.is_eq(x,45),U32.is_eq(x,43),Chr{x},t)

def decimal_split(p: Bool & String) ->
    {Hub.Int.read.split(True{},64n,10,p) == Local.Int.read.split(True{},64n,10,p) : Maybe<&2,Word(64n)>}:
  (neg,t) = p
  read_signed(neg,64n,Hub.Int.bits(64n,10n),10,t)

def decimal_read(+s: String) ->
    {Hub.Int.read(64n,True{},10,s) == Local.Int.read(64n,True{},10,s) : Maybe<&2,Word(64n)>}:
  %sign(s) : {Hub.Int.read(64n,True{},10,s) == Local.Int.read.split(True{},64n,10,_) : Maybe<&2,Word(64n)>}
  decimal_split(Hub.Radix.sign(s))
