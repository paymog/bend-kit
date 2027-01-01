import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-sub-proof.bend as Sub
import ./decimal-div-proof.bend as Digit
import ./decimal-scale-proof.bend as Scale
import ./decimal-quotient-word-proof.bend as Word
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
def keep(b: Bool,+u: List<&2,U32>,+v: List<&2,U32>) -> List<&2,U32>:
  match b:
    case False{}: u
    case True{}: F.Big.norm(F.Big.sub(u,v,0))

def Reduced(+base: Nat,+b: Bool,+u: Nat,+v: Nat,+r: List<&2,U32>) -> Type:
  {Nat.add(Big.value(base,r),L.scale(b,v)) == u : Nat} & N.lt(Big.value(base,r),v) & Canon.canonical(r,base)

def kept_true(+u: List<&2,U32>,+v: List<&2,U32>,+base: Nat,
    h: N.lt(Big.value(base,u),Nat.double(Big.value(base,v))),
    sub: {Nat.add(Big.value(base,keep(True{},u,v)),Big.value(base,v)) == Big.value(base,u) : Nat} & Canon.canonical(keep(True{},u,v),base)) ->
    Reduced(base,True{},Big.value(base,u),Big.value(base,v),keep(True{},u,v)):
  (+e,canonical) = sub
  +r = Big.value(base,keep(True{},u,v))
  +d = Big.value(base,v)
  +bound = N.lt_of_add_lt_add_right(r,d,d,(%Equal.sym(Nat,Nat.add(r,d),Big.value(base,u),e) : N.lt(_,Nat.add(d,d));
    %N.double_eq_add(d) : N.lt(Big.value(base,u),_); h))
  (e,bound,canonical)

def reduce(b: Bool,+u: List<&2,U32>,+v: List<&2,U32>,+base: Nat,+cap: Nat,radix: Sub.Radix<base,cap>,
    h: N.lt(Big.value(base,u),Nat.double(Big.value(base,v))),
    cmp: {Cmp.is_ge(Nat.cmp(Big.value(base,u),Big.value(base,v))) == b : Bool},
    cu: Canon.canonical(u,base),ul: Big.limbs(u,base),vl: Big.limbs(v,base)) ->
    Reduced(base,b,Big.value(base,u),Big.value(base,v),keep(b,u,v)):
  match b:
    case False{}:
      (N.add_zero(Big.value(base,u)),Digit.lt_case(Nat.cmp(Big.value(base,u),Big.value(base,v)),cmp),cu)
    case True{}:
      +le = N.le_of_not_lt(Big.value(base,u),Big.value(base,v),Digit.ge_case(Nat.cmp(Big.value(base,u),Big.value(base,v)),cmp))
      kept_true(u,v,base,h,Sub.normalized(u,v,base,cap,radix,le,ul,vl))

def conserve(+b: Bool,+q: Nat,+v: Nat,+u: Nat,+r: Nat,e: {Nat.add(r,L.scale(b,v)) == u : Nat}) ->
    {Nat.add(Nat.mul(L.bit(b,q),Nat.double(v)),Nat.double(r)) == Nat.double(Nat.add(Nat.mul(q,Nat.double(v)),u)) : Nat}:
  +scaled = L.scale(b,v)
  +before : {Nat.add(L.scale(b,Nat.double(v)),Nat.double(r)) == Nat.double(u) : Nat} =
    (%L.scale_double(b,v) : {Nat.add(_,Nat.double(r)) == Nat.double(u) : Nat}
     %N.add_comm(Nat.double(r),Nat.double(scaled)) : {_ == Nat.double(u) : Nat}
     Equal.trans(Nat,Nat.add(Nat.double(r),Nat.double(scaled)),Nat.double(Nat.add(r,scaled)),Nat.double(u),
       N.double_add_sym(r,scaled),Equal.cong(Nat,Nat,Nat.double,Nat.add(r,scaled),u,e)))
  L.divmod_step_eq(b,False{},q,Nat.double(v),u,Nat.double(r),before)

def any_true(b: Bool) -> {Bool.or(b,True{}) == True{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def top_nonzero(z: Bool,+x: U32,+base: Nat,zero: {U32.is_zero(x) == z : Bool},pos: N.lt(0n,Big.value(base,Con{x,Nil{}}))) ->
    {Bool.or(Bool.not(U32.is_zero(x)),False{}) == True{} : Bool}:
  match z:
    case False{}:
      %Equal.sym(Bool,U32.is_zero(x),False{},zero) : {Bool.or(Bool.not(_),False{}) == True{} : Bool}
      {==}
    case True{}:
      +same : {Nat.is_eq(U32.to_nat(x),0n) == True{} : Bool} = (%L.u32_is_eq_nat(x,0) : {_ == True{} : Bool}; zero)
      +e = N.eq_of_is_eq(U32.to_nat(x),0n,same)
      Empty.absurd({Bool.or(Bool.not(U32.is_zero(x)),False{}) == True{} : Bool},N.lt_irrefl(0n)(
        (%e : N.lt(0n,_); %Big.limb(base,x) : N.lt(0n,U32.to_nat(x)); pos)))

def any_nonempty(t: List<&2,U32>,+x: U32,+base: Nat,pos: N.lt(0n,Big.value(base,Con{x,t})),
    canonical: Canon.canonical(t,base)) -> {F.Big.any(Con{x,t}) == True{} : Bool}:
  match t:
    case Nil{}:
      top_nonzero(U32.is_zero(x),x,base,{==},pos)
    case Con{+y,+ys}:
      (digit,next_pos,tail) = canonical
      %Equal.sym(Bool,F.Big.any(Con{y,ys}),True{},any_nonempty(ys,y,base,next_pos,tail)) :
        {Bool.or(Bool.not(U32.is_zero(x)),_) == True{} : Bool}
      any_true(Bool.not(U32.is_zero(x)))

def any(xs: List<&2,U32>,+base: Nat,c: Canon.canonical(xs,base)) ->
    {F.Big.any(xs) == Nat.is_lt(0n,Big.value(base,xs)) : Bool}:
  match xs:
    case Nil{}: {==}
    case Con{+x,+tail}:
      (digit,+pos,rest) = c
      +p = Nat.is_lt(0n,Big.value(base,Con{x,tail}))
      Equal.trans(Bool,F.Big.any(Con{x,tail}),True{},p,any_nonempty(tail,x,base,pos,rest),Equal.sym(Bool,p,True{},pos))

def State(+base: Nat,+wb: Nat,+v: List<&2,U32>,+u: List<&2,U32>,+q: F.W4) -> Nat:
  Nat.add(Nat.mul(Word.rank(q,wb),Nat.double(Big.value(base,v))),Big.value(base,u))

def Restored(+wb: Nat,+target: Nat,+d: Nat,out: F.W4 & Bool) -> Type:
  (+quot,+sticky) = out
  Sigma<&2,&1,Nat,r => {Nat.add(Nat.mul(Word.rank(quot,wb),d),r) == target : Nat} & N.lt(r,d) & {sticky == Nat.is_lt(0n,r) : Bool}>

def retarget(+wb: Nat,+a: Nat,+b: Nat,+d: Nat,-out: F.W4 & Bool,eq: {a == b : Nat},proof: Restored(wb,a,d,out)) ->
    Restored(wb,b,d,out):
  %eq : Restored(wb,_,d,out)
  proof

def Next(+f: Nat,+k: Nat,+base: Nat,+wb: Nat,+v: List<&2,U32>) -> Type:
  @+u: List<&2,U32> -> @+q: F.W4 -> Canon.canonical(u,base) ->
    N.lt(Big.value(base,u),Nat.double(Big.value(base,v))) -> N.lt(Word.rank(q,wb),L.pow2(1n+k)) ->
    Restored(wb,Nat.mul(L.pow2(f),State(base,wb,v,u,q)),Nat.double(Big.value(base,v)),F.Div.go(f,v,u,q))

def next_target(+f: Nat,+before: Nat,+after: Nat,e: {after == Nat.double(before) : Nat}) ->
    {Nat.mul(L.pow2(f),after) == Nat.mul(L.pow2(1n+f),before) : Nat}:
  +x = L.pow2(f)
  Equal.trans(Nat,Nat.mul(x,after),Nat.mul(x,Nat.double(before)),Nat.mul(L.pow2(1n+f),before),
    Equal.cong(Nat,Nat,y => Nat.mul(x,y),after,Nat.double(before),e),
    Equal.trans(Nat,Nat.mul(x,Nat.double(before)),Nat.double(Nat.mul(x,before)),Nat.mul(Nat.double(x),before),
      Equal.sym(Nat,Nat.double(Nat.mul(x,before)),Nat.mul(x,Nat.double(before)),N.mul_double_sym(x,before)),
      Equal.sym(Nat,Nat.mul(Nat.double(x),before),Nat.double(Nat.mul(x,before)),Word.double_mul(x,before))))

def room_at(+f: Nat,+k: Nat,+ceiling: Nat,h: N.le(L.pow2(Nat.add(k,1n+f)),ceiling)) -> N.le(L.pow2(k),ceiling):
  +next = Nat.add(k,1n+f)
  +lt : N.lt(k,next) = (%N.add_zero(k) : N.lt(_,next); N.add_lt_add_left(0n,1n+f,k,{==}))
  N.le_trans(L.pow2(k),L.pow2(next),ceiling,N.le_of_lt(L.pow2(k),L.pow2(next),Field.pow2_lt(k,next,lt)),h)

def replay(+f: Nat,+k: Nat,+b: Bool,+v: List<&2,U32>,+u: List<&2,U32>,+q: F.W4,+base: Nat,+wb: Nat,
    +qb: N.lt(Word.rank(q,wb),L.pow2(k)),
    +push: {Word.rank(Word.append_bit(b,q),wb) == L.bit(b,Word.rank(q,wb)) : Nat},
    +balance: {Nat.add(Big.value(base,keep(b,u,v)),L.scale(b,Big.value(base,v))) == Big.value(base,u) : Nat},
    below: N.lt(Big.value(base,keep(b,u,v)),Big.value(base,v)),
    times: {Big.value(base,F.Big.mul1(keep(b,u,v),2,0)) == Nat.double(Big.value(base,keep(b,u,v))) : Nat} & Canon.canonical(F.Big.mul1(keep(b,u,v),2,0),base),
    go: Next(f,k,base,wb,v)) ->
    Restored(wb,Nat.mul(L.pow2(1n+f),State(base,wb,v,u,q)),Nat.double(Big.value(base,v)),
      F.Div.go(f,v,F.Big.mul1(keep(b,u,v),2,0),Word.append_bit(b,q))):
  (+twice,uc) = times
  +r = keep(b,u,v)
  +u2 = F.Big.mul1(r,2,0)
  +q2 = Word.append_bit(b,q)
  +d = Nat.double(Big.value(base,v))
  +e : {State(base,wb,v,u2,q2) == Nat.double(State(base,wb,v,u,q)) : Nat} =
    (%Equal.sym(Nat,Word.rank(q2,wb),L.bit(b,Word.rank(q,wb)),push) :
      {Nat.add(Nat.mul(_,d),Big.value(base,u2)) == Nat.double(State(base,wb,v,u,q)) : Nat}
     %Equal.sym(Nat,Big.value(base,u2),Nat.double(Big.value(base,r)),twice) :
      {Nat.add(Nat.mul(L.bit(b,Word.rank(q,wb)),d),_) == Nat.double(State(base,wb,v,u,q)) : Nat}
     conserve(b,Word.rank(q,wb),Big.value(base,v),Big.value(base,u),Big.value(base,r),balance))
  +u_fit : N.lt(Big.value(base,u2),d) =
    (%Equal.sym(Nat,Big.value(base,u2),Nat.double(Big.value(base,r)),twice) : N.lt(_,d);
     L.bit_lt_double(False{},Big.value(base,r),Big.value(base,v),below))
  +q_fit : N.lt(Word.rank(q2,wb),L.pow2(1n+k)) =
    (%Equal.sym(Nat,Word.rank(q2,wb),L.bit(b,Word.rank(q,wb)),push) : N.lt(_,L.pow2(1n+k));
     L.bit_lt_double(b,Word.rank(q,wb),L.pow2(k),qb))
  retarget(wb,Nat.mul(L.pow2(f),State(base,wb,v,u2,q2)),Nat.mul(L.pow2(1n+f),State(base,wb,v,u,q)),d,F.Div.go(f,v,u2,q2),
    next_target(f,State(base,wb,v,u,q),State(base,wb,v,u2,q2),e),go(u2,q2,uc,u_fit,q_fit))

def from_reduced(+f: Nat,+k: Nat,+b: Bool,+v: List<&2,U32>,+u: List<&2,U32>,+q: F.W4,+base: Nat,+cap: Nat,+wb: Nat,+half: Nat,
    +radix: Sub.Radix<base,cap>,word: {L.pow2(32n) == wb : Nat},half_word: {L.pow2(31n) == half : Nat},
    +qb: N.lt(Word.rank(q,wb),L.pow2(k)),room: N.le(L.pow2(Nat.add(k,1n+f)),Word.room(half,wb)),
    reduced: Reduced(base,b,Big.value(base,u),Big.value(base,v),keep(b,u,v)),go: Next(f,k,base,wb,v)) ->
    Restored(wb,Nat.mul(L.pow2(1n+f),State(base,wb,v,u,q)),Nat.double(Big.value(base,v)),
      F.Div.go(f,v,F.Big.mul1(keep(b,u,v),2,0),Word.append_bit(b,q))):
  (e,h,c) = reduced
  +qroom = N.lt_of_lt_of_le(Word.rank(q,wb),L.pow2(k),Word.room(half,wb),qb,room_at(f,k,Word.room(half,wb),room))
  replay(f,k,b,v,u,q,base,wb,qb,Word.append_exact(q,b,wb,word,Word.clear(q,wb,half,half_word,qroom)),e,h,
    Scale.doubled(keep(b,u,v),base,cap,radix,c),go)

def selected(b: Bool,+f: Nat,+v: List<&2,U32>,+u: List<&2,U32>,+q: F.W4) -> F.W4 & Bool:
  F.Txt.if(F.W4 & Bool,b,
    e => F.Div.go(f,v, F.Big.mul1(F.Big.norm(F.Big.sub(u,v,0)),2,0),F.W4.set0(F.W4.shl1(q))),
    e => F.Div.go(f,v,F.Big.mul1(u,2,0),F.W4.shl1(q)))

def select_eq(b: Bool,+f: Nat,+v: List<&2,U32>,+u: List<&2,U32>,+q: F.W4) ->
    {selected(b,f,v,u,q) == F.Div.go(f,v,F.Big.mul1(keep(b,u,v),2,0),Word.append_bit(b,q)) : F.W4 & Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def from_branch(+f: Nat,+k: Nat,+b: Bool,+v: List<&2,U32>,+u: List<&2,U32>,+q: F.W4,+base: Nat,+cap: Nat,+wb: Nat,+half: Nat,
    +radix: Sub.Radix<base,cap>,word: {L.pow2(32n) == wb : Nat},half_word: {L.pow2(31n) == half : Nat},
    qb: N.lt(Word.rank(q,wb),L.pow2(k)),room: N.le(L.pow2(Nat.add(k,1n+f)),Word.room(half,wb)),
    u_fit: N.lt(Big.value(base,u),Nat.double(Big.value(base,v))),
    actual: {Cmp.is_ge(F.Big.cmp(u,v)) == b : Bool},numeric: {Cmp.is_ge(Nat.cmp(Big.value(base,u),Big.value(base,v))) == b : Bool},
    cu: Canon.canonical(u,base),ul: Big.limbs(u,base),vl: Big.limbs(v,base),go: Next(f,k,base,wb,v)) ->
    Restored(wb,Nat.mul(L.pow2(1n+f),State(base,wb,v,u,q)),Nat.double(Big.value(base,v)),F.Div.go(1n+f,v,u,q)):
  +target = Nat.mul(L.pow2(1n+f),State(base,wb,v,u,q))
  +d = Nat.double(Big.value(base,v))
  %Equal.sym(Bool,Cmp.is_ge(F.Big.cmp(u,v)),b,actual) : Restored(wb,target,d,selected(_,f,v,u,q))
  %Equal.sym(F.W4 & Bool,selected(b,f,v,u,q),F.Div.go(f,v,F.Big.mul1(keep(b,u,v),2,0),Word.append_bit(b,q)),select_eq(b,f,v,u,q)) :
    Restored(wb,target,d,_)
  from_reduced(f,k,b,v,u,q,base,cap,wb,half,radix,word,half_word,qb,room,reduce(b,u,v,base,cap,radix,u_fit,numeric,cu,ul,vl),go)

def step(+f: Nat,+k: Nat,+v: List<&2,U32>,+u: List<&2,U32>,+q: F.W4,+base: Nat,+cap: Nat,+wb: Nat,+half: Nat,
    radix: Sub.Radix<base,cap>,word: {L.pow2(32n) == wb : Nat},half_word: {L.pow2(31n) == half : Nat},
    qb: N.lt(Word.rank(q,wb),L.pow2(k)),room: N.le(L.pow2(Nat.add(k,1n+f)),Word.room(half,wb)),
    u_fit: N.lt(Big.value(base,u),Nat.double(Big.value(base,v))),
    u_data: Canon.canonical(u,base) & Canon.canonical(u,base) & Big.limbs(u,base),
    v_data: Canon.canonical(v,base) & Big.limbs(v,base),go: Next(f,k,base,wb,v)) ->
    Restored(wb,Nat.mul(L.pow2(1n+f),State(base,wb,v,u,q)),Nat.double(Big.value(base,v)),F.Div.go(1n+f,v,u,q)):
  (u_cmp,u_rec,u_limbs) = u_data
  (v_cmp,v_limbs) = v_data
  +b = Cmp.is_ge(F.Big.cmp(u,v))
  +model = Cmp.is_ge(Nat.cmp(Big.value(base,u),Big.value(base,v)))
  from_branch(f,k,b,v,u,q,base,cap,wb,half,radix,word,half_word,qb,room,u_fit,{==},
    Equal.sym(Bool,b,model,Digit.comparison(u,v,base,u_cmp,v_cmp)),u_rec,u_limbs,v_limbs,go)

def step_with_divisor(+f: Nat,+k: Nat,+v: List<&2,U32>,+u: List<&2,U32>,+q: F.W4,+base: Nat,+cap: Nat,+wb: Nat,+half: Nat,
    radix: Sub.Radix<base,cap>,word: {L.pow2(32n) == wb : Nat},half_word: {L.pow2(31n) == half : Nat},
    qb: N.lt(Word.rank(q,wb),L.pow2(k)),room: N.le(L.pow2(Nat.add(k,1n+f)),Word.room(half,wb)),
    u_fit: N.lt(Big.value(base,u),Nat.double(Big.value(base,v))),cu: Canon.canonical(u,base),
    v_data: Canon.canonical(v,base) & Canon.canonical(v,base) & Big.limbs(v,base),
    go: Canon.canonical(v,base) -> Next(f,k,base,wb,v)) ->
    Restored(wb,Nat.mul(L.pow2(1n+f),State(base,wb,v,u,q)),Nat.double(Big.value(base,v)),F.Div.go(1n+f,v,u,q)):
  (v_cmp,v_rec,vl) = v_data
  step(f,k,v,u,q,base,cap,wb,half,radix,word,half_word,qb,room,u_fit,Digit.split(u,base,cu),(v_cmp,vl),go(v_rec))

def restoring(f: Nat,+k: Nat,+v: List<&2,U32>,+u: List<&2,U32>,+q: F.W4,+base: Nat,+cap: Nat,+wb: Nat,+half: Nat,
    +radix: Sub.Radix<base,cap>,+word: {L.pow2(32n) == wb : Nat},+half_word: {L.pow2(31n) == half : Nat},
    qb: N.lt(Word.rank(q,wb),L.pow2(k)),+room: N.le(L.pow2(Nat.add(k,f)),Word.room(half,wb)),
    u_fit: N.lt(Big.value(base,u),Nat.double(Big.value(base,v))),cu: Canon.canonical(u,base),cv: Canon.canonical(v,base)) ->
    Restored(wb,Nat.mul(L.pow2(f),State(base,wb,v,u,q)),Nat.double(Big.value(base,v)),F.Div.go(f,v,u,q)):
  match f:
    case 0n:
      (Big.value(base,u),(Equal.sym(Nat,Nat.mul(1n,State(base,wb,v,u,q)),State(base,wb,v,u,q),N.one_mul(State(base,wb,v,u,q))),u_fit,any(u,base,cu)))
    case 1n+ +p:
      step_with_divisor(p,k,v,u,q,base,cap,wb,half,radix,word,half_word,qb,room,u_fit,cu,Digit.split(v,base,cv),
        vc => +u2 => +q2 => uc => enough => qfit =>
          restoring(p,1n+k,v,u2,q2,base,cap,wb,half,radix,word,half_word,qfit,
            (%N.add_succ(k,p) : N.le(L.pow2(_),Word.room(half,wb)); room),
            enough,uc,vc))
