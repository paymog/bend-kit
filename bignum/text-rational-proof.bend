import Base
import ./bigint.bend as B
import ./decimal.bend as D
import ./rational.bend as R
import ./magnitude-proof.bend as M
import ./mul-kara-proof.bend as K
import ./div-one-proof.bend as One
import ./limb-injective-proof.bend as Inject
import ./order-proof.bend as O
import ./norm-top-proof.bend as Disjoint
import ./text-bigint-proof.bend as Text
import ./text-decimal-proof.bend as Decimal
import ./text-slash-proof.bend as Slash
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Env<-r: Nat,-cap: Nat> is Data:
  Env{settings: K.Settings<r,cap>, limit: Nat, half: Nat,
    limit_word: {U32.to_nat(9999) == limit : Nat}, radix_succ: {r == 1n+limit : Nat}, even: {r == Nat.mul(2n,half) : Nat}, positive: N.lt(0n,r),
    cap_word: {cap == L.pow2(32n) : Nat}, bit_budget: N.le(58n,cap), limb_budget: N.le(10000n,cap)}

def positive(d: B.BigInt) -> Data:
  match d:
    case B.BigInt{False{},x <> t}: M.Canon(10000,x <> t)
    case _: Empty

def Canonical(+x: R.Rational) -> Data:
  R.Rational{+n,+d} = x
  +Sigma<Text.Canonical(n),_ => +Sigma<positive(d),_ => {B.BigInt.gcd(n,d) == B.BigInt.one() : B.BigInt}>>

def quotient(+r: Nat,+cap: Nat,e: Env<r,cap>,+n: B.BigInt,h: Text.Canonical(n)) -> {D.Decimal.quot(B.BigInt.divmod(n,B.BigInt.one())) == n : B.BigInt}:
  Env{env,limit,half,el,er,even,pos,_,_,_} = e
  B.BigInt{+sign,+xs} = n
  (canon,hs) = h
  +pair = One.magnitude(r,cap,limit,half,env,el,er,even,pos,xs,canon)
  Equal.cong(Maybe<&1,B.BigInt & B.BigInt>,B.BigInt,D.Decimal.quot,B.BigInt.divmod(n,B.BigInt.one()),Some{(n,B.BigInt.zero())},One.signed(sign,xs,pair,hs))

def low.den(+n: B.BigInt,+d: B.BigInt,p: positive(d)) -> {D.Decimal.lowest.den(n,d) == (n,d) : B.BigInt & B.BigInt}:
  match d:
    case B.BigInt{False{},x <> t}: {==}
    case B.BigInt{False{},Nil{}}: Empty.absurd({D.Decimal.lowest.den(n,d) == (n,d) : B.BigInt & B.BigInt},p)
    case B.BigInt{True{},x <> t}: Empty.absurd({D.Decimal.lowest.den(n,d) == (n,d) : B.BigInt & B.BigInt},p)
    case B.BigInt{True{},Nil{}}: Empty.absurd({D.Decimal.lowest.den(n,d) == (n,d) : B.BigInt & B.BigInt},p)

def low.quot(+n: B.BigInt,+d: B.BigInt,en: {D.Decimal.quot(B.BigInt.divmod(n,B.BigInt.one())) == n : B.BigInt},
  ed: {D.Decimal.quot(B.BigInt.divmod(d,B.BigInt.one())) == d : B.BigInt},hp: positive(d)) ->
  {D.Decimal.lowest.by(n,d,B.BigInt.one()) == (n,d) : B.BigInt & B.BigInt}:
  %Equal.sym(B.BigInt,D.Decimal.quot(B.BigInt.divmod(n,B.BigInt.one())),n,en) : {D.Decimal.lowest.den(_,D.Decimal.quot(B.BigInt.divmod(d,B.BigInt.one()))) == (n,d) : B.BigInt & B.BigInt}
  %Equal.sym(B.BigInt,D.Decimal.quot(B.BigInt.divmod(d,B.BigInt.one())),d,ed) : {D.Decimal.lowest.den(n,_) == (n,d) : B.BigInt & B.BigInt}
  low.den(n,d,hp)

def norm(+n: B.BigInt,+d: B.BigInt,g: {B.BigInt.gcd(n,d) == B.BigInt.one() : B.BigInt},
  en: {D.Decimal.quot(B.BigInt.divmod(n,B.BigInt.one())) == n : B.BigInt},ed: {D.Decimal.quot(B.BigInt.divmod(d,B.BigInt.one())) == d : B.BigInt},hp: positive(d)) ->
  {R.Rational.norm(n,d) == R.Rational{n,d} : R.Rational}:
  %Equal.sym(B.BigInt,B.BigInt.gcd(n,d),B.BigInt.one(),g) : {R.Rational.low(D.Decimal.lowest.by(n,d,_)) == R.Rational{n,d} : R.Rational}
  Equal.cong(B.BigInt & B.BigInt,R.Rational,R.Rational.low,D.Decimal.lowest.by(n,d,B.BigInt.one()),(n,d),low.quot(n,d,en,ed,hp))

def cmp.eq(c: Cmp,+r: Nat,+ds: M.Limbs,e: {Cmp.is_eq(c) == True{} : Bool},h: O.Order(c,M.value(r,ds),M.value(r,One.one()))) ->
  {M.value(r,ds) == M.value(r,One.one()) : Nat}:
  match c:
    case EQ{}: h
    case LT{}: Empty.absurd({M.value(r,ds) == M.value(r,One.one()) : Nat},Disjoint.contradiction(Equal.sym(Bool,False{},True{},e)))
    case GT{}: Empty.absurd({M.value(r,ds) == M.value(r,One.one()) : Nat},Disjoint.contradiction(Equal.sym(Bool,False{},True{},e)))

def one.eq(+r: Nat,+ds: M.Limbs,+er: {U32.to_nat(10000) == r : Nat},+pos: N.lt(0n,r),h: M.Canon(10000,ds),
  e: {D.Decimal.is_one(B.BigInt{False{},ds}) == True{} : Bool}) -> {B.BigInt{False{},ds} == B.BigInt.one() : B.BigInt}:
  (+d,+t) = h
  +o : M.Limbs = One.one()
  +ce = O.compare(10000,r,er,pos,ds,o,d,({==},Unit{}),t,{==})
  +same = Inject.inject(10000,r,ds,o,er,pos,d,({==},Unit{}),t,{==},cmp.eq(B.Mag.cmp(ds,o),r,ds,e,ce))
  Equal.cong(M.Limbs,B.BigInt,v => B.BigInt{False{},v},ds,o,same)

def integer.text(sign: Bool,+xs: M.Limbs,h: Text.sign.ok(B.BigInt{sign,xs})) -> {D.Decimal.show(D.Decimal{B.BigInt{sign,xs},0n}) == B.BigInt.show(B.BigInt{sign,xs}) : String}:
  match sign xs:
    case False{} Nil{}: {==}
    case False{} x <> t: {==}
    case True{} x <> t: {==}
    case True{} Nil{}: Empty.absurd({"-0" == "0" : String},Disjoint.contradiction(h))

def integer.show(+n: B.BigInt,h: Text.sign.ok(n)) -> {D.Decimal.show(D.Decimal{n,0n}) == B.BigInt.show(n) : String}:
  B.BigInt{s,xs} = n
  integer.text(s,xs,h)

def integer.read(+n: B.BigInt,+nc: Text.Canonical(n),+cap: Nat,ec: {cap == L.pow2(32n) : Nat},lim: N.le(58n,cap),size: N.le(10000n,cap)) ->
  {D.Decimal.read(B.BigInt.show(n)) == Some{D.Decimal{n,0n}} : Maybe<&2,D.Decimal>}:
  (_,hs) = nc
  %integer.show(n,hs) : {D.Decimal.read(_) == Some{D.Decimal{n,0n}} : Maybe<&2,D.Decimal>}
  Decimal.prove(D.Decimal{n,0n},cap,ec,lim,size,nc)

def read.split(+s: String,+parts: List<&2,String>,out: R.Rational,e: {String.split(s,'/') == parts : List<&2,String>},
  h: {R.Rational.read.parts(parts) == Some{out} : Maybe<&2,R.Rational>}) -> {R.Rational.read(s) == Some{out} : Maybe<&2,R.Rational>}:
  %Equal.sym(List<&2,String>,String.split(s,'/'),parts,e) : {R.Rational.read.parts(_) == Some{out} : Maybe<&2,R.Rational>}
  h

def plain.result(+n: B.BigInt,e: {D.Decimal.read(B.BigInt.show(n)) == Some{D.Decimal{n,0n}} : Maybe<&2,D.Decimal>},
  h: {R.Rational.norm(n,B.BigInt.one()) == R.Rational{n,B.BigInt.one()} : R.Rational}) ->
  {R.Rational.read.parts(B.BigInt.show(n) <> Nil{}) == Some{R.Rational{n,B.BigInt.one()}} : Maybe<&2,R.Rational>}:
  %Equal.sym(Maybe<&2,D.Decimal>,D.Decimal.read(B.BigInt.show(n)),Some{D.Decimal{n,0n}},e) : {R.Rational.read.dec(_) == Some{R.Rational{n,B.BigInt.one()}} : Maybe<&2,R.Rational>}
  Equal.cong(R.Rational,Maybe<&2,R.Rational>,v => Some{v},R.Rational.norm(n,B.BigInt.one()),R.Rational{n,B.BigInt.one()},h)

def plain(+n: B.BigInt,+d: B.BigInt,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},lim: N.le(58n,cap),size: N.le(10000n,cap),
  +nc: Text.Canonical(n),+e: {d == B.BigInt.one() : B.BigInt},h: {R.Rational.norm(n,d) == R.Rational{n,d} : R.Rational}) ->
  {R.Rational.read(B.BigInt.show(n)) == Some{R.Rational{n,d}} : Maybe<&2,R.Rational>}:
  (canon,_) = nc
  +s = B.BigInt.show(n)
  +hh : {R.Rational.norm(n,B.BigInt.one()) == R.Rational{n,B.BigInt.one()} : R.Rational} = (%e : {R.Rational.norm(n,_) == R.Rational{n,_} : R.Rational}; h)
  %Equal.sym(B.BigInt,d,B.BigInt.one(),e) : {R.Rational.read(s) == Some{R.Rational{n,_}} : Maybe<&2,R.Rational>}
  read.split(s,s <> Nil{},R.Rational{n,B.BigInt.one()},Slash.alone(s,Slash.shown(n,canon)),plain.result(n,integer.read(n,nc,cap,ec,lim,size),hh))

def make.result(+n: B.BigInt,+d: B.BigInt,e: {B.BigInt.is_zero(d) == False{} : Bool},
  h: {R.Rational.norm(n,d) == R.Rational{n,d} : R.Rational}) ->
  {R.Rational.make(n,d) == Some{R.Rational{n,d}} : Maybe<&2,R.Rational>}:
  %Equal.sym(Bool,B.BigInt.is_zero(d),False{},e) : {R.Rational.make.if(_,n,d) == Some{R.Rational{n,d}} : Maybe<&2,R.Rational>}
  Equal.cong(R.Rational,Maybe<&2,R.Rational>,v => Some{v},R.Rational.norm(n,d),R.Rational{n,d},h)

def fraction.result(+a: Maybe<&2,B.BigInt>,+b: Maybe<&2,B.BigInt>,+n: B.BigInt,+d: B.BigInt,
  en: {a == Some{n} : Maybe<&2,B.BigInt>},ed: {b == Some{d} : Maybe<&2,B.BigInt>},
  h: {R.Rational.make(n,d) == Some{R.Rational{n,d}} : Maybe<&2,R.Rational>}) ->
  {R.Rational.read.frac(a,b) == Some{R.Rational{n,d}} : Maybe<&2,R.Rational>}:
  +out : Maybe<&2,R.Rational> = Some{R.Rational{n,d}}
  Equal.trans(Maybe<&2,R.Rational>,R.Rational.read.frac(a,b),R.Rational.read.frac(Some{n},b),out,
    Equal.cong(Maybe<&2,B.BigInt>,Maybe<&2,R.Rational>,v => R.Rational.read.frac(v,b),a,Some{n},en),
    Equal.trans(Maybe<&2,R.Rational>,R.Rational.read.frac(Some{n},b),R.Rational.make(n,d),out,
      Equal.cong(Maybe<&2,B.BigInt>,Maybe<&2,R.Rational>,v => R.Rational.read.frac(Some{n},v),b,Some{d},ed),h))

def fraction.split(+a: String,+b: String,+n: B.BigInt,+d: B.BigInt,ha: Slash.Clear(a),hb: Slash.Clear(b),
  en: {B.BigInt.read(a) == Some{n} : Maybe<&2,B.BigInt>},ed: {B.BigInt.read(b) == Some{d} : Maybe<&2,B.BigInt>},
  h: {R.Rational.make(n,d) == Some{R.Rational{n,d}} : Maybe<&2,R.Rational>}) ->
  {R.Rational.read(a ++ "/" ++ b) == Some{R.Rational{n,d}} : Maybe<&2,R.Rational>}:
  read.split(a ++ "/" ++ b,a <> b <> Nil{},R.Rational{n,d},Slash.fraction(a,b,ha,hb),
    fraction.result(B.BigInt.read(a),B.BigInt.read(b),n,d,en,ed,h))

def fraction(+n: B.BigInt,+d: B.BigInt,+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},+lim: N.le(58n,cap),+size: N.le(10000n,cap),
  +nc: Text.Canonical(n),+dc: Text.Canonical(d),h: {R.Rational.make(n,d) == Some{R.Rational{n,d}} : Maybe<&2,R.Rational>}) ->
  {R.Rational.read(B.BigInt.show(n) ++ "/" ++ B.BigInt.show(d)) == Some{R.Rational{n,d}} : Maybe<&2,R.Rational>}:
  (cn,_) = nc
  (cd,_) = dc
  +a = B.BigInt.show(n)
  +b = B.BigInt.show(d)
  fraction.split(a,b,n,d,Slash.shown(n,cn),Slash.shown(d,cd),
    Text.prove(n,cap,ec,lim,size,nc),Text.prove(d,cap,ec,lim,size,dc),h)

def branch(one: Bool,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},lim: N.le(58n,cap),size: N.le(10000n,cap),
  +n: B.BigInt,+d: B.BigInt,nc: Text.Canonical(n),dc: Text.Canonical(d),
  unit: {one == True{} : Bool} -> {d == B.BigInt.one() : B.BigInt},nz: {B.BigInt.is_zero(d) == False{} : Bool},
  h: {R.Rational.norm(n,d) == R.Rational{n,d} : R.Rational}) ->
  {R.Rational.read(R.Rational.show.if(one,n,d)) == Some{R.Rational{n,d}} : Maybe<&2,R.Rational>}:
  match one:
    case True{}: plain(n,d,cap,ec,lim,size,nc,unit({==}),h)
    case False{}: fraction(n,d,cap,ec,lim,size,nc,dc,make.result(n,d,nz,h))

def select(+r: Nat,+cap: Nat,env: Env<r,cap>,+n: B.BigInt,+d: B.BigInt,nc: Text.Canonical(n),dc: Text.Canonical(d),
  unit: {D.Decimal.is_one(d) == True{} : Bool} -> {d == B.BigInt.one() : B.BigInt},nz: {B.BigInt.is_zero(d) == False{} : Bool},
  h: {R.Rational.norm(n,d) == R.Rational{n,d} : R.Rational}) ->
  {R.Rational.read(R.Rational.show(R.Rational{n,d})) == Some{R.Rational{n,d}} : Maybe<&2,R.Rational>}:
  Env{_,_,_,_,_,_,_,ec,lim,size} = env
  branch(D.Decimal.is_one(d),cap,ec,lim,size,n,d,nc,dc,unit,nz,h)

def one.when(+r: Nat,+cap: Nat,env: Env<r,cap>,+xs: M.Limbs,dc: M.Canon(10000,xs),
  e: {D.Decimal.is_one(B.BigInt{False{},xs}) == True{} : Bool}) -> {B.BigInt{False{},xs} == B.BigInt.one() : B.BigInt}:
  Env{settings,_,_,_,_,_,pos,_,_,_} = env
  one.eq(r,xs,One.rad(r,cap,settings),pos,dc,e)

def reduce(+r: Nat,+cap: Nat,+env: Env<r,cap>,+n: B.BigInt,+d: B.BigInt,+nc: Text.Canonical(n),+dc: Text.Canonical(d),hp: positive(d),
  unit: {D.Decimal.is_one(d) == True{} : Bool} -> {d == B.BigInt.one() : B.BigInt},nz: {B.BigInt.is_zero(d) == False{} : Bool},
  g: {B.BigInt.gcd(n,d) == B.BigInt.one() : B.BigInt}) ->
  {R.Rational.read(R.Rational.show(R.Rational{n,d})) == Some{R.Rational{n,d}} : Maybe<&2,R.Rational>}:
  select(r,cap,env,n,d,nc,dc,unit,nz,norm(n,d,g,quotient(r,cap,env,n,nc),quotient(r,cap,env,d,dc),hp))

def finish(+r: Nat,+cap: Nat,+env: Env<r,cap>,+n: B.BigInt,+d: B.BigInt,nc: Text.Canonical(n),+dc: positive(d),
  g: {B.BigInt.gcd(n,d) == B.BigInt.one() : B.BigInt}) ->
  {R.Rational.read(R.Rational.show(R.Rational{n,d})) == Some{R.Rational{n,d}} : Maybe<&2,R.Rational>}:
  match d:
    case B.BigInt{False{},+x <> +t}:
      (+digits,+top) = dc
      reduce(r,cap,env,n,B.BigInt{False{},x <> t},nc,((digits,top),Unit{}),(digits,top),e => one.when(r,cap,env,x <> t,(digits,top),e),{==},g)
    case B.BigInt{False{},Nil{}}: Empty.absurd({R.Rational.read(R.Rational.show(R.Rational{n,d})) == Some{R.Rational{n,d}} : Maybe<&2,R.Rational>},dc)
    case B.BigInt{True{},x <> t}: Empty.absurd({R.Rational.read(R.Rational.show(R.Rational{n,d})) == Some{R.Rational{n,d}} : Maybe<&2,R.Rational>},dc)
    case B.BigInt{True{},Nil{}}: Empty.absurd({R.Rational.read(R.Rational.show(R.Rational{n,d})) == Some{R.Rational{n,d}} : Maybe<&2,R.Rational>},dc)

def prove(+x: R.Rational,+r: Nat,+cap: Nat,env: Env<r,cap>,h: Canonical(x)) ->
  {R.Rational.read(R.Rational.show(x)) == Some{x} : Maybe<&2,R.Rational>}:
  R.Rational{n,d} = x
  (nc,rest) = h
  (dc,g) = rest
  finish(r,cap,env,n,d,nc,dc,g)
