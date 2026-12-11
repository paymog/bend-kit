import Base
import ./decimal.bend as Dec
import ./text-ascii-proof.bend as Ascii
import ./text-leading-proof.bend as Leading
import bend-mathlib@0.8.0.0/nat.bend as N

def classify(+c: U32,d: Ascii.Digit<c>) -> {Dec.Decimal.class(c) == Dec.Digit{c} : Dec.Class}:
  Ascii.Digit{+w,h,e} = d
  %Equal.sym(U32,c,U32.add(48,w),e) : {Dec.Decimal.class(_) == Dec.Digit{_} : Dec.Class}
  Ascii.digit.elim(x => {Dec.Decimal.class(U32.add(48,x)) == Dec.Digit{U32.add(48,x)} : Dec.Class},
    w,h,{==},{==},{==},{==},{==},{==},{==},{==},{==},{==})

def collect(s: String,+ds: String) -> String:
  match s:
    case SNil{}: ds
    case SCon{Chr{c},t}: collect(t,Dec.Decimal.read.push(c,ds))

def collect.append(+whole: String,+frac: String,+ds: String) -> {collect(frac,collect(whole,ds)) == collect(whole ++ frac,ds) : String}:
  match whole:
    case SNil{}: {==}
    case SCon{Chr{c},t}: collect.append(t,frac,Dec.Decimal.read.push(c,ds))

def collect.nonempty(+s: String,+c: Char,+tail: String) ->
  {collect(s,SCon{c,tail}) == String.reverse.go(s,SCon{c,tail}) : String}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{a},t}: collect.nonempty(t,Chr{a},SCon{c,tail})

def collect.first(+s: String,h: Leading.First(s)) -> {collect(s,SNil{}) == String.reverse(s) : String}:
  match s:
    case SNil{}: Empty.absurd({SNil{} == SNil{} : String},h)
    case SCon{Chr{c},+t}:
      %Equal.sym(Bool,U32.is_eq(c,48),False{},h) : {collect(t,Dec.Decimal.read.lead(_,c)) == String.reverse.go(t,SCon{Chr{c},SNil{}}) : String}
      collect.nonempty(t,Chr{c},SNil{})

def collect.zeros(k: Nat,+s: String) -> {collect(String.repeat("0",k) ++ s,SNil{}) == collect(s,SNil{}) : String}:
  match k:
    case 0n: {==}
    case 1n+p: collect.zeros(p,s)

def whole(+s: String,+neg: Bool,+rev: String,h: Ascii.All(s)) ->
  {Dec.Decimal.read.go(s,Dec.Whole{neg,rev}) == Dec.Whole{neg,collect(s,rev)} : Dec.Scan}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c},+t}:
      (head,tail) = h
      %Equal.sym(Dec.Class,Dec.Decimal.class(c),Dec.Digit{c},classify(c,head)) :
        {Dec.Decimal.read.go(t,Dec.Decimal.read.step(Dec.Whole{neg,rev},_)) == Dec.Whole{neg,collect(t,Dec.Decimal.read.push(c,rev))} : Dec.Scan}
      whole(t,neg,Dec.Decimal.read.push(c,rev),tail)

def frac(+s: String,+neg: Bool,+rev: String,+scale: Nat,h: Ascii.All(s)) ->
  {Dec.Decimal.read.go(s,Dec.Frac{neg,rev,scale}) == Dec.Frac{neg,collect(s,rev),Nat.add(String.length(s),scale)} : Dec.Scan}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c},+t}:
      (head,tail) = h
      +len = String.length(t)
      +a = Nat.add(len,1n+scale)
      +b : Nat = 1n+Nat.add(len,scale)
      %Equal.sym(Dec.Class,Dec.Decimal.class(c),Dec.Digit{c},classify(c,head)) :
        {Dec.Decimal.read.go(t,Dec.Decimal.read.step(Dec.Frac{neg,rev,scale},_)) == Dec.Frac{neg,collect(t,Dec.Decimal.read.push(c,rev)),b} : Dec.Scan}
      +ds = Dec.Decimal.read.push(c,rev)
      Equal.trans(Dec.Scan,Dec.Decimal.read.go(t,Dec.Frac{neg,ds,1n+scale}),Dec.Frac{neg,collect(t,ds),a},Dec.Frac{neg,collect(t,ds),b},
        frac(t,neg,ds,1n+scale,tail),Equal.cong(Nat,Dec.Scan,n => Dec.Frac{neg,collect(t,ds),n},a,b,N.add_succ(len,scale)))

def start(neg: Bool) -> Dec.Scan:
  match neg:
    case False{}: Dec.Begin{}
    case True{}: Dec.Signed{True{}}

def start.digit(neg: Bool,+c: U32) ->
  {Dec.Decimal.read.step(start(neg),Dec.Digit{c}) == Dec.Whole{neg,Dec.Decimal.read.push(c,SNil{})} : Dec.Scan}:
  match neg:
    case False{}: {==}
    case True{}: {==}

def start.whole(+s: String,+neg: Bool,h: Ascii.All(s),n: Ascii.Nonempty(s)) ->
  {Dec.Decimal.read.go(s,start(neg)) == Dec.Whole{neg,collect(s,SNil{})} : Dec.Scan}:
  match s:
    case SNil{}: Empty.absurd({start(neg) == Dec.Whole{neg,SNil{}} : Dec.Scan},n)
    case SCon{Chr{+c},+t}:
      (hd,dt) = h
      +ds = Dec.Decimal.read.push(c,SNil{})
      %Equal.sym(Dec.Class,Dec.Decimal.class(c),Dec.Digit{c},classify(c,hd)) :
        {Dec.Decimal.read.go(t,Dec.Decimal.read.step(start(neg),_)) == Dec.Whole{neg,collect(t,ds)} : Dec.Scan}
      %Equal.sym(Dec.Scan,Dec.Decimal.read.step(start(neg),Dec.Digit{c}),Dec.Whole{neg,ds},start.digit(neg,c)) :
        {Dec.Decimal.read.go(t,_) == Dec.Whole{neg,collect(t,ds)} : Dec.Scan}
      whole(t,neg,ds,dt)

def dot.frac(+s: String,+neg: Bool,+rev: String,h: Ascii.All(s),n: Ascii.Nonempty(s)) ->
  {Dec.Decimal.read.go(s,Dec.Dot{neg,rev}) == Dec.Frac{neg,collect(s,rev),String.length(s)} : Dec.Scan}:
  match s:
    case SNil{}: Empty.absurd({Dec.Dot{neg,rev} == Dec.Frac{neg,rev,0n} : Dec.Scan},n)
    case SCon{Chr{+c},+t}:
      (hd,dt) = h
      +ds = Dec.Decimal.read.push(c,rev)
      +l = String.length(t)
      +total : Nat = 1n+l
      %Equal.sym(Dec.Class,Dec.Decimal.class(c),Dec.Digit{c},classify(c,hd)) :
        {Dec.Decimal.read.go(t,Dec.Decimal.read.step(Dec.Dot{neg,rev},_)) == Dec.Frac{neg,collect(t,ds),total} : Dec.Scan}
      Equal.trans(Dec.Scan,Dec.Decimal.read.go(t,Dec.Frac{neg,ds,1n}),Dec.Frac{neg,collect(t,ds),Nat.add(l,1n)},Dec.Frac{neg,collect(t,ds),total},frac(t,neg,ds,1n,dt),
        Equal.cong(Nat,Dec.Scan,a => Dec.Frac{neg,collect(t,ds),a},Nat.add(l,1n),total,Equal.trans(Nat,Nat.add(l,1n),1n+Nat.add(l,0n),total,N.add_succ(l,0n),Equal.cong(Nat,Nat,k => 1n+k,Nat.add(l,0n),l,N.add_zero(l)))))

def run.append(+a: String,+b: String,+s: Dec.Scan) ->
  {Dec.Decimal.read.go(a ++ b,s) == Dec.Decimal.read.go(b,Dec.Decimal.read.go(a,s)) : Dec.Scan}:
  match a:
    case SNil{}: {==}
    case SCon{Chr{c},t}: run.append(t,b,Dec.Decimal.read.step(s,Dec.Decimal.class(c)))

def nonempty(+s: String,+k: Nat,e: {String.length(s) == 1n+k : Nat}) -> Ascii.Nonempty(s):
  match s:
    case SNil{}: Empty.absurd(Ascii.Nonempty(SNil{}),N.lt_zero(0n)((%Equal.sym(Nat,0n,1n+k,e) : N.lt(0n,_); {==})))
    case SCon{c,t}: Unit{}

def point(+a: String,+b: String,+neg: Bool,+k: Nat,ha: Ascii.All(a),hb: Ascii.All(b),n: Ascii.Nonempty(a),+e: {String.length(b) == 1n+k : Nat}) ->
  {Dec.Decimal.read.go(a ++ SCon{Chr{46},b},start(neg)) == Dec.Frac{neg,collect(a ++ b,SNil{}),1n+k} : Dec.Scan}:
  +dot : String = SCon{Chr{46},b}
  +acc = collect(a,SNil{})
  +s0 = Dec.Decimal.read.go(a,start(neg))
  +mid = Dec.Decimal.read.go(dot,s0)
  +s1 : Dec.Scan = Dec.Whole{neg,acc}
  +next = Dec.Decimal.read.go(b,Dec.Dot{neg,acc})
  +l = String.length(b)
  +t : Dec.Scan = Dec.Frac{neg,collect(b,acc),l}
  +out : Dec.Scan = Dec.Frac{neg,collect(a ++ b,SNil{}),1n+k}
  +step = Equal.trans(Dec.Scan,mid,next,out,Equal.cong(Dec.Scan,Dec.Scan,v => Dec.Decimal.read.go(dot,v),s0,s1,start.whole(a,neg,ha,n)),
    Equal.trans(Dec.Scan,next,t,out,dot.frac(b,neg,acc,hb,nonempty(b,k,e)),
      Equal.trans(Dec.Scan,t,Dec.Frac{neg,collect(b,acc),1n+k},out,Equal.cong(Nat,Dec.Scan,u => Dec.Frac{neg,collect(b,acc),u},l,1n+k,e),
        Equal.cong(String,Dec.Scan,u => Dec.Frac{neg,u,1n+k},collect(b,acc),collect(a ++ b,SNil{}),collect.append(a,b,SNil{})))))
  Equal.trans(Dec.Scan,Dec.Decimal.read.go(a ++ dot,start(neg)),mid,out,run.append(a,dot,start(neg)),step)
