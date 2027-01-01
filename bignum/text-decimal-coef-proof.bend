import Base
import ./bigint.bend as B
import ./decimal.bend as Dec
import ./magnitude-proof.bend as M
import ./text-ascii-proof.bend as Ascii
import ./text-leading-proof.bend as Leading
import ./text-decimal-scan-proof.bend as Scan
import ./text-bigint-proof.bend as Text
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def append.nil(+s: String) -> {s ++ SNil{} == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{+c,+t}:
      Equal.cong(String,String,v => SCon{c,v},t ++ SNil{},t,append.nil(t))

def append.cons(+s: String,+c: Char,+t: String) -> {(s ++ SCon{c,SNil{}}) ++ t == s ++ SCon{c,t} : String}:
  match s:
    case SNil{}: {==}
    case SCon{+h,+r}:
      Equal.cong(String,String,v => SCon{h,v},(r ++ SCon{c,SNil{}}) ++ t,r ++ SCon{c,t},append.cons(r,c,t))

def reverse.append(+s: String,+a: String,+b: String) ->
  {String.reverse.go(s,a ++ b) == String.reverse.go(s,a) ++ b : String}:
  match s:
    case SNil{}: {==}
    case SCon{c,t}: reverse.append(t,SCon{c,a},b)

def reverse.cons(+c: Char,+s: String) -> {String.reverse(SCon{c,s}) == String.reverse(s) ++ SCon{c,SNil{}} : String}:
  reverse.append(s,SNil{},SCon{c,SNil{}})

def reverse.go.inverse(+s: String,+a: String) -> {String.reverse(String.reverse.go(s,a)) == String.reverse(a) ++ s : String}:
  match s:
    case SNil{}: Equal.sym(String,String.reverse(a) ++ SNil{},String.reverse(a),append.nil(String.reverse(a)))
    case SCon{+c,+t}:
      +p : String = SCon{c,a}
      +mid = String.reverse(p) ++ t
      +right = String.reverse(a) ++ SCon{c,t}
      Equal.trans(String,String.reverse(String.reverse.go(t,p)),mid,right,reverse.go.inverse(t,p),
        Equal.trans(String,mid,(String.reverse(a) ++ SCon{c,SNil{}}) ++ t,right,
          Equal.cong(String,String,v => v ++ t,String.reverse(p),String.reverse(a) ++ SCon{c,SNil{}},reverse.cons(c,a)),
          append.cons(String.reverse(a),c,t)))

def reverse.inverse(+s: String) -> {String.reverse(String.reverse(s)) == s : String}:
  reverse.go.inverse(s,SNil{})

def reverse.more(+s: String,+h: Char,+t: String) -> Ascii.Nonempty(String.reverse.go(s,SCon{h,t})):
  match s:
    case SNil{}: Unit{}
    case SCon{c,r}: reverse.more(r,c,SCon{h,t})

def reverse.nonempty(+s: String,h: Ascii.Nonempty(s)) -> Ascii.Nonempty(String.reverse(s)):
  match s:
    case SNil{}: Empty.absurd(Ascii.Nonempty(SNil{}),h)
    case SCon{c,t}: reverse.more(t,c,SNil{})

def finish.rev(+neg: Bool,+rev: String,h: Ascii.Nonempty(rev)) -> {Dec.Decimal.read.digits(neg,rev) == Dec.Decimal.read.coef(neg,rev) : B.BigInt}:
  match rev:
    case SNil{}: Empty.absurd({Dec.Decimal.read.digits(neg,SNil{}) == Dec.Decimal.read.coef(neg,SNil{}) : B.BigInt},h)
    case SCon{c,t}: {==}

def choose(neg: Bool,u: B.BigInt) -> B.BigInt:
  match neg:
    case False{}: u
    case True{}: B.BigInt.neg(u)

def coef.part(neg: Bool,+rev: String,+u: B.BigInt,e: {B.BigInt.read(String.reverse(rev)) == Some{u} : Maybe<&2,B.BigInt>}) ->
  {Dec.Decimal.read.coef(neg,rev) == choose(neg,u) : B.BigInt}:
  match neg:
    case False{}: Equal.cong(Maybe<&2,B.BigInt>,B.BigInt,Dec.Decimal.read.abs,B.BigInt.read(String.reverse(rev)),Some{u},e)
    case True{}: Equal.cong(Maybe<&2,B.BigInt>,B.BigInt,v => B.BigInt.neg(Dec.Decimal.read.abs(v)),B.BigInt.read(String.reverse(rev)),Some{u},e)

def coeff(+neg: Bool,+s: String,+rev: String,+u: B.BigInt,h: Ascii.Nonempty(s),+e: {rev == String.reverse(s) : String},
  read: {B.BigInt.read(s) == Some{u} : Maybe<&2,B.BigInt>}) -> {Dec.Decimal.read.digits(neg,rev) == choose(neg,u) : B.BigInt}:
  +sv = String.reverse(s)
  +v = String.reverse(rev)
  +w = String.reverse(sv)
  +ee = Equal.trans(String,v,w,s,Equal.cong(String,String,String.reverse,rev,sv,e),reverse.inverse(s))
  +rp = Equal.trans(Maybe<&2,B.BigInt>,B.BigInt.read(v),B.BigInt.read(s),Some{u},Equal.cong(String,Maybe<&2,B.BigInt>,B.BigInt.read,v,s,ee),read)
  +nn : Ascii.Nonempty(rev) = (%Equal.sym(String,rev,sv,e) : Ascii.Nonempty(_); reverse.nonempty(s,h))
  Equal.trans(B.BigInt,Dec.Decimal.read.digits(neg,rev),Dec.Decimal.read.coef(neg,rev),choose(neg,u),finish.rev(neg,rev,nn),coef.part(neg,rev,u,rp))

def choose.abs(sign: Bool,+x: U32,+t: M.Limbs) -> {choose(sign,B.BigInt{False{},x <> t}) == B.BigInt{sign,x <> t} : B.BigInt}:
  match sign:
    case False{}: {==}
    case True{}: {==}

def recovered(+sign: Bool,+x: U32,+t: M.Limbs,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},lim: N.le(58n,cap),size: N.le(10000n,cap),
  +ds: M.digits(10000,x <> t),+top: M.top.ok(x <> t),+rev: String,e: {rev == Scan.collect(B.Mag.show(x <> t,""),SNil{}) : String}) ->
  {Dec.Decimal.read.digits(sign,rev) == B.BigInt{sign,x <> t} : B.BigInt}:
  +s = B.Mag.show(x <> t,"")
  +u : B.BigInt = B.BigInt{False{},x <> t}
  +rr = Equal.trans(String,rev,Scan.collect(s,SNil{}),String.reverse(s),e,Scan.collect.first(s,Leading.mag(t,x,"",ds,top)))
  Equal.trans(B.BigInt,Dec.Decimal.read.digits(sign,rev),choose(sign,u),B.BigInt{sign,x <> t},
    coeff(sign,s,rev,u,Ascii.mag.nonempty(t,x,""),rr,Text.nonempty(False{},x,t,cap,ec,lim,size,ds,top)),choose.abs(sign,x,t))
