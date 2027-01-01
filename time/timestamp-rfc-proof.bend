import Base
import ./pure.bend as T
import ./timestamp-padding-proof.bend as P
import ./timestamp-width-proof.bend as W
import ./timestamp-fields-proof.bend as F
import ./timestamp-fraction-proof.bend as Frac
import ./timestamp-finish-proof.bend as End
import ./timestamp-pipe-proof.bend as Pipe
import ./timestamp-scan-proof.bend as S
import ./timestamp-decimal-proof.bend as A
import bend-mathlib@0.8.0.0/nat.bend as N

# Scan the higher digits first, then recover x from its quotient and final digit.
def scan(w: Nat,+x: U32,+tail: String,+h: P.fits(w,x)) ->
  {T.digits.go(w,T.field(w,x,tail),0,True{}) == Some{(x,tail)} : Maybe<&1,U32 & String>}:
  match w:
    case 0n:
      %Equal.sym(String,U32.show.go(10n,x,tail),tail,P.stop(10n,x,tail,h)) : {Some{(0,_)} == Some{(x,tail)} : Maybe<&1,U32 & String>}
      Equal.cong(U32,Maybe<&1,U32 & String>,v => Some{(v,tail)},0,x,Equal.sym(U32,x,0,P.zero(x,h)))
    case 1n+ +k:
      +q = U32.div(x,10)
      +d = U32.mod(x,10)
      +rest = S.digit(d,tail)
      +s = T.field(k,q,rest)
      +a = U32.sub(U32.add(U32.mul(q,10),U32.add(48,d)),48)
      %N.add_comm(k,1n) : {T.digits.go(_,s,0,True{}) == Some{(x,tail)} : Maybe<&1,U32 & String>}
      %Equal.sym(Maybe<&1,U32 & String>,T.digits.go(Nat.add(k,1n),s,0,True{}),S.continue(1n,T.digits.go(k,s,0,True{})),S.split(k,1n,s,0,True{})) : {_ == Some{(x,tail)} : Maybe<&1,U32 & String>}
      %Equal.sym(Maybe<&1,U32 & String>,T.digits.go(k,s,0,True{}),Some{(q,rest)},scan(k,q,rest,h)) : {S.continue(1n,_) == Some{(x,tail)} : Maybe<&1,U32 & String>}
      Equal.trans(Maybe<&1,U32 & String>,T.digits.go(1n,rest,q,True{}),Some{(a,tail)},Some{(x,tail)},
        S.step(0n,d,tail,q,A.digit(x)),Equal.cong(U32,Maybe<&1,U32 & String>,v => Some{(v,tail)},a,x,A.decimal_last(x)))

def number(+w: Nat,+x: U32,+vs: List<&2,U32>,+tail: String,h: P.fits(w,x)) ->
  {T.num(w,T.P{vs,T.field(w,x,tail)}) == Some{T.P{Con{x,vs},tail}} : Maybe<&2,T.P>}:
  Equal.cong(Maybe<&1,U32 & String>,Maybe<&2,T.P>,v => T.push(vs,v),T.digits.go(w,T.field(w,x,tail),0,True{}),Some{(x,tail)},scan(w,x,tail,h))

def n2(+x: U32,+vs: List<&2,U32>,+tail: String,h: {U32.is_lt(x,100) == True{} : Bool}) ->
  {T.num(2n,T.P{vs,T.field(2n,x,tail)}) == Some{T.P{Con{x,vs},tail}} : Maybe<&2,T.P>}:
  number(2n,x,vs,tail,W.fit_word(2n,x,100,({==},({==},{==})),h))

def replay(+y: U32,+m: U32,+d: U32,+h: U32,+mi: U32,+s: U32,+n: U32,
  v: {T.DateTime.valid(T.DateTime{T.Date{y,m,d},h,mi,s,n}) == True{} : Bool},f: F.Valid<y,m,d,h,mi,s,n>) ->
  {T.rfc3339.parse(T.DateTime.rfc3339(T.DateTime{T.Date{y,m,d},h,mi,s,n})) == Some{T.DateTime.to_instant(T.DateTime{T.Date{y,m,d},h,mi,s,n})} : Maybe<&2,T.Instant>}:
  F.Valid{hy,hm,hd,hh,hmi,hs,+hn,_} = f
  +date : T.Date = T.Date{y,m,d}
  +t : T.DateTime = T.DateTime{date,h,mi,s,n}
  +out : Maybe<&2,T.Instant> = Some{T.DateTime.to_instant(t)}
  +tail13 : String = ""
  +route13 : List<&2,Pipe.Step> = Nil{}
  +p13 : T.P = T.P{[0,0,0,n,s,mi,h,d,m,y],tail13}
  +tail12 = P.cat("Z",tail13)
  +route12 : List<&2,Pipe.Step> = Con{Pipe.Zone{},route13}
  +p12 : T.P = T.P{[n,s,mi,h,d,m,y],tail12}
  +tail11 = P.cat(T.frac(n),tail12)
  +route11 : List<&2,Pipe.Step> = Con{Pipe.Fraction{},route12}
  +p11 : T.P = T.P{[s,mi,h,d,m,y],tail11}
  +tail10 = T.field(2n,s,tail11)
  +route10 : List<&2,Pipe.Step> = Con{Pipe.Number{2n},route11}
  +p10 : T.P = T.P{[mi,h,d,m,y],tail10}
  +tail9 = P.cat(":",tail10)
  +route9 : List<&2,Pipe.Step> = Con{Pipe.Literal{58,58},route10}
  +p9 : T.P = T.P{[mi,h,d,m,y],tail9}
  +tail8 = T.field(2n,mi,tail9)
  +route8 : List<&2,Pipe.Step> = Con{Pipe.Number{2n},route9}
  +p8 : T.P = T.P{[h,d,m,y],tail8}
  +tail7 = P.cat(":",tail8)
  +route7 : List<&2,Pipe.Step> = Con{Pipe.Literal{58,58},route8}
  +p7 : T.P = T.P{[h,d,m,y],tail7}
  +tail6 = T.field(2n,h,tail7)
  +route6 : List<&2,Pipe.Step> = Con{Pipe.Number{2n},route7}
  +p6 : T.P = T.P{[d,m,y],tail6}
  +tail5 = P.cat("T",tail6)
  +route5 : List<&2,Pipe.Step> = Con{Pipe.Literal{84,116},route6}
  +p5 : T.P = T.P{[d,m,y],tail5}
  +tail4 = T.field(2n,d,tail5)
  +route4 : List<&2,Pipe.Step> = Con{Pipe.Number{2n},route5}
  +p4 : T.P = T.P{[m,y],tail4}
  +tail3 = P.cat("-",tail4)
  +route3 : List<&2,Pipe.Step> = Con{Pipe.Literal{45,45},route4}
  +p3 : T.P = T.P{[m,y],tail3}
  +tail2 = T.field(2n,m,tail3)
  +route2 : List<&2,Pipe.Step> = Con{Pipe.Number{2n},route3}
  +p2 : T.P = T.P{[y],tail2}
  +tail1 = P.cat("-",tail2)
  +route1 : List<&2,Pipe.Step> = Con{Pipe.Literal{45,45},route2}
  +p1 : T.P = T.P{[y],tail1}
  +tail0 = T.field(4n,y,tail1)
  +route0 : List<&2,Pipe.Step> = Con{Pipe.Number{4n},route1}
  +p0 : T.P = T.P{[],tail0}
  k13 = End.rfc(date,y,m,d,h,mi,s,n,{==},v)
  k12 = Pipe.hop(Pipe.Zone{},route13,True{},p12,p13,out,{==},k13)
  k11 = Pipe.hop(Pipe.Fraction{},route12,True{},p11,p12,out,Frac.fraction(n,[s,mi,h,d,m,y],hn),k12)
  k10 = Pipe.hop(Pipe.Number{2n},route11,True{},p10,p11,out,n2(s,[mi,h,d,m,y],tail11,hs),k11)
  k9 = Pipe.hop(Pipe.Literal{58,58},route10,True{},p9,p10,out,{==},k10)
  k8 = Pipe.hop(Pipe.Number{2n},route9,True{},p8,p9,out,n2(mi,[h,d,m,y],tail9,hmi),k9)
  k7 = Pipe.hop(Pipe.Literal{58,58},route8,True{},p7,p8,out,{==},k8)
  k6 = Pipe.hop(Pipe.Number{2n},route7,True{},p6,p7,out,n2(h,[d,m,y],tail7,hh),k7)
  k5 = Pipe.hop(Pipe.Literal{84,116},route6,True{},p5,p6,out,{==},k6)
  k4 = Pipe.hop(Pipe.Number{2n},route5,True{},p4,p5,out,n2(d,[m,y],tail5,hd),k5)
  k3 = Pipe.hop(Pipe.Literal{45,45},route4,True{},p3,p4,out,{==},k4)
  k2 = Pipe.hop(Pipe.Number{2n},route3,True{},p2,p3,out,n2(m,[y],tail3,hm),k3)
  k1 = Pipe.hop(Pipe.Literal{45,45},route2,True{},p1,p2,out,{==},k2)
  year = W.fit_word(4n,y,10000,({==},({==},({==},({==},{==})))),hy)
  k0 = Pipe.hop(Pipe.Number{4n},route1,True{},p0,p1,out,number(4n,y,[],tail1,year),k1)
  Equal.trans(Maybe<&2,T.Instant>,T.rfc3339.parse(tail0),Pipe.walk(route0,True{},p0),out,Pipe.rfc(tail0),k0)

def roundtrip(+y: U32,+m: U32,+d: U32,+h: U32,+mi: U32,+s: U32,+n: U32,
  +v: {T.DateTime.valid(T.DateTime{T.Date{y,m,d},h,mi,s,n}) == True{} : Bool}) ->
  {T.rfc3339.parse(T.DateTime.rfc3339(T.DateTime{T.Date{y,m,d},h,mi,s,n})) == Some{T.DateTime.to_instant(T.DateTime{T.Date{y,m,d},h,mi,s,n})} : Maybe<&2,T.Instant>}:
  replay(y,m,d,h,mi,s,n,v,F.valid(y,m,d,h,mi,s,n,v))
