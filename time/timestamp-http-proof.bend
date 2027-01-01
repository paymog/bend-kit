import Base
import ./pure.bend as T
import ./timestamp-padding-proof.bend as P
import ./timestamp-width-proof.bend as W
import ./timestamp-names-proof.bend as Names
import ./timestamp-fields-proof.bend as F
import ./timestamp-finish-proof.bend as End
import ./timestamp-pipe-proof.bend as Pipe

def replay(+y: U32,+m: U32,+d: U32,+h: U32,+mi: U32,+s: U32,
  v: {T.DateTime.valid(T.DateTime{T.Date{y,m,d},h,mi,s,0}) == True{} : Bool},f: F.Valid<y,m,d,h,mi,s,0>) ->
  {T.http_date.parse(T.DateTime.http_date(T.DateTime{T.Date{y,m,d},h,mi,s,0})) == Some{T.DateTime.to_instant(T.DateTime{T.Date{y,m,d},h,mi,s,0})} : Maybe<&2,T.Instant>}:
  F.Valid{hy,_,hd,hh,hmi,hs,_,hm} = f
  +date : T.Date = T.Date{y,m,d}
  +t : T.DateTime = T.DateTime{date,h,mi,s,0}
  +wd = U32.sub(T.Date.weekday(date),1)
  +mo = U32.sub(m,1)
  +out : Maybe<&2,T.Instant> = Some{T.DateTime.to_instant(t)}
  +tail14 : String = ""
  +route14 : List<&2,Pipe.Step> = Nil{}
  +p14 : T.P = T.P{[s,mi,h,y,mo,d,wd],tail14}
  +tail13 = P.cat(" GMT",tail14)
  +route13 : List<&2,Pipe.Step> = Con{Pipe.Prefix{" GMT"},route14}
  +p13 : T.P = T.P{[s,mi,h,y,mo,d,wd],tail13}
  +tail12 = P.cat(T.pad(s,2n),tail13)
  +route12 : List<&2,Pipe.Step> = Con{Pipe.Number{2n},route13}
  +p12 : T.P = T.P{[mi,h,y,mo,d,wd],tail12}
  +tail11 = P.cat(":",tail12)
  +route11 : List<&2,Pipe.Step> = Con{Pipe.Literal{58,58},route12}
  +p11 : T.P = T.P{[mi,h,y,mo,d,wd],tail11}
  +tail10 = P.cat(T.pad(mi,2n),tail11)
  +route10 : List<&2,Pipe.Step> = Con{Pipe.Number{2n},route11}
  +p10 : T.P = T.P{[h,y,mo,d,wd],tail10}
  +tail9 = P.cat(":",tail10)
  +route9 : List<&2,Pipe.Step> = Con{Pipe.Literal{58,58},route10}
  +p9 : T.P = T.P{[h,y,mo,d,wd],tail9}
  +tail8 = P.cat(T.pad(h,2n),tail9)
  +route8 : List<&2,Pipe.Step> = Con{Pipe.Number{2n},route9}
  +p8 : T.P = T.P{[y,mo,d,wd],tail8}
  +tail7 = P.cat(" ",tail8)
  +route7 : List<&2,Pipe.Step> = Con{Pipe.Literal{32,32},route8}
  +p7 : T.P = T.P{[y,mo,d,wd],tail7}
  +tail6 = P.cat(T.pad(y,4n),tail7)
  +route6 : List<&2,Pipe.Step> = Con{Pipe.Number{4n},route7}
  +p6 : T.P = T.P{[mo,d,wd],tail6}
  +tail5 = P.cat(" ",tail6)
  +route5 : List<&2,Pipe.Step> = Con{Pipe.Literal{32,32},route6}
  +p5 : T.P = T.P{[mo,d,wd],tail5}
  +tail4 = P.cat(T.name(T.MONTHS(),mo),tail5)
  +route4 : List<&2,Pipe.Step> = Con{Pipe.Name{T.MONTHS()},route5}
  +p4 : T.P = T.P{[d,wd],tail4}
  +tail3 = P.cat(" ",tail4)
  +route3 : List<&2,Pipe.Step> = Con{Pipe.Literal{32,32},route4}
  +p3 : T.P = T.P{[d,wd],tail3}
  +tail2 = P.cat(T.pad(d,2n),tail3)
  +route2 : List<&2,Pipe.Step> = Con{Pipe.Number{2n},route3}
  +p2 : T.P = T.P{[wd],tail2}
  +tail1 = P.cat(", ",tail2)
  +route1 : List<&2,Pipe.Step> = Con{Pipe.Prefix{", "},route2}
  +p1 : T.P = T.P{[wd],tail1}
  +tail0 = P.cat(T.name(T.WEEKDAYS(),wd),tail1)
  +route0 : List<&2,Pipe.Step> = Con{Pipe.Name{T.WEEKDAYS()},route1}
  +p0 : T.P = T.P{[],tail0}
  k14 = End.http(y,m,d,h,mi,s,wd,mo,F.month_back(m),v)
  k13 = Pipe.hop(Pipe.Prefix{" GMT"},route14,False{},p13,p14,out,Pipe.text(" GMT",[s,mi,h,y,mo,d,wd],tail14,{==}),k14)
  k12 = Pipe.hop(Pipe.Number{2n},route13,False{},p12,p13,out,W.n2(s,[mi,h,y,mo,d,wd],tail13,hs),k13)
  k11 = Pipe.hop(Pipe.Literal{58,58},route12,False{},p11,p12,out,{==},k12)
  k10 = Pipe.hop(Pipe.Number{2n},route11,False{},p10,p11,out,W.n2(mi,[h,y,mo,d,wd],tail11,hmi),k11)
  k9 = Pipe.hop(Pipe.Literal{58,58},route10,False{},p9,p10,out,{==},k10)
  k8 = Pipe.hop(Pipe.Number{2n},route9,False{},p8,p9,out,W.n2(h,[y,mo,d,wd],tail9,hh),k9)
  k7 = Pipe.hop(Pipe.Literal{32,32},route8,False{},p7,p8,out,{==},k8)
  k6 = Pipe.hop(Pipe.Number{4n},route7,False{},p6,p7,out,W.n4(y,[mo,d,wd],tail7,hy),k7)
  k5 = Pipe.hop(Pipe.Literal{32,32},route6,False{},p5,p6,out,{==},k6)
  k4 = Pipe.hop(Pipe.Name{T.MONTHS()},route5,False{},p4,p5,out,Names.month(mo,[d,wd],tail5,hm),k5)
  k3 = Pipe.hop(Pipe.Literal{32,32},route4,False{},p3,p4,out,{==},k4)
  k2 = Pipe.hop(Pipe.Number{2n},route3,False{},p2,p3,out,W.n2(d,[wd],tail3,hd),k3)
  k1 = Pipe.hop(Pipe.Prefix{", "},route2,False{},p1,p2,out,Pipe.text(", ",[wd],tail2,{==}),k2)
  k0 = Pipe.hop(Pipe.Name{T.WEEKDAYS()},route1,False{},p0,p1,out,Names.week(wd,[],tail1,F.weekday_index(date)),k1)
  Equal.trans(Maybe<&2,T.Instant>,T.http_date.parse(tail0),Pipe.walk(route0,False{},p0),out,Pipe.http(tail0),k0)

def roundtrip(+y: U32,+m: U32,+d: U32,+h: U32,+mi: U32,+s: U32,
  +v: {T.DateTime.valid(T.DateTime{T.Date{y,m,d},h,mi,s,0}) == True{} : Bool}) ->
  {T.http_date.parse(T.DateTime.http_date(T.DateTime{T.Date{y,m,d},h,mi,s,0})) == Some{T.DateTime.to_instant(T.DateTime{T.Date{y,m,d},h,mi,s,0})} : Maybe<&2,T.Instant>}:
  replay(y,m,d,h,mi,s,v,F.valid(y,m,d,h,mi,s,0,v))
