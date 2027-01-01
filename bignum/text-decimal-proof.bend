import Base
import ./bigint.bend as B
import ./decimal.bend as Dec
import ./magnitude-proof.bend as M
import ./text-ascii-proof.bend as Ascii
import ./text-point-proof.bend as Point
import ./text-decimal-scan-proof.bend as Scan
import ./text-decimal-coef-proof.bend as Coef
import ./text-bigint-proof.bend as Text
import ./norm-top-proof.bend as Disjoint
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def encoded(+neg: Bool,+body: String) -> {Dec.Decimal.read(Dec.Decimal.show.sign(neg,body)) == Dec.Decimal.read.fin(Dec.Decimal.read.go(body,Scan.start(neg))) : Maybe<&2,Dec.Decimal>}:
  match neg:
    case False{}: {==}
    case True{}: {==}

def final.state(scale: Nat,neg: Bool,rev: String) -> Dec.Scan:
  match scale:
    case 0n: Dec.Whole{neg,rev}
    case 1n+k: Dec.Frac{neg,rev,1n+k}

def read.final(scale: Nat,+neg: Bool,+rev: String) ->
  {Dec.Decimal.read.fin(final.state(scale,neg,rev)) == Some{Dec.Decimal{Dec.Decimal.read.digits(neg,rev),scale}} : Maybe<&2,Dec.Decimal>}:
  match scale:
    case 0n: {==}
    case 1n+k: {==}

def point.cut(+s: String,+neg: Bool,+k: Nat,h: Point.Cut<Point.pad.nz(s,1n+k),1n+k,Nat.sub(String.length(Point.pad.nz(s,1n+k)),1n+k)>) ->
  {Dec.Decimal.read.go(Dec.Decimal.show.point(1n+k,s),Scan.start(neg)) == Dec.Frac{neg,Scan.collect(s,SNil{}),1n+k} : Dec.Scan}:
  Point.Cut{joined,whole,len,hd,td} = h
  +n : Nat = 1n+k
  +pad = Point.pad.nz(s,n)
  +index = Nat.sub(String.length(pad),n)
  +a = String.take(pad,index)
  +b = String.drop(pad,index)
  +dots = a ++ SCon{Chr{46},b}
  +rev = Scan.collect(a ++ b,SNil{})
  +mid = Scan.collect(pad,SNil{})
  +out = Scan.collect(s,SNil{})
  +e = Equal.trans(String,rev,mid,out,Equal.cong(String,String,w => Scan.collect(w,SNil{}),a ++ b,pad,joined),
    Scan.collect.zeros(Nat.sub(1n+n,String.length(s)),s))
  Equal.trans(Dec.Scan,Dec.Decimal.read.go(dots,Scan.start(neg)),Dec.Frac{neg,rev,n},Dec.Frac{neg,out,n},Scan.point(a,b,neg,k,hd,td,whole,len),
    Equal.cong(String,Dec.Scan,w => Dec.Frac{neg,w,n},rev,out,e))

def point(scale: Nat,+s: String,+neg: Bool,h: Ascii.All(s),nonempty: Ascii.Nonempty(s)) ->
  {Dec.Decimal.read.go(Dec.Decimal.show.point(scale,s),Scan.start(neg)) == final.state(scale,neg,Scan.collect(s,SNil{})) : Dec.Scan}:
  match scale:
    case 0n: Scan.start.whole(s,neg,h,nonempty)
    case 1n+ +k: point.cut(s,neg,k,Point.padded(s,1n+k,h))

def replay(+scale: Nat,+s: String,+neg: Bool,+coef: B.BigInt,h: Ascii.All(s),nonempty: Ascii.Nonempty(s),
  eq: {Dec.Decimal.read.digits(neg,Scan.collect(s,SNil{})) == coef : B.BigInt}) ->
  {Dec.Decimal.read(Dec.Decimal.show.sign(neg,Dec.Decimal.show.point(scale,s))) == Some{Dec.Decimal{coef,scale}} : Maybe<&2,Dec.Decimal>}:
  +body = Dec.Decimal.show.point(scale,s)
  +scan = Dec.Decimal.read.go(body,Scan.start(neg))
  +rev = Scan.collect(s,SNil{})
  +end = final.state(scale,neg,rev)
  +a = Dec.Decimal.read.fin(scan)
  +b = Dec.Decimal.read.fin(end)
  +out : Maybe<&2,Dec.Decimal> = Some{Dec.Decimal{coef,scale}}
  Equal.trans(Maybe<&2,Dec.Decimal>,Dec.Decimal.read(Dec.Decimal.show.sign(neg,body)),a,out,encoded(neg,body),
    Equal.trans(Maybe<&2,Dec.Decimal>,a,b,out,Equal.cong(Dec.Scan,Maybe<&2,Dec.Decimal>,Dec.Decimal.read.fin,scan,end,point(scale,s,neg,h,nonempty)),
      Equal.trans(Maybe<&2,Dec.Decimal>,b,Some{Dec.Decimal{Dec.Decimal.read.digits(neg,rev),scale}},out,read.final(scale,neg,rev),
        Equal.cong(B.BigInt,Maybe<&2,Dec.Decimal>,v => Some{Dec.Decimal{v,scale}},Dec.Decimal.read.digits(neg,rev),coef,eq))))

def cmp.sign(sign: Bool,+x: U32,+t: M.Limbs) -> {Cmp.is_lt(B.BigInt.cmp(B.BigInt{sign,x <> t},B.BigInt.zero())) == sign : Bool}:
  match sign:
    case False{}: {==}
    case True{}: {==}

def nonempty(+sign: Bool,+x: U32,+t: M.Limbs,+scale: Nat,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},lim: N.le(58n,cap),size: N.le(10000n,cap),
  +d: M.digits(10000,x <> t),top: M.top.ok(x <> t)) ->
  {Dec.Decimal.read(Dec.Decimal.show(Dec.Decimal{B.BigInt{sign,x <> t},scale})) == Some{Dec.Decimal{B.BigInt{sign,x <> t},scale}} : Maybe<&2,Dec.Decimal>}:
  +s = B.Mag.show(x <> t,"")
  +u : B.BigInt = B.BigInt{sign,x <> t}
  +body = Dec.Decimal.show.point(scale,s)
  %Equal.sym(Bool,Cmp.is_lt(B.BigInt.cmp(u,B.BigInt.zero())),sign,cmp.sign(sign,x,t)) :
    {Dec.Decimal.read(Dec.Decimal.show.sign(_,body)) == Some{Dec.Decimal{u,scale}} : Maybe<&2,Dec.Decimal>}
  replay(scale,s,sign,u,Ascii.mag(x <> t,"",d,Unit{}),Ascii.mag.nonempty(t,x,""),Coef.recovered(sign,x,t,cap,ec,lim,size,d,top,Scan.collect(s,SNil{}),{==}))

def zero(sign: Bool,+n: Nat,e: {sign == False{} : Bool}) ->
  {Dec.Decimal.read(Dec.Decimal.show(Dec.Decimal{B.BigInt{sign,Nil{}},n})) == Some{Dec.Decimal{B.BigInt{sign,Nil{}},n}} : Maybe<&2,Dec.Decimal>}:
  match sign:
    case False{}: replay(n,"0",False{},B.BigInt.zero(),(Ascii.Digit{0,{==},{==}},Unit{}),Unit{},{==})
    case True{}: Empty.absurd({Dec.Decimal.read(Dec.Decimal.show(Dec.Decimal{B.BigInt{True{},Nil{}},n})) == Some{Dec.Decimal{B.BigInt{True{},Nil{}},n}} : Maybe<&2,Dec.Decimal>},Disjoint.contradiction(e))

def canonical(d: Dec.Decimal) -> Data:
  Dec.Decimal{coef,_} = d
  Text.Canonical(coef)

def integer(+coef: B.BigInt,+scale: Nat,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},lim: N.le(58n,cap),size: N.le(10000n,cap),h: Text.Canonical(coef)) ->
  {Dec.Decimal.read(Dec.Decimal.show(Dec.Decimal{coef,scale})) == Some{Dec.Decimal{coef,scale}} : Maybe<&2,Dec.Decimal>}:
  match coef:
    case B.BigInt{s,Nil{}}:
      (_,e) = h
      zero(s,scale,e)
    case B.BigInt{s,+x <> +t}:
      (limbs,_) = h
      (d,top) = limbs
      nonempty(s,x,t,scale,cap,ec,lim,size,d,top)

def prove(+d: Dec.Decimal,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},lim: N.le(58n,cap),size: N.le(10000n,cap),h: canonical(d)) ->
  {Dec.Decimal.read(Dec.Decimal.show(d)) == Some{d} : Maybe<&2,Dec.Decimal>}:
  Dec.Decimal{coef,scale} = d
  integer(coef,scale,cap,ec,lim,size,h)
