import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-token-proof.bend as Token
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def digit(+d: U32,+tail: String,+o: U32,+n: Nat,h: {J.is_hex(d) == True{} : Bool}) ->
    {J.hex(P.Cur{SCon{Chr{d},tail},o,n}) == P.Ok{J.hexd(d),P.Cur{tail,U32.add(o,1),P.dec(n)}} : P.Res<U32>}:
  %Equal.sym(Bool,J.is_hex(d),True{},h) :
    {P.map.r(~U32,~U32,~(x => J.hexd(x)),P.satisfy.if(_,d,tail,o,n,"hex digit")) ==
      P.Ok{J.hexd(d),P.Cur{tail,U32.add(o,1),P.dec(n)}} : P.Res<U32>}
  {==}

def seq_ok(~B: Data,~q: P.Cur -> P.Res<B>,+c: P.Cur,+mid: P.Cur,+end: P.Cur,+x: U32,+y: B,
    a: {J.hex(c) == P.Ok{x,mid} : P.Res<U32>},b: {q(mid) == P.Ok{y,end} : P.Res<B>}) ->
    {P.seq(~U32,~B,~J.hex,~q,c) == P.Ok{(x,y),end} : P.Res<P.Both(U32,B)>}:
  %Equal.sym(P.Res<U32>,J.hex(c),P.Ok{x,mid},a) : {P.seq.a(~U32,~B,~q,_) == P.Ok{(x,y),end} : P.Res<P.Both(U32,B)>}
  Equal.cong(P.Res<B>,P.Res<P.Both(U32,B)>,r => P.seq.b(U32,B,x,r),q(mid),P.Ok{y,end},b)

def four(+a: U32,+b: U32,+c: U32,+d: U32) -> String:
  SCon{Chr{a},SCon{Chr{b},SCon{Chr{c},SCon{Chr{d},SNil{}}}}}

def text_ok(~A: Data,~p: P.Cur -> P.Res<A>,+s: String,+o: U32,+n: Nat,+end: P.Cur,+v: A,+taken: String,
    body: {p(P.Cur{s,o,n}) == P.Ok{v,end} : P.Res<A>},take: {String.take(s,U32.to_nat(U32.sub(P.off(end),o))) == taken : String}) ->
    {P.text(~A,~p,P.Cur{s,o,n}) == P.Ok{taken,end} : P.Res<String>}:
  %Equal.sym(P.Res<A>,p(P.Cur{s,o,n}),P.Ok{v,end},body) : {P.text.r(A,s,o,_) == P.Ok{taken,end} : P.Res<String>}
  Equal.cong(String,P.Res<String>,t => P.Ok{t,end},String.take(s,U32.to_nat(U32.sub(P.off(end),o))),taken,take)

def capture(+w: String,+tail: String,+o: U32,+n: Nat,distance: {U32.to_nat(U32.sub(P.off(Token.advance(w,tail,o,n)),o)) == String.length(w) : Nat}) ->
    {String.take(w ++ tail,U32.to_nat(U32.sub(P.off(Token.advance(w,tail,o,n)),o))) == w : String}:
  %Equal.sym(Nat,U32.to_nat(U32.sub(P.off(Token.advance(w,tail,o,n)),o)),String.length(w),distance) : {String.take(w ++ tail,_) == w : String}
  Token.take_prefix(w,tail)

def lex(+a: U32,+b: U32,+c: U32,+d: U32,+tail: String,+o: U32,+n: Nat,
    ha: {J.is_hex(a) == True{} : Bool},hb: {J.is_hex(b) == True{} : Bool},
    hc: {J.is_hex(c) == True{} : Bool},hd: {J.is_hex(d) == True{} : Bool},
    distance: {U32.to_nat(U32.sub(P.off(Token.advance(four(a,b,c,d),tail,o,n)),o)) == 4n : Nat}) ->
    {J.hex4(P.Cur{four(a,b,c,d) ++ tail,o,n}) == P.Ok{J.hex.val(four(a,b,c,d),0),Token.advance(four(a,b,c,d),tail,o,n)} : P.Res<U32>}:
  +w = four(a,b,c,d)
  +s = w ++ tail
  +o1 = U32.add(o,1)
  +o2 = U32.add(o1,1)
  +o3 = U32.add(o2,1)
  +n1 = P.dec(n)
  +n2 = P.dec(n1)
  +n3 = P.dec(n2)
  +last : String = SCon{Chr{d},tail}
  +cd : String = SCon{Chr{c},last}
  +bcd : String = SCon{Chr{b},cd}
  +start : P.Cur = P.Cur{s,o,n}
  +at1 : P.Cur = P.Cur{bcd,o1,n1}
  +at2 : P.Cur = P.Cur{cd,o2,n2}
  +at3 : P.Cur = P.Cur{last,o3,n3}
  +end = Token.advance(w,tail,o,n)
  +x = J.hexd(a)
  +y = J.hexd(b)
  +z = J.hexd(c)
  +t = J.hexd(d)
  +two = seq_ok(~U32,~J.hex,at2,at3,end,z,t,digit(c,last,o2,n2,hc),digit(d,tail,o3,n3,hd))
  +three = seq_ok(~P.Both(U32,U32),~(g => P.seq(~U32,~U32,~J.hex,~J.hex,g)),at1,at2,end,y,(z,t),digit(b,cd,o1,n1,hb),two)
  +all = seq_ok(~P.Both(U32,P.Both(U32,U32)),~(f => P.seq(~U32,~P.Both(U32,U32),~J.hex,~(g => P.seq(~U32,~U32,~J.hex,~J.hex,g)),f)),
    start,at1,end,x,(y,(z,t)),digit(a,bcd,o,n,ha),three)
  +text = text_ok(~P.Both(U32,P.Both(U32,P.Both(U32,U32))),~(e => P.seq(~U32,~P.Both(U32,P.Both(U32,U32)),~J.hex,
    ~(f => P.seq(~U32,~P.Both(U32,U32),~J.hex,~(g => P.seq(~U32,~U32,~J.hex,~J.hex,g)),f)),e)),
    s,o,n,end,(x,(y,(z,t))),w,all,capture(w,tail,o,n,distance))
  Equal.cong(P.Res<String>,P.Res<U32>,r => P.map.r(~String,~U32,~(s => J.hex.val(s,0)),r),
    P.text(~P.Both(U32,P.Both(U32,P.Both(U32,U32))),~(e => P.seq(~U32,~P.Both(U32,P.Both(U32,U32)),~J.hex,
      ~(f => P.seq(~U32,~P.Both(U32,U32),~J.hex,~(g => P.seq(~U32,~U32,~J.hex,~J.hex,g)),f)),e)),start),P.Ok{w,end},text)

def advance_nat(p: String,+tail: String,+o: U32,+n: Nat,+limit: Nat,+fits: N.le(limit,L.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(p),U32.to_nat(o)),limit)) ->
    {U32.to_nat(P.off(Token.advance(p,tail,o,n))) == Nat.add(String.length(p),U32.to_nat(o)) : Nat}:
  match p:
    case SNil{}: {==}
    case SCon{ch,+t}:
      +j = U32.add(o,1)
      +x = U32.to_nat(o)
      +k = String.length(t)
      +near = N.lt_of_le_of_lt(1n+x,1n+Nat.add(k,x),limit,Packed.le_add_left(x,k),bound)
      +e = Packed.add_one_nat(o,N.lt_of_lt_of_le(1n+x,limit,L.pow2(32n),near,fits))
      +next : N.lt(Nat.add(k,U32.to_nat(j)),limit) = (
        %Equal.sym(Nat,U32.to_nat(j),1n+x,e) : N.lt(Nat.add(k,_),limit)
        %Equal.sym(Nat,Nat.add(k,1n+x),1n+Nat.add(k,x),N.add_succ(k,x)) : N.lt(_,limit)
        bound)
      %N.add_succ(k,x) : {U32.to_nat(P.off(Token.advance(t,tail,j,P.dec(n)))) == _ : Nat}
      %e : {U32.to_nat(P.off(Token.advance(t,tail,j,P.dec(n)))) == Nat.add(k,_) : Nat}
      advance_nat(t,tail,j,P.dec(n),limit,fits,next)

def distance(+p: String,+tail: String,+o: U32,+n: Nat,bound: N.lt(Nat.add(U32.to_nat(o),String.length(p)),L.pow2(32n))) ->
    {U32.to_nat(U32.sub(P.off(Token.advance(p,tail,o,n)),o)) == String.length(p) : Nat}:
  +j = P.off(Token.advance(p,tail,o,n))
  +x = U32.to_nat(o)
  +y = U32.to_nat(j)
  +k = String.length(p)
  +turn : N.lt(Nat.add(k,x),L.pow2(32n)) = (%N.add_comm(x,k) : N.lt(_,L.pow2(32n)); bound)
  +exact = advance_nat(p,tail,o,n,L.pow2(32n),N.le_refl(L.pow2(32n)),turn)
  +lower : N.le(x,y) = (%Equal.sym(Nat,y,Nat.add(k,x),exact) : N.le(x,_); Packed.le_add_left(x,k))
  %Equal.sym(Nat,U32.to_nat(U32.sub(j,o)),Nat.sub(y,x),L.u32_sub_nat(j,o,lower)) : {_ == k : Nat}
  %Equal.sym(Nat,y,Nat.add(k,x),exact) : {Nat.sub(_,x) == k : Nat}
  N.add_sub_cancel(k,x)

def literal_hex(+start: P.Cur,+mid: P.Cur,+end: P.Cur,+v: U32,
    lit: {P.lit("\\u",start) == P.Ok{"\\u",mid} : P.Res<String>},
    hex: {J.hex4(mid) == P.Ok{v,end} : P.Res<U32>}) ->
    {J.esc.u(start) == P.Ok{v,end} : P.Res<U32>}:
  %Equal.sym(P.Res<String>,P.lit("\\u",start),P.Ok{"\\u",mid},lit) : {P.skip.a(~String,~U32,~J.hex4,_) == P.Ok{v,end} : P.Res<U32>}
  hex

def escape(+a: U32,+b: U32,+c: U32,+d: U32,+tail: String,+o: U32,+n: Nat,
    ha: {J.is_hex(a) == True{} : Bool},hb: {J.is_hex(b) == True{} : Bool},
    hc: {J.is_hex(c) == True{} : Bool},hd: {J.is_hex(d) == True{} : Bool},
    bound: N.lt(Nat.add(U32.to_nat(U32.add(o,2)),String.length(four(a,b,c,d))),L.pow2(32n))) ->
    {J.esc.u(P.Cur{"\\u" ++ (four(a,b,c,d) ++ tail),o,n}) ==
      P.Ok{J.hex.val(four(a,b,c,d),0),Token.advance(four(a,b,c,d),tail,U32.add(o,2),Nat.sub(n,2n))} : P.Res<U32>}:
  +w = four(a,b,c,d)
  +s = w ++ tail
  +j = U32.add(o,2)
  +k = Nat.sub(n,2n)
  +mid : P.Cur = P.Cur{s,j,k}
  +end = Token.advance(w,tail,j,k)
  +v = J.hex.val(w,0)
  literal_hex(P.Cur{"\\u" ++ s,o,n},mid,end,v,Token.literal("\\u",s,o,n),
    lex(a,b,c,d,tail,j,k,ha,hb,hc,hd,distance(w,tail,j,k,bound)))
