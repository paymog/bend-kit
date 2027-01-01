import Base
import ./json.bend as J
import ./json-hex-agreement-proof.bend as Hex
import ./json-hex-proof.bend as Form
import ./json-unicode-unit-proof.bend as U
import ./json-quote-lookahead-proof.bend as Look
import ./json-packed-short-proof.bend as Short
import ../encoding/utf8-spec.bend as Utf8
import ../encoding/utf8-arithmetic-proof.bend as A
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def or_left(b: Bool) -> {Bool.or(True{},b) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def or_right(b: Bool) -> {Bool.or(b,True{}) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def and_yes(+a: Bool,+b: Bool,l: {a == True{} : Bool},r: {b == True{} : Bool}) -> {Bool.and(a,b) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},l) : {Bool.and(_,b) == True{} : Bool}
  r

def not_yes(+b: Bool,miss: {b == False{} : Bool},hit: {b == True{} : Bool}) -> Empty:
  Hex.false_true(Equal.trans(Bool,False{},b,True{},Equal.sym(Bool,b,False{},miss),hit))

def below(+a: U32,+b: U32,no: {U32.is_le(b,a) == False{} : Bool}) -> {U32.is_lt(a,b) == True{} : Bool}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  A.u32.lt(a,b,N.lt_of_not_le(y,x,(%L.u32_is_le_nat(b,a) : {_ == False{} : Bool}; no)))

def next(+a: U32,+b: U32,+p: U32,same: {U32.sub(b,1) == p : U32},pos: {U32.is_le(1,b) == True{} : Bool},
    lo: {U32.is_lt(p,a) == True{} : Bool}) -> {U32.is_le(b,a) == True{} : Bool}:
  +x = U32.to_nat(p)
  +y = U32.to_nat(a)
  A.u32.le(b,a,(%A.prev.nat(b,p,same,pos) : N.le(_,y); N.succ_le_of_lt(x,y,A.lt.nat(p,a,lo))))

def midpoint(m: Bool,+c: U32,at: {U32.is_le(c,56319) == m : Bool},lo: {U32.is_le(55296,c) == True{} : Bool},
    hi: {U32.is_le(c,57343) == True{} : Bool},not_high: {J.is_hi(c) == False{} : Bool},not_low: {J.is_lo(c) == False{} : Bool}) -> Empty:
  match m:
    case True{}: not_yes(J.is_hi(c),not_high,and_yes(U32.is_le(55296,c),U32.is_le(c,56319),lo,at))
    case False{}: not_yes(J.is_lo(c),not_low,and_yes(U32.is_le(56320,c),U32.is_le(c,57343),next(c,56320,56319,{==},{==},below(56319,c,at)),hi))

def outside_case(lo: Bool,hi: Bool,+c: U32,lb: {U32.is_le(c,55295) == lo : Bool},rb: {U32.is_le(57344,c) == hi : Bool},
    not_high: {J.is_hi(c) == False{} : Bool},not_low: {J.is_lo(c) == False{} : Bool}) ->
    {Bool.or(U32.is_le(c,55295),U32.is_le(57344,c)) == True{} : Bool}:
  match lo hi:
    case True{} _:
      %Equal.sym(Bool,U32.is_le(c,55295),True{},lb) : {Bool.or(_,U32.is_le(57344,c)) == True{} : Bool}
      or_left(U32.is_le(57344,c))
    case False{} True{}:
      %Equal.sym(Bool,U32.is_le(57344,c),True{},rb) : {Bool.or(U32.is_le(c,55295),_) == True{} : Bool}
      or_right(U32.is_le(c,55295))
    case False{} False{}:
      Empty.absurd({Bool.or(U32.is_le(c,55295),U32.is_le(57344,c)) == True{} : Bool},
        midpoint(U32.is_le(c,56319),c,{==},next(c,55296,55295,{==},{==},below(55295,c,lb)),
          A.lt.prev(c,57344,57343,{==},{==},below(c,57344,rb)),not_high,not_low))

def outside(+c: U32,not_high: {J.is_hi(c) == False{} : Bool},not_low: {J.is_lo(c) == False{} : Bool}) ->
    {Bool.or(U32.is_le(c,55295),U32.is_le(57344,c)) == True{} : Bool}:
  outside_case(U32.is_le(c,55295),U32.is_le(57344,c),c,{==},{==},not_high,not_low)

def power_word(+n: Nat,+w: U32,same: {U32.shln(1,n) == w : U32},fit: N.lt(n,32n)) ->
    {U32.to_nat(w) == L.pow2(n) : Nat}:
  %same : {U32.to_nat(_) == L.pow2(n) : Nat}
  Field.shln_one_nat(n,fit)

# Keep the Unicode limit folded rather than normalizing its unary Nat (bendlang/bend#1071).
def word_lt(+v: U32,+w: U32,+limit: Nat,rank: {U32.to_nat(w) == limit : Nat},bound: N.lt(U32.to_nat(v),limit)) ->
    {U32.is_lt(v,w) == True{} : Bool}:
  A.u32.lt(v,w,(%Equal.sym(Nat,U32.to_nat(w),limit,rank) : N.lt(U32.to_nat(v),_); bound))

def hex_scalar(q: U.Quad,ds: U.digits(q),hi: {J.is_hi(U.value(q)) == False{} : Bool},lo: {J.is_lo(U.value(q)) == False{} : Bool}) ->
    Utf8.scalar(U.value(q)):
  U.Quad{+a,+b,+c,+d} = q
  (ha,hb,hc,hd) = ds
  +v = J.hex.val(Form.four(a,b,c,d),0)
  +below_word = word_lt(v,65536,L.pow2(16n),power_word(16n,65536,{==},{==}),Hex.four_room(a,b,c,d,ha,hb,hc,hd))
  (A.le.trans(v,65536,1114111,A.lt.le(v,65536,below_word),{==}),outside(v,hi,lo))

def short_value(tag: Short.Short) -> Utf8.scalar(J.esc.simple(Short.letter(tag))):
  match tag:
    case Short.Quote{}: ({==},{==})
    case Short.Slash{}: ({==},{==})
    case Short.ReverseSlash{}: ({==},{==})
    case Short.Backspace{}: ({==},{==})
    case Short.FormFeed{}: ({==},{==})
    case Short.LineFeed{}: ({==},{==})
    case Short.CarriageReturn{}: ({==},{==})
    case Short.Tab{}: ({==},{==})

def short_tag(+e: U32,tag: Sigma<&2,&2,Short.Short,t => {e == Short.letter(t) : U32}>) -> Utf8.scalar(J.esc.simple(e)):
  (+t,eq) = tag
  %Equal.sym(U32,e,Short.letter(t),eq) : Utf8.scalar(J.esc.simple(_))
  short_value(t)

def short_scalar(+e: U32,good: {J.is_simple(e) == True{} : Bool}) -> Utf8.scalar(J.esc.simple(e)):
  short_tag(e,Short.classify(e,good))

def gap(+hi: U32,+lo: U32,+m: U32,+eq: {U32.sub(hi,lo) == m : U32},fit: {U32.is_le(lo,hi) == True{} : Bool}) ->
    {Nat.sub(U32.to_nat(hi),U32.to_nat(lo)) == U32.to_nat(m) : Nat}:
  +a = U32.to_nat(hi)
  +b = U32.to_nat(lo)
  +v = U32.to_nat(U32.sub(hi,lo))
  Equal.trans(Nat,Nat.sub(a,b),v,U32.to_nat(m),
    Equal.sym(Nat,v,Nat.sub(a,b),L.u32_sub_nat(hi,lo,A.le.nat(lo,hi,fit))),Equal.cong(U32,Nat,U32.to_nat,U32.sub(hi,lo),m,eq))

def sub_room(+x: U32,+lo: U32,+hi: U32,+m: U32,span: {U32.sub(hi,lo) == m : U32},ordered: {U32.is_le(lo,hi) == True{} : Bool},
    start: {U32.is_le(lo,x) == True{} : Bool},end: {U32.is_le(x,hi) == True{} : Bool}) ->
    N.le(U32.to_nat(U32.sub(x,lo)),U32.to_nat(m)):
  +a = U32.to_nat(x)
  +b = U32.to_nat(lo)
  +c = U32.to_nat(hi)
  +d = U32.to_nat(m)
  +v = U32.to_nat(U32.sub(x,lo))
  %Equal.sym(Nat,v,Nat.sub(a,b),L.u32_sub_nat(x,lo,A.le.nat(lo,x,start))) : N.le(_,d)
  %gap(hi,lo,m,span,ordered) : N.le(Nat.sub(a,b),_)
  N.sub_le_sub_right(a,c,A.le.nat(x,hi,end),b)

def low_room(+x: U32,+test: {J.is_lo(x) == True{} : Bool}) -> N.le(U32.to_nat(U32.sub(x,56320)),1023n):
  +a = U32.is_le(56320,x)
  +b = U32.is_le(x,57343)
  sub_room(x,56320,57343,1023,{==},{==},Look.and_left(a,b,test),Look.and_right(a,b,test))

def high_room(+x: U32,+test: {J.is_hi(x) == True{} : Bool}) -> N.le(U32.to_nat(U32.sub(x,55296)),1023n):
  +a = U32.is_le(55296,x)
  +b = U32.is_le(x,56319)
  sub_room(x,55296,56319,1023,{==},{==},Look.and_left(a,b,test),Look.and_right(a,b,test))

def block_bound(+a: Nat,+b: Nat,+m: Nat,+bound: Nat,e: {Nat.mul(m,m) == bound : Nat},
    aa: N.lt(a,m),bb: N.lt(b,m)) -> N.lt(Nat.add(Nat.mul(a,m),b),bound):
  +p = Nat.mul(a,m)
  +q = Nat.add(p,m)
  +r = Nat.mul(1n+a,m)
  +whole = Nat.add(p,b)
  +first : N.lt(whole,r) = (%Equal.sym(Nat,r,q,N.succ_mul(a,m)) : N.lt(whole,_); N.add_lt_add_left(b,m,p,bb))
  %e : N.lt(whole,_)
  N.lt_of_lt_of_le(whole,r,Nat.mul(m,m),first,N.mul_le_mul_right(1n+a,m,m,N.succ_le_of_lt(a,m,aa)))

def radix_square(+a: Nat,+n: Nat,+m: Nat,rank: {L.pow2(n) == a : Nat},twice: {Nat.add(n,n) == m : Nat}) ->
    {Nat.mul(a,a) == L.pow2(m) : Nat}:
  %rank : {Nat.mul(_,_) == L.pow2(m) : Nat}
  %twice : {Nat.mul(L.pow2(n),L.pow2(n)) == L.pow2(_) : Nat}
  Equal.sym(Nat,L.pow2(Nat.add(n,n)),Nat.mul(L.pow2(n),L.pow2(n)),Field.pow2_add(n,n))

def payload_room(+a: U32,+b: U32,+m: U32,+max: Nat,+block: Nat,
    +next: {1n+max == U32.to_nat(m) : Nat},square: {Nat.mul(U32.to_nat(m),U32.to_nat(m)) == block : Nat},
    aa: N.le(U32.to_nat(a),max),bb: N.le(U32.to_nat(b),max)) ->
    N.lt(Nat.add(Nat.mul(U32.to_nat(a),U32.to_nat(m)),U32.to_nat(b)),block):
  +ma = U32.to_nat(m)
  +da : N.lt(U32.to_nat(a),ma) = (%next : N.lt(U32.to_nat(a),_); N.lt_succ_of_le(U32.to_nat(a),max,aa))
  +db : N.lt(U32.to_nat(b),ma) = (%next : N.lt(U32.to_nat(b),_); N.lt_succ_of_le(U32.to_nat(b),max,bb))
  block_bound(U32.to_nat(a),U32.to_nat(b),ma,block,square,da,db)

def cap_for(+i: Nat,+j: Nat,+k: Nat,+base: Nat,+block: Nat,+cap: Nat,
    e_base: {L.pow2(i) == base : Nat},+e_block: {L.pow2(j) == block : Nat},e_cap: {L.pow2(k) == cap : Nat},
    low: N.lt(i,j),high: N.lt(1n+j,k)) -> N.lt(Nat.add(base,block),cap):
  +half = L.pow2(1n+j)
  +h : N.le(base,block) = (%e_base : N.le(_,block); %e_block : N.le(L.pow2(i),_);
    N.le_of_lt(L.pow2(i),L.pow2(j),Field.pow2_lt(i,j,low)))
  +step : {Nat.add(block,block) == half : Nat} =
    (%e_block : {Nat.add(_,_) == half : Nat}; N.double_eq_add_sym(L.pow2(j)))
  +pre : N.le(Nat.add(base,block),half) = (%step : N.le(Nat.add(base,block),_); N.add_le_add_right(base,block,block,h))
  +top : N.lt(half,cap) = (%e_cap : N.lt(half,_); Field.pow2_lt(1n+j,k,high))
  N.lt_of_le_of_lt(Nat.add(base,block),half,cap,pre,top)

def join_word(+tag: U32,+m: U32,+a: U32,+b: U32) -> U32:
  U32.add(U32.add(tag,U32.mul(a,m)),b)

def join_rank(+tag: U32,+m: U32,+a: U32,+b: U32,+block: Nat,+cap: Nat,+word: {cap == L.pow2(32n) : Nat},
    fit: N.lt(Nat.add(U32.to_nat(tag),block),cap),payload: N.lt(Nat.add(Nat.mul(U32.to_nat(a),U32.to_nat(m)),U32.to_nat(b)),block)) ->
    {U32.to_nat(join_word(tag,m,a,b)) == Nat.add(U32.to_nat(tag),Nat.add(Nat.mul(U32.to_nat(a),U32.to_nat(m)),U32.to_nat(b))) : Nat}:
  +p = U32.mul(a,m)
  +mid = U32.add(tag,p)
  +t = U32.to_nat(tag)
  +x = Nat.mul(U32.to_nat(a),U32.to_nat(m))
  +y = U32.to_nat(b)
  +r = Nat.add(x,y)
  +s = Nat.add(t,x)
  +z = Nat.add(t,r)
  +le = N.add_le_add_left(x,r,t,N.le_add_right(x,y))
  +room = N.lt_trans(z,Nat.add(t,block),cap,N.add_lt_add_left(r,block,t,payload),fit)
  +mid_fit = N.lt_of_le_of_lt(s,z,cap,le,room)
  +mul_fit = N.lt_of_le_of_lt(x,s,cap,N.le_add_left(x,t),mid_fit)
  +rank : {U32.to_nat(p) == x : Nat} = L.u32_mul_nat(a,m,(%word : N.lt(x,_); mul_fit))
  +mid_ok : N.lt(Nat.add(t,U32.to_nat(p)),cap) = (%Equal.sym(Nat,U32.to_nat(p),x,rank) : N.lt(Nat.add(t,_),cap); mid_fit)
  +mid_rank : {U32.to_nat(mid) == s : Nat} =
    (%rank : {U32.to_nat(mid) == Nat.add(t,_) : Nat}; A.add.bounded(tag,p,cap,word,mid_ok))
  +out_fit : N.lt(Nat.add(U32.to_nat(mid),y),cap) =
    (%Equal.sym(Nat,U32.to_nat(mid),s,mid_rank) : N.lt(Nat.add(_,y),cap);
     %Equal.sym(Nat,Nat.add(s,y),z,N.add_assoc(t,x,y)) : N.lt(_,cap); room)
  +out = U32.to_nat(join_word(tag,m,a,b))
  Equal.trans(Nat,out,Nat.add(U32.to_nat(mid),y),z,A.add.bounded(mid,b,cap,word,out_fit),
    Equal.trans(Nat,Nat.add(U32.to_nat(mid),y),Nat.add(s,y),z,
      Equal.cong(Nat,Nat,k => Nat.add(k,y),U32.to_nat(mid),s,mid_rank),N.add_assoc(t,x,y)))

def scalar_rank(+c: U32,+base: U32,+end: U32,+max: U32,+block: Nat,+r: Nat,
    bound: N.lt(r,block),+rank: {U32.to_nat(c) == Nat.add(U32.to_nat(base),r) : Nat},
    top: {U32.to_nat(end) == Nat.add(U32.to_nat(base),block) : Nat},adj: {U32.sub(end,1) == max : U32},
    pos: {U32.is_le(1,end) == True{} : Bool},base_ge: {U32.is_le(57344,base) == True{} : Bool},
    eq_max: {max == 1114111 : U32}) -> Utf8.scalar(c):
  +t = U32.to_nat(base)
  +low : {U32.is_le(base,c) == True{} : Bool} = A.u32.le(base,c,(%Equal.sym(Nat,U32.to_nat(c),Nat.add(t,r),rank) : N.le(t,_); N.le_add_right(t,r)))
  +high : {U32.is_lt(c,end) == True{} : Bool} = A.u32.lt(c,end,
    (%Equal.sym(Nat,U32.to_nat(c),Nat.add(t,r),rank) : N.lt(_,U32.to_nat(end));
     %Equal.sym(Nat,U32.to_nat(end),Nat.add(t,block),top) : N.lt(Nat.add(t,r),_); N.add_lt_add_left(r,block,t,bound)))
  +desc : {U32.is_le(c,1114111) == True{} : Bool} = (%eq_max : {U32.is_le(c,_) == True{} : Bool}; A.lt.prev(c,end,max,adj,pos,high))
  +above = A.le.trans(57344,base,c,base_ge,low)
  (desc,(%Equal.sym(Bool,U32.is_le(57344,c),True{},above) : {Bool.or(U32.is_le(c,55295),_) == True{} : Bool}; or_right(U32.is_le(c,55295))))

def ceiling(+base: U32,+length: U32,+result: U32,+block: Nat,+cap: Nat,word: {cap == L.pow2(32n) : Nat},
    +span: {U32.to_nat(length) == block : Nat},sum: {U32.add(base,length) == result : U32},room: N.lt(Nat.add(U32.to_nat(base),block),cap)) ->
    {U32.to_nat(result) == Nat.add(U32.to_nat(base),block) : Nat}:
  +fit : N.lt(Nat.add(U32.to_nat(base),U32.to_nat(length)),cap) =
    (%Equal.sym(Nat,U32.to_nat(length),block,span) : N.lt(Nat.add(U32.to_nat(base),_),cap); room)
  +v = U32.add(base,length)
  +a = U32.to_nat(base)
  +b = U32.to_nat(length)
  Equal.trans(Nat,U32.to_nat(result),U32.to_nat(v),Nat.add(a,block),Equal.cong(U32,Nat,U32.to_nat,result,v,Equal.sym(U32,v,result,sum)),
    Equal.trans(Nat,U32.to_nat(v),Nat.add(a,b),Nat.add(a,block),A.add.bounded(base,length,cap,word,fit),
      Equal.cong(Nat,Nat,x => Nat.add(a,x),b,block,span)))

def paired_at(+tag: U32,+m: U32,+len: U32,+end: U32,+max: U32,+a: U32,+b: U32,+block: Nat,+cap: Nat,+word: {cap == L.pow2(32n) : Nat},
    +bound: N.lt(Nat.add(Nat.mul(U32.to_nat(a),U32.to_nat(m)),U32.to_nat(b)),block),
    +room: N.lt(Nat.add(U32.to_nat(tag),block),cap),length: {U32.to_nat(len) == block : Nat},
    sum: {U32.add(tag,len) == end : U32},adj: {U32.sub(end,1) == max : U32},pos: {U32.is_le(1,end) == True{} : Bool},
    tag_ge: {U32.is_le(57344,tag) == True{} : Bool},eq: {max == 1114111 : U32}) -> Utf8.scalar(join_word(tag,m,a,b)):
  +r = Nat.add(Nat.mul(U32.to_nat(a),U32.to_nat(m)),U32.to_nat(b))
  +v = join_word(tag,m,a,b)
  scalar_rank(v,tag,end,max,block,r,bound,join_rank(tag,m,a,b,block,cap,word,room,bound),
    ceiling(tag,len,end,block,cap,word,length,sum,room),adj,pos,tag_ge,eq)

def paired(+hi: U32,+lo: U32,good_hi: {J.is_hi(hi) == True{} : Bool},good_lo: {J.is_lo(lo) == True{} : Bool}) ->
    Utf8.scalar(J.join((hi,lo))):
  +a = U32.sub(hi,55296)
  +b = U32.sub(lo,56320)
  +block = L.pow2(20n)
  +cap = L.pow2(32n)
  paired_at(65536,1024,1048576,1114112,1114111,a,b,block,cap,{==},
    payload_room(a,b,1024,U32.to_nat(1023),block,A.prev.nat(1024,1023,{==},{==}),
      radix_square(U32.to_nat(1024),10n,20n,Equal.sym(Nat,U32.to_nat(1024),L.pow2(10n),power_word(10n,1024,{==},{==})),{==}),
      high_room(hi,good_hi),low_room(lo,good_lo)),
    cap_for(16n,20n,32n,U32.to_nat(65536),block,cap,
      Equal.sym(Nat,U32.to_nat(65536),L.pow2(16n),power_word(16n,65536,{==},{==})),{==},{==},{==},{==}),
    power_word(20n,1048576,{==},{==}),{==},{==},{==},{==},{==})
