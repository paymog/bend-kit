import Base
import ./json.bend as J
import ./json-token-proof.bend as Token
import ./json-hex-proof.bend as Hex
import bend-kit-json@0.7.3.3/json.bend as Ref
import ../bytes/canonical-model.bend as BoolProof
import ../bits/field-proof.bend as Field
import ../bytes/append-proof.bend as Packed
import ../json/hub/string-scan-proof.bend as ReferenceScan
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def impossible(b: Bool) -> Type:
  match b:
    case False{}: Unit
    case True{}: Empty

def false_true(h: {False{} == True{} : Bool}) -> Empty:
  %h : impossible(_)
  Unit{}

def accepted_digit(d: Bool,lo: Bool,hi: Bool,+c: U32,ok: {Bool.or(d,Bool.or(lo,hi)) == True{} : Bool}) ->
    {Bool.pick(U32,d,U32.sub(c,48),Bool.pick(U32,lo,U32.sub(c,87),Bool.pick(U32,hi,U32.sub(c,55),99))) ==
      Bool.pick(U32,d,U32.sub(c,48),Bool.pick(U32,lo,U32.sub(c,87),U32.sub(c,55))) : U32}:
  match d lo hi:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}:
      Empty.absurd({99 == U32.sub(c,55) : U32},false_true(ok))

def digit(+c: U32,h: {J.is_hex(c) == True{} : Bool}) -> {Ref.hexd(c) == J.hexd(c) : U32}:
  accepted_digit(J.is_digit(c),Bool.and(U32.is_le(97,c),U32.is_le(c,102)),Bool.and(U32.is_le(65,c),U32.is_le(c,70)),c,h)

def reference(s: String,+acc: U32) -> U32:
  match s:
    case SNil{}: acc
    case SCon{Chr{+c},t}: reference(t,U32.add(U32.mul(acc,16),Ref.hexd(c)))

def fold(s: String,+acc: U32,accepted: Token.All(~J.is_hex,s)) -> {reference(s,acc) == J.hex.val(s,acc) : U32}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c},+t}:
      (ok,rest) = accepted
      +old = U32.mul(acc,16)
      %digit(c,ok) : {reference(t,U32.add(old,Ref.hexd(c))) == J.hex.val(t,U32.add(old,_)) : U32}
      fold(t,U32.add(old,Ref.hexd(c)),rest)

def count4(+a: U32,+b: U32,+c: U32,+d: U32,
    ha: {J.is_hex(a) == True{} : Bool},hb: {J.is_hex(b) == True{} : Bool},hc: {J.is_hex(c) == True{} : Bool},hd: {J.is_hex(d) == True{} : Bool}) ->
    {reference(Hex.four(a,b,c,d),0) == J.hex.val(Hex.four(a,b,c,d),0) : U32}:
  fold(Hex.four(a,b,c,d),0,(ha,hb,hc,hd,Unit{}))

def word_le(+a: U32,+b: U32,h: {U32.is_le(a,b) == True{} : Bool}) -> N.le(U32.to_nat(a),U32.to_nat(b)):
  %L.u32_is_le_nat(a,b) : {_ == True{} : Bool}
  h

def nibble_sub(+v: U32,+a: U32,+b: U32,lo: N.le(U32.to_nat(a),U32.to_nat(v)),hi: {U32.is_le(v,b) == True{} : Bool},
    span: N.lt(Nat.sub(U32.to_nat(b),U32.to_nat(a)),16n)) -> N.lt(U32.to_nat(U32.sub(v,a)),16n):
  +x = U32.to_nat(v)
  +m = U32.to_nat(a)
  +n = U32.to_nat(b)
  %Equal.sym(Nat,U32.to_nat(U32.sub(v,a)),Nat.sub(x,m),L.u32_sub_nat(v,a,lo)) : N.lt(_,16n)
  N.lt_of_le_of_lt(Nat.sub(x,m),Nat.sub(n,m),16n,N.sub_le_sub_right(x,n,word_le(v,b,hi),m),span)

def form(d: Bool,lo: Bool,hi: Bool,+c: U32,
    dec: {d == True{} : Bool} -> N.lt(U32.to_nat(U32.sub(c,48)),16n),
    lower: {lo == True{} : Bool} -> N.lt(U32.to_nat(U32.sub(c,87)),16n),
    upper: {hi == True{} : Bool} -> N.lt(U32.to_nat(U32.sub(c,55)),16n),
    ok: {Bool.or(d,Bool.or(lo,hi)) == True{} : Bool}) ->
    N.lt(U32.to_nat(Bool.pick(U32,d,U32.sub(c,48),Bool.pick(U32,lo,U32.sub(c,87),U32.sub(c,55)))),16n):
  match d lo hi:
    case True{} _ _: dec({==})
    case False{} True{} _: lower({==})
    case False{} False{} True{}: upper({==})
    case False{} False{} False{}: Empty.absurd(N.lt(U32.to_nat(U32.sub(c,55)),16n),false_true(ok))

def range(+c: U32,ok: {J.is_hex(c) == True{} : Bool}) -> N.lt(U32.to_nat(J.hexd(c)),16n):
  +da = U32.is_le(48,c)
  +db = U32.is_le(c,57)
  +la = U32.is_le(97,c)
  +lb = U32.is_le(c,102)
  +ua = U32.is_le(65,c)
  +ub = U32.is_le(c,70)
  form(Bool.and(da,db),Bool.and(la,lb),Bool.and(ua,ub),c,
    +h => nibble_sub(c,48,57,word_le(48,c,BoolProof.and_left(da,db,h)),BoolProof.and_right(da,db,h),{==}),
    +h => nibble_sub(c,87,102,N.le_trans(U32.to_nat(87),U32.to_nat(97),U32.to_nat(c),{==},
      word_le(97,c,BoolProof.and_left(la,lb,h))),BoolProof.and_right(la,lb,h),{==}),
    +h => nibble_sub(c,55,70,N.le_trans(U32.to_nat(55),U32.to_nat(65),U32.to_nat(c),{==},
      word_le(65,c,BoolProof.and_left(ua,ub,h))),BoolProof.and_right(ua,ub,h),{==}),ok)

def shift_literal(+word: U32,+k: Nat,same: {word == U32.shln(1,k) : U32},lt32: N.lt(k,32n)) ->
    {U32.to_nat(word) == L.pow2(k) : Nat}:
  %Equal.sym(U32,word,U32.shln(1,k),same) : {U32.to_nat(_) == L.pow2(k) : Nat}
  Field.shln_one_nat(k,lt32)

def nat_not_equal(a: Nat,b: Nat,h: N.lt(a,b)) -> {Nat.is_eq(a,b) == False{} : Bool}:
  match a b:
    case 0n 0n: Empty.absurd({True{} == False{} : Bool},false_true(h))
    case 0n 1n+y: {==}
    case 1n+x 0n: {==}
    case 1n+x 1n+y: nat_not_equal(x,y,h)

def not_equal(+x: U32,+y: U32,lt: N.lt(U32.to_nat(x),U32.to_nat(y))) -> {U32.is_eq(x,y) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_eq(x,y),Nat.is_eq(U32.to_nat(x),U32.to_nat(y)),L.u32_is_eq_nat(x,y)) : {_ == False{} : Bool}
  nat_not_equal(U32.to_nat(x),U32.to_nat(y),lt)

def push(+x: U32,+y: U32) -> U32:
  U32.add(U32.mul(x,16),y)

def word_add(+m: U32,+y: U32,+product: Nat,+limit: Nat,ex: {U32.to_nat(m) == product : Nat},
    bound: N.lt(Nat.add(product,U32.to_nat(y)),limit),fit: N.le(limit,L.pow2(32n))) -> N.lt(U32.to_nat(U32.add(m,y)),limit):
  +b : N.lt(Nat.add(U32.to_nat(m),U32.to_nat(y)),limit) = (
    %Equal.sym(Nat,U32.to_nat(m),product,ex) : N.lt(Nat.add(_,U32.to_nat(y)),limit)
    bound)
  +sum = Nat.add(U32.to_nat(m),U32.to_nat(y))
  %Equal.sym(Nat,U32.to_nat(U32.add(m,y)),sum,L.u32_add_nat(m,y,N.lt_of_lt_of_le(sum,limit,L.pow2(32n),b,fit))) : N.lt(_,limit)
  b

def grow(+x: Nat,+r: Nat,+b: Nat,+z: Nat,h: N.lt(x,b),hr: N.lt(r,16n),ez: {Nat.mul(b,16n) == z : Nat}) ->
    N.lt(Nat.add(Nat.mul(x,16n),r),z):
  +p = Nat.mul(x,16n)
  +limit = Nat.mul(1n+x,16n)
  +lo : N.lt(Nat.add(p,r),limit) = (
    %Equal.sym(Nat,limit,Nat.add(p,16n),N.succ_mul(x,16n)) : N.lt(Nat.add(p,r),_)
    N.add_lt_add_left(r,16n,p,hr))
  %ez : N.lt(Nat.add(p,r),_)
  N.lt_of_lt_of_le(Nat.add(p,r),limit,Nat.mul(b,16n),lo,N.mul_le_mul_right(1n+x,b,16n,N.succ_le_of_lt(x,b,h)))

def mul_exact(+x: U32,+y: U32,+n: Nat,+word: {U32.to_nat(y) == n : Nat},h: N.lt(Nat.mul(U32.to_nat(x),n),L.pow2(32n))) ->
    {U32.to_nat(U32.mul(x,y)) == Nat.mul(U32.to_nat(x),n) : Nat}:
  +v = U32.to_nat(x)
  %word : {U32.to_nat(U32.mul(x,y)) == Nat.mul(v,_) : Nat}
  L.u32_mul_nat(x,y,(%Equal.sym(Nat,U32.to_nat(y),n,word) : N.lt(Nat.mul(v,_),L.pow2(32n)); h))

def push_room(+x: U32,+y: U32,+width: Nat,h: N.lt(U32.to_nat(x),L.pow2(width)),digit_bound: N.lt(U32.to_nat(y),16n),
    +fit: N.le(L.pow2(Nat.add(width,4n)),L.pow2(32n))) -> N.lt(U32.to_nat(push(x,y)),L.pow2(Nat.add(width,4n))):
  +bound = L.pow2(Nat.add(width,4n))
  +p = Nat.mul(U32.to_nat(x),16n)
  +r = U32.to_nat(y)
  +radix = Equal.sym(Nat,bound,Nat.mul(L.pow2(width),16n),Field.pow2_add(width,4n))
  +room = grow(U32.to_nat(x),r,L.pow2(width),bound,h,digit_bound,radix)
  +mul_room = N.lt_of_le_of_lt(p,Nat.add(p,r),bound,N.le_add_right(p,r),room)
  +exact = mul_exact(x,16,16n,{==},N.lt_of_lt_of_le(p,bound,L.pow2(32n),mul_room,fit))
  word_add(U32.mul(x,16),y,p,bound,exact,room,fit)

def not_equal_bounded(+x: U32,+y: U32,+limit: Nat,eq: {U32.to_nat(y) == limit : Nat},
    lt: N.lt(U32.to_nat(x),limit)) -> {U32.is_eq(x,y) == False{} : Bool}:
  not_equal(x,y,(%Equal.sym(Nat,U32.to_nat(y),limit,eq) : N.lt(U32.to_nat(x),_); lt))

def safe_step(+x: U32,+c: U32,+y: U32,eq: {Ref.hexd(c) == y : U32},hr: N.lt(U32.to_nat(y),16n),
    hx: N.lt(U32.to_nat(x),L.pow2(16n))) -> {ReferenceScan.hstep(x,c) == push(x,y) : U32}:
  %Equal.sym(U32,Ref.hexd(c),y,eq) :
    {Bool.pick(U32,Bool.or(U32.is_eq(_,99),U32.is_eq(x,65536)),65536,push(x,_)) == push(x,y) : U32}
  +noninvalid = not_equal(y,99,N.lt_of_lt_of_le(U32.to_nat(y),16n,U32.to_nat(99),hr,{==}))
  +nonoverflow = not_equal_bounded(x,65536,L.pow2(16n),shift_literal(65536,16n,{==},{==}),hx)
  %Equal.sym(Bool,U32.is_eq(y,99),False{},noninvalid) : {Bool.pick(U32,Bool.or(_,U32.is_eq(x,65536)),65536,push(x,y)) == push(x,y) : U32}
  %Equal.sym(Bool,U32.is_eq(x,65536),False{},nonoverflow) : {Bool.pick(U32,Bool.or(False{},_),65536,push(x,y)) == push(x,y) : U32}
  {==}

def step(+x: U32,+c: U32,+width: Nat,room: N.lt(U32.to_nat(x),L.pow2(width)),room16: N.le(width,16n),
    +valid: {J.is_hex(c) == True{} : Bool}) -> {ReferenceScan.hstep(x,c) == push(x,J.hexd(c)) : U32}:
  safe_step(x,c,J.hexd(c),digit(c,valid),range(c,valid),
    N.lt_of_lt_of_le(U32.to_nat(x),L.pow2(width),L.pow2(16n),room,Packed.pow2_le(width,16n,room16)))

def room(+x: U32,+c: U32,+width: Nat,h: N.lt(U32.to_nat(x),L.pow2(width)),
    fit: N.le(Nat.add(width,4n),32n),valid: {J.is_hex(c) == True{} : Bool}) ->
    N.lt(U32.to_nat(push(x,J.hexd(c))),L.pow2(Nat.add(width,4n))):
  push_room(x,J.hexd(c),width,h,range(c,valid),Packed.pow2_le(Nat.add(width,4n),32n,fit))

def four_actual(+a: U32,+b: U32,+c: U32,+d: U32,
    +ha: {J.is_hex(a) == True{} : Bool},+hb: {J.is_hex(b) == True{} : Bool},
    +hc: {J.is_hex(c) == True{} : Bool},hd: {J.is_hex(d) == True{} : Bool}) ->
    {ReferenceScan.hexval(a,b,c,d) == J.hex.val(Hex.four(a,b,c,d),0) : U32}:
  +x = push(0,J.hexd(a))
  +y = push(x,J.hexd(b))
  +z = push(y,J.hexd(c))
  +ra = room(0,a,0n,{==},{==},ha)
  +rb = room(x,b,4n,ra,{==},hb)
  +rc = room(y,c,8n,rb,{==},hc)
  +goal = J.hex.val(Hex.four(a,b,c,d),0)
  %Equal.sym(U32,ReferenceScan.hstep(0,a),x,step(0,a,0n,{==},{==},ha)) :
    {ReferenceScan.hstep(ReferenceScan.hstep(ReferenceScan.hstep(_,b),c),d) == goal : U32}
  %Equal.sym(U32,ReferenceScan.hstep(x,b),y,step(x,b,4n,ra,{==},hb)) :
    {ReferenceScan.hstep(ReferenceScan.hstep(_,c),d) == goal : U32}
  %Equal.sym(U32,ReferenceScan.hstep(y,c),z,step(y,c,8n,rb,{==},hc)) :
    {ReferenceScan.hstep(_,d) == goal : U32}
  step(z,d,12n,rc,{==},hd)

def packed(+a: U32,+b: U32,+c: U32,+d: U32,+rest: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+j: U32,
    cur: Scan.Cur(a <> b <> c <> d <> rest,t,n,j),
    ha: {J.is_hex(a) == True{} : Bool},hb: {J.is_hex(b) == True{} : Bool},
    hc: {J.is_hex(c) == True{} : Bool},hd: {J.is_hex(d) == True{} : Bool}) ->
    {Ref.hex4.b(Tree.reify(U32,t),n,j) == (Tree.reify(U32,t),J.hex.val(Hex.four(a,b,c,d),0)) : Array<U32> & U32}:
  %four_actual(a,b,c,d,ha,hb,hc,hd) : {Ref.hex4.b(Tree.reify(U32,t),n,j) == (Tree.reify(U32,t),_) : Array<U32> & U32}
  ReferenceScan.hex4.cur(a,b,c,d,rest,t,n,j,cur)

def four_room(+a: U32,+b: U32,+c: U32,+d: U32,
    ha: {J.is_hex(a) == True{} : Bool},hb: {J.is_hex(b) == True{} : Bool},
    hc: {J.is_hex(c) == True{} : Bool},hd: {J.is_hex(d) == True{} : Bool}) ->
    N.lt(U32.to_nat(J.hex.val(Hex.four(a,b,c,d),0)),L.pow2(16n)):
  +x = push(0,J.hexd(a))
  +y = push(x,J.hexd(b))
  +z = push(y,J.hexd(c))
  +ra = room(0,a,0n,{==},{==},ha)
  +rb = room(x,b,4n,ra,{==},hb)
  +rc = room(y,c,8n,rb,{==},hc)
  +last = push(z,J.hexd(d))
  +word : {last == J.hex.val(Hex.four(a,b,c,d),0) : U32} = {==}
  +width : {Nat.add(12n,4n) == 16n : Nat} = {==}
  %word : N.lt(U32.to_nat(_),L.pow2(16n))
  %width : N.lt(U32.to_nat(last),L.pow2(_))
  room(z,d,12n,rc,{==},hd)
