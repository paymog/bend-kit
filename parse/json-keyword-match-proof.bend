import Base
import ./json-valid.bend as Domain
import ../json/scan-proof.bend as Scan
import ../json/hub/scan-proof.bend as Cursor
import ../json/hub/parser-proof.bend as Hub
import ../bytes/append-proof.bend as Word
import ../json/number-scan-proof.bend as Shared
import ../lemmas/array.bend as Tree
import ../encoding/utf8-spec.bend as Utf8
import ../encoding/utf8-arithmetic-proof.bend as Arith
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def is_ascii(+c: U32) -> Bool:
  U32.is_lt(c,128)

def ascii(w: String) -> Data:
  Scan.Oks(~is_ascii,Domain.codes(w))

def scan(w: String,xs: List<&2,U32>,+ok: Bool) -> Bool:
  match w xs:
    case SNil{} _: ok
    case SCon{Chr{c},t} Nil{}: False{}
    case SCon{Chr{c},t} Con{h,r}: scan(t,r,Bool.and(ok,U32.is_eq(h,c)))

def unequal_at(b: Bool,+a: U32,+z: U32,e: {U32.is_eq(a,z) == b : Bool},lt: N.lt(U32.to_nat(z),U32.to_nat(a))) ->
    {U32.is_eq(a,z) == False{} : Bool}:
  match b:
    case False{}: e
    case True{}:
      +same = Word.u32_eq_true(a,z,e)
      Empty.absurd({U32.is_eq(a,z) == False{} : Bool},N.lt_irrefl(U32.to_nat(a))((%Equal.sym(U32,a,z,same) : N.lt(U32.to_nat(_),U32.to_nat(a)); lt)))

def eof_miss(+c: U32,p: {U32.is_lt(c,128) == True{} : Bool}) -> {U32.is_eq(256,c) == False{} : Bool}:
  +h : N.lt(U32.to_nat(c),128n) = (%L.u32_is_lt_nat(c,128) : {_ == True{} : Bool}; p)
  unequal_at(U32.is_eq(256,c),256,c,{==},N.lt_trans(U32.to_nat(c),128n,256n,h,{==}))

def and_false(b: Bool) -> {Bool.and(b,False{}) == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def miss(w: String,+t: Tree.Tree<U32>,+n: U32,+i: U32) ->
    {Ref.word.go(w,False{},Ref.pk(Tree.reify(U32,t),n,i),n,i) == (Tree.reify(U32,t),False{}) : Array<U32> & Bool}:
  match w:
    case SNil{}:
      %Hub.pk.pair(U32.is_lt(i,n),t,i) : {Ref.word.go(SNil{},False{},_,n,i) == (Tree.reify(U32,t),False{}) : Array<U32> & Bool}
      {==}
    case SCon{Chr{+c},r}:
      %Hub.pk.pair(U32.is_lt(i,n),t,i) : {Ref.word.go(SCon{Chr{c},r},False{},_,n,i) == (Tree.reify(U32,t),False{}) : Array<U32> & Bool}
      miss(r,t,n,U32.add(i,1))

def word(w: String,+xs: List<&2,U32>,+ok: Bool,+t: Tree.Tree<U32>,+n: U32,+i: U32,valid: ascii(w),+cur: Scan.Cur(xs,t,n,i)) ->
    {Ref.word.go(w,ok,Ref.pk(Tree.reify(U32,t),n,i),n,i) == (Tree.reify(U32,t),scan(w,xs,ok)) : Array<U32> & Bool}:
  match w xs:
    case SNil{} _:
      %Hub.pk.pair(U32.is_lt(i,n),t,i) : {Ref.word.go(SNil{},ok,_,n,i) == (Tree.reify(U32,t),ok) : Array<U32> & Bool}
      {==}
    case SCon{Chr{+c},+r} Nil{}:
      (head,tail) = valid
      %Cursor.pk.first(Nil{},t,n,i,cur) : {Ref.word.go(SCon{Chr{c},r},ok,_,n,i) == (Tree.reify(U32,t),False{}) : Array<U32> & Bool}
      %Equal.sym(Bool,U32.is_eq(256,c),False{},eof_miss(c,head)) :
        {Ref.word.go(r,Bool.and(ok,_),Ref.pk(Tree.reify(U32,t),n,U32.add(i,1)),n,U32.add(i,1)) == (Tree.reify(U32,t),False{}) : Array<U32> & Bool}
      %Equal.sym(Bool,Bool.and(ok,False{}),False{},and_false(ok)) :
        {Ref.word.go(r,_,Ref.pk(Tree.reify(U32,t),n,U32.add(i,1)),n,U32.add(i,1)) == (Tree.reify(U32,t),False{}) : Array<U32> & Bool}
      miss(r,t,n,U32.add(i,1))
    case SCon{Chr{+c},+r} Con{+h,+s}:
      (head,tail) = valid
      %Cursor.pk.first(h <> s,t,n,i,cur) : {Ref.word.go(SCon{Chr{c},r},ok,_,n,i) == (Tree.reify(U32,t),scan(r,s,Bool.and(ok,U32.is_eq(h,c)))) : Array<U32> & Bool}
      word(r,s,Bool.and(ok,U32.is_eq(h,c)),t,n,U32.add(i,1),tail,Scan.cur.next(h,s,t,n,i,cur))

def starts(w: String,s: String,+ok: Bool) ->
    {scan(w,Domain.codes(s),ok) == String.starts_with.go.if(w,s,ok) : Bool}:
  match w s ok:
    case SNil{} _ False{}: {==}
    case SNil{} _ True{}: {==}
    case SCon{Chr{c},t} SNil{} False{}: {==}
    case SCon{Chr{c},t} SNil{} True{}: {==}
    case SCon{Chr{c},t} SCon{Chr{h},r} False{}: starts(t,r,False{})
    case SCon{Chr{c},t} SCon{Chr{h},r} True{}: starts(t,r,U32.is_eq(h,c))

def scan_false(w: String,xs: List<&2,U32>) -> {scan(w,xs,False{}) == False{} : Bool}:
  match w xs:
    case SNil{} _: {==}
    case SCon{Chr{h},t} Nil{}: {==}
    case SCon{Chr{h},t} Con{c,r}: scan_false(t,r)

def no_match_byte(+h: U32,+t: String,+b: U32,+xs: List<&2,U32>,+ok: Bool,
    small: {U32.is_lt(h,128) == True{} : Bool},big: N.le(128n,U32.to_nat(b))) ->
    {scan(SCon{Chr{h},t},b <> xs,ok) == False{} : Bool}:
  +low : N.lt(U32.to_nat(h),128n) = (%L.u32_is_lt_nat(h,128) : {_ == True{} : Bool}; small)
  +false = unequal_at(U32.is_eq(b,h),b,h,{==},N.lt_of_lt_of_le(U32.to_nat(h),128n,U32.to_nat(b),low,big))
  %Equal.sym(Bool,U32.is_eq(b,h),False{},false) : {scan(t,xs,Bool.and(ok,_)) == False{} : Bool}
  %Equal.sym(Bool,Bool.and(ok,False{}),False{},and_false(ok)) : {scan(t,xs,_) == False{} : Bool}
  scan_false(t,xs)

def tag_bound(+tag: U32,+q: U32,+hi: U32,h: {U32.is_le(q,hi) == True{} : Bool},fit: N.le(Nat.add(U32.to_nat(tag),U32.to_nat(hi)),L.pow2(8n)),
    b: N.le(128n,U32.to_nat(tag))) -> N.le(128n,U32.to_nat(U32.add(tag,q))):
  +k = U32.to_nat(tag)
  +n = U32.to_nat(q)
  %Equal.sym(Nat,U32.to_nat(U32.add(tag,q)),Nat.add(k,n),Arith.tag.nat(tag,q,hi,h,fit)) : N.le(128n,_)
  N.le_trans(128n,k,Nat.add(k,n),b,N.le_add_right(k,n))

def no_match_three(b: Bool,+c: U32,+tail: String,+h: U32,+t: String,+ok: Bool,
    eq: {U32.is_lt(c,65536) == b : Bool},bound: {U32.is_le(c,1114111) == True{} : Bool},small: {U32.is_lt(h,128) == True{} : Bool}) ->
    {scan(SCon{Chr{h},t},Domain.codes(Utf8.point.three(b,c,tail)),ok) == False{} : Bool}:
  match b:
    case True{}:
      +q = U32.shrn(c,12n)
      +r = Utf8.emit(Utf8.digit(U32.shrn(c,6n),0n),Utf8.emit(Utf8.digit(c,0n),tail))
      no_match_byte(h,t,U32.add(224,q),Domain.codes(r),ok,small,
        tag_bound(224,q,15,Arith.shift12.le(c,65535,Arith.lt.prev(c,65536,65535,{==},{==},eq)),{==},{==}))
    case False{}:
      +q = U32.shrn(c,18n)
      +r = Utf8.emit(Utf8.digit(U32.shrn(c,12n),0n),Utf8.emit(Utf8.digit(U32.shrn(c,6n),0n),Utf8.emit(Utf8.digit(c,0n),tail)))
      no_match_byte(h,t,U32.add(240,q),Domain.codes(r),ok,small,tag_bound(240,q,4,Arith.shift18.le(c,1114111,bound),{==},{==}))

def no_match_two(b: Bool,+c: U32,+tail: String,+h: U32,+t: String,+ok: Bool,
    eq: {U32.is_lt(c,2048) == b : Bool},bound: {U32.is_le(c,1114111) == True{} : Bool},small: {U32.is_lt(h,128) == True{} : Bool}) ->
    {scan(SCon{Chr{h},t},Domain.codes(Utf8.point.two(b,c,tail)),ok) == False{} : Bool}:
  match b:
    case True{}:
      +q = U32.shrn(c,6n)
      +r = Utf8.emit(Utf8.digit(c,0n),tail)
      no_match_byte(h,t,U32.add(192,q),Domain.codes(r),ok,small,
        tag_bound(192,q,31,Arith.shift6.le(c,2047,Arith.lt.prev(c,2048,2047,{==},{==},eq)),{==},{==}))
    case False{}: no_match_three(U32.is_lt(c,65536),c,tail,h,t,ok,{==},bound,small)

def ascii_head(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{Chr{h},t}: U32.is_lt(h,128)

def wire_scan(w: String,+s: String,b: Bool,+ok: Bool,+head: {ascii_head(s) == b : Bool},known: ascii(w),valid: Utf8.scalars(s)) ->
    {scan(w,Domain.codes(Utf8.encode(s)),ok) == scan(w,Domain.codes(s),ok) : Bool}:
  match w s b:
    case SNil{} _ _: {==}
    case SCon{Chr{h},t} SNil{} _: {==}
    case SCon{Chr{+h},+t} SCon{Chr{+c},+r} True{}:
      (small,remaining) = known
      (x,more) = valid
      %Equal.sym(Bool,U32.is_lt(c,128),True{},head) :
        {scan(SCon{Chr{h},t},Domain.codes(Utf8.point(_,c,Utf8.encode(r))),ok) == scan(t,Domain.codes(r),Bool.and(ok,U32.is_eq(c,h))) : Bool}
      wire_scan(t,r,ascii_head(r),Bool.and(ok,U32.is_eq(c,h)),{==},remaining,more)
    case SCon{Chr{+h},+t} SCon{Chr{+c},+r} False{}:
      (+small,remaining) = known
      ((bound,nosurr),more) = valid
      +lo : N.le(128n,U32.to_nat(c)) = N.le_of_not_lt(U32.to_nat(c),128n,(%L.u32_is_lt_nat(c,128) : {_ == False{} : Bool}; head))
      %Equal.sym(Bool,U32.is_lt(c,128),False{},head) :
        {scan(SCon{Chr{h},t},Domain.codes(Utf8.point(_,c,Utf8.encode(r))),ok) == scan(SCon{Chr{h},t},c <> Domain.codes(r),ok) : Bool}
      Equal.trans(Bool,scan(SCon{Chr{h},t},Domain.codes(Utf8.point.two(U32.is_lt(c,2048),c,Utf8.encode(r))),ok),False{},
        scan(SCon{Chr{h},t},c <> Domain.codes(r),ok),no_match_two(U32.is_lt(c,2048),c,Utf8.encode(r),h,t,ok,{==},bound,small),
        Equal.sym(Bool,scan(SCon{Chr{h},t},c <> Domain.codes(r),ok),False{},no_match_byte(h,t,c,Domain.codes(r),ok,small,lo)))

def agreement(+w: String,+s: String,+t: Tree.Tree<U32>,+n: U32,+i: U32,+known: ascii(w),valid: Utf8.scalars(s),
    cur: Scan.Cur(Domain.codes(Utf8.encode(s)),t,n,i)) ->
    {Ref.word(Tree.reify(U32,t),n,w,i) == (Tree.reify(U32,t),String.starts_with(s,w)) : Array<U32> & Bool}:
  +xs = Domain.codes(Utf8.encode(s))
  +observed = scan(w,xs,True{})
  +raw = scan(w,Domain.codes(s),True{})
  +found = String.starts_with(s,w)
  Equal.trans(Array<U32> & Bool,Ref.word(Tree.reify(U32,t),n,w,i),(Tree.reify(U32,t),observed),(Tree.reify(U32,t),found),
    word(w,xs,True{},t,n,i,known,cur),Equal.cong(Bool,Array<U32> & Bool,x => (Tree.reify(U32,t),x),observed,found,
      Equal.trans(Bool,observed,raw,found,wire_scan(w,s,ascii_head(s),True{},{==},known,valid),starts(w,s,True{}))))
