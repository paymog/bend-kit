import Base
import ./json.bend as J
import ./json-ascii-dispatch-proof.bend as Ascii
import ./json-hex-agreement-proof.bend as Hex
import ./json-quote-packed-short-failure-proof.bend as ShortBad
import ./json-quote-hex-failure-proof.bend as Syntax
import ./json-quote-lookahead-proof.bend as Look
import ./json-quote-packed-hex-failure-proof.bend as HexBad
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-quote-packed-piece-proof.bend as Piece
import ./json-packed-short-proof.bend as Short
import ./json-packed-unicode-proof.bend as Unicode
import ./json-unicode-unit-proof.bend as U
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import ../json/hub/scan-proof.bend as Read
import ../json/hub/string-scan-proof.bend as RefScan
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Escape(+t: Tree.Tree<U32>,+n: U32,+i: U32,+c: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,-out: Ref.Sb) -> Type:
  {Ref.esc.b(False{},(Tree.reify(U32,t),c),n,i,acc,key,stack) == (Tree.reify(U32,t),out) : Array<U32> & Ref.Sb}

def esc_after(+xs: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,-out: Ref.Sb,
    cur: Scan.Cur(92 <> xs,t,n,i),step: {Ref.esc.b.one(False{},n,i,acc,key,stack,(Tree.reify(U32,t),Scan.first(xs))) ==
      (Tree.reify(U32,t),out) : Array<U32> & Ref.Sb}) -> Escape(t,n,i,92,acc,key,stack,out):
  +j = U32.add(i,1)
  %Read.pk.first(xs,t,n,j,Scan.cur.next(92,xs,t,n,i,cur)) :
    {Ref.esc.b.one(False{},n,i,acc,key,stack,_) == (Tree.reify(U32,t),out) : Array<U32> & Ref.Sb}
  step

def bad_unit(+s: String,+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,
    +cur: Scan.Cur(92 <> 117 <> Wire.bytes(s),t,n,i),scalars: Utf8.scalars(s),why: Look.BadHex<s>) -> Escape(t,n,i,92,acc,key,stack,Ref.BFail{}):
  +xs = Wire.bytes(s)
  +mid = Scan.cur.skip(92 <> 117 <> Nil{},xs,t,n,i,2,{==},cur)
  esc_after(117 <> xs,t,n,i,acc,key,stack,Ref.BFail{},cur,
    Unicode.code_unit(t,n,i,65536,acc,key,stack,Ref.BFail{},HexBad.hex(s,t,n,U32.add(i,2),mid,scalars,why),{==}))

def high_at(+qa: U.Quad,+s: String,+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,
    +cur: Scan.Cur(Wire.bytes(U.spell(qa,"\\u" ++ s)),t,n,i),+scalars: Utf8.scalars(s),
    ds: Piece.UnitParts(qa),hi: {J.is_hi(U.value(qa)) == True{} : Bool},why: Look.BadHex<s>) ->
    Escape(t,n,i,92,acc,key,stack,Ref.BEsc{U32.add(i,6),Ref.w.cp(65533,acc),key,stack}):
  U.Quad{+a,+b,+c,+d} = qa
  (ascii,(ha,hb,hc,hd)) = ds
  +q : U.Quad = U.Quad{a,b,c,d}
  +v = U.value(q)
  +xs = Wire.bytes(s)
  +rest : List<&2,U32> = 92 <> 117 <> xs
  -end : Ref.Sb = Ref.BEsc{U32.add(i,6),Ref.w.cp(65533,acc),key,stack}
  +span : Scan.Cur(92 <> 117 <> a <> b <> c <> d <> rest,t,n,i) =
    (%Wire.encoded_append(Wire.unit_source(q),"\\u" ++ s,ascii) : Scan.Cur(_,t,n,i); cur)
  +at = Scan.cur.skip(92 <> 117 <> a <> b <> c <> d <> Nil{},rest,t,n,i,6,{==},span)
  +hex = Scan.cur.skip(92 <> 117 <> a <> b <> c <> d <> 92 <> 117 <> Nil{},xs,t,n,i,8,{==},span)
  Unicode.span(a,b,c,d,rest,t,n,i,acc,key,stack,end,span,ha,hb,hc,hd,known =>
    Unicode.look_value(t,n,i,v,65536,acc,key,stack,False{},known,hi,{==},Unicode.u_prefix(xs,t,n,U32.add(i,6),at),
      HexBad.hex(s,t,n,U32.add(i,8),hex,scalars,why)))

def escape_missing(+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,
    cur: Scan.Cur(92 <> Nil{},t,n,i)) -> Escape(t,n,i,92,acc,key,stack,Ref.BFail{}):
  esc_after(Nil{},t,n,i,acc,key,stack,Ref.BFail{},cur,{==})

def high_short_witness(+h: U32,+ge: N.le(128n,U32.to_nat(h)),w: Sigma<&2,&2,Short.Short,x => {h == Short.letter(x) : U32}>) -> Empty:
  (+x,eq) = w
  +k = Short.letter(x)
  +a = Equal.cong(U32,Bool,v => U32.is_lt(v,128),h,k,eq)
  +bad = N.not_lt_of_le(128n,U32.to_nat(h),ge)
  +test = Equal.trans(Bool,U32.is_lt(h,128),U32.is_lt(k,128),True{},a,Piece.literal_ascii(x))
  Hex.false_true(Equal.trans(Bool,False{},U32.is_lt(h,128),True{},
    Equal.trans(Bool,False{},Nat.is_lt(U32.to_nat(h),128n),U32.is_lt(h,128),Equal.sym(Bool,Nat.is_lt(U32.to_nat(h),128n),False{},bad),
      Equal.sym(Bool,U32.is_lt(h,128),Nat.is_lt(U32.to_nat(h),128n),L.u32_is_lt_nat(h,128))),test))

def high_short_case(b: Bool,+h: U32,+ge: N.le(128n,U32.to_nat(h)),test: {J.is_simple(h) == b : Bool}) -> {J.is_simple(h) == False{} : Bool}:
  match b:
    case False{}: test
    case True{}: Empty.absurd({J.is_simple(h) == False{} : Bool},high_short_witness(h,ge,Short.classify(h,test)))

def high_short(+h: U32,+ge: N.le(128n,U32.to_nat(h))) -> {J.is_simple(h) == False{} : Bool}:
  high_short_case(J.is_simple(h),h,ge,{==})

def bad_short(+h: U32,+s: String,+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,
    cur: Scan.Cur(92 <> Wire.bytes(SCon{Chr{h},s}),t,n,i),+scalars: Utf8.scalars(SCon{Chr{h},s}),
    not_u: {U32.is_eq(h,117) == False{} : Bool},bad: {J.is_simple(h) == False{} : Bool}) -> Escape(t,n,i,92,acc,key,stack,Ref.BFail{}):
  +tail : String = SCon{Chr{h},s}
  +q = Ascii.wire_head(tail)
  +no = Equal.trans(Bool,U32.is_eq(q,117),U32.is_eq(h,117),False{},Ascii.transport(~Wire.is_u,~Wire.high_u,tail,scalars),not_u)
  +badq = Equal.trans(Bool,J.is_simple(q),J.is_simple(h),False{},Ascii.transport(~J.is_simple,~high_short,tail,scalars),bad)
  esc_after(Wire.bytes(tail),t,n,i,acc,key,stack,Ref.BFail{},cur,ShortBad.one(q,t,n,i,acc,key,stack,no,badq))

def and_never(b: Bool) -> {Bool.and(Bool.and(b,True{}),False{}) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def eof3(+a: U32,+b: U32) -> {Ref.utf8.ok3(256,a,b) == False{} : Bool}:
  %Equal.sym(Bool,Bool.and(Bool.and(Ref.cont(b),True{}),False{}),False{},and_never(Ref.cont(b))) :
    {Bool.and(Bool.and(Bool.and(_,Ref.cont(a)),U32.is_le(2048,Ref.utf8.c3(256,a,b))),
      Bool.or(U32.is_lt(Ref.utf8.c3(256,a,b),55296),U32.is_lt(57343,Ref.utf8.c3(256,a,b)))) == False{} : Bool}
  {==}

def eof4(+a: U32,+b: U32,+c: U32) -> {Ref.utf8.ok4(256,a,b,c) == False{} : Bool}:
  +x = Bool.and(Ref.cont(c),Ref.cont(b))
  %Equal.sym(Bool,Bool.and(Bool.and(x,True{}),False{}),False{},and_never(x)) :
    {Bool.and(Bool.and(Bool.and(_,Ref.cont(a)),U32.is_le(65536,Ref.utf8.c4(256,a,b,c))),
      U32.is_le(Ref.utf8.c4(256,a,b,c),1114111)) == False{} : Bool}
  {==}

def eof_cp(+a: U32,+b: U32,+c: U32) -> {Ref.utf8.n(256,a,b,c) == Ref.Cp{0,0} : Ref.Cp}:
  +x : Ref.Cp = Ref.Cp{Ref.utf8.c3(256,a,b),3}
  +y : Ref.Cp = Ref.Cp{Ref.utf8.c4(256,a,b,c),4}
  %Equal.sym(Bool,Ref.utf8.ok3(256,a,b),False{},eof3(a,b)) : {Bool.pick(Ref.Cp,_,x,Bool.pick(Ref.Cp,Ref.utf8.ok4(256,a,b,c),y,Ref.Cp{0,0})) == Ref.Cp{0,0} : Ref.Cp}
  %Equal.sym(Bool,Ref.utf8.ok4(256,a,b,c),False{},eof4(a,b,c)) : {Bool.pick(Ref.Cp,_,y,Ref.Cp{0,0}) == Ref.Cp{0,0} : Ref.Cp}
  {==}

def at_any(+t: Tree.Tree<U32>,+n: U32,+j: U32) -> U32:
  Bool.pick(U32,U32.is_lt(j,n),Packed.peek(t,j),256)

def missing_close(+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>) ->
    Escape(t,n,i,256,acc,key,stack,Ref.BFail{}):
  +j1 = U32.add(i,1)
  +j2 = U32.add(i,2)
  +j3 = U32.add(i,3)
  +b = at_any(t,n,j1)
  +c = at_any(t,n,j2)
  +d = at_any(t,n,j3)
  -a = Tree.reify(U32,t)
  %RefScan.pk.any(t,n,j1) : {Ref.esc.b.cp(acc,key,stack,i,Ref.utf8.b1(n,i,256,_)) == (a,Ref.BFail{}) : Array<U32> & Ref.Sb}
  %RefScan.pk.any(t,n,j2) : {Ref.esc.b.cp(acc,key,stack,i,Ref.utf8.b2(n,i,256,b,_)) == (a,Ref.BFail{}) : Array<U32> & Ref.Sb}
  %RefScan.pk.any(t,n,j3) : {Ref.esc.b.cp(acc,key,stack,i,Ref.utf8.b3(256,b,c,_)) == (a,Ref.BFail{}) : Array<U32> & Ref.Sb}
  %Equal.sym(Ref.Cp,Ref.utf8.n(256,b,c,d),Ref.Cp{0,0},eof_cp(b,c,d)) :
    {Ref.esc.b.cp(acc,key,stack,i,(a,_)) == (a,Ref.BFail{}) : Array<U32> & Ref.Sb}
  {==}

def plain_off(+c: U32,ge: {U32.is_le(32,c) == False{} : Bool}) -> {Ref.plain(c) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_le(32,c),False{},ge) :
    {Bool.and(Bool.and(Bool.and(_,U32.is_lt(c,128)),U32.is_ne(c,34)),U32.is_ne(c,92)) == False{} : Bool}
  {==}

def non_plain_control(+c: U32,close: {U32.is_eq(c,34) == False{} : Bool},slash: {U32.is_eq(c,92) == False{} : Bool},
    bad: {J.is_plain(c) == False{} : Bool}) -> {U32.is_le(32,c) == False{} : Bool}:
  +b = Bool.and(Bool.not(U32.is_eq(c,34)),Bool.not(U32.is_eq(c,92)))
  +a = U32.is_le(32,c)
  +e : {b == True{} : Bool} = (
    %Equal.sym(Bool,U32.is_eq(c,34),False{},close) : {Bool.and(Bool.not(_),Bool.not(U32.is_eq(c,92))) == True{} : Bool}
    %Equal.sym(Bool,U32.is_eq(c,92),False{},slash) : {Bool.and(Bool.not(False{}),Bool.not(_)) == True{} : Bool}
    {==})
  +q = Equal.cong(Bool,Bool,x => Bool.and(a,x),b,True{},e)
  Equal.trans(Bool,a,J.is_plain(c),False{},Equal.sym(Bool,J.is_plain(c),a,Equal.trans(Bool,J.is_plain(c),Bool.and(a,True{}),a,q,
    Syntax.true_tail(a))),bad)
