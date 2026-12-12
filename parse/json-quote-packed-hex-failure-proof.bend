import Base
import ./json.bend as J
import ./json-ascii-dispatch-proof.bend as Ascii
import ./json-hex-agreement-proof.bend as Hex
import ./json-valid.bend as Domain
import ./json-quote-hex-failure-proof.bend as Syntax
import ./json-quote-lookahead-proof.bend as Look
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import ../json/hub/scan-proof.bend as Read
import ../json/hub/string-scan-proof.bend as RefScan
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import bend-kit-json@0.7.3.3/json.bend as Ref

def decode_bad(d: Bool,l: Bool,u: Bool,+c: U32,bad: {Bool.or(d,Bool.or(l,u)) == False{} : Bool}) ->
    {Bool.pick(U32,d,U32.sub(c,48),Bool.pick(U32,l,U32.sub(c,87),Bool.pick(U32,u,U32.sub(c,55),99))) == 99 : U32}:
  match d l u:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: Empty.absurd({U32.sub(c,55) == 99 : U32},Hex.false_true(Equal.sym(Bool,True{},False{},bad)))
    case False{} True{} _: Empty.absurd({U32.sub(c,87) == 99 : U32},Hex.false_true(Equal.sym(Bool,True{},False{},bad)))
    case True{} _ _: Empty.absurd({U32.sub(c,48) == 99 : U32},Hex.false_true(Equal.sym(Bool,True{},False{},bad)))

def hexd_miss(+c: U32,bad: {J.is_hex(c) == False{} : Bool}) -> {Ref.hexd(c) == 99 : U32}:
  decode_bad(J.is_digit(c),Bool.and(U32.is_le(97,c),U32.is_le(c,102)),Bool.and(U32.is_le(65,c),U32.is_le(c,70)),c,bad)

def or_true(b: Bool) -> {Bool.or(b,True{}) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def poison_step(+b: U32) -> {RefScan.hstep(65536,b) == 65536 : U32}:
  %Equal.sym(Bool,Bool.or(U32.is_eq(Ref.hexd(b),99),True{}),True{},or_true(U32.is_eq(Ref.hexd(b),99))) :
    {Bool.pick(U32,_,65536,U32.add(U32.mul(65536,16),Ref.hexd(b))) == 65536 : U32}
  {==}

def poison(k: Nat,+t: Tree.Tree<U32>,+n: U32,+j: U32) ->
    {Ref.hex4.b.go(k,Ref.pk(Tree.reify(U32,t),n,j),n,j,65536) == (Tree.reify(U32,t),65536) : Array<U32> & U32}:
  match k:
    case 0n:
      %RefScan.pk.any(t,n,j) : {Ref.hex4.b.go(0n,_,n,j,65536) == (Tree.reify(U32,t),65536) : Array<U32> & U32}
      {==}
    case 1n+ +h:
      +b = Bool.pick(U32,U32.is_lt(j,n),Packed.peek(t,j),256)
      %RefScan.pk.any(t,n,j) : {Ref.hex4.b.go(1n+h,_,n,j,65536) == (Tree.reify(U32,t),65536) : Array<U32> & U32}
      %Equal.sym(U32,RefScan.hstep(65536,b),65536,poison_step(b)) :
        {Ref.hex4.b.go(h,Ref.pk(Tree.reify(U32,t),n,U32.add(j,1)),n,U32.add(j,1),_) == (Tree.reify(U32,t),65536) : Array<U32> & U32}
      poison(h,t,n,U32.add(j,1))

def miss_step(+v: U32,+b: U32,bad: {J.is_hex(b) == False{} : Bool}) -> {RefScan.hstep(v,b) == 65536 : U32}:
  %Equal.sym(U32,Ref.hexd(b),99,hexd_miss(b,bad)) : {Bool.pick(U32,Bool.or(U32.is_eq(_,99),U32.is_eq(v,65536)),65536,U32.add(U32.mul(v,16),_)) == 65536 : U32}
  {==}

def fail_head(+k: Nat,+xs: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+j: U32,+v: U32,
    cur: Scan.Cur(xs,t,n,j),bad: {J.is_hex(Scan.first(xs)) == False{} : Bool}) ->
    {Ref.hex4.b.go(1n+k,Ref.pk(Tree.reify(U32,t),n,j),n,j,v) == (Tree.reify(U32,t),65536) : Array<U32> & U32}:
  +b = Scan.first(xs)
  %Read.pk.first(xs,t,n,j,cur) : {Ref.hex4.b.go(1n+k,_,n,j,v) == (Tree.reify(U32,t),65536) : Array<U32> & U32}
  %Equal.sym(U32,RefScan.hstep(v,b),65536,miss_step(v,b,bad)) :
    {Ref.hex4.b.go(k,Ref.pk(Tree.reify(U32,t),n,U32.add(j,1)),n,U32.add(j,1),_) == (Tree.reify(U32,t),65536) : Array<U32> & U32}
  poison(k,t,n,U32.add(j,1))

def ascii_cons(+c: U32,+s: String,small: {U32.is_lt(c,128) == True{} : Bool}) ->
    {Wire.bytes(SCon{Chr{c},s}) == c <> Wire.bytes(s) : List<&2,U32>}:
  %Equal.sym(Bool,U32.is_lt(c,128),True{},small) : {Domain.codes(Utf8.point(_,c,Utf8.encode(s))) == c <> Wire.bytes(s) : List<&2,U32>}
  {==}

def hit_head(+k: Nat,+c: U32,+xs: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+j: U32,+v: U32,
    cur: Scan.Cur(c <> xs,t,n,j),rest: {Ref.hex4.b.go(k,Ref.pk(Tree.reify(U32,t),n,U32.add(j,1)),n,U32.add(j,1),RefScan.hstep(v,c)) ==
      (Tree.reify(U32,t),65536) : Array<U32> & U32}) ->
    {Ref.hex4.b.go(1n+k,Ref.pk(Tree.reify(U32,t),n,j),n,j,v) == (Tree.reify(U32,t),65536) : Array<U32> & U32}:
  %Read.pk.cur(c,xs,t,n,j,cur) : {Ref.hex4.b.go(1n+k,_,n,j,v) == (Tree.reify(U32,t),65536) : Array<U32> & U32}
  rest

def fail(k: Nat,s: String,test: Bool,+t: Tree.Tree<U32>,+n: U32,+j: U32,+v: U32,
    +cur: Scan.Cur(Wire.bytes(s),t,n,j),+scalars: Utf8.scalars(s),
    +select: {J.is_hex(Ascii.first(s)) == test : Bool},bad: {Syntax.enough(k,s) == False{} : Bool}) ->
    {Ref.hex4.b.go(k,Ref.pk(Tree.reify(U32,t),n,j),n,j,v) == (Tree.reify(U32,t),65536) : Array<U32> & U32}:
  match k s test:
    case 0n _ _: Empty.absurd({Ref.hex4.b.go(0n,Ref.pk(Tree.reify(U32,t),n,j),n,j,v) == (Tree.reify(U32,t),65536) : Array<U32> & U32},Hex.false_true(Equal.sym(Bool,True{},False{},bad)))
    case 1n+h SNil{} _: fail_head(h,Nil{},t,n,j,v,cur,{==})
    case 1n+ +h SCon{Chr{+c},+rest} False{}:
      fail_head(h,Wire.bytes(SCon{Chr{c},rest}),t,n,j,v,cur,
        Equal.trans(Bool,J.is_hex(Ascii.wire_head(SCon{Chr{c},rest})),J.is_hex(c),False{},Ascii.transport(~J.is_hex,~Wire.nonhex,SCon{Chr{c},rest},scalars),select))
    case 1n+ +h SCon{Chr{+c},+rest} True{}:
      +xs = Wire.bytes(rest)
      +start : Scan.Cur(c <> xs,t,n,j) = (%ascii_cons(c,rest,Wire.hex_ascii(c,select)) : Scan.Cur(_,t,n,j); cur)
      +more = Syntax.enough(h,rest)
      +tail_bad = Equal.trans(Bool,more,Bool.and(J.is_hex(c),more),False{},
        Equal.cong(Bool,Bool,x => Bool.and(x,more),True{},J.is_hex(c),Equal.sym(Bool,J.is_hex(c),True{},select)),bad)
      hit_head(h,c,xs,t,n,j,v,start,fail(h,rest,J.is_hex(Ascii.first(rest)),t,n,U32.add(j,1),RefScan.hstep(v,c),
        Scan.cur.next(c,xs,t,n,j,start),Wire.scalar_tail(c,rest,scalars),{==},tail_bad))

def hex(+s: String,+t: Tree.Tree<U32>,+n: U32,+j: U32,cur: Scan.Cur(Wire.bytes(s),t,n,j),valid: Utf8.scalars(s),why: Look.BadHex<s>) ->
    {Ref.hex4.b(Tree.reify(U32,t),n,j) == (Tree.reify(U32,t),65536) : Array<U32> & U32}:
  fail(4n,s,J.is_hex(Ascii.first(s)),t,n,j,0,cur,valid,{==},Syntax.bad_syntax(s,why))
