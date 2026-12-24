import Base
import ./json.bend as J
import ./json-quote-token-proof.bend as Token
import ./json-quote-lookahead-proof.bend as Look
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-quote-packed-replay-proof.bend as Run
import ./json-quote-packed-failure-proof.bend as Fault
import ./json-quote-packed-control-failure-proof.bend as Control
import ./json-quote-packed-hex-failure-proof.bend as HexBad
import ./json-quote-packed-piece-proof.bend as Piece
import ./json-quote-string-reject-proof.bend as StringSide
import ./json-quote-packed-partition-proof.bend as Partition
import ./json-unicode-unit-proof.bend as U
import ./json-quoted-agreement-proof.bend as Quote
import ./json-packed-string-trace-proof.bend as Trace
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import ../json/hub/writer-proof.bend as Writer
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Cur(+p: List<&2,U32>,+s: String,+t: Tree.Tree<U32>,+n: U32,+i: U32) -> Data:
  Scan.Cur(List.append(&2,U32,p,Wire.bytes(s)),t,n,i)

def source_at(+p: List<&2,U32>,+s: String,+out: String,+t: Tree.Tree<U32>,+n: U32,+i: U32,shape: {s == out : String},cur: Cur(p,s,t,n,i)) ->
    Cur(p,out,t,n,i):
  %shape : Cur(p,_,t,n,i)
  cur

def raw(+f: Nat,+p: List<&2,U32>,+c: U32,+s: String,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32,
    cur: Cur(p,SCon{Chr{c},s},t,n,i),oks: Scan.Oks(~Ref.plain,p),cap: N.le(U32.to_nat(n),g),
    +ge: {U32.is_le(32,c) == False{} : Bool}) -> {Run.run(f,g,t,n,i,acc,key,stack,depth) == None{} : Maybe<&1,Ref.Val>}:
  +lt = N.lt_of_not_le(32n,U32.to_nat(c),(%L.u32_is_le_nat(32,c) : {_ == False{} : Bool}; ge))
  +small : {U32.is_lt(c,128) == True{} : Bool} =
    (%Equal.sym(Bool,U32.is_lt(c,128),Nat.is_lt(U32.to_nat(c),128n),L.u32_is_lt_nat(c,128)) : {_ == True{} : Bool};
      N.lt_trans(U32.to_nat(c),32n,128n,lt,{==}))
  Run.fails(f,p,c <> Wire.bytes(s),g,t,n,i,acc,key,stack,depth,
    (%HexBad.ascii_cons(c,s,small) : Scan.Cur(List.append(&2,U32,p,_),t,n,i); cur),oks,cap,Fault.plain_off(c,ge),
    Control.control(c,t,n,Run.offset(p,i),Writer.feed(p,acc),key,stack,lt))

def bad_unit(+f: Nat,+p: List<&2,U32>,+s: String,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32,
    +cur: Cur(p,"\\u" ++ s,t,n,i),oks: Scan.Oks(~Ref.plain,p),cap: N.le(U32.to_nat(n),g),
    scalars: Utf8.scalars(s),bad: Look.BadHex<s>) -> {Run.run(f,g,t,n,i,acc,key,stack,depth) == None{} : Maybe<&1,Ref.Val>}:
  +xs = Wire.bytes("\\u" ++ s)
  Run.fails(f,p,xs,g,t,n,i,acc,key,stack,depth,cur,oks,cap,{==},
    Fault.bad_unit(s,t,n,Run.offset(p,i),Writer.feed(p,acc),key,stack,Trace.skip(p,xs,t,n,i,cur),scalars,bad))

def follower_at(+f: Nat,+p: List<&2,U32>,+s: String,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32,+a: U32,+b: U32,+c: U32,+d: U32,
    +cur: Cur(p,U.spell(U.Quad{a,b,c,d},"\\u" ++ s),t,n,i),oks: Scan.Oks(~Ref.plain,p),+cap: N.le(U32.to_nat(n),g),
    +scalars: Utf8.scalars(s),+hi: {J.is_hi(U.value(U.Quad{a,b,c,d})) == True{} : Bool},ds: U.digits(U.Quad{a,b,c,d}),
    parts: Quote.Ascii(Wire.unit_source(U.Quad{a,b,c,d})) & Quote.Ascii(Wire.unit_source(U.Quad{a,b,c,d})),
    bad: Look.BadHex<s> & Look.BadHex<s>) -> {Run.run(f,g,t,n,i,acc,key,stack,depth) == None{} : Maybe<&1,Ref.Val>}:
  (for_wire,for_hit) = parts
  (first,last) = bad
  +q : U.Quad = U.Quad{a,b,c,d}
  +suffix = "\\u" ++ s
  +src = U.spell(q,suffix)
  +xs = Wire.bytes(src)
  +ys = Wire.bytes(suffix)
  +pre : List<&2,U32> = 92 <> 117 <> a <> b <> c <> d <> Nil{}
  +j = Run.offset(p,i)
  +k = U32.add(j,6)
  -w = Writer.feed(p,acc)
  -w1 = Ref.w.cp(65533,w)
  +start = Trace.skip(p,xs,t,n,i,cur)
  +eq = Wire.encoded_append(Wire.unit_source(q),suffix,for_wire)
  +rest = Scan.cur.skip(pre,ys,t,n,j,6,{==},(%eq : Scan.Cur(_,t,n,j); start))
  hit = Fault.high_at(q,s,t,n,j,w,key,stack,start,scalars,(for_hit,ds),hi,first)
  Run.jump(f,p,xs,g,t,n,i,acc,key,stack,depth,Run.state(k,w1,key,stack),cur,oks,cap,
    (%Equal.sym(List<&2,U32>,xs,List.append(&2,U32,pre,ys),eq) : {Ref.plain(Scan.first(_)) == False{} : Bool}; {==}),
    (%Equal.sym(List<&2,U32>,xs,List.append(&2,U32,pre,ys),eq) : Fault.Escape(t,n,j,Scan.first(_),w,key,stack,Run.state(k,w1,key,stack)); hit),
    +left => bad_unit(left,Nil{},s,g,t,n,k,w1,key,stack,depth,rest,Unit{},cap,scalars,last))

def follower_parts(+f: Nat,+p: List<&2,U32>,+s: String,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32,+a: U32,+b: U32,+c: U32,+d: U32,
    cur: Cur(p,U.spell(U.Quad{a,b,c,d},"\\u" ++ s),t,n,i),oks: Scan.Oks(~Ref.plain,p),cap: N.le(U32.to_nat(n),g),
    scalars: Utf8.scalars(s),hi: {J.is_hi(U.value(U.Quad{a,b,c,d})) == True{} : Bool},bits: Piece.UnitParts(U.Quad{a,b,c,d}),
    bad: Look.BadHex<s>) -> {Run.run(f,g,t,n,i,acc,key,stack,depth) == None{} : Maybe<&1,Ref.Val>}:
  (part,ds) = bits
  follower_at(f,p,s,g,t,n,i,acc,key,stack,depth,a,b,c,d,cur,oks,cap,scalars,hi,ds,
    Partition.copy_ascii(Wire.unit_source(U.Quad{a,b,c,d}),part),StringSide.copy_bad(s,bad))

def follower(+f: Nat,+p: List<&2,U32>,+s: String,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32,q: U.Quad,
    cur: Cur(p,U.spell(q,"\\u" ++ s),t,n,i),oks: Scan.Oks(~Ref.plain,p),cap: N.le(U32.to_nat(n),g),
    scalars: Utf8.scalars(s),hi: {J.is_hi(U.value(q)) == True{} : Bool},digits: U.digits(q),bad: Look.BadHex<s>) ->
    {Run.run(f,g,t,n,i,acc,key,stack,depth) == None{} : Maybe<&1,Ref.Val>}:
  U.Quad{+a,+b,+c,+d} = q
  follower_parts(f,p,s,g,t,n,i,acc,key,stack,depth,a,b,c,d,cur,oks,cap,scalars,hi,Piece.unit(U.Quad{a,b,c,d},digits),bad)

def terminal(+f: Nat,+p: List<&2,U32>,+s: String,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32,
    cur: Cur(p,s,t,n,i),oks: Scan.Oks(~Ref.plain,p),cap: N.le(U32.to_nat(n),g),valid: Utf8.scalars(s),reason: Token.Reject<s>) ->
    {Run.run(f,g,t,n,i,acc,key,stack,depth) == None{} : Maybe<&1,Ref.Val>}:
  match reason:
    case Token.MissingClose{eq}:
      Run.fails(f,p,Nil{},g,t,n,i,acc,key,stack,depth,source_at(p,s,SNil{},t,n,i,eq,cur),oks,cap,{==},
        Fault.missing_close(t,n,Run.offset(p,i),Writer.feed(p,acc),key,stack))
    case Token.BadRaw{+c,+tail,eq,close,slash,plain}:
      raw(f,p,c,tail,g,t,n,i,acc,key,stack,depth,source_at(p,s,SCon{Chr{c},tail},t,n,i,eq,cur),oks,cap,Fault.non_plain_control(c,close,slash,plain))
    case Token.MissingEscape{eq}:
      +at = source_at(p,s,"\\",t,n,i,eq,cur)
      Run.fails(f,p,92 <> Nil{},g,t,n,i,acc,key,stack,depth,at,oks,cap,{==},
        Fault.escape_missing(t,n,Run.offset(p,i),Writer.feed(p,acc),key,stack,Trace.skip(p,92 <> Nil{},t,n,i,at)))
    case Token.BadShort{+e,+tail,+eq,not_u,bad}:
      +rest : String = SCon{Chr{e},tail}
      +whole : String = SCon{Chr{92},rest}
      +xs : List<&2,U32> = 92 <> Wire.bytes(rest)
      +at = source_at(p,s,whole,t,n,i,eq,cur)
      +scalars = Wire.scalar_tail(92,rest,(%eq : Utf8.scalars(_); valid))
      Run.fails(f,p,xs,g,t,n,i,acc,key,stack,depth,at,oks,cap,{==},
        Fault.bad_short(e,tail,t,n,Run.offset(p,i),Writer.feed(p,acc),key,stack,Trace.skip(p,xs,t,n,i,at),scalars,not_u,bad))
    case Token.BadUnit{+tail,+eq,bad}:
      +whole = "\\u" ++ tail
      bad_unit(f,p,tail,g,t,n,i,acc,key,stack,depth,source_at(p,s,whole,t,n,i,eq,cur),oks,cap,
        Partition.drop_scalars("\\u",tail,(%eq : Utf8.scalars(_); valid)),bad)
    case Token.BadFollower{+q,+tail,+eq,hi,ds,bad}:
      +raw = U.spell(q,"\\u" ++ tail)
      +rest = "\\u" ++ tail
      +text = U.text(q)
      +scalars = Partition.drop_scalars(text,rest,Wire.scalar_tail(117,text ++ rest,
        Wire.scalar_tail(92,SCon{Chr{117},text ++ rest},(%eq : Utf8.scalars(_); valid))))
      follower(f,p,tail,g,t,n,i,acc,key,stack,depth,q,source_at(p,s,raw,t,n,i,eq,cur),oks,cap,
        Partition.drop_scalars("\\u",tail,scalars),hi,ds,bad)
