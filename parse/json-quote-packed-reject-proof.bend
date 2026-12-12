import Base
import ./json-quote-token-proof.bend as Token
import ./json-quote-recognize-proof.bend as Read
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-quote-packed-hex-failure-proof.bend as Hex
import ./json-quote-packed-piece-proof.bend as Piece
import ./json-quote-packed-partition-proof.bend as Partition
import ./json-quote-packed-replay-proof.bend as Run
import ./json-quote-packed-tail-reject-proof.bend as Tail
import ./json-quoted-agreement-proof.bend as Quote
import ./json-packed-escape-grammar-proof.bend as Packed
import ./json-packed-string-trace-proof.bend as Trace
import ./json-packed-raw-proof.bend as Raw
import ./json-string-grammar-proof.bend as G
import ./json-string-spans-proof.bend as Span
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import ../json/hub/string-scan-proof.bend as RefScan
import ../json/hub/writer-proof.bend as Writer
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-mathlib@0.8.0.0/list.bend as Lists
import bend-mathlib@0.8.0.0/nat.bend as N

def Resume(+s: String,+g: Nat,+t: Tree.Tree<U32>,+n: U32,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32) -> Type:
  @+f: Nat -> @+p: List<&2,U32> -> @+i: U32 -> @-acc: Ref.W ->
    Tail.Cur(p,s,t,n,i) -> Scan.Oks(~Ref.plain,p) -> {Run.run(f,g,t,n,i,acc,key,stack,depth) == None{} : Maybe<&1,Ref.Val>}

def plain(+f: Nat,+p: List<&2,U32>,+c: U32,+s: String,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32,
    cur: Tail.Cur(p,SCon{Chr{c},s},t,n,i),oks: Scan.Oks(~Ref.plain,p),
    small: {U32.is_lt(c,128) == True{} : Bool},good: {Ref.plain(c) == True{} : Bool},next: Resume(s,g,t,n,key,stack,depth)) ->
    {Run.run(f,g,t,n,i,acc,key,stack,depth) == None{} : Maybe<&1,Ref.Val>}:
  +xs = Wire.bytes(s)
  +one : List<&2,U32> = c <> Nil{}
  +q = List.append(&2,U32,p,one)
  +view : Scan.Cur(List.append(&2,U32,p,c <> xs),t,n,i) = (%Hex.ascii_cons(c,s,small) : Scan.Cur(List.append(&2,U32,p,_),t,n,i); cur)
  next(f,q,i,acc,(%Lists.append_assoc_sym(&2,U32,p,one,xs) : Scan.Cur(_,t,n,i); view),RefScan.oks.snoc(p,c,oks,good))

def advance(glyph: Span.Glyph,+f: Nat,+p: List<&2,U32>,+s: String,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32,
    +cur: Scan.Cur(List.append(&2,U32,p,Raw.input(glyph,Wire.bytes(s))),t,n,i),oks: Scan.Oks(~Ref.plain,p),+cap: N.le(U32.to_nat(n),g),
    step: Raw.stop(glyph) & Raw.hit(glyph,t,n,Run.offset(p,i),Writer.feed(p,acc),key,stack),next: Resume(s,g,t,n,key,stack,depth)) ->
    {Run.run(f,g,t,n,i,acc,key,stack,depth) == None{} : Maybe<&1,Ref.Val>}:
  match glyph:
    case Span.Glyph{+c,+w,+v}:
      (stop,hit) = step
      +xs = Wire.bytes(s)
      +ys = Raw.input(Span.Glyph{c,w,v},xs)
      +j = Run.offset(p,i)
      +k = U32.add(j,U32.from_nat(Scan.len(Packed.bytes(Span.Glyph{c,w,v}))))
      -old = Writer.feed(p,acc)
      -new = Raw.writer(Span.Glyph{c,w,v},old)
      +rest = Packed.after(Span.Glyph{c,w,v},xs,t,n,j,Trace.skip(p,ys,t,n,i,cur))
      Run.jump(f,p,ys,g,t,n,i,acc,key,stack,depth,Run.state(k,new,key,stack),cur,oks,cap,stop,hit,
        +left => next(left,Nil{},k,new,rest,Unit{}))

def special(+piece: G.ScalarPiece,+f: Nat,+p: List<&2,U32>,+s: String,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32,cur: Tail.Cur(p,Token.write(piece,s),t,n,i),
    oks: Scan.Oks(~Ref.plain,p),cap: N.le(U32.to_nat(n),g),info: Piece.Special(piece,s),next: Resume(s,g,t,n,key,stack,depth)) ->
    {Run.run(f,g,t,n,i,acc,key,stack,depth) == None{} : Maybe<&1,Ref.Val>}:
  (part,allowed) = info
  +glyph = Packed.glyph(piece)
  +xs = Wire.bytes(s)
  +ys = Raw.input(glyph,xs)
  +spelling = Span.spelling(G.glyph(piece) <> Nil{},s)
  +eq = Equal.trans(List<&2,U32>,Wire.bytes(Token.write(piece,s)),Wire.bytes(spelling),ys,
    Equal.cong(String,List<&2,U32>,x => Wire.bytes(x),Token.write(piece,s),spelling,Read.glyph_spelling(G.glyph(piece),Nil{},s)),
    Quote.code_piece(piece,Nil{},s,xs,part,{==}))
  +view : Scan.Cur(List.append(&2,U32,p,ys),t,n,i) = (%eq : Scan.Cur(List.append(&2,U32,p,_),t,n,i); cur)
  advance(glyph,f,p,s,g,t,n,i,acc,key,stack,depth,view,oks,cap,
    Packed.step(piece,xs,t,n,Run.offset(p,i),Writer.feed(p,acc),key,stack,Trace.skip(p,ys,t,n,i,view),allowed),next)

def direct(small: Bool,+c: U32,+f: Nat,+p: List<&2,U32>,+s: String,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32,
    cur: Tail.Cur(p,SCon{Chr{c},s},t,n,i),oks: Scan.Oks(~Ref.plain,p),cap: N.le(U32.to_nat(n),g),
    valid: Utf8.scalars(SCon{Chr{c},s}),after: Utf8.scalars(s),+test: {U32.is_lt(c,128) == small : Bool},good: G.allowed(G.Direct{c},s),
    next: Resume(s,g,t,n,key,stack,depth)) -> {Run.run(f,g,t,n,i,acc,key,stack,depth) == None{} : Maybe<&1,Ref.Val>}:
  match small:
    case True{}: plain(f,p,c,s,g,t,n,i,acc,key,stack,depth,cur,oks,test,Partition.packed_plain(c,test,good),next)
    case False{}: special(G.Direct{c},f,p,s,g,t,n,i,acc,key,stack,depth,cur,oks,cap,Piece.special(G.Direct{c},s,test,valid,after,good),next)

def piece(q: G.ScalarPiece,+f: Nat,+p: List<&2,U32>,+s: String,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32,
    cur: Tail.Cur(p,Token.write(q,s),t,n,i),oks: Scan.Oks(~Ref.plain,p),cap: N.le(U32.to_nat(n),g),
    valid: Utf8.scalars(Token.write(q,s)),after: Utf8.scalars(s),good: G.allowed(q,s),next: Resume(s,g,t,n,key,stack,depth)) ->
    {Run.run(f,g,t,n,i,acc,key,stack,depth) == None{} : Maybe<&1,Ref.Val>}:
  match q:
    case G.Direct{+c}: direct(U32.is_lt(c,128),c,f,p,s,g,t,n,i,acc,key,stack,depth,cur,oks,cap,valid,after,{==},good,next)
    case G.ShortForm{+e}:
      +a : G.ScalarPiece = G.ShortForm{e}
      special(a,f,p,s,g,t,n,i,acc,key,stack,depth,cur,oks,cap,Piece.special(a,s,Unit{},valid,after,good),next)
    case G.HexScalar{+u}:
      +a : G.ScalarPiece = G.HexScalar{u}
      special(a,f,p,s,g,t,n,i,acc,key,stack,depth,cur,oks,cap,Piece.special(a,s,Unit{},valid,after,good),next)
    case G.LoneLow{+u}:
      +a : G.ScalarPiece = G.LoneLow{u}
      special(a,f,p,s,g,t,n,i,acc,key,stack,depth,cur,oks,cap,Piece.special(a,s,Unit{},valid,after,good),next)
    case G.LoneHigh{+u}:
      +a : G.ScalarPiece = G.LoneHigh{u}
      special(a,f,p,s,g,t,n,i,acc,key,stack,depth,cur,oks,cap,Piece.special(a,s,Unit{},valid,after,good),next)
    case G.SurrogatePair{+u,+v}:
      +a : G.ScalarPiece = G.SurrogatePair{u,v}
      special(a,f,p,s,g,t,n,i,acc,key,stack,depth,cur,oks,cap,Piece.special(a,s,Unit{},valid,after,good),next)

def replay(steps: Nat,+s: String,path: Read.BadPath<s>,+f: Nat,+p: List<&2,U32>,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32,
    cur: Tail.Cur(p,s,t,n,i),oks: Scan.Oks(~Ref.plain,p),+cap: N.le(U32.to_nat(n),g),valid: Utf8.scalars(s),room: N.lt(String.length(s),steps)) ->
    {Run.run(f,g,t,n,i,acc,key,stack,depth) == None{} : Maybe<&1,Ref.Val>}:
  match steps path:
    case _ Read.Here{reason}: Tail.terminal(f,p,s,g,t,n,i,acc,key,stack,depth,cur,oks,cap,valid,reason)
    case 0n Read.Later{q,rest,form,allowed,bad}:
      Empty.absurd({Run.run(f,g,t,n,i,acc,key,stack,depth) == None{} : Maybe<&1,Ref.Val>},N.lt_zero(String.length(s))(room))
    case 1n+ +fuel Read.Later{+q,+rest,+form,allowed,bad}:
      +src = Token.write(q,rest)
      +eq = Equal.trans(String,s,Token.Write(q,rest),src,form,Token.write_exact(q,rest))
      +at = Tail.source_at(p,s,src,t,n,i,eq,cur)
      +v : Utf8.scalars(src) = (%eq : Utf8.scalars(_); valid)
      +tail = Partition.drop_glyph(G.glyph(q),rest,v)
      piece(q,f,p,rest,g,t,n,i,acc,key,stack,depth,at,oks,cap,v,tail,allowed,
        +left => +p1 => +j => w => c => h => replay(fuel,rest,bad,left,p1,g,t,n,j,w,key,stack,depth,c,h,cap,tail,
          Read.child_room(fuel,s,rest,Read.progress(s,q,rest,form),room)))
