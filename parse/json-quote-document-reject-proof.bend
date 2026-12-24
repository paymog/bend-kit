import Base
import ./json.bend as J
import ./json-quote-token-proof.bend as Token
import ./json-quote-recognize-proof.bend as Read
import ./json-quote-grammar-copy-proof.bend as Copy
import ./json-quote-lookahead-proof.bend as Look
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-quote-packed-reject-proof.bend as Packed
import ./json-quote-string-reject-proof.bend as Reject
import ./json-quote-string-document-reject-proof.bend as Text
import ./json-quote-derived-agreement-proof.bend as Agreement
import ./json-string-grammar-proof.bend as G
import ./json-unicode-unit-proof.bend as U
import ./json-input-cursor-proof.bend as Input
import ./json-root-proof.bend as Root
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-whitespace-proof.bend as Space
import ./json-valid.bend as Domain
import ./json-reference.bend as Project
import ../encoding/utf8-spec.bend as Utf8
import ../json/hub/value-lead-proof.bend as Lead
import ../json/number-scan-proof.bend as Config
import ../json/scan-proof.bend as Scan
import ../bytes/append-proof.bend as Offset
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def bad_unit(+s: String,+t: String,+eq: {s == "\\u" ++ t : String},reasons: Copy.Dup(Look.BadHex<t>)) -> Copy.Dup(Token.Reject<s>):
  (a,b) = reasons
  (Token.BadUnit{t,eq,a},Token.BadUnit{t,eq,b})

def bad_follower(+s: String,+q: U.Quad,+t: String,+eq: {s == U.spell(q,"\\u" ++ t) : String},+hi: {J.is_hi(U.value(q)) == True{} : Bool},
    digits: Copy.Dup(U.digits(q)),reasons: Copy.Dup(Look.BadHex<t>)) -> Copy.Dup(Token.Reject<s>):
  (a,b) = digits
  (c,d) = reasons
  (Token.BadFollower{q,t,eq,hi,a,c},Token.BadFollower{q,t,eq,hi,b,d})

def reason(+s: String,bad: Token.Reject<s>) -> Copy.Dup(Token.Reject<s>):
  match bad:
    case Token.MissingClose{+e}: (Token.MissingClose{e},Token.MissingClose{e})
    case Token.BadRaw{+c,+t,+e,+q,+b,+p}: (Token.BadRaw{c,t,e,q,b,p},Token.BadRaw{c,t,e,q,b,p})
    case Token.MissingEscape{+e}: (Token.MissingEscape{e},Token.MissingEscape{e})
    case Token.BadShort{+c,+t,+e,+u,+b}: (Token.BadShort{c,t,e,u,b},Token.BadShort{c,t,e,u,b})
    case Token.BadUnit{+t,e,b}: bad_unit(s,t,e,Reject.copy_bad(t,b))
    case Token.BadFollower{+q,+t,e,h,a,b}: bad_follower(s,q,t,e,h,Copy.quad(q,a),Reject.copy_bad(t,b))

def here(+s: String,rs: Copy.Dup(Token.Reject<s>)) -> Copy.Dup(Read.BadPath<s>):
  (a,b) = rs
  (Read.Here{a},Read.Here{b})

def later(+s: String,+q: G.ScalarPiece,+t: String,+eq: {s == Token.Write(q,t) : String},
    steps: Copy.Dup(G.allowed(q,t)),paths: Copy.Dup(Read.BadPath<t>)) -> Copy.Dup(Read.BadPath<s>):
  (a,b) = steps
  (c,d) = paths
  (Read.Later{q,t,eq,a,c},Read.Later{q,t,eq,b,d})

def copy_path(f: Nat,+s: String,path: Read.BadPath<s>,room: N.lt(String.length(s),f)) -> Copy.Dup(Read.BadPath<s>):
  match f path:
    case _ Read.Here{r}: here(s,reason(s,r))
    case 0n Read.Later{q,t,e,a,b}: Empty.absurd(Copy.Dup(Read.BadPath<s>),N.lt_zero(String.length(s))(room))
    case 1n+ +left Read.Later{+q,+t,+e,a,b}:
      later(s,q,t,e,Copy.piece(q,t,a),copy_path(left,t,b,Read.child_room(left,s,t,Read.progress(s,q,t,e),room)))

def entry(+w: String,+s: String,+t: Tree.Tree<U32>,+n: U32,+white: Scan.Oks(~J.is_ws,Domain.codes(w)),valid: Utf8.scalars(s),
    cur: Scan.Cur(Wire.bytes(Agreement.source(w,s)),t,n,0),path: Read.BadPath<s>) ->
    {Ref.parse.bytes(Bytes.Bytes{n,Tree.reify(U32,t)}) == None{} : Maybe<&1,Ref.Val>}:
  +source : String = SCon{Chr{34},s}
  +p = Domain.codes(w)
  +xs = Wire.bytes(s)
  +wire : List<&2,U32> = 34 <> xs
  +g = Space.fuel(n)
  +f : Nat = 3n+Nat.mul(U32.to_nat(n),4n)
  +i = Offset.advance(Scan.len(p),0)
  +j = U32.add(i,1)
  -init = Ref.w.new()
  +whole : Scan.Cur(List.append(&2,U32,p,wire),t,n,0) = (%Space.codes(w,source,Space.chars_ok(w,white)) : Scan.Cur(_,t,n,0); cur)
  +rest = Suffix.cursor_after(p,wire,t,n,0,whole)
  +inside = Scan.cur.next(34,xs,t,n,i,rest)
  +enough = Space.enough(U32.to_nat(n))
  -a = Space.run(1n+f,g,t,n,Ref.BValue{0,Nil{}},0)
  -b = Space.run(1n+f,g,t,n,Ref.BValue{i,Nil{}},0)
  -c = Space.run(f,g,t,n,Ref.BEsc{j,init,False{},Nil{}},0)
  +start_eq = Space.packed_value(p,wire,t,n,g,f,0,i,Nil{},0,whole,Space.bytes_ok(w,Space.chars_ok(w,white)),
    Suffix.run_room(p,wire,t,n,0,g,whole,enough),{==},Scan.cur.len(wire,t,n,i,rest))
  +open_eq = Lead.value.step(Config.Loose{},f,g,t,n,i,wire,Nil{},0,Ref.BEsc{j,init,False{},Nil{}},rest,{==},{==})
  +reject = Packed.replay(1n+String.length(s),s,path,f,Nil{},g,t,n,j,init,False{},Nil{},0,inside,Unit{},enough,valid,N.lt_succ_self(String.length(s)))
  %Equal.sym(Nat,g,1n+f,N.add_comm(Nat.mul(U32.to_nat(n),4n),4n)) : {Space.run(_,g,t,n,Ref.BValue{0,Nil{}},0) == None{} : Maybe<&1,Ref.Val>}
  Equal.trans(Maybe<&1,Ref.Val>,a,b,None{},start_eq,Equal.trans(Maybe<&1,Ref.Val>,b,c,None{},open_eq,reject))

def packed(+w: String,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),white: Scan.Oks(~J.is_ws,Domain.codes(w)),
    +input: Domain.Text(Agreement.source(w,s),lim),path: Read.BadPath<s>) ->
    {Ref.parse.bytes(Ref.utf8(Agreement.source(w,s))) == None{} : Maybe<&1,Ref.Val>}:
  (+valid,+fit) = input
  +src = Agreement.source(w,s)
  +rest : String = SCon{Chr{34},s}
  +t = Input.tree(src)
  +n = Input.count(src)
  %Equal.sym(Bytes.Bytes,Ref.utf8(src),Bytes.Bytes{n,Tree.reify(U32,t)},Input.bytes(src,lim,cap,input)) : {Ref.parse.bytes(_) == None{} : Maybe<&1,Ref.Val>}
  entry(w,s,t,n,white,Wire.scalar_tail(34,s,Suffix.valid_tail(w,rest,valid)),Input.cursor(src,lim,cap,input),path)

# Keep the driver outputs opaque in the equality motive (bendlang/bend#1071).
def both_none(-r: Maybe<&1,Ref.Val>,+j: Maybe<&2,J.Val>,packed_eq: {r == None{} : Maybe<&1,Ref.Val>},
    string_eq: {j == None{} : Maybe<&2,J.Val>}) -> {Project.result(r) == j : Maybe<&2,J.Val>}:
  Equal.trans(Maybe<&2,J.Val>,Project.result(r),None{},j,
    Equal.cong(Maybe<&1,Ref.Val>,Maybe<&2,J.Val>,Project.result,r,None{},packed_eq),
    Equal.sym(Maybe<&2,J.Val>,j,None{},string_eq))

def reject(+w: String,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+white: Scan.Oks(~J.is_ws,Domain.codes(w)),
    +input: Domain.Text(Agreement.source(w,s),lim),paths: Copy.Dup(Read.BadPath<s>)) -> Agreement.Agreement(Agreement.source(w,s)):
  (+valid,+fit) = input
  (bytes_path,text_path) = paths
  +src = Agreement.source(w,s)
  both_none(Ref.parse.bytes(Ref.utf8(src)),J.parse(src),packed(w,s,lim,cap,white,input,bytes_path),
    Text.string(w,s,lim,cap,Space.chars_ok(w,white),Root.char_fits(src,lim,fit),text_path))

def decide(+w: String,+s: String,+lim: Nat,cap: N.le(lim,L.pow2(32n)),white: Scan.Oks(~J.is_ws,Domain.codes(w)),
    input: Domain.Text(Agreement.source(w,s),lim),decision: Read.Decision<s>) -> Agreement.Agreement(Agreement.source(w,s)):
  match decision:
    case Read.Recognized{+pieces,+tail,form,grammar}: Agreement.recognized(w,s,pieces,tail,lim,cap,white,input,form,grammar)
    case Read.Rejected{path}: reject(w,s,lim,cap,white,input,copy_path(1n+String.length(s),s,path,N.lt_succ_self(String.length(s))))

def document(+w: String,+s: String,+lim: Nat,cap: N.le(lim,L.pow2(32n)),white: Scan.Oks(~J.is_ws,Domain.codes(w)),
    input: Domain.Text(Agreement.source(w,s),lim)) -> Agreement.Agreement(Agreement.source(w,s)):
  decide(w,s,lim,cap,white,input,Read.recognize(s))
