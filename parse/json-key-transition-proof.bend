import Base
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-container-key-syntax-proof.bend as Syntax
import ./json-string-key-prefix-proof.bend as Source
import ./json-key-agreement-proof.bend as Good
import ./json-key-reject-agreement-proof.bend as Bad
import ./json-container-evidence-proof.bend as Evidence
import ./json-quote-grammar-copy-proof.bend as Copy
import ./json-quote-recognize-proof.bend as Read
import ./json-container-punctuation-proof.bend as Punct
import ./json-string-grammar-proof.bend as G
import ./json-quote-document-reject-proof.bend as QuoteReject
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-quote-packed-partition-proof.bend as Partition
import ./json-suffix-agreement-proof.bend as Suffix
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type KeyStep<-s: String,-o: U32,-f: Nat,-g: Nat,-t: Tree.Tree<U32>,-n: U32,-i: U32,-d: U32,
    -seen: List<&1,Bytes.Bytes & Ref.Val>,-up: List<&1,Ref.Open>> is Type:
  Rejected{proof: Bad.Rejected<s,o,f,g,t,n,i,d,Ref.OObj{seen} <> up>}
  Accepted{tail: String,proof: Good.Matched<s,o,f,g,t,n,i,d,seen,up,tail>}

# The source remains abstract in transports so they do not unfold either parser (bendlang/bend#1071).
type SourceAt<-s: String,-o: U32,-lim: Nat,-t: Tree.Tree<U32>,-n: U32,-i: U32> is Data:
  SourceAt{domain: Domain.Text(s,lim),fit: N.lt(Nat.add(U32.to_nat(o),String.length(s)),lim),cur: Scan.Cur(Wire.bytes(s),t,n,i)}

def source_at(+a: String,+b: String,+o: U32,+lim: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,eq: {a == b : String},
    src: SourceAt<a,o,lim,t,n,i>) -> SourceAt<b,o,lim,t,n,i>:
  %eq : SourceAt<_,o,lim,t,n,i>
  src

def result_at(+a: String,+b: String,+o: U32,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -seen: List<&1,Bytes.Bytes & Ref.Val>,-up: List<&1,Ref.Open>,eq: {a == b : String},proof: KeyStep<a,o,f,g,t,n,i,d,seen,up>) -> KeyStep<b,o,f,g,t,n,i,d,seen,up>:
  %eq : KeyStep<_,o,f,g,t,n,i,d,seen,up>
  proof

def reached(+p: String,+s: String,+o: U32,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-stack: List<&1,Ref.Open>,
    +lim: Nat,cap: N.le(lim,L.pow2(32n)),room: N.le(U32.to_nat(n),g),white: Scan.Oks(~J.is_ws,Domain.codes(p)),
    src: SourceAt<p ++ SCon{Chr{34},s},o,lim,t,n,i>,path: Copy.Dup(Read.BadPath<s>)) -> Bad.Rejected<p ++ SCon{Chr{34},s},o,f,g,t,n,i,d,stack>:
  SourceAt{dom,fit,cur} = src
  (valid,bytes) = dom
  +body : String = SCon{Chr{34},s}
  Bad.malformed(p,s,o,f,g,t,n,i,d,stack,lim,cap,room,white,Wire.scalar_tail(34,s,Partition.drop_scalars(p,body,valid)),fit,cur,path)

def no_quote(+p: String,+s: String,+o: U32,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-stack: List<&1,Ref.Open>,
    +lim: Nat,room: N.le(U32.to_nat(n),g),white: Scan.Oks(~J.is_ws,Domain.codes(p)),stop: Suffix.nonspace(s),
    src: SourceAt<p ++ s,o,lim,t,n,i>,fault: Copy.Dup(Punct.Missing<34,s>)) -> Bad.Rejected<p ++ s,o,f,g,t,n,i,d,stack>:
  SourceAt{dom,fit,cur} = src
  (valid,bytes) = dom
  Bad.no_quote(p,s,o,f,g,t,n,i,d,stack,white,stop,Partition.drop_scalars(p,s,valid),room,cur,fault)

def accepted(+p: String,+ps: List<&2,G.ScalarPiece>,+q: String,+tail: String,+o: U32,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,
    +n: U32,+i: U32,+d: U32,seen: List<&1,Bytes.Bytes & Ref.Val>,up: List<&1,Ref.Open>,+lim: Nat,cap: N.le(lim,L.pow2(32n)),
    room: N.le(U32.to_nat(n),g),before: Scan.Oks(~J.is_ws,Domain.codes(p)),after: Scan.Oks(~J.is_ws,Domain.codes(q)),
    src: SourceAt<Source.source(p,ps,q,tail),o,lim,t,n,i>,grammar: G.valid(ps,SCon{Chr{34},Source.tail(q,tail)})) ->
    KeyStep<Source.source(p,ps,q,tail),o,f,g,t,n,i,d,seen,up>:
  SourceAt{dom,fit,cur} = src
  Accepted{tail,Good.recognized(p,ps,q,tail,o,f,g,t,n,i,d,seen,up,lim,cap,room,before,after,fit,cur,dom,Copy.valid(ps,SCon{Chr{34},Source.tail(q,tail)},grammar))}

def no_colon(+p: String,+ps: List<&2,G.ScalarPiece>,+q: String,+r: String,+o: U32,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,
    +n: U32,+i: U32,+d: U32,-stack: List<&1,Ref.Open>,+lim: Nat,cap: N.le(lim,L.pow2(32n)),room: N.le(U32.to_nat(n),g),
    before: Scan.Oks(~J.is_ws,Domain.codes(p)),after: Scan.Oks(~J.is_ws,Domain.codes(q)),stop: Suffix.nonspace(r),
    src: SourceAt<Bad.colon_source(p,ps,q,r),o,lim,t,n,i>,fault: Punct.Missing<58,r>,grammar: G.valid(ps,SCon{Chr{34},q ++ r})) ->
    Bad.Rejected<Bad.colon_source(p,ps,q,r),o,f,g,t,n,i,d,stack>:
  SourceAt{dom,fit,cur} = src
  (valid,bytes) = dom
  Bad.missing_colon(p,ps,q,r,o,f,g,t,n,i,d,stack,lim,cap,room,before,after,stop,valid,fit,cur,Evidence.duplicate(58,r,fault),Copy.valid(ps,SCon{Chr{34},q ++ r},grammar))

def choose(+s: String,+o: U32,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    seen: List<&1,Bytes.Bytes & Ref.Val>,up: List<&1,Ref.Open>,+lim: Nat,cap: N.le(lim,L.pow2(32n)),room: N.le(U32.to_nat(n),g),
    src: SourceAt<s,o,lim,t,n,i>,decision: Syntax.Decision<s>) -> KeyStep<s,o,f,g,t,n,i,d,seen,up>:
  match decision:
    case Syntax.Accepted{+p,+ps,+q,+r,+form,white,post,grammar}:
      +a = Source.source(p,ps,q,r)
      result_at(a,s,o,f,g,t,n,i,d,seen,up,Equal.sym(String,s,a,form),
        accepted(p,ps,q,r,o,f,g,t,n,i,d,seen,up,lim,cap,room,Evidence.white(p,white),Evidence.white(q,post),source_at(s,a,o,lim,t,n,i,form,src),grammar))
    case Syntax.NoOpening{+p,+r,+form,white,stop,fault}:
      +a = p ++ r
      result_at(a,s,o,f,g,t,n,i,d,seen,up,Equal.sym(String,s,a,form),
        Rejected{no_quote(p,r,o,f,g,t,n,i,d,Ref.OObj{seen} <> up,lim,room,Evidence.white(p,white),Suffix.stop_data(r,stop),
          source_at(s,a,o,lim,t,n,i,form,src),Evidence.duplicate(34,r,fault))})
    case Syntax.BadString{+p,+r,+form,white,path}:
      +a = p ++ SCon{Chr{34},r}
      +h = String.length(r)
      result_at(a,s,o,f,g,t,n,i,d,seen,up,Equal.sym(String,s,a,form),
        Rejected{reached(p,r,o,f,g,t,n,i,d,Ref.OObj{seen} <> up,lim,cap,room,Evidence.white(p,white),
          source_at(s,a,o,lim,t,n,i,form,src),QuoteReject.copy_path(1n+h,r,path,N.lt_succ_self(h)))})
    case Syntax.NoColon{+p,+ps,+q,+r,+form,white,post,grammar,stop,fault}:
      +a = Bad.colon_source(p,ps,q,r)
      result_at(a,s,o,f,g,t,n,i,d,seen,up,Equal.sym(String,s,a,form),
        Rejected{no_colon(p,ps,q,r,o,f,g,t,n,i,d,Ref.OObj{seen} <> up,lim,cap,room,Evidence.white(p,white),Evidence.white(q,post),Suffix.stop_data(r,stop),
          source_at(s,a,o,lim,t,n,i,form,src),fault,grammar)})

def key(+s: String,+o: U32,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    seen: List<&1,Bytes.Bytes & Ref.Val>,up: List<&1,Ref.Open>,+lim: Nat,cap: N.le(lim,L.pow2(32n)),room: N.le(U32.to_nat(n),g),
    src: SourceAt<s,o,lim,t,n,i>) -> KeyStep<s,o,f,g,t,n,i,d,seen,up>:
  choose(s,o,f,g,t,n,i,d,seen,up,lim,cap,room,src,Syntax.read(s))
