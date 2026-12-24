import Base
import ./json-number-document-proof.bend as Doc
import ./json-number-packed-miss-proof.bend as Bad
import ./json-number-grammar-proof.bend as G
import ./json-number-reject-syntax-proof.bend as Reject
import ./json-number-input-proof.bend as Syntax
import ./json-number-string-proof.bend as Text
import ./json-whitespace-proof.bend as Space
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-valid.bend as Domain
import ./json-input-cursor-proof.bend as Input
import ./json.bend as J
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import ../json/hub/number-scan-proof.bend as Hub
import ../json/number-scan-proof.bend as Config
import ../json/value-model.bend as Model
import ../bytes/append-proof.bend as Offset
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def run(+w: List<&2,U32>,+c: U32,+more: List<&2,U32>,+xs: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,
    +cur: Scan.Cur(List.append(&2,U32,w,c <> List.append(&2,U32,more,xs)),t,n,0),white: Scan.Oks(~Ref.is_ws,w),
    stop: {Ref.is_ws(c) == False{} : Bool},bad: Bad.Missing(c <> more,0,xs)) ->
    {Ref.parse.bytes(Bytes.Bytes{n,Tree.reify(U32,t)}) == None{} : Maybe<&1,Ref.Val>}:
  +p : List<&2,U32> = c <> more
  +q : List<&2,U32> = c <> List.append(&2,U32,more,xs)
  +i = Offset.advance(Scan.len(w),0)
  +g = Space.fuel(n)
  +f : Nat = 3n+Doc.fuel(p,n)
  +k = Hub.steps(p,0)
  +rest = Suffix.cursor_after(w,q,t,n,0,cur)
  +large = Space.enough(U32.to_nat(n))
  +room = Suffix.run_room(p,xs,t,n,i,U32.to_nat(n),rest,N.le_refl(U32.to_nat(n)))
  -start = Space.run(1n+Nat.add(k,f),g,t,n,Ref.BValue{0,Nil{}},0)
  -mid = Space.run(1n+Nat.add(k,f),g,t,n,Ref.BValue{i,Nil{}},0)
  +lead : {start == mid : Maybe<&1,Ref.Val>} = Space.packed_value(w,q,t,n,g,Nat.add(k,f),0,i,Nil{},0,cur,white,
    Suffix.run_room(w,q,t,n,0,g,cur,large),stop,Scan.cur.len(q,t,n,i,rest))
  +failure : {mid == None{} : Maybe<&1,Ref.Val>} = Bad.value(c,more,xs,f,g,t,n,i,Nil{},0,rest,
    N.le_trans(Scan.len(p),U32.to_nat(n),g,room,large),bad)
  Doc.production(1n+Nat.add(k,f),t,n,None{},Doc.fuel_eq(p,n,room,{==}),
    Equal.trans(Maybe<&1,Ref.Val>,start,mid,None{},lead,failure))

def document(+w: String,+c: U32,+more: List<&2,U32>,+tail: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),+text: Domain.Text(w ++ (Model.byte.text(c <> more) ++ tail),lim),
    ascii: G.Ascii(c <> more),stop: {Ref.is_ws(c) == False{} : Bool},bad: Bad.Missing(c <> more,0,Domain.codes(Utf8.encode(tail)))) ->
    {Ref.parse.bytes(Ref.utf8(w ++ (Model.byte.text(c <> more) ++ tail))) == None{} : Maybe<&1,Ref.Val>}:
  +p : List<&2,U32> = c <> more
  +src = w ++ (Model.byte.text(p) ++ tail)
  +t = Input.tree(src)
  +n = Input.count(src)
  +xs = Domain.codes(Utf8.encode(tail))
  +pre = Domain.codes(w)
  +wire = Doc.spell(w,p,tail,white,ascii)
  +cur : Scan.Cur(List.append(&2,U32,pre,c <> List.append(&2,U32,more,xs)),t,n,0) =
    (%wire : Scan.Cur(_,t,n,0); Input.cursor(src,lim,cap,text))
  %Equal.sym(Bytes.Bytes,Ref.utf8(src),Bytes.Bytes{n,Tree.reify(U32,t)},Input.bytes(src,lim,cap,text)) :
    {Ref.parse.bytes(_) == None{} : Maybe<&1,Ref.Val>}
  run(pre,c,more,xs,t,n,cur,Space.bytes_ok(w,Space.chars_ok(w,white)),stop,bad)

def nonempty(neg: Bool,i: G.Integer,+tail: List<&2,U32>) -> N.lt(0n,Scan.len(G.signed(neg,i,tail))):
  match neg i:
    case False{} G.IntZero{}: {==}
    case False{} G.Nonzero{h,t,ok,nz,rest}: {==}
    case True{} _: {==}

def nonspace(neg: Bool,i: G.Integer,+tail: List<&2,U32>) -> {Ref.is_ws(Scan.first(G.signed(neg,i,tail))) == False{} : Bool}:
  match neg i:
    case False{} G.IntZero{}: {==}
    case False{} G.Nonzero{+h,t,ok,nz,rest}: Suffix.not_ascii_space(h,G.digit_lo(h,ok))
    case True{} _: {==}

def spelled(+w: String,p: List<&2,U32>,+tail: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    white: Scan.Oks(~J.is_ws,Domain.codes(w)),text: Domain.Text(w ++ (Model.byte.text(p) ++ tail),lim),
    ascii: G.Ascii(p),positive: N.lt(0n,Scan.len(p)),stop: {Ref.is_ws(Scan.first(p)) == False{} : Bool},
    bad: Bad.Missing(p,0,Domain.codes(Utf8.encode(tail)))) ->
    {Ref.parse.bytes(Ref.utf8(w ++ (Model.byte.text(p) ++ tail))) == None{} : Maybe<&1,Ref.Val>}:
  match p:
    case Nil{}:
      Empty.absurd({Ref.parse.bytes(Ref.utf8(w ++ tail)) == None{} : Maybe<&1,Ref.Val>},Config.false_true(positive))
    case Con{c,t}: document(w,c,t,tail,lim,cap,white,text,ascii,stop,bad)

def dot(+w: String,+neg: Bool,+i: G.Integer,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    white: Scan.Oks(~J.is_ws,Domain.codes(w)),text: Domain.Text(w ++ (Model.byte.text(G.signed(neg,i,46 <> Nil{})) ++ s),lim),
    valid: Utf8.scalars(s),no: Text.no_digit(s)) ->
    {Ref.parse.bytes(Ref.utf8(w ++ (Model.byte.text(G.signed(neg,i,46 <> Nil{})) ++ s))) == None{} : Maybe<&1,Ref.Val>}:
  +r : List<&2,U32> = 46 <> Nil{}
  spelled(w,G.signed(neg,i,r),s,lim,cap,white,text,G.ascii_signed(neg,i,r,({==},Unit{})),
    nonempty(neg,i,r),nonspace(neg,i,r),Reject.dot(neg,i,s,valid,no))

def sign_ascii(sig: G.Sign) -> G.Ascii(Reject.sign_bytes(sig)):
  match sig:
    case G.Unsigned{}: Unit{}
    case G.Plus{}: ({==},Unit{})
    case G.Minus{}: ({==},Unit{})

def letter_ascii(l: G.Letter) -> {U32.is_lt(Syntax.lead_letter(l),128) == True{} : Bool}:
  match l:
    case G.Lower{}: {==}
    case G.Upper{}: {==}

def exp_prefix(+f: G.Fraction,+l: G.Letter,+sig: G.Sign) -> List<&2,U32>:
  G.fraction(f,Syntax.lead_letter(l) <> Reject.sign_bytes(sig))

def exponent(+w: String,+neg: Bool,+i: G.Integer,+f: G.Fraction,+l: G.Letter,+sig: G.Sign,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    white: Scan.Oks(~J.is_ws,Domain.codes(w)),text: Domain.Text(w ++ (Model.byte.text(G.signed(neg,i,exp_prefix(f,l,sig))) ++ s),lim),
    valid: Utf8.scalars(s),stop: Syntax.sign_stop(sig,s),no: Text.no_digit(s)) ->
    {Ref.parse.bytes(Ref.utf8(w ++ (Model.byte.text(G.signed(neg,i,exp_prefix(f,l,sig))) ++ s))) == None{} : Maybe<&1,Ref.Val>}:
  +r = exp_prefix(f,l,sig)
  +k : List<&2,U32> = Syntax.lead_letter(l) <> Reject.sign_bytes(sig)
  spelled(w,G.signed(neg,i,r),s,lim,cap,white,text,G.ascii_signed(neg,i,r,G.ascii_frac(f,k,(letter_ascii(l),sign_ascii(sig)))),
    nonempty(neg,i,r),nonspace(neg,i,r),Reject.exponent(neg,i,f,l,sig,s,valid,stop,no))
