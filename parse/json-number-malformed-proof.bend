import Base
import ./json.bend as J
import ./json-number-replay-proof.bend as Replay
import ./json-number-document-proof.bend as Doc
import ./json-number-minus-document-proof.bend as Minus
import ./json-number-boundary-proof.bend as Boundary
import ./json-ascii-dispatch-proof.bend as Wire
import ./json-reference.bend as Project
import ./json-number-string-proof.bend as Text
import ./json-number-string-reject-proof.bend as StringSide
import ./json-number-reject-document-proof.bend as Packed
import ./json-number-reject-syntax-proof.bend as SyntaxBytes
import ./json-number-input-proof.bend as Syntax
import ./json-number-grammar-proof.bend as G
import ./json-whitespace-proof.bend as Space
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-root-proof.bend as Root
import ./json-token-proof.bend as Token
import ./json-valid.bend as Domain
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import ../json/value-model.bend as Model
import ../json/number-scan-proof.bend as Config
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def unsigned(+i: G.Integer,+f: G.Fraction,+p: List<&2,U32>,+s: String) ->
    {Model.byte.text(G.integer(i,G.fraction(f,p))) ++ s == Text.body_text(i,f,G.NoExponent{}) ++ (Model.byte.text(p) ++ s) : String}:
  +q = G.fraction(f,p)
  +a = Text.integer_text(i)
  +b = Text.fraction_text(f)
  +t = Model.byte.text(p)
  %Equal.sym(String,Model.byte.text(G.integer(i,q)),a ++ Model.byte.text(q),Text.integer_join(i,q)) : {_ ++ s == Text.body_text(i,f,G.NoExponent{}) ++ (t ++ s) : String}
  %Equal.sym(String,Model.byte.text(q),b ++ t,Text.fraction_join(f,p)) : {(a ++ _) ++ s == (a ++ (b ++ SNil{})) ++ (t ++ s) : String}
  %Equal.sym(String,b ++ SNil{},b,Token.append_empty(b)) : {(a ++ (b ++ t)) ++ s == (a ++ _) ++ (t ++ s) : String}
  Equal.trans(String,(a ++ (b ++ t)) ++ s,a ++ (b ++ (t ++ s)),(a ++ b) ++ (t ++ s),Replay.append_three(a,b,t,s),
    Equal.sym(String,(a ++ b) ++ (t ++ s),a ++ (b ++ (t ++ s)),Token.append_assoc(a,b,t ++ s)))

def signed(neg: Bool,+i: G.Integer,+f: G.Fraction,+p: List<&2,U32>,+s: String) ->
    {Model.byte.text(G.signed(neg,i,G.fraction(f,p))) ++ s == Text.number_text(neg,i,f,G.NoExponent{}) ++ (Model.byte.text(p) ++ s) : String}:
  match neg:
    case False{}: unsigned(i,f,p,s)
    case True{}:
      Equal.cong(String,String,x => SCon{Chr{45},x},Model.byte.text(G.integer(i,G.fraction(f,p))) ++ s,
        Text.body_text(i,f,G.NoExponent{}) ++ (Model.byte.text(p) ++ s),unsigned(i,f,p,s))

def sign(sig: G.Sign,+s: String) -> {Model.byte.text(SyntaxBytes.sign_bytes(sig)) ++ s == Syntax.lead_sign(sig) ++ s : String}:
  match sig:
    case G.Unsigned{}: {==}
    case G.Plus{}: {==}
    case G.Minus{}: {==}

def exponent_suffix(+l: G.Letter,+sig: G.Sign,+s: String) ->
    {Model.byte.text(Syntax.lead_letter(l) <> SyntaxBytes.sign_bytes(sig)) ++ s == SCon{Chr{Syntax.lead_letter(l)},Syntax.lead_sign(sig) ++ s} : String}:
  Equal.cong(String,String,x => SCon{Chr{Syntax.lead_letter(l)},x},Model.byte.text(SyntaxBytes.sign_bytes(sig)) ++ s,Syntax.lead_sign(sig) ++ s,sign(sig,s))

def packed_as(+from: String,+to: String,eq: {from == to : String},
    proof: {Ref.parse.bytes(Ref.utf8(from)) == None{} : Maybe<&1,Ref.Val>}) ->
    {Ref.parse.bytes(Ref.utf8(to)) == None{} : Maybe<&1,Ref.Val>}:
  %eq : {Ref.parse.bytes(Ref.utf8(_)) == None{} : Maybe<&1,Ref.Val>}
  proof

def dot_tail(+s: String) -> String:
  SCon{Chr{46},s}

def dot_form(+neg: Bool,+i: G.Integer,+s: String) -> String:
  Text.number_text(neg,i,G.NoFraction{},G.NoExponent{}) ++ dot_tail(s)

def dot(+w: String,+neg: Bool,+i: G.Integer,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),+text: Domain.Text(w ++ dot_form(neg,i,s),lim),
    hi: Syntax.int_stop(i,dot_tail(s)),+no: Text.no_digit(s)) ->
    {J.parse(w ++ dot_form(neg,i,s)) == None{} : Maybe<&2,J.Val>} &
    {Ref.parse.bytes(Ref.utf8(w ++ dot_form(neg,i,s))) == None{} : Maybe<&1,Ref.Val>}:
  (+chars,+bound) = text
  +p : List<&2,U32> = 46 <> Nil{}
  +q = Model.byte.text(G.signed(neg,i,p))
  +form = dot_form(neg,i,s)
  +src = w ++ form
  +wire = w ++ (q ++ s)
  +eq = Equal.cong(String,String,x => w ++ x,q ++ s,form,signed(neg,i,G.NoFraction{},p,s))
  +packed_text : Domain.Text(wire,lim) = (%Equal.sym(String,wire,src,eq) : Domain.Text(_,lim); (chars,bound))
  +valid : Utf8.scalars(wire) = (%Equal.sym(String,wire,src,eq) : Utf8.scalars(_); chars)
  (StringSide.dot(w,neg,i,s,lim,cap,Root.char_fits(src,lim,bound),Space.chars_ok(w,white),hi,no),
    packed_as(wire,src,eq,Packed.dot(w,neg,i,s,lim,cap,white,packed_text,Suffix.valid_tail(q,s,Suffix.valid_tail(w,q ++ s,valid)),no)))

def exp_tail(+l: G.Letter,+sig: G.Sign,+s: String) -> String:
  SCon{Chr{Syntax.lead_letter(l)},Syntax.lead_sign(sig) ++ s}

def exp_form(+neg: Bool,+i: G.Integer,+f: G.Fraction,+l: G.Letter,+sig: G.Sign,+s: String) -> String:
  Text.number_text(neg,i,f,G.NoExponent{}) ++ exp_tail(l,sig,s)

def exponent(+w: String,+neg: Bool,+i: G.Integer,+f: G.Fraction,+l: G.Letter,+sig: G.Sign,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),+text: Domain.Text(w ++ exp_form(neg,i,f,l,sig,s),lim),
    hi: Syntax.int_stop(i,Text.fraction_text(f) ++ exp_tail(l,sig,s)),hf: Syntax.frac_stop(f,exp_tail(l,sig,s)),
    +sign: Syntax.sign_stop(sig,s),+no: Text.no_digit(s)) ->
    {J.parse(w ++ exp_form(neg,i,f,l,sig,s)) == None{} : Maybe<&2,J.Val>} &
    {Ref.parse.bytes(Ref.utf8(w ++ exp_form(neg,i,f,l,sig,s))) == None{} : Maybe<&1,Ref.Val>}:
  (+chars,+bound) = text
  +p : List<&2,U32> = Syntax.lead_letter(l) <> SyntaxBytes.sign_bytes(sig)
  +q = Model.byte.text(G.signed(neg,i,G.fraction(f,p)))
  +m = Text.number_text(neg,i,f,G.NoExponent{})
  +form = exp_form(neg,i,f,l,sig,s)
  +wire = w ++ (q ++ s)
  +src = w ++ form
  +spell : {q ++ s == form : String} =
    Equal.trans(String,q ++ s,m ++ (Model.byte.text(p) ++ s),form,signed(neg,i,f,p,s),
      Equal.cong(String,String,x => m ++ x,Model.byte.text(p) ++ s,exp_tail(l,sig,s),exponent_suffix(l,sig,s)))
  +eq = Equal.cong(String,String,x => w ++ x,q ++ s,form,spell)
  +packed_text : Domain.Text(wire,lim) = (%Equal.sym(String,wire,src,eq) : Domain.Text(_,lim); (chars,bound))
  +valid : Utf8.scalars(wire) = (%Equal.sym(String,wire,src,eq) : Utf8.scalars(_); chars)
  (StringSide.exponent(w,neg,i,f,l,sig,s,lim,cap,Root.char_fits(src,lim,bound),Space.chars_ok(w,white),hi,hf,sign,no),
    packed_as(wire,src,eq,Packed.exponent(w,neg,i,f,l,sig,s,lim,cap,white,packed_text,Suffix.valid_tail(q,s,Suffix.valid_tail(w,q ++ s,valid)),sign,no)))

def agreement(+src: String,proofs: {J.parse(src) == None{} : Maybe<&2,J.Val>} &
    {Ref.parse.bytes(Ref.utf8(src)) == None{} : Maybe<&1,Ref.Val>}) ->
    {Project.result(Ref.parse.bytes(Ref.utf8(src))) == J.parse(src) : Maybe<&2,J.Val>}:
  (a,b) = proofs
  Equal.trans(Maybe<&2,J.Val>,Project.result(Ref.parse.bytes(Ref.utf8(src))),None{},J.parse(src),
    Equal.cong(Maybe<&1,Ref.Val>,Maybe<&2,J.Val>,Project.result,Ref.parse.bytes(Ref.utf8(src)),None{},b),
    Equal.sym(Maybe<&2,J.Val>,J.parse(src),None{},a))

def leading(+s: String) -> Data:
  {Bool.or(U32.is_eq(Wire.first(s),45),Ref.digit(Wire.first(s))) == True{} : Bool}

def minus_false(s: String,stop: Syntax.no_minus(s)) -> {U32.is_eq(Wire.first(s),45) == False{} : Bool}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{h},t}: stop

def no_unsigned(+s: String,lead: leading(s),minus: Syntax.no_minus(s),digit: Text.no_digit(s)) -> Empty:
  +c = Wire.first(s)
  +route : {Bool.or(False{},Ref.digit(c)) == True{} : Bool} = (%minus_false(s,minus) : {Bool.or(_,Ref.digit(c)) == True{} : Bool}; lead)
  Config.false_true(Equal.trans(Bool,False{},Ref.digit(c),True{},Equal.sym(Bool,Ref.digit(c),False{},Boundary.digit_false(s,digit)),route))

def number_agrees(+w: String,+s: String) -> Type:
  {Project.result(Ref.parse.bytes(Ref.utf8(w ++ s))) == J.parse(w ++ s) : Maybe<&2,J.Val>}

def no_integer(neg: Bool,+w: String,+b: String,+lim: Nat,cap: N.le(lim,L.pow2(32n)),
    white: Scan.Oks(~J.is_ws,Domain.codes(w)),text: Domain.Text(w ++ Syntax.minus_prefix(neg,b),lim),
    lead: leading(Syntax.minus_prefix(neg,b)),stop: Syntax.minus_stop(neg,b),digit: Text.no_digit(b)) ->
    number_agrees(w,Syntax.minus_prefix(neg,b)):
  match neg:
    case True{}: agreement(w ++ SCon{Chr{45},b},Minus.document(w,b,lim,cap,white,text,digit))
    case False{}: Empty.absurd(number_agrees(w,b),no_unsigned(b,lead,stop,digit))

def unsigned_shape(+i: G.Integer,+f: G.Fraction,+t: String) ->
    {Text.integer_text(i) ++ (Text.fraction_text(f) ++ t) == Text.number_text(False{},i,f,G.NoExponent{}) ++ t : String}:
  +a = Text.integer_text(i)
  +b = Text.fraction_text(f)
  %Equal.sym(String,b ++ SNil{},b,Token.append_empty(b)) : {a ++ (b ++ t) == (a ++ _) ++ t : String}
  Equal.sym(String,(a ++ b) ++ t,a ++ (b ++ t),Token.append_assoc(a,b,t))

def exponent_shape(neg: Bool,+i: G.Integer,+f: G.Fraction,+t: String) ->
    {Syntax.minus_prefix(neg,Text.integer_text(i) ++ (Text.fraction_text(f) ++ t)) ==
      Text.number_text(neg,i,f,G.NoExponent{}) ++ t : String}:
  match neg:
    case False{}: unsigned_shape(i,f,t)
    case True{}:
      +a = Text.integer_text(i)
      +b = Text.fraction_text(f)
      Equal.cong(String,String,x => SCon{Chr{45},x},a ++ (b ++ t),Text.number_text(False{},i,f,G.NoExponent{}) ++ t,unsigned_shape(i,f,t))

def dot_shape(+neg: Bool,+i: G.Integer,+s: String) ->
    {Syntax.minus_prefix(neg,Text.integer_text(i) ++ dot_tail(s)) == dot_form(neg,i,s) : String}:
  exponent_shape(neg,i,G.NoFraction{},dot_tail(s))

def transport(+w: String,+s: String,+r: String,eq: {s == r : String},proof: number_agrees(w,r)) -> number_agrees(w,s):
  %Equal.sym(String,s,r,eq) : number_agrees(w,_)
  proof

def spelled_dot(+w: String,+s: String,+b: String,+neg: Bool,+i: G.Integer,+a: String,+t: String,+lim: Nat,
    cap: N.le(lim,L.pow2(32n)),white: Scan.Oks(~J.is_ws,Domain.codes(w)),text: Domain.Text(w ++ s,lim),
    sign: {s == Syntax.minus_prefix(neg,b) : String},bi: {b == Text.integer_text(i) ++ a : String},
    hi: Syntax.int_stop(i,a),+punct: {a == dot_tail(t) : String},no: Text.no_digit(t)) -> number_agrees(w,s):
  +spelled : {b == Text.integer_text(i) ++ dot_tail(t) : String} =
    Equal.trans(String,b,Text.integer_text(i) ++ a,Text.integer_text(i) ++ dot_tail(t),bi,
      Equal.cong(String,String,x => Text.integer_text(i) ++ x,a,dot_tail(t),punct))
  +src = dot_form(neg,i,t)
  +eq : {s == src : String} =
    Equal.trans(String,s,Syntax.minus_prefix(neg,b),src,sign,
      Equal.trans(String,Syntax.minus_prefix(neg,b),Syntax.minus_prefix(neg,Text.integer_text(i) ++ dot_tail(t)),src,
        Equal.cong(String,String,x => Syntax.minus_prefix(neg,x),b,Text.integer_text(i) ++ dot_tail(t),spelled),dot_shape(neg,i,t)))
  transport(w,s,src,eq,agreement(w ++ src,dot(w,neg,i,t,lim,cap,white,(%eq : Domain.Text(w ++ _,lim); text),
    (%punct : Syntax.int_stop(i,_); hi),no)))

def spelled_exp(+w: String,+s: String,+b: String,+neg: Bool,+i: G.Integer,+f: G.Fraction,+l: G.Letter,+sig: G.Sign,
    +a: String,+r: String,+t: String,+lim: Nat,cap: N.le(lim,L.pow2(32n)),white: Scan.Oks(~J.is_ws,Domain.codes(w)),text: Domain.Text(w ++ s,lim),
    sign: {s == Syntax.minus_prefix(neg,b) : String},bi: {b == Text.integer_text(i) ++ a : String},hi: Syntax.int_stop(i,a),
    af: {a == Text.fraction_text(f) ++ r : String},hf: Syntax.frac_stop(f,r),+punct: {r == exp_tail(l,sig,t) : String},
    sig_stop: Syntax.sign_stop(sig,t),no: Text.no_digit(t)) -> number_agrees(w,s):
  +suffix = exp_tail(l,sig,t)
  +tail = Text.fraction_text(f) ++ suffix
  +int_text = Text.integer_text(i)
  +a_eq : {a == tail : String} =
    Equal.trans(String,a,Text.fraction_text(f) ++ r,tail,af,
      Equal.cong(String,String,x => Text.fraction_text(f) ++ x,r,suffix,punct))
  +b_eq : {b == int_text ++ tail : String} =
    Equal.trans(String,b,int_text ++ a,int_text ++ tail,bi,Equal.cong(String,String,x => int_text ++ x,a,tail,a_eq))
  +src = exp_form(neg,i,f,l,sig,t)
  +eq : {s == src : String} =
    Equal.trans(String,s,Syntax.minus_prefix(neg,b),src,sign,
      Equal.trans(String,Syntax.minus_prefix(neg,b),Syntax.minus_prefix(neg,int_text ++ tail),src,
        Equal.cong(String,String,x => Syntax.minus_prefix(neg,x),b,int_text ++ tail,b_eq),exponent_shape(neg,i,f,suffix)))
  transport(w,s,src,eq,agreement(w ++ src,exponent(w,neg,i,f,l,sig,t,lim,cap,white,(%eq : Domain.Text(w ++ _,lim); text),
    (%a_eq : Syntax.int_stop(i,_); hi),(%punct : Syntax.frac_stop(f,_); hf),sig_stop,no)))

def classified(+w: String,+s: String,+lim: Nat,cap: N.le(lim,L.pow2(32n)),white: Scan.Oks(~J.is_ws,Domain.codes(w)),
    text: Domain.Text(w ++ s,lim),lead: leading(s),parts: Syntax.Number<s>) -> number_agrees(w,s):
  match parts:
    case Syntax.Parts{+neg,+b,+sign,stop,Syntax.NoInteger{digit}}:
      +r = Syntax.minus_prefix(neg,b)
      transport(w,s,r,sign,no_integer(neg,w,b,lim,cap,white,(%sign : Domain.Text(w ++ _,lim); text),(%sign : leading(_); lead),stop,digit))
    case Syntax.Parts{neg,b,sign,stop,Syntax.NoFraction{i,a,t,bi,hi,punct,no}}:
      spelled_dot(w,s,b,neg,i,a,t,lim,cap,white,text,sign,bi,hi,punct,no)
    case Syntax.Parts{neg,b,sign,stop,Syntax.NoExponent{i,f,l,sig,a,r,t,bi,hi,af,hf,punct,sig_stop,no}}:
      spelled_exp(w,s,b,neg,i,f,l,sig,a,r,t,lim,cap,white,text,sign,bi,hi,af,hf,punct,sig_stop,no)
    case Syntax.Parts{neg,b,sign,stop,Syntax.Complete{i,f,e,a,r,t,bi,hi,af,hf,re,he}}:
      Doc.derived(w,s,b,neg,i,f,e,a,r,t,lim,cap,white,text,sign,bi,af,re,hi,hf,he)

def numeric(+w: String,+s: String,+lim: Nat,cap: N.le(lim,L.pow2(32n)),white: Scan.Oks(~J.is_ws,Domain.codes(w)),
    text: Domain.Text(w ++ s,lim),lead: leading(s)) -> number_agrees(w,s):
  classified(w,s,lim,cap,white,text,lead,Syntax.number(s))
