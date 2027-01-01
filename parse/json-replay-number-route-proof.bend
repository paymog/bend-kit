import Base
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-parser-context-proof.bend as State
import ./json-replay-root-transition-proof.bend as Replay
import ./json-recursive-budget-proof.bend as Budget
import ./json-key-transition-proof.bend as Input
import ./json-replay-shape-proof.bend as Shape
import ./json-replay-number-proof.bend as Good
import ./json-replay-number-reject-proof.bend as Bad
import ./json-number-malformed-proof.bend as Malformed
import ./json-number-replay-proof.bend as Grammar
import ./json-number-input-proof.bend as Syntax
import ./json-number-grammar-proof.bend as G
import ./json-number-string-proof.bend as Text
import ./json-token-proof.bend as Token
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def letter_not(l: G.Letter,+c: U32,lo: {U32.is_eq(101,c) == False{} : Bool},hi: {U32.is_eq(69,c) == False{} : Bool}) ->
    {U32.is_eq(Syntax.lead_letter(l),c) == False{} : Bool}:
  match l:
    case G.Lower{}: lo
    case G.Upper{}: hi

def no_integer(neg: Bool,+w: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(w ++ Syntax.minus_prefix(neg,s),lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(w ++ Syntax.minus_prefix(neg,s))),lim),
    +cur: Scan.Cur(Wire.bytes(w ++ Syntax.minus_prefix(neg,s)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(w ++ Syntax.minus_prefix(neg,s)),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(w ++ Syntax.minus_prefix(neg,s)))),pf),
    +depth: N.le(State.level(up),U32.to_nat(i)),+white: Scan.Oks(~J.is_ws,Domain.codes(w)),lead: Malformed.leading(Syntax.minus_prefix(neg,s)),stop: Syntax.minus_stop(neg,s),no: Text.no_digit(s)) ->
    Replay.Step(String.length(w ++ Syntax.minus_prefix(neg,s)),State.State{w ++ Syntax.minus_prefix(neg,s),o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  match neg:
    case True{}: Bad.minus(w,s,o,i,t,n,lim,g,sf,pf,up,dom,fit,cur,cap,size,room,sr,pr,depth,white,no)
    case False{}: Empty.absurd(Replay.Step(String.length(w ++ s),State.State{w ++ s,o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}),Malformed.no_unsigned(s,lead,stop,no))

def remainders(+neg: Bool,+z: G.Integer,+fr: G.Fraction,+s: String,+b: String,+a: String,+r: String,+tail: String,
    sign: {s == Syntax.minus_prefix(neg,b) : String},bi: {b == Text.integer_text(z) ++ a : String},af: {a == Text.fraction_text(fr) ++ r : String},ext: {r == tail : String}) ->
    {s == Text.number_text(neg,z,fr,G.NoExponent{}) ++ tail : String}:
  +x = Text.integer_text(z)
  +y = Text.fraction_text(fr)
  +mid = x ++ (y ++ tail)
  +whole = Syntax.minus_prefix(neg,mid)
  +dst = Text.number_text(neg,z,fr,G.NoExponent{}) ++ tail
  +ae = Equal.trans(String,a,y ++ r,y ++ tail,af,Equal.cong(String,String,p => y ++ p,r,tail,ext))
  +be = Equal.trans(String,b,x ++ a,mid,bi,Equal.cong(String,String,p => x ++ p,a,y ++ tail,ae))
  Equal.trans(String,s,Syntax.minus_prefix(neg,b),dst,sign,Equal.trans(String,Syntax.minus_prefix(neg,b),whole,dst,
    Equal.cong(String,String,p => Syntax.minus_prefix(neg,p),b,mid,be),Malformed.exponent_shape(neg,z,fr,tail)))

def decide(+w: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(w ++ s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(w ++ s)),lim),+cur: Scan.Cur(Wire.bytes(w ++ s),t,n,i),
    +cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(1n+String.length(w ++ s),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(w ++ s))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),+lead: Malformed.leading(s),view: Syntax.Number<s>) ->
    Replay.Step(String.length(w ++ s),State.State{w ++ s,o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  match view:
    case Syntax.Parts{+neg,+b,+sign,stop,Syntax.NoInteger{no}}:
      +src = w ++ s
      +r = Syntax.minus_prefix(neg,b)
      +dst = w ++ r
      +eq = Equal.cong(String,String,x => w ++ x,s,r,sign)
      Shape.apply(src,dst,String.length(src),State.Value{},up,o,i,t,n,lim,g,sf,pf,eq,{==},dom,fit,cur,cap,size,room,sr,pr,depth,
        +nd => +nf => +nc => +ns => +np => no_integer(neg,w,b,o,i,t,n,lim,g,sf,pf,up,nd,nf,nc,cap,size,room,ns,np,depth,white,(%sign : Malformed.leading(_); lead),stop,no))
    case Syntax.Parts{+neg,+b,sign,_,Syntax.NoFraction{+z,+a,+tail,bi,hi,+punct,no}}:
      +src = w ++ s
      +end = Malformed.dot_tail(tail)
      +r = Malformed.dot_form(neg,z,tail)
      +eq = Equal.cong(String,String,x => w ++ x,s,r,remainders(neg,z,G.NoFraction{},s,b,a,a,end,sign,bi,{==},punct))
      Shape.apply(src,w ++ r,String.length(src),State.Value{},up,o,i,t,n,lim,g,sf,pf,eq,{==},dom,fit,cur,cap,size,room,sr,pr,depth,
        +nd => +nf => +nc => +ns => +np => Bad.dot(w,neg,z,tail,o,i,t,n,lim,g,sf,pf,up,nd,nf,nc,cap,size,room,ns,np,depth,white,(%punct : Syntax.int_stop(z,_); hi),no))
    case Syntax.Parts{+neg,+b,sign,_,Syntax.NoExponent{+z,+fr,+l,+sig,+a,+r,+tail,bi,hi,+af,hf,+punct,sign_stop,no}}:
      +src = w ++ s
      +end = Malformed.exp_tail(l,sig,tail)
      +dst = Malformed.exp_form(neg,z,fr,l,sig,tail)
      +ae : {a == Text.fraction_text(fr) ++ end : String} = Equal.trans(String,a,Text.fraction_text(fr) ++ r,Text.fraction_text(fr) ++ end,af,
        Equal.cong(String,String,x => Text.fraction_text(fr) ++ x,r,end,punct))
      +eq = Equal.cong(String,String,x => w ++ x,s,dst,remainders(neg,z,fr,s,b,a,r,end,sign,bi,af,punct))
      Shape.apply(src,w ++ dst,String.length(src),State.Value{},up,o,i,t,n,lim,g,sf,pf,eq,{==},dom,fit,cur,cap,size,room,sr,pr,depth,
        +nd => +nf => +nc => +ns => +np => Bad.exponent(w,neg,z,fr,l,sig,tail,o,i,t,n,lim,g,sf,pf,up,nd,nf,nc,cap,size,room,ns,np,depth,white,
          (%ae : Syntax.int_stop(z,_); hi),(%punct : Syntax.frac_stop(fr,_); hf),sign_stop,no,letter_not(l,44,{==},{==}),letter_not(l,93,{==},{==}),letter_not(l,125,{==},{==})))
    case Syntax.Parts{+neg,+b,sign,_,Syntax.Complete{+z,+fr,+ex,+a,+r,+tail,bi,hi,+af,hf,+re,he}}:
      +src = w ++ s
      +word = Text.number_text(neg,z,fr,ex)
      +fa = Text.fraction_text(fr)
      +ea = Text.exponent_text(ex)
      +ae : {a == fa ++ (ea ++ tail) : String} = Equal.trans(String,a,fa ++ r,fa ++ (ea ++ tail),af,Equal.cong(String,String,x => fa ++ x,r,ea ++ tail,re))
      +be = Grammar.spelling(b,Text.integer_text(z),fa,ea,a,r,tail,bi,af,re)
      +eq = Equal.trans(String,src,w ++ (word ++ tail),(w ++ word) ++ tail,
        Equal.cong(String,String,x => w ++ x,s,word ++ tail,Grammar.whole_spelling(neg,s,b,z,fr,ex,tail,sign,be)),
        Equal.sym(String,(w ++ word) ++ tail,w ++ (word ++ tail),Token.append_assoc(w,word,tail)))
      Shape.apply(src,(w ++ word) ++ tail,String.length(src),State.Value{},up,o,i,t,n,lim,g,sf,pf,eq,{==},dom,fit,cur,cap,size,room,sr,pr,depth,
        +nd => +nf => +nc => +ns => +np => Good.complete(w,neg,z,fr,ex,tail,o,i,t,n,lim,g,sf,pf,up,nd,nf,nc,cap,size,room,ns,np,depth,white,
          (%ae : Syntax.int_stop(z,_); hi),(%re : Syntax.frac_stop(fr,_); hf),he))
