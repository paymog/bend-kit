import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-parser-context-proof.bend as State
import ./json-recursive-driver-proof.bend as Driver
import ./json-replay-root-transition-proof.bend as Replay
import ./json-recursive-budget-proof.bend as Budget
import ./json-key-transition-proof.bend as Input
import ./json-replay-end-proof.bend as End
import ./json-replay-value-reject-proof.bend as Failure
import ./json-replay-quote-reject-proof.bend as Quote
import ./json-replay-number-rollback-proof.bend as TextSide
import ./json-replay-number-packed-reject-proof.bend as ByteSide
import ./json-number-malformed-proof.bend as Malformed
import ./json-number-reject-document-proof.bend as ByteParts
import ./json-number-reject-syntax-proof.bend as ByteSyntax
import ./json-number-packed-miss-proof.bend as Bad
import ./json-quote-string-failure-proof.bend as Fail
import ./json-number-minus-document-proof.bend as Minus
import ./json-number-string-reject-proof.bend as Reject
import ./json-number-miss-proof.bend as Miss
import ./json-number-input-proof.bend as Syntax
import ./json-number-grammar-proof.bend as G
import ./json-number-string-proof.bend as Text
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-whitespace-proof.bend as Space
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import ../json/value-model.bend as Model
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def bytes(+w: String,+s: String,+p: List<&2,U32>,+tail: String,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(w ++ s,lim),cur: Scan.Cur(Wire.bytes(w ++ s),t,n,i),room: N.le(U32.to_nat(n),g),white: Scan.Oks(~J.is_ws,Domain.codes(w)),
    +form: {s == Model.byte.text(p) ++ tail : String},ascii: G.Ascii(p),positive: N.lt(0n,Scan.len(p)),stop: {Ref.is_ws(Scan.first(p)) == False{} : Bool},
    reason: Utf8.scalars(tail) -> Bad.Missing(p,0,Wire.bytes(tail))) ->
    {Space.run(pf,g,t,n,Ref.BValue{i,State.packed_stack(up)},State.depth(up)) == None{} : Maybe<&1,Ref.Val>}:
  +word = Model.byte.text(p)
  +text = word ++ tail
  +all = Replay.domain_scalars(w ++ s,lim,dom)
  +valid : Utf8.scalars(w ++ text) = (%form : Utf8.scalars(w ++ _); all)
  +placed : Scan.Cur(Wire.bytes(w ++ text),t,n,i) = (%form : Scan.Cur(Wire.bytes(w ++ _),t,n,i); cur)
  ByteSide.spelled(w,p,tail,t,n,i,State.depth(up),State.packed_stack(up),pf,g,white,placed,room,ascii,positive,stop,
    reason(Suffix.valid_tail(word,tail,Suffix.valid_tail(w,text,valid))))

def minus(+w: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(w ++ SCon{Chr{45},s},lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(w ++ SCon{Chr{45},s})),lim),
    +cur: Scan.Cur(Wire.bytes(w ++ SCon{Chr{45},s}),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(w ++ SCon{Chr{45},s}),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(w ++ SCon{Chr{45},s}))),pf),
    +depth: N.le(State.level(up),U32.to_nat(i)),+white: Scan.Oks(~J.is_ws,Domain.codes(w)),+no: Text.no_digit(s)) ->
    Replay.Step(String.length(w ++ SCon{Chr{45},s}),State.State{w ++ SCon{Chr{45},s},o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  +raw : String = SCon{Chr{45},s}
  +src = w ++ raw
  +f : Nat = 3n+Nat.sub(pf,3n)
  +pre = Domain.codes(w)
  +r = Wire.bytes(s)
  +whole : Scan.Cur(List.append(&2,U32,pre,45 <> r),t,n,i) = (%Space.codes(w,raw,Space.chars_ok(w,white)) : Scan.Cur(_,t,n,i); cur)
  +scalar = Wire.scalar_tail(45,s,Suffix.valid_tail(w,raw,Replay.domain_scalars(src,lim,dom)))
  text : Fail.Failure<P.Step<J.Val,J.Fr>,J.open(P.Cur{src,o,String.length(src)})> =
    Quote.as_failure(~P.Step<J.Val,J.Fr>,J.open(P.Cur{src,o,String.length(src)}),Minus.missing(w,s,o,Space.chars_ok(w,white),no))
  packed : {Space.run(f,g,t,n,Ref.BValue{i,State.packed_stack(up)},State.depth(up)) == None{} : Maybe<&1,Ref.Val>} =
    ByteSide.at(pre,45,Nil{},r,t,n,i,State.depth(up),State.packed_stack(up),f,g,whole,
      Space.bytes_ok(w,Space.chars_ok(w,white)),room,{==},Bad.minus(s,scalar,no))
  +d = State.depth(up)
  -st : Ref.Sb = Ref.BValue{i,State.packed_stack(up)}
  +paid = End.fuel_packed(Scan.len(Wire.bytes(src)),pf,pr)
  Driver.Rejected{(%Equal.sym(Nat,pf,f,paid) : {Space.run(_,g,t,n,st,d) == None{} : Maybe<&1,Ref.Val>}; packed),
    Failure.text_failed(src,o,sf,State.string_stack(up),Failure.fuel_one(String.length(src),sf,sr),text)}

def dot(+w: String,+neg: Bool,+z: G.Integer,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(w ++ Malformed.dot_form(neg,z,s),lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(w ++ Malformed.dot_form(neg,z,s))),lim),
    +cur: Scan.Cur(Wire.bytes(w ++ Malformed.dot_form(neg,z,s)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(w ++ Malformed.dot_form(neg,z,s)),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(w ++ Malformed.dot_form(neg,z,s)))),pf),
    +depth: N.le(State.level(up),U32.to_nat(i)),+white: Scan.Oks(~J.is_ws,Domain.codes(w)),hi: Syntax.int_stop(z,Malformed.dot_tail(s)),+no: Text.no_digit(s)) ->
    Replay.Step(String.length(w ++ Malformed.dot_form(neg,z,s)),State.State{w ++ Malformed.dot_form(neg,z,s),o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  +tail = Malformed.dot_tail(s)
  +lex = Malformed.dot_form(neg,z,s)
  +r : List<&2,U32> = 46 <> Nil{}
  +p = G.signed(neg,z,r)
  +form : {lex == Model.byte.text(p) ++ s : String} = Equal.sym(String,Model.byte.text(p) ++ s,lex,Malformed.signed(neg,z,G.NoFraction{},r,s))
  Driver.Rejected{bytes(w,lex,p,s,i,t,n,lim,g,pf,up,dom,cur,room,white,form,G.ascii_signed(neg,z,r,({==},Unit{})),
    ByteParts.nonempty(neg,z,r),ByteParts.nonspace(neg,z,r),valid => ByteSyntax.dot(neg,z,s,valid,no)),
    TextSide.rollback(w,neg,z,G.NoFraction{},46,s,o,sf,up,lim,cap,white,fit,sr,{==},{==},{==},{==},
      Reject.body(z,G.NoFraction{},tail,lim,cap,hi,(+a => +b => room => Miss.fraction(s,a,b,no)),(+a => +b => Text.exp_miss(tail,a,b,{==}))))}

def exponent(+w: String,+neg: Bool,+z: G.Integer,+fr: G.Fraction,+l: G.Letter,+sig: G.Sign,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(w ++ Malformed.exp_form(neg,z,fr,l,sig,s),lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(w ++ Malformed.exp_form(neg,z,fr,l,sig,s))),lim),
    +cur: Scan.Cur(Wire.bytes(w ++ Malformed.exp_form(neg,z,fr,l,sig,s)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(w ++ Malformed.exp_form(neg,z,fr,l,sig,s)),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(w ++ Malformed.exp_form(neg,z,fr,l,sig,s)))),pf),
    +depth: N.le(State.level(up),U32.to_nat(i)),+white: Scan.Oks(~J.is_ws,Domain.codes(w)),hi: Syntax.int_stop(z,Text.fraction_text(fr) ++ Malformed.exp_tail(l,sig,s)),
    hf: Syntax.frac_stop(fr,Malformed.exp_tail(l,sig,s)),+stop: Syntax.sign_stop(sig,s),+no: Text.no_digit(s),
    comma: {U32.is_eq(Syntax.lead_letter(l),44) == False{} : Bool},arr: {U32.is_eq(Syntax.lead_letter(l),93) == False{} : Bool},obj: {U32.is_eq(Syntax.lead_letter(l),125) == False{} : Bool}) ->
    Replay.Step(String.length(w ++ Malformed.exp_form(neg,z,fr,l,sig,s)),State.State{w ++ Malformed.exp_form(neg,z,fr,l,sig,s),o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  +k : List<&2,U32> = Syntax.lead_letter(l) <> ByteSyntax.sign_bytes(sig)
  +r = ByteParts.exp_prefix(fr,l,sig)
  +p = G.signed(neg,z,r)
  +word = Text.number_text(neg,z,fr,G.NoExponent{})
  +tail = Malformed.exp_tail(l,sig,s)
  +lex = Malformed.exp_form(neg,z,fr,l,sig,s)
  +form : {lex == Model.byte.text(p) ++ s : String} = Equal.sym(String,Model.byte.text(p) ++ s,lex,
    Equal.trans(String,Model.byte.text(p) ++ s,word ++ (Model.byte.text(k) ++ s),lex,Malformed.signed(neg,z,fr,k,s),
      Equal.cong(String,String,x => word ++ x,Model.byte.text(k) ++ s,tail,Malformed.exponent_suffix(l,sig,s))))
  +src = w ++ lex
  packed : {Space.run(pf,g,t,n,Ref.BValue{i,State.packed_stack(up)},State.depth(up)) == None{} : Maybe<&1,Ref.Val>} =
    bytes(w,lex,p,s,i,t,n,lim,g,pf,up,dom,cur,room,white,form,G.ascii_signed(neg,z,r,G.ascii_frac(fr,k,(ByteParts.letter_ascii(l),ByteParts.sign_ascii(sig)))),
      ByteParts.nonempty(neg,z,r),ByteParts.nonspace(neg,z,r),valid => ByteSyntax.exponent(neg,z,fr,l,sig,s,valid,stop,no))
  path : Reject.Body(z,fr,tail,lim) = Reject.exp_body(z,fr,l,sig,s,lim,cap,hi,hf,stop,no)
  text : {Driver.value(sf,P.Cur{src,o,String.length(src)},State.string_stack(up)) == None{} : Maybe<&2,J.Val>} =
    TextSide.rollback(w,neg,z,fr,Syntax.lead_letter(l),Syntax.lead_sign(sig) ++ s,o,sf,up,lim,cap,white,fit,sr,Reject.letter_space(l),comma,arr,obj,path)
  Driver.Rejected{packed,text}
