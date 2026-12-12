import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-parser-context-proof.bend as State
import ./json-recursive-driver-proof.bend as Driver
import ./json-replay-array-route-proof.bend as ArrayRoute
import ./json-replay-object-route-proof.bend as ObjectRoute
import ./json-container-separator-reject-proof.bend as Separator
import ./json-container-punctuation-proof.bend as Punct
import ./json-document-end-proof.bend as End
import ./json-number-context-proof.bend as Context
import ./json-number-string-reject-proof.bend as Reject
import ./json-number-document-proof.bend as Doc
import ./json-number-string-proof.bend as Text
import ./json-number-grammar-proof.bend as G
import ./json-number-packed-proof.bend as Packed
import ./json-replay-quote-route-proof.bend as Quote
import ./json-replay-number-proof.bend as Number
import ./json-replay-leaf-proof.bend as Leaf
import ./json-replay-progress-proof.bend as Ledger
import ./json-string-progress-proof.bend as Progress
import ./json-token-proof.bend as Token
import ./json-valid.bend as Domain
import ../json/value-step-proof.bend as Seg
import ../json/value-model.bend as Model
import ../json/scan-proof.bend as Scan
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def after(up: State.Frames,+f: Nat,+c: U32,+s: String,+o: U32,+v: J.Val,+room: N.le(2n+String.length(SCon{Chr{c},s}),f),
    ws: {J.is_ws(c) == False{} : Bool},comma: {U32.is_eq(c,44) == False{} : Bool},
    arr: {U32.is_eq(c,93) == False{} : Bool},obj: {U32.is_eq(c,125) == False{} : Bool}) ->
    {Driver.after(f,P.Cur{SCon{Chr{c},s},o,String.length(SCon{Chr{c},s})},v,State.string_stack(up)) == None{} : Maybe<&2,J.Val>}:
  match up:
    case State.Top{}:
      +tail : String = SCon{Chr{c},s}
      +len = String.length(tail)
      +cur : P.Cur = P.Cur{tail,o,len}
      +paid = ArrayRoute.fuel_two(len,f,room)
      %Equal.sym(Nat,f,2n+Nat.sub(f,2n),paid) : {Driver.after(_,cur,v,Nil{}) == None{} : Maybe<&2,J.Val>}
      Equal.trans(Maybe<&2,J.Val>,Driver.after(2n+Nat.sub(f,2n),cur,v,Nil{}),Driver.finish(P.Ok{v,cur}),None{},
        Driver.done(v,cur,1n+Nat.sub(f,2n)),End.string_split(SNil{},tail,o,len,v,Unit{},ws))
    case State.ArrayFrame{_,+vs,_,+rest}:
      +tail : String = SCon{Chr{c},s}
      +len = String.length(tail)
      ArrayRoute.failed_text(tail,o,f,v,vs,State.string_stack(rest),ArrayRoute.fuel_two(len,f,room),
        Separator.array(SNil{},tail,o,len,vs,v,Unit{},ws,Punct.Wrong{c,s,{==},comma},Punct.Wrong{c,s,{==},arr}))
    case State.ObjectFrame{_,+m,_,+key,_,_,+rest}:
      +tail : String = SCon{Chr{c},s}
      +len = String.length(tail)
      ObjectRoute.text_reject(tail,o,f,v,m,key,State.string_stack(rest),room,
        Separator.object(SNil{},tail,o,len,m,key,v,Unit{},ws,Punct.Wrong{c,s,{==},comma},Punct.Wrong{c,s,{==},obj}))

def positive(+w: String,+neg: Bool,+z: G.Integer,+fr: G.Fraction) -> N.lt(0n,String.length(w ++ Text.number_text(neg,z,fr,G.NoExponent{}))):
  +num : G.Number = G.Number{neg,z,fr,G.NoExponent{}}
  +p = G.render(num)
  +word = Text.number_text(neg,z,fr,G.NoExponent{})
  Doc.nonempty_append(w,word,
    (%Text.same_text(neg,z,fr,G.NoExponent{}) : N.lt(0n,String.length(_));
     %Equal.sym(Nat,String.length(Model.byte.text(p)),Scan.len(p),Seg.text.len(p)) : N.lt(0n,_);
     Packed.nonempty(p,G.valid(num))))

def finish(+h: String,+c: U32,+s: String,+o: U32,+sf: Nat,+up: State.Frames,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+v: J.Val,
    fit: N.lt(Nat.add(U32.to_nat(o),String.length(h ++ SCon{Chr{c},s})),lim),nonempty: N.lt(0n,String.length(h)),
    read: {J.open(Leaf.src(h,SCon{Chr{c},s},o)) == P.Ok{P.Leaf{v},Leaf.dest(h,SCon{Chr{c},s},o)} : P.Res<P.Step<J.Val,J.Fr>>},
    ws: {J.is_ws(c) == False{} : Bool},comma: {U32.is_eq(c,44) == False{} : Bool},
    arr: {U32.is_eq(c,93) == False{} : Bool},obj: {U32.is_eq(c,125) == False{} : Bool},
    paid: {sf == Nat.add(0n,Nat.sub(sf,0n)) : Nat} & N.le(2n+String.length(SCon{Chr{c},s}),Nat.sub(sf,0n))) ->
    {Driver.value(sf,Leaf.src(h,SCon{Chr{c},s},o),State.string_stack(up)) == None{} : Maybe<&2,J.Val>}:
  (_,room) = paid
  +tail : String = SCon{Chr{c},s}
  +stack = State.string_stack(up)
  +j = Leaf.offset(h,tail,o)
  +next = Leaf.dest(h,tail,o)
  +moves = Progress.advance(h,tail,o,lim,cap,fit,nonempty)
  +left : N.le(2n+String.length(tail),sf) = (%N.sub_zero(sf) : N.le(2n+String.length(tail),_); room)
  Equal.trans(Maybe<&2,J.Val>,Driver.value(sf,Leaf.src(h,tail,o),stack),Driver.after(sf,next,v,stack),None{},
    Driver.value_leaf(sf,Leaf.src(h,tail,o),v,tail,j,String.length(tail),stack,read,moves),after(up,sf,c,s,j,v,left,ws,comma,arr,obj))

def rollback(+w: String,+neg: Bool,+z: G.Integer,+fr: G.Fraction,+c: U32,+s: String,+o: U32,+sf: Nat,+up: State.Frames,+lim: Nat,
    +cap: N.le(lim,L.pow2(32n)),+white: Scan.Oks(~J.is_ws,Domain.codes(w)),
    +fit: N.lt(Nat.add(U32.to_nat(o),String.length(Context.source(w,neg,z,fr,G.NoExponent{},SCon{Chr{c},s}))),lim),
    +sr: N.le(1n+String.length(Context.source(w,neg,z,fr,G.NoExponent{},SCon{Chr{c},s})),sf),
    ws: {J.is_ws(c) == False{} : Bool},comma: {U32.is_eq(c,44) == False{} : Bool},arr: {U32.is_eq(c,93) == False{} : Bool},obj: {U32.is_eq(c,125) == False{} : Bool},
    path: Reject.Body(z,fr,SCon{Chr{c},s},lim)) ->
    {Driver.value(sf,P.Cur{Context.source(w,neg,z,fr,G.NoExponent{},SCon{Chr{c},s}),o,String.length(Context.source(w,neg,z,fr,G.NoExponent{},SCon{Chr{c},s}))},State.string_stack(up)) == None{} : Maybe<&2,J.Val>}:
  +tail : String = SCon{Chr{c},s}
  +p = Text.number_text(neg,z,fr,G.NoExponent{})
  +h = w ++ p
  +lex = p ++ tail
  +src = w ++ lex
  +len = String.length(src)
  +mid = Context.text_start(w,p,tail,o)
  +end = Context.text_end(w,neg,z,fr,G.NoExponent{},tail,o)
  +v : J.Val = J.Num{p}
  +form = Token.append_assoc(w,p,tail)
  +lead = positive(w,neg,z,fr)
  +positive2 = N.succ_le_succ(1n,String.length(h),N.succ_le_of_lt(0n,String.length(h),lead))
  +parsed = Context.open_leaf(w,neg,z,fr,G.NoExponent{},tail,o,white,
    Reject.number(neg,z,fr,tail,P.off(mid),P.fuel(mid),lim,cap,Text.fit_after(w,lex,o,len,lim,cap,fit),path))
  +normalized = Quote.normalize(h ++ tail,src,o,v,end,Leaf.dest(h,tail,o),Equal.sym(String,h ++ tail,src,form),Number.cursor(w,p,tail,o),parsed)
  +fit0 : N.lt(Nat.add(U32.to_nat(o),String.length(h ++ tail)),lim) = (%Equal.sym(String,h ++ tail,src,form) : N.lt(Nat.add(U32.to_nat(o),String.length(_)),lim); fit)
  +sr0 : N.le(1n+String.length(h ++ tail),sf) = (%Equal.sym(String,h ++ tail,src,form) : N.le(1n+String.length(_),sf); sr)
  %form : {Driver.value(sf,P.Cur{_,o,String.length(_)},State.string_stack(up)) == None{} : Maybe<&2,J.Val>}
  finish(h,c,s,o,sf,up,lim,cap,v,fit0,lead,normalized,ws,comma,arr,obj,Ledger.text(h,tail,1n,2n,0n,sf,sr0,positive2))
