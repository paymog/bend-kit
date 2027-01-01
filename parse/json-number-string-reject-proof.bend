import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-number-string-proof.bend as Text
import ./json-number-input-proof.bend as Syntax
import ./json-number-replay-proof.bend as Replay
import ./json-number-miss-proof.bend as Miss
import ./json-number-lex-proof.bend as Lex
import ./json-number-grammar-proof.bend as G
import ./json-number-document-proof.bend as Doc
import ./json-document-end-proof.bend as End
import ./json-token-proof.bend as Token
import ./json-hex-proof.bend as Cursor
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Frac(+f: G.Fraction,+s: String,+lim: Nat) -> Type:
  @+o: U32 -> @+n: Nat -> N.lt(Nat.add(U32.to_nat(o),String.length(Text.fraction_text(f))),lim) ->
  {J.frac(P.Cur{Text.fraction_text(f) ++ s,o,n}) == P.Ok{Text.fraction_value(f),Token.advance(Text.fraction_text(f),s,o,n)} : P.Res<Maybe<&2,String>>}

def Exp(+s: String) -> Type:
  @+o: U32 -> @+n: Nat -> {J.exp(P.Cur{s,o,n}) == P.Ok{None{},P.Cur{s,o,n}} : P.Res<Lex.Exponent()>}

def Body(+i: G.Integer,+f: G.Fraction,+s: String,+lim: Nat) -> Type:
  @+o: U32 -> @+n: Nat -> N.lt(Nat.add(U32.to_nat(o),String.length(Text.body_text(i,f,G.NoExponent{}) ++ s)),lim) ->
  {J.num.body(P.Cur{Text.body_text(i,f,G.NoExponent{}) ++ s,o,n}) ==
    P.Ok{Text.parts_value(i,f,G.NoExponent{}),Token.advance(Text.body_text(i,f,G.NoExponent{}),s,o,n)} : P.Res<Lex.Parts()>}

def body(+i: G.Integer,+f: G.Fraction,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),hi: Syntax.int_stop(i,Text.fraction_text(f) ++ s),
    frac: Frac(f,s,lim),exp: Exp(s),+o: U32,+n: Nat,fit: N.lt(Nat.add(U32.to_nat(o),String.length(Text.body_text(i,f,G.NoExponent{}) ++ s)),lim)) ->
    {J.num.body(P.Cur{Text.body_text(i,f,G.NoExponent{}) ++ s,o,n}) ==
      P.Ok{Text.parts_value(i,f,G.NoExponent{}),Token.advance(Text.body_text(i,f,G.NoExponent{}),s,o,n)} : P.Res<Lex.Parts()>}:
  +a = Text.integer_text(i)
  +b = Text.fraction_text(f)
  +input = b ++ s
  +mid = Token.advance(a,input,o,n)
  +j = P.off(mid)
  +jn = P.fuel(mid)
  +end = Text.advance_from(b,s,mid)
  +k = P.off(end)
  +kn = P.fuel(end)
  +all : N.lt(Nat.add(U32.to_nat(o),String.length(a ++ input)),lim) =
    (%Replay.append_three(a,b,SNil{},s) : N.lt(Nat.add(U32.to_nat(o),String.length(_)),lim); fit)
  +left : N.lt(Nat.add(U32.to_nat(j),String.length(input)),lim) = Text.fit_after(a,input,o,n,lim,cap,all)
  +ih = Replay.integer(i,input,o,n,lim,cap,Text.prefix_room(a,input,o,lim,all),hi)
  +fh : {J.frac(mid) == P.Ok{Text.fraction_value(f),end} : P.Res<Maybe<&2,String>>} =
    Equal.trans(P.Res<Maybe<&2,String>>,J.frac(mid),J.frac(Text.place(input,mid)),P.Ok{Text.fraction_value(f),end},
      Equal.cong(P.Cur,P.Res<Maybe<&2,String>>,J.frac,mid,Text.place(input,mid),Text.at_tail(a,input,o,n)),
      frac(j,jn,Text.prefix_room(b,s,j,lim,left)))
  +eh : {J.exp(end) == P.Ok{None{},P.Cur{s,k,kn}} : P.Res<Lex.Exponent()>} =
    Equal.trans(P.Res<Lex.Exponent()>,J.exp(end),J.exp(Text.place(s,end)),P.Ok{None{},P.Cur{s,k,kn}},
      Equal.cong(P.Cur,P.Res<Lex.Exponent()>,J.exp,end,Text.place(s,end),Text.at_tail(b,s,j,jn)),exp(k,kn))
  Text.body_join(a,b,SNil{},s,o,n,a,Text.fraction_value(f),None{},ih,fh,eh)

def number(neg: Bool,+i: G.Integer,+f: G.Fraction,+s: String,+o: U32,+n: Nat,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    +fit: N.lt(Nat.add(U32.to_nat(o),String.length(Text.number_text(neg,i,f,G.NoExponent{}) ++ s)),lim),proof: Body(i,f,s,lim)) ->
    {J.num(P.Cur{Text.number_text(neg,i,f,G.NoExponent{}) ++ s,o,n}) ==
      P.Ok{Text.number_text(neg,i,f,G.NoExponent{}),Token.advance(Text.number_text(neg,i,f,G.NoExponent{}),s,o,n)} : P.Res<String>}:
  match neg:
    case False{}:
      +p = Text.body_text(i,f,G.NoExponent{})
      +end = Token.advance(p,s,o,n)
      Lex.num_at(p,s,o,n,P.Cur{p ++ s,o,n},end,None{},Text.parts_value(i,f,G.NoExponent{}),Text.minus_miss_body(i,f,G.NoExponent{},s,o,n),
        proof(o,n,fit),Cursor.distance(p,s,o,n,N.lt_of_lt_of_le(Nat.add(U32.to_nat(o),String.length(p)),lim,L.pow2(32n),Text.prefix_room(p,s,o,lim,fit),cap)))
    case True{}:
      +p = Text.body_text(i,f,G.NoExponent{})
      +w : String = SCon{Chr{45},p}
      +at = U32.add(o,1)
      +left = P.dec(n)
      +end = Token.advance(w,s,o,n)
      Lex.num_at(w,s,o,n,P.Cur{p ++ s,at,left},end,Some{45},Text.parts_value(i,f,G.NoExponent{}),Lex.minus_hit(p ++ s,o,n),
        proof(at,left,Text.tail_room(o,String.length(p ++ s),lim,cap,fit)),
        Cursor.distance(w,s,o,n,N.lt_of_lt_of_le(Nat.add(U32.to_nat(o),String.length(w)),lim,L.pow2(32n),Text.prefix_room(w,s,o,lim,fit),cap)))

def finish(+src: String,+h: U32,+s: String,+o: U32,+n: Nat,+v: J.Val,stop: {J.is_ws(h) == False{} : Bool},
    run: {P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(src)) == P.Ok{v,P.Cur{SCon{Chr{h},s},o,n}} : P.Res<J.Val>}) ->
    {J.parse(src) == None{} : Maybe<&2,J.Val>}:
  +r : String = SCon{Chr{h},s}
  Equal.trans(Maybe<&2,J.Val>,J.parse(src),J.maybe(P.keep.a(~J.Val,~Unit,~P.eof,P.keep.a(~J.Val,~String,~J.ws,P.Ok{v,P.Cur{r,o,n}}))),None{},
    End.string_result(src,r,o,n,v,run),End.string_split(SNil{},r,o,n,v,Unit{},stop))

def document(+w: String,+neg: Bool,+i: G.Integer,+f: G.Fraction,+h: U32,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    +fit: N.lt(String.length(w ++ (Text.number_text(neg,i,f,G.NoExponent{}) ++ SCon{Chr{h},s})),lim),white: Token.All(~J.is_ws,w),
    stop: {J.is_ws(h) == False{} : Bool},proof: Body(i,f,SCon{Chr{h},s},lim)) ->
    {J.parse(w ++ (Text.number_text(neg,i,f,G.NoExponent{}) ++ SCon{Chr{h},s})) == None{} : Maybe<&2,J.Val>}:
  +tail : String = SCon{Chr{h},s}
  +p = Text.number_text(neg,i,f,G.NoExponent{})
  +input = p ++ tail
  +src = w ++ input
  +n = String.length(src)
  +c = Doc.string_start(w,neg,i,f,G.NoExponent{},tail)
  +end = Doc.string_end(w,neg,i,f,G.NoExponent{},tail)
  +parsed : {J.num(Text.place(input,c)) == P.Ok{p,end} : P.Res<String>} =
    number(neg,i,f,tail,P.off(c),P.fuel(c),lim,cap,Text.fit_after(w,input,0,n,lim,cap,fit),proof)
  finish(src,h,s,P.off(end),P.fuel(end),J.Num{p},stop,Doc.replay_leaf(w,neg,i,f,G.NoExponent{},tail,lim,cap,fit,white,parsed))

def dot(+w: String,+neg: Bool,+i: G.Integer,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    fit: N.lt(String.length(w ++ (Text.number_text(neg,i,G.NoFraction{},G.NoExponent{}) ++ SCon{Chr{46},s})),lim),
    white: Token.All(~J.is_ws,w),hi: Syntax.int_stop(i,SCon{Chr{46},s}),no: Text.no_digit(s)) ->
    {J.parse(w ++ (Text.number_text(neg,i,G.NoFraction{},G.NoExponent{}) ++ SCon{Chr{46},s})) == None{} : Maybe<&2,J.Val>}:
  +tail : String = SCon{Chr{46},s}
  document(w,neg,i,G.NoFraction{},46,s,lim,cap,fit,white,{==},
    body(i,G.NoFraction{},tail,lim,cap,hi,(+o => +n => room => Miss.fraction(s,o,n,no)),(+o => +n => Text.exp_miss(tail,o,n,{==}))))

def letter_tag(l: G.Letter) -> {J.is_e(Syntax.lead_letter(l)) == True{} : Bool}:
  match l:
    case G.Lower{}: {==}
    case G.Upper{}: {==}

def letter_space(l: G.Letter) -> {J.is_ws(Syntax.lead_letter(l)) == False{} : Bool}:
  match l:
    case G.Lower{}: {==}
    case G.Upper{}: {==}

def exp_option(+l: G.Letter,+sig: G.Sign,+s: String,sign: Syntax.sign_stop(sig,s),no: Text.no_digit(s),
    +o: U32,+n: Nat) ->
    {J.exp(P.Cur{SCon{Chr{Syntax.lead_letter(l)},Syntax.lead_sign(sig) ++ s},o,n}) ==
      P.Ok{None{},P.Cur{SCon{Chr{Syntax.lead_letter(l)},Syntax.lead_sign(sig) ++ s},o,n}} : P.Res<Lex.Exponent()>}:
  +at = U32.add(o,1)
  Miss.exp_missing(Syntax.lead_letter(l),Syntax.lead_sign(sig) ++ s,o,n,Miss.sign_at(sig,at),letter_tag(l),
    Miss.exp_tail(sig,s,at,P.dec(n),sign,no))

def exp_body(+i: G.Integer,+f: G.Fraction,+l: G.Letter,+sig: G.Sign,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    hi: Syntax.int_stop(i,Text.fraction_text(f) ++ SCon{Chr{Syntax.lead_letter(l)},Syntax.lead_sign(sig) ++ s}),
    hf: Syntax.frac_stop(f,SCon{Chr{Syntax.lead_letter(l)},Syntax.lead_sign(sig) ++ s}),sign: Syntax.sign_stop(sig,s),no: Text.no_digit(s)) ->
    Body(i,f,SCon{Chr{Syntax.lead_letter(l)},Syntax.lead_sign(sig) ++ s},lim):
  +t = Syntax.lead_sign(sig) ++ s
  +tail : String = SCon{Chr{Syntax.lead_letter(l)},t}
  body(i,f,tail,lim,cap,hi,(+o => +n => room => Replay.fraction(f,tail,o,n,lim,cap,room,hf)),exp_option(l,sig,s,sign,no))

def exponent(+w: String,+neg: Bool,+i: G.Integer,+f: G.Fraction,+l: G.Letter,+sig: G.Sign,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    fit: N.lt(String.length(w ++ (Text.number_text(neg,i,f,G.NoExponent{}) ++ SCon{Chr{Syntax.lead_letter(l)},Syntax.lead_sign(sig) ++ s})),lim),
    white: Token.All(~J.is_ws,w),hi: Syntax.int_stop(i,Text.fraction_text(f) ++ SCon{Chr{Syntax.lead_letter(l)},Syntax.lead_sign(sig) ++ s}),
    hf: Syntax.frac_stop(f,SCon{Chr{Syntax.lead_letter(l)},Syntax.lead_sign(sig) ++ s}),sign: Syntax.sign_stop(sig,s),no: Text.no_digit(s)) ->
    {J.parse(w ++ (Text.number_text(neg,i,f,G.NoExponent{}) ++ SCon{Chr{Syntax.lead_letter(l)},Syntax.lead_sign(sig) ++ s})) == None{} : Maybe<&2,J.Val>}:
  +t = Syntax.lead_sign(sig) ++ s
  document(w,neg,i,f,Syntax.lead_letter(l),t,lim,cap,fit,white,letter_space(l),
    exp_body(i,f,l,sig,s,lim,cap,hi,hf,sign,no))
