import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-root-proof.bend as Root
import ./json-token-proof.bend as Token
import ./json-number-input-proof.bend as Syntax
import ./json-number-replay-proof.bend as Replay
import ./json-number-boundary-proof.bend as Boundary
import ./json-hex-proof.bend as Cursor
import ./json-input-cursor-proof.bend as Input
import ./json-valid.bend as Domain
import ./json-reference.bend as Project
import ./json-number-grammar-proof.bend as G
import ./json-number-string-proof.bend as Text
import ./json-number-packed-proof.bend as Packed
import ./json-whitespace-proof.bend as Space
import ./json-suffix-agreement-proof.bend as Suffix
import ../json/hub/number-proof.bend as Num
import ../json/hub/number-scan-proof.bend as Hub
import ../json/hub/value-scan-proof.bend as Value
import ../json/number-scan-proof.bend as Config
import ../json/scan-proof.bend as Scan
import ../json/value-model.bend as Model
import ../json/value-step-proof.bend as Seg
import ../encoding/utf8-spec.bend as Utf8
import ../bytes/append-proof.bend as Offset
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def ascii_prefix(p: List<&2,U32>,+s: String,ascii: G.Ascii(p)) ->
    {Domain.codes(Utf8.encode(Model.byte.text(p) ++ s)) == List.append(&2,U32,p,Domain.codes(Utf8.encode(s))) : List<&2,U32>}:
  match p:
    case Nil{}: {==}
    case Con{+h,+t}:
      (first,rest) = ascii
      +x = Utf8.encode(Model.byte.text(t) ++ s)
      +z = List.append(&2,U32,t,Domain.codes(Utf8.encode(s)))
      %Equal.sym(Bool,U32.is_lt(h,128),True{},first) : {Domain.codes(Utf8.point(_,h,x)) == h <> z : List<&2,U32>}
      Equal.cong(List<&2,U32>,List<&2,U32>,r => h <> r,Domain.codes(x),z,ascii_prefix(t,s,rest))

def spell(+w: String,+p: List<&2,U32>,+s: String,white: Scan.Oks(~J.is_ws,Domain.codes(w)),ascii: G.Ascii(p)) ->
    {Domain.codes(Utf8.encode(w ++ (Model.byte.text(p) ++ s))) ==
      List.append(&2,U32,Domain.codes(w),List.append(&2,U32,p,Domain.codes(Utf8.encode(s)))) : List<&2,U32>}:
  +v = Model.byte.text(p) ++ s
  +ws = Domain.codes(w)
  +q = Domain.codes(Utf8.encode(v))
  +r = List.append(&2,U32,p,Domain.codes(Utf8.encode(s)))
  Equal.trans(List<&2,U32>,Domain.codes(Utf8.encode(w ++ v)),List.append(&2,U32,ws,q),List.append(&2,U32,ws,r),
    Space.codes(w,v,Space.chars_ok(w,white)),Equal.cong(List<&2,U32>,List<&2,U32>,t => List.append(&2,U32,ws,t),q,r,ascii_prefix(p,s,ascii)))

def budget(+p: List<&2,U32>,+n: U32,+room: N.le(Scan.len(p),U32.to_nat(n)),positive: N.lt(0n,Scan.len(p))) ->
    N.le(1n+Nat.add(Hub.steps(p,0),3n),Space.fuel(n)):
  +k = Hub.steps(p,0)
  +b = Scan.len(p)
  +x = U32.to_nat(n)
  +f = Nat.mul(x,4n)
  +steps = N.le_trans(k,1n+b,1n+x,Packed.steps(p,0),room)
  +ok = N.le_trans(k,1n+x,f,steps,Packed.one_more(x,N.lt_of_lt_of_le(0n,b,x,positive,room)))
  %N.add_succ(k,3n) : N.le(_,Nat.add(f,4n))
  N.add_le_add_right(k,f,4n,ok)

def fuel(+p: List<&2,U32>,+n: U32) -> Nat:
  Nat.sub(Space.fuel(n),1n+Nat.add(Hub.steps(p,0),3n))

def fuel_eq(+p: List<&2,U32>,+n: U32,room: N.le(Scan.len(p),U32.to_nat(n)),pos: N.lt(0n,Scan.len(p))) ->
    {Space.fuel(n) == 1n+Nat.add(Hub.steps(p,0),3n+fuel(p,n)) : Nat}:
  +g = Space.fuel(n)
  +k = Hub.steps(p,0)
  +need : Nat = 1n+Nat.add(k,3n)
  +extra = fuel(p,n)
  Equal.trans(Nat,g,Nat.add(extra,need),1n+Nat.add(k,3n+extra),Equal.sym(Nat,Nat.add(extra,need),g,N.sub_add_cancel(g,need,budget(p,n,room,pos))),
    Equal.trans(Nat,Nat.add(extra,need),Nat.add(need,extra),1n+Nat.add(k,3n+extra),N.add_comm(extra,need),
      Equal.cong(Nat,Nat,x => 1n+x,Nat.add(Nat.add(k,3n),extra),Nat.add(k,3n+extra),N.add_assoc(k,3n,extra))))

def production(+f: Nat,+t: Tree.Tree<U32>,+n: U32,-out: Maybe<&1,Ref.Val>,
    budget: {Space.fuel(n) == f : Nat},run: {Space.run(f,Space.fuel(n),t,n,Ref.BValue{0,Nil{}},0) == out : Maybe<&1,Ref.Val>}) ->
    {Ref.parse.bytes(Bytes.Bytes{n,Tree.reify(U32,t)}) == out : Maybe<&1,Ref.Val>}:
  +g = Space.fuel(n)
  Equal.trans(Maybe<&1,Ref.Val>,Space.run(g,g,t,n,Ref.BValue{0,Nil{}},0),Space.run(f,g,t,n,Ref.BValue{0,Nil{}},0),out,
    Equal.cong(Nat,Maybe<&1,Ref.Val>,x => Space.run(x,g,t,n,Ref.BValue{0,Nil{}},0),g,f,budget),run)

def packed_leaf(+w: List<&2,U32>,+p: List<&2,U32>,+xs: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,
    +cap: N.le(lim,L.pow2(32n)),size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +cur: Scan.Cur(List.append(&2,U32,w,List.append(&2,U32,p,xs)),t,n,0),white: Scan.Oks(~Ref.is_ws,w),
    +good: Num.valid(p,0),stop: Num.boundary(p,0,xs),ascii: G.Ascii(p),not_space: {Ref.is_ws(Scan.first(List.append(&2,U32,p,xs))) == False{} : Bool}) ->
    {Ref.parse.bytes(Bytes.Bytes{n,Tree.reify(U32,t)}) == Space.run(3n+fuel(p,n),Space.fuel(n),t,n,
      Ref.BAfter{Ref.Num{Model.pack(p)},Offset.advance(Scan.len(p),Offset.advance(Scan.len(w),0)),Nil{}},0) : Maybe<&1,Ref.Val>}:
  +i = Offset.advance(Scan.len(w),0)
  +j = Offset.advance(Scan.len(p),i)
  +q = List.append(&2,U32,p,xs)
  +g = Space.fuel(n)
  +f : Nat = 3n+fuel(p,n)
  +k = Hub.steps(p,0)
  +all = Suffix.cursor_after(w,q,t,n,0,cur)
  +endcur = Suffix.cursor_after(p,xs,t,n,i,all)
  +ej = Scan.cur.len(xs,t,n,j,endcur)
  +ei = Scan.cur.len(q,t,n,i,all)
  +large = Space.enough(U32.to_nat(n))
  +room = Suffix.run_room(p,xs,t,n,i,U32.to_nat(n),all,N.le_refl(U32.to_nat(n)))
  -start = Space.run(1n+Nat.add(k,f),g,t,n,Ref.BValue{0,Nil{}},0)
  -mid = Space.run(1n+Nat.add(k,f),g,t,n,Ref.BValue{i,Nil{}},0)
  -end = Space.run(f,g,t,n,Ref.BAfter{Ref.Num{Model.pack(p)},j,Nil{}},0)
  +lead : {start == mid : Maybe<&1,Ref.Val>} =
    Space.packed_value(w,q,t,n,g,Nat.add(k,f),0,i,Nil{},0,cur,white,Suffix.run_room(w,q,t,n,0,g,cur,large),not_space,ei)
  +leaf : {mid == end : Maybe<&1,Ref.Val>} =
    Value.num.leaf(Config.Loose{},p,xs,f,g,t,n,i,j,Nil{},0,lim,cap,size,large,all,ej,good,Packed.octets(p,ascii),stop)
  production(1n+Nat.add(k,f),t,n,end,fuel_eq(p,n,room,Packed.nonempty(p,good)),
    Equal.trans(Maybe<&1,Ref.Val>,start,mid,end,lead,leaf))

def numeric_stop(i: G.Integer,+s: String) -> Suffix.nonspace(Text.integer_text(i) ++ s):
  match i:
    case G.IntZero{}: {==}
    case G.Nonzero{+h,t,ok,nz,more}:
      +lo = G.digit_lo(h,ok)
      Text.no_whitespace(h,G.digit_not(h,32,{==},lo),G.digit_not(h,9,{==},lo),G.digit_not(h,10,{==},lo),G.digit_not(h,13,{==},lo))

def number_stop(neg: Bool,+i: G.Integer,+f: G.Fraction,+e: G.Exponent,+s: String) ->
    Suffix.nonspace(Text.number_text(neg,i,f,e) ++ s):
  match neg:
    case True{}: {==}
    case False{}:
      +a = Text.integer_text(i)
      +b = Text.fraction_text(f) ++ Text.exponent_text(e)
      %Equal.sym(String,(a ++ b) ++ s,a ++ (b ++ s),Token.append_assoc(a,b,s)) : Suffix.nonspace(_)
      numeric_stop(i,b ++ s)

def open_number(neg: Bool,+i: G.Integer,+f: G.Fraction,+e: G.Exponent,+s: String,+o: U32,+n: Nat,+v: String,+end: P.Cur,
    num: {J.num(P.Cur{Text.number_text(neg,i,f,e) ++ s,o,n}) == P.Ok{v,end} : P.Res<String>}) ->
    {J.open(P.Cur{Text.number_text(neg,i,f,e) ++ s,o,n}) == P.Ok{P.Leaf{J.Num{v}},end} : P.Res<P.Step<J.Val,J.Fr>>}:
  match neg:
    case True{}: Text.open_at(45,Text.body_text(i,f,e) ++ s,o,n,v,end,{==},{==},{==},{==},{==},{==},{==},num)
    case False{}:
      +a = Text.integer_text(i)
      +b = Text.fraction_text(f) ++ Text.exponent_text(e)
      +assoc = Token.append_assoc(a,b,s)
      %Equal.sym(String,(a ++ b) ++ s,a ++ (b ++ s),assoc) :
        {J.open(P.Cur{_,o,n}) == P.Ok{P.Leaf{J.Num{v}},end} : P.Res<P.Step<J.Val,J.Fr>>}
      Text.open_integer(i,b ++ s,o,n,v,end,(%assoc : {J.num(P.Cur{_,o,n}) == P.Ok{v,end} : P.Res<String>}; num))

def nonempty_append(+w: String,+p: String,h: N.lt(0n,String.length(p))) -> N.lt(0n,String.length(w ++ p)):
  +a = String.length(w)
  +b = String.length(p)
  %Equal.sym(Nat,String.length(w ++ p),Nat.add(a,b),Text.length_append(w,p)) : N.lt(0n,_)
  N.lt_of_lt_of_le(0n,b,Nat.add(a,b),h,N.le_add_left(b,a))

def progress_at(+pre: String,+s: String,+n: Nat,+lim: Nat,cap: N.le(lim,L.pow2(32n)),fit: N.lt(String.length(pre),lim),
    positive: N.lt(0n,String.length(pre))) -> {U32.is_lt(0,P.off(Token.advance(pre,s,0,n))) == True{} : Bool}:
  +k = String.length(pre)
  +j = P.off(Token.advance(pre,s,0,n))
  +nat = Cursor.advance_nat(pre,s,0,n,lim,cap,(%Equal.sym(Nat,Nat.add(k,0n),k,N.add_zero(k)) : N.lt(_,lim); fit))
  %Equal.sym(Bool,U32.is_lt(0,j),Nat.is_lt(0n,U32.to_nat(j)),L.u32_is_lt_nat(0,j)) : {_ == True{} : Bool}
  %Equal.sym(Nat,U32.to_nat(j),Nat.add(k,0n),nat) : {Nat.is_lt(0n,_) == True{} : Bool}
  %Equal.sym(Nat,Nat.add(k,0n),k,N.add_zero(k)) : {Nat.is_lt(0n,_) == True{} : Bool}
  positive

def string_start(+w: String,+neg: Bool,+i: G.Integer,+f: G.Fraction,+e: G.Exponent,+s: String) -> P.Cur:
  +input = Text.number_text(neg,i,f,e) ++ s
  Token.advance(w,input,0,String.length(w ++ input))

def string_end(+w: String,+neg: Bool,+i: G.Integer,+f: G.Fraction,+e: G.Exponent,+s: String) -> P.Cur:
  Text.advance_from(Text.number_text(neg,i,f,e),s,string_start(w,neg,i,f,e,s))

def replay_leaf(+w: String,+neg: Bool,+i: G.Integer,+f: G.Fraction,+e: G.Exponent,+s: String,+lim: Nat,
    +cap: N.le(lim,L.pow2(32n)),+fit: N.lt(String.length(w ++ (Text.number_text(neg,i,f,e) ++ s)),lim),
    white: Token.All(~J.is_ws,w),
    word: {J.num(Text.place(Text.number_text(neg,i,f,e) ++ s,string_start(w,neg,i,f,e,s))) ==
      P.Ok{Text.number_text(neg,i,f,e),string_end(w,neg,i,f,e,s)} : P.Res<String>}) ->
    {P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(w ++ (Text.number_text(neg,i,f,e) ++ s))) ==
      P.Ok{J.Num{Text.number_text(neg,i,f,e)},Text.place(s,string_end(w,neg,i,f,e,s))} : P.Res<J.Val>}:
  +p = Text.number_text(neg,i,f,e)
  +r = p ++ s
  +src = w ++ r
  +n = String.length(src)
  +start = P.start(src)
  +mid = string_start(w,neg,i,f,e,s)
  +o = P.off(mid)
  +left = P.fuel(mid)
  +end = string_end(w,neg,i,f,e,s)
  +at = P.off(end)
  +fuel = P.fuel(end)
  +place = Text.place(s,end)
  +v : J.Val = J.Num{p}
  +wire_at = Text.place(r,mid)
  +lead = Root.skip_before(w,r,0,n,white,number_stop(neg,i,f,e,s))
  +value = open_number(neg,i,f,e,s,o,left,p,end,word)
  +step = Equal.trans(P.Res<P.Step<J.Val,J.Fr>>,J.open(start),J.open(wire_at),P.Ok{P.Leaf{v},place},lead,
    Equal.trans(P.Res<P.Step<J.Val,J.Fr>>,J.open(wire_at),P.Ok{P.Leaf{v},end},P.Ok{P.Leaf{v},place},value,
      Equal.cong(P.Cur,P.Res<P.Step<J.Val,J.Fr>>,c => P.Ok{P.Leaf{v},c},end,place,Text.at_tail(p,s,o,left))))
  +whole = w ++ p
  +eat = Token.advance(whole,s,0,n)
  +offset = Equal.cong(P.Cur,U32,P.off,eat,end,Text.advance_append(w,p,s,0,n))
  +allfit : N.lt(String.length(whole ++ s),lim) = (%Equal.sym(String,whole ++ s,src,Token.append_assoc(w,p,s)) : N.lt(String.length(_),lim); fit)
  +progress : {U32.is_lt(0,at) == True{} : Bool} =
    (%offset : {U32.is_lt(0,_) == True{} : Bool};
     progress_at(whole,s,n,lim,cap,Text.prefix_room(whole,s,0,lim,allfit),nonempty_append(w,p,Text.nonempty(neg,i,f,e))))
  Root.replay(start,v,s,at,fuel,step,progress)

def string_leaf(+w: String,+neg: Bool,+i: G.Integer,+f: G.Fraction,+e: G.Exponent,+s: String,+lim: Nat,
    +cap: N.le(lim,L.pow2(32n)),+fit: N.lt(String.length(w ++ (Text.number_text(neg,i,f,e) ++ s)),lim),
    white: Token.All(~J.is_ws,w),si: Syntax.int_stop(i,Text.fraction_text(f) ++ (Text.exponent_text(e) ++ s)),
    sf: Syntax.frac_stop(f,Text.exponent_text(e) ++ s),se: Syntax.exp_stop(e,s)) ->
    {P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(w ++ (Text.number_text(neg,i,f,e) ++ s))) ==
      P.Ok{J.Num{Text.number_text(neg,i,f,e)},Text.place(s,string_end(w,neg,i,f,e,s))} : P.Res<J.Val>}:
  +p = Text.number_text(neg,i,f,e)
  +r = p ++ s
  +n = String.length(w ++ r)
  +c = string_start(w,neg,i,f,e,s)
  replay_leaf(w,neg,i,f,e,s,lim,cap,fit,white,
    Replay.good(neg,i,f,e,s,P.off(c),P.fuel(c),lim,cap,Text.fit_after(w,r,0,n,lim,cap,fit),si,sf,se))

def valid_prefix(w: String,+s: String,valid: Utf8.scalars(w ++ s)) -> Utf8.scalars(w):
  match w:
    case SNil{}: Unit{}
    case SCon{Chr{c},t}:
      (h,r) = valid
      (h,valid_prefix(t,s,r))

def unwrap(r: Maybe<&2,J.Val>) -> J.Val:
  match r:
    case None{}: J.Null{}
    case Some{x}: x

def payload(+p: List<&2,U32>,+lim: Nat,cap: N.le(lim,L.pow2(32n)),valid: Domain.Text(Model.byte.text(p),lim),ascii: G.Ascii(p)) ->
    {Project.value(Ref.Num{Model.pack(p)}) == J.Num{Model.byte.text(p)} : J.Val}:
  +s = Model.byte.text(p)
  Equal.cong(Maybe<&2,J.Val>,J.Val,unwrap,Some{Project.value(Ref.Num{Model.pack(p)})},Some{J.Num{s}},
    Packed.payload(s,lim,cap,valid,Packed.wire_text(p,ascii)))

def size_from_input(+s: String,+lim: Nat,fit: N.lt(Nat.add(String.length(Utf8.encode(s)),3n),lim),
    cur: Scan.Cur(Domain.codes(Utf8.encode(s)),Input.tree(s),Input.count(s),0)) ->
    N.lt(Nat.add(U32.to_nat(Input.count(s)),3n),lim):
  +p = Domain.codes(Utf8.encode(s))
  +m = Scan.len(p)
  +n = U32.to_nat(Input.count(s))
  +length : {m == n : Nat} = (%N.add_zero(m) : {_ == n : Nat}; Scan.cur.len(p,Input.tree(s),Input.count(s),0,cur))
  %length : N.lt(Nat.add(_,3n),lim)
  %Equal.sym(Nat,m,String.length(Utf8.encode(s)),Input.code_count(Utf8.encode(s))) : N.lt(Nat.add(_,3n),lim)
  fit

def payload_size(+p: List<&2,U32>,+n: U32,+lim: Nat,ascii: G.Ascii(p),len: N.le(Scan.len(p),U32.to_nat(n)),
    size: N.lt(Nat.add(U32.to_nat(n),3n),lim)) -> N.lt(Nat.add(String.length(Utf8.encode(Model.byte.text(p))),3n),lim):
  +text = Model.byte.text(p)
  %Equal.sym(String,Utf8.encode(text),text,Packed.wire_text(p,ascii)) : N.lt(Nat.add(String.length(_),3n),lim)
  %Equal.sym(Nat,String.length(text),Scan.len(p),Seg.text.len(p)) : N.lt(Nat.add(_,3n),lim)
  N.lt_of_le_of_lt(Nat.add(Scan.len(p),3n),Nat.add(U32.to_nat(n),3n),lim,N.add_le_add_right(Scan.len(p),U32.to_nat(n),3n,len),size)

def payload_spelling(+p: List<&2,U32>,+word: String,+lim: Nat,cap: N.le(lim,L.pow2(32n)),
    txt: Domain.Text(Model.byte.text(p),lim),ascii: G.Ascii(p),eq: {Model.byte.text(p) == word : String}) ->
    {Project.value(Ref.Num{Model.pack(p)}) == J.Num{word} : J.Val}:
  Equal.trans(J.Val,Project.value(Ref.Num{Model.pack(p)}),J.Num{Model.byte.text(p)},J.Num{word},
    payload(p,lim,cap,txt,ascii),
    Equal.cong(String,J.Val,x => J.Num{x},Model.byte.text(p),word,eq))

def join_document(+source: String,+s: String,+o: U32,+left: Nat,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+at: U32,
    v: Ref.Val,+v_text: J.Val,cur: Scan.Cur(Domain.codes(Utf8.encode(s)),t,n,at),
    room: N.le(U32.to_nat(n),g),valid: Utf8.scalars(s),-b: Bytes.Bytes,
    bytes: {Ref.utf8(source) == b : Bytes.Bytes},
    packed: {Ref.parse.bytes(b) == Space.run(3n+f,g,t,n,Ref.BAfter{v,at,Nil{}},0) : Maybe<&1,Ref.Val>},
    value: {Project.value(v) == v_text : J.Val},
    string: {P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(source)) == P.Ok{v_text,P.Cur{s,o,left}} : P.Res<J.Val>}) ->
    {Project.result(Ref.parse.bytes(Ref.utf8(source))) == J.parse(source) : Maybe<&2,J.Val>}:
  +run : {P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(source)) == P.Ok{Project.value(v),P.Cur{s,o,left}} : P.Res<J.Val>} =
    (%Equal.sym(J.Val,Project.value(v),v_text,value) :
      {P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(source)) == P.Ok{_,P.Cur{s,o,left}} : P.Res<J.Val>}; string)
  -finished = Space.run(3n+f,g,t,n,Ref.BAfter{v,at,Nil{}},0)
  %Equal.sym(Bytes.Bytes,Ref.utf8(source),b,bytes) :
    {Project.result(Ref.parse.bytes(_)) == J.parse(source) : Maybe<&2,J.Val>}
  Equal.trans(Maybe<&2,J.Val>,Project.result(Ref.parse.bytes(b)),Project.result(finished),J.parse(source),
    Equal.cong(Maybe<&1,Ref.Val>,Maybe<&2,J.Val>,Project.result,Ref.parse.bytes(b),finished,packed),
    Suffix.after_value(source,s,o,left,f,g,t,n,at,v,cur,room,valid,run))

def certified(+w: String,+neg: Bool,+i: G.Integer,+f: G.Fraction,+e: G.Exponent,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),+text: Domain.Text(w ++ (Text.number_text(neg,i,f,e) ++ s),lim),
    +si: Syntax.int_stop(i,Text.fraction_text(f) ++ (Text.exponent_text(e) ++ s)),
    +sf: Syntax.frac_stop(f,Text.exponent_text(e) ++ s),+se: Syntax.exp_stop(e,s)) ->
    {Project.result(Ref.parse.bytes(Ref.utf8(w ++ (Text.number_text(neg,i,f,e) ++ s)))) ==
      J.parse(w ++ (Text.number_text(neg,i,f,e) ++ s)) : Maybe<&2,J.Val>}:
  (+valid,+bound) = text
  +g : G.Number = G.Number{neg,i,f,e}
  +p = G.render(g)
  +wbytes = Domain.codes(w)
  +r = Domain.codes(Utf8.encode(s))
  +word = Text.number_text(neg,i,f,e)
  +v = word ++ s
  +src = w ++ v
  +rew = Text.same_text(neg,i,f,e)
  +t = Input.tree(src)
  +n = Input.count(src)
  +at = Offset.advance(Scan.len(wbytes),0)
  +end = Offset.advance(Scan.len(p),at)
  +cur = Input.cursor(src,lim,cap,text)
  +letter = Domain.codes(Utf8.encode(src))
  +raw = List.append(&2,U32,p,r)
  +seq = List.append(&2,U32,wbytes,raw)
  +ascii = G.ascii_number(g)
  +spelled : {letter == seq : List<&2,U32>} =
    (%rew : {Domain.codes(Utf8.encode(w ++ (_ ++ s))) == seq : List<&2,U32>};
     spell(w,p,s,white,ascii))
  +whole : Scan.Cur(seq,t,n,0) = (%spelled : Scan.Cur(_,t,n,0); cur)
  +part = Suffix.cursor_after(wbytes,raw,t,n,0,whole)
  +rest = Suffix.cursor_after(p,r,t,n,at,part)
  +v_valid = Suffix.valid_tail(w,v,valid)
  +s_valid = Suffix.valid_tail(word,s,v_valid)
  +stop = number_stop(neg,i,f,e,s)
  +no_ws : {Ref.is_ws(Scan.first(raw)) == False{} : Bool} =
    (%ascii_prefix(p,s,ascii) : {Ref.is_ws(Scan.first(_)) == False{} : Bool}
     %Equal.sym(String,Model.byte.text(p),word,rew) : {Ref.is_ws(Scan.first(Domain.codes(Utf8.encode(_ ++ s)))) == False{} : Bool}
     Suffix.wire_stop(v,Suffix.string_stop(v,stop),v_valid))
  +size = size_from_input(src,lim,bound,cur)
  +doc = packed_leaf(wbytes,p,r,t,n,lim,cap,size,whole,Space.bytes_ok(w,Space.chars_ok(w,white)),G.valid(g),
    Boundary.actual(e,neg,i,f,s,s_valid,si,sf,se),ascii,no_ws)
  +letter_fit = payload_size(p,n,lim,ascii,Suffix.run_room(p,r,t,n,at,U32.to_nat(n),part,N.le_refl(U32.to_nat(n))),size)
  +letter_valid : Utf8.scalars(Model.byte.text(p)) = (%Equal.sym(String,Model.byte.text(p),word,rew) : Utf8.scalars(_); valid_prefix(word,s,v_valid))
  +d = string_end(w,neg,i,f,e,s)
  join_document(src,s,P.off(d),P.fuel(d),fuel(p,n),Space.fuel(n),t,n,end,Ref.Num{Model.pack(p)},J.Num{word},
    rest,Space.enough(U32.to_nat(n)),s_valid,Bytes.Bytes{n,Tree.reify(U32,t)},Input.bytes(src,lim,cap,text),doc,
    payload_spelling(p,word,lim,cap,(letter_valid,letter_fit),ascii,rew),
    string_leaf(w,neg,i,f,e,s,lim,cap,Root.char_fits(src,lim,bound),Space.chars_ok(w,white),si,sf,se))

def derived(+w: String,+s: String,+b: String,+neg: Bool,+i: G.Integer,+f: G.Fraction,+e: G.Exponent,+a: String,+r: String,+tail: String,
    +lim: Nat,cap: N.le(lim,L.pow2(32n)),white: Scan.Oks(~J.is_ws,Domain.codes(w)),text: Domain.Text(w ++ s,lim),
    sign: {s == Syntax.minus_prefix(neg,b) : String},ei: {b == Text.integer_text(i) ++ a : String},+ef: {a == Text.fraction_text(f) ++ r : String},
    +ee: {r == Text.exponent_text(e) ++ tail : String},hi: Syntax.int_stop(i,a),hf: Syntax.frac_stop(f,r),he: Syntax.exp_stop(e,tail)) ->
    {Project.result(Ref.parse.bytes(Ref.utf8(w ++ s))) == J.parse(w ++ s) : Maybe<&2,J.Val>}:
  +p = Text.number_text(neg,i,f,e)
  +q = Text.fraction_text(f) ++ (Text.exponent_text(e) ++ tail)
  +a_end = Equal.trans(String,a,Text.fraction_text(f) ++ r,q,ef,
    Equal.cong(String,String,x => Text.fraction_text(f) ++ x,r,Text.exponent_text(e) ++ tail,ee))
  +b_end = Replay.spelling(b,Text.integer_text(i),Text.fraction_text(f),Text.exponent_text(e),a,r,tail,ei,ef,ee)
  +all = Replay.whole_spelling(neg,s,b,i,f,e,tail,sign,b_end)
  %Equal.sym(String,s,p ++ tail,all) : {Project.result(Ref.parse.bytes(Ref.utf8(w ++ _))) == J.parse(w ++ _) : Maybe<&2,J.Val>}
  certified(w,neg,i,f,e,tail,lim,cap,white,(%all : Domain.Text(w ++ _,lim); text),
    (%a_end : Syntax.int_stop(i,_); hi),(%ee : Syntax.frac_stop(f,_); hf),he)
