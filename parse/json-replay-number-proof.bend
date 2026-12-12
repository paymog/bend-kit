import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-parser-context-proof.bend as State
import ./json-replay-root-transition-proof.bend as Replay
import ./json-recursive-budget-proof.bend as Budget
import ./json-key-transition-proof.bend as Input
import ./json-number-context-proof.bend as Context
import ./json-number-document-proof.bend as Doc
import ./json-number-input-proof.bend as Syntax
import ./json-number-grammar-proof.bend as G
import ./json-number-string-proof.bend as Text
import ./json-number-packed-proof.bend as Packed
import ./json-token-proof.bend as Token
import ./json-quoted-prefix-proof.bend as Cursor
import ./json-string-progress-proof.bend as Progress
import ./json-replay-key-prefix-proof.bend as Normalize
import ./json-replay-quote-route-proof.bend as Quote
import ./json-replay-leaf-proof.bend as Leaf
import ./json-replay-progress-proof.bend as Ledger
import ./json-replay-values-proof.bend as V
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-replay-trace-cost-proof.bend as Credit
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-whitespace-proof.bend as Space
import ./json-reference.bend as Project
import ../json/value-step-proof.bend as Seg
import ../encoding/utf8-spec.bend as Utf8
import ../json/hub/number-scan-proof.bend as Hub
import ../json/scan-proof.bend as Scan
import ../json/value-model.bend as Model
import ../bytes/append-proof.bend as Offset
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cursor(+w: String,+p: String,+s: String,+o: U32) ->
    {Text.advance_from(p,s,Token.advance(w,p ++ s,o,String.length(w ++ (p ++ s)))) == Leaf.dest(w ++ p,s,o) : P.Cur}:
  +h = w ++ p
  +a = String.length(w ++ (p ++ s))
  +b = String.length(h ++ s)
  +one = Token.advance(h,s,o,a)
  +two = Token.advance(h,s,o,b)
  +last = Progress.consume(h,s,o)
  Equal.trans(P.Cur,Text.advance_from(p,s,Token.advance(w,p ++ s,o,a)),one,Leaf.dest(h,s,o),
    Equal.sym(P.Cur,one,Text.advance_from(p,s,Token.advance(w,p ++ s,o,a)),Text.advance_append(w,p,s,o,a)),
    Equal.trans(P.Cur,one,two,Leaf.dest(h,s,o),
      Equal.cong(Nat,P.Cur,x => Token.advance(h,s,o,x),a,b,Equal.cong(String,Nat,String.length,w ++ (p ++ s),h ++ s,
        Equal.sym(String,h ++ s,w ++ (p ++ s),Token.append_assoc(w,p,s)))),
      Equal.trans(P.Cur,two,last,Leaf.dest(h,s,o),Equal.sym(P.Cur,last,two,Cursor.cursor(h,s,o,b)),Normalize.as_tail(h,s,o))))

def charge_nonempty(+k: Nat,a: Nat,positive: N.lt(0n,a),bill: N.le(k,2n+a)) -> N.le(k,Nat.mul(4n,a)):
  match a:
    case 0n: Empty.absurd(N.le(k,0n),N.lt_zero(0n)(positive))
    case 1n+ +rest:
      +four = Nat.mul(4n,rest)
      +next = Nat.mul(4n,1n+rest)
      +bound : N.le(3n+rest,4n+four) = N.le_trans(3n+rest,3n+four,4n+four,N.add_le_add_left(rest,four,3n,Credit.credits(rest)),N.le_succ(3n+four))
      +times : {next == 4n+four : Nat} =
        Equal.trans(Nat,next,Nat.mul(1n+rest,4n),4n+four,N.mul_comm(4n,1n+rest),
          Equal.trans(Nat,Nat.mul(1n+rest,4n),Nat.add(Nat.mul(rest,4n),4n),4n+four,N.succ_mul(rest,4n),
            (%N.mul_comm(4n,rest) : {Nat.add(_,4n) == 4n+four : Nat}; N.add_comm(four,4n))))
      +wide : N.le(3n+rest,next) = (%Equal.sym(Nat,next,4n+four,times) : N.le(3n+rest,_); bound)
      N.le_trans(k,3n+rest,next,bill,wide)

def layout(+w: String,+num: G.Number,+word: String,+s: String,white: Scan.Oks(~J.is_ws,Domain.codes(w)),eq: {Model.byte.text(G.render(num)) == word : String}) ->
    {Wire.bytes((w ++ word) ++ s) == List.append(&2,U32,Domain.codes(w),List.append(&2,U32,G.render(num),Wire.bytes(s))) : List<&2,U32>}:
  %Equal.sym(String,(w ++ word) ++ s,w ++ (word ++ s),Token.append_assoc(w,word,s)) : {Wire.bytes(_) == List.append(&2,U32,Domain.codes(w),List.append(&2,U32,G.render(num),Wire.bytes(s))) : List<&2,U32>}
  %eq : {Wire.bytes(w ++ (_ ++ s)) == List.append(&2,U32,Domain.codes(w),List.append(&2,U32,G.render(num),Wire.bytes(s))) : List<&2,U32>}
  Doc.spell(w,G.render(num),s,white,G.ascii_number(num))

def head_bound(+w: String,+num: G.Number,+word: String,white: Scan.Oks(~J.is_ws,Domain.codes(w)),eq: {Model.byte.text(G.render(num)) == word : String}) ->
    N.le(Scan.len(G.render(num)),Scan.len(Wire.bytes(w ++ word))):
  +p = G.render(num)
  +pre = Domain.codes(w)
  +e = Doc.spell(w,p,SNil{},white,G.ascii_number(num))
  +as_word : {Wire.bytes(w ++ (word ++ SNil{})) == List.append(&2,U32,pre,List.append(&2,U32,p,Nil{})) : List<&2,U32>} =
    (%eq : {Wire.bytes(w ++ (_ ++ SNil{})) == List.append(&2,U32,pre,List.append(&2,U32,p,Nil{})) : List<&2,U32>}; e)
  +h = Scan.len(Wire.bytes(w ++ word))
  +a = Scan.len(p)
  +b = Scan.len(pre)
  +all : {h == Nat.add(b,a) : Nat} =
    (%Token.append_empty(word) : {Scan.len(Wire.bytes(w ++ _)) == Nat.add(b,a) : Nat}
     %Equal.sym(List<&2,U32>,Wire.bytes(w ++ (word ++ SNil{})),List.append(&2,U32,pre,List.append(&2,U32,p,Nil{})),as_word) : {Scan.len(_) == Nat.add(b,a) : Nat}
     Equal.trans(Nat,Scan.len(List.append(&2,U32,pre,List.append(&2,U32,p,Nil{}))),Nat.add(b,Scan.len(List.append(&2,U32,p,Nil{}))),Nat.add(b,a),
       Scan.len.append(pre,List.append(&2,U32,p,Nil{})),Equal.cong(Nat,Nat,x => Nat.add(b,x),Scan.len(List.append(&2,U32,p,Nil{})),a,
         Equal.trans(Nat,Scan.len(List.append(&2,U32,p,Nil{})),Nat.add(a,0n),a,Scan.len.append(p,Nil{}),N.add_zero(a)))))
  %Equal.sym(Nat,h,Nat.add(b,a),all) : N.le(a,_)
  N.le_add_left(a,b)

def with_bill(+h: String,+s: String,+o: U32,+i: U32,+j: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(h ++ s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(h ++ s)),lim),+cur: Scan.Cur(Wire.bytes(h ++ s),t,n,i),
    +cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(1n+String.length(h ++ s),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(h ++ s))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),
    +rv: V.Value,+value: J.Val,+cost: Nat,proj: {Project.value(V.emit(rv,True{})) == value : J.Val},nonempty: N.le(1n,String.length(h)),post: Scan.Cur(Wire.bytes(s),t,n,j),
    text: {J.open(Leaf.src(h,s,o)) == P.Ok{P.Leaf{value},Leaf.dest(h,s,o)} : P.Res<P.Step<J.Val,J.Fr>>},
    packed: {Space.run(Nat.add(cost,Nat.sub(pf,cost)),g,t,n,Ref.BValue{i,State.packed_stack(up)},State.depth(up)) ==
      Space.run(Nat.sub(pf,cost),g,t,n,Ref.BAfter{V.emit(rv,True{}),j,State.packed_stack(up)},State.depth(up)) : Maybe<&1,Ref.Val>},
    bill: {pf == Nat.add(cost,Nat.sub(pf,cost)) : Nat} & N.le(Budget.budget(Scan.len(Wire.bytes(s))),Nat.sub(pf,cost))) ->
    Replay.Step(String.length(h ++ s),State.State{h ++ s,o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  (paid,enough) = bill
  +left = Nat.sub(pf,cost)
  +d = State.depth(up)
  -stack = State.packed_stack(up)
  -from : Ref.Sb = Ref.BValue{i,stack}
  -to : Ref.Sb = Ref.BAfter{V.emit(rv,True{}),j,stack}
  Leaf.accept(h,s,o,i,j,t,n,lim,g,sf,pf,left,up,dom,fit,cur,cap,size,room,sr,pr,depth,rv,value,proj,nonempty,post,enough,
    (%Equal.sym(Nat,pf,Nat.add(cost,left),paid) : {Space.run(_,g,t,n,from,d) == Space.run(left,g,t,n,to,d) : Maybe<&1,Ref.Val>}; packed),text)

def complete(+w: String,+neg: Bool,+z: G.Integer,+fr: G.Fraction,+ex: G.Exponent,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,
    +n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text((w ++ Text.number_text(neg,z,fr,ex)) ++ s,lim),
    +fit: N.lt(Nat.add(U32.to_nat(o),String.length((w ++ Text.number_text(neg,z,fr,ex)) ++ s)),lim),
    +cur: Scan.Cur(Wire.bytes((w ++ Text.number_text(neg,z,fr,ex)) ++ s),t,n,i),
    +cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(1n+String.length((w ++ Text.number_text(neg,z,fr,ex)) ++ s),sf),
    +pr: N.le(Budget.budget(Scan.len(Wire.bytes((w ++ Text.number_text(neg,z,fr,ex)) ++ s))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),
    +si: Syntax.int_stop(z,Text.fraction_text(fr) ++ (Text.exponent_text(ex) ++ s)),+fs: Syntax.frac_stop(fr,Text.exponent_text(ex) ++ s),+es: Syntax.exp_stop(ex,s)) ->
    Replay.Step(String.length((w ++ Text.number_text(neg,z,fr,ex)) ++ s),State.State{(w ++ Text.number_text(neg,z,fr,ex)) ++ s,o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  +num : G.Number = G.Number{neg,z,fr,ex}
  +p = G.render(num)
  +word = Text.number_text(neg,z,fr,ex)
  +h = w ++ word
  +src = h ++ s
  +wire = Context.source(w,neg,z,fr,ex,s)
  +eq : {src == wire : String} = Token.append_assoc(w,word,s)
  +same : {Model.byte.text(p) == word : String} = Text.same_text(neg,z,fr,ex)
  +pre = Domain.codes(w)
  +tail = Wire.bytes(s)
  +raw = List.append(&2,U32,p,tail)
  +seq = List.append(&2,U32,pre,raw)
  +k = Offset.advance(Scan.len(pre),i)
  +j = Context.byte_end(pre,p,i)
  +wire_eq = layout(w,num,word,s,white,same)
  +all : Scan.Cur(seq,t,n,i) = (%wire_eq : Scan.Cur(_,t,n,i); cur)
  +mid = Suffix.cursor_after(pre,raw,t,n,i,all)
  +end = Suffix.cursor_after(p,tail,t,n,k,mid)
  +valid0 = Replay.domain_scalars(src,lim,dom)
  +valid : Utf8.scalars(wire) = (%eq : Utf8.scalars(_); valid0)
  +number_chars = Doc.valid_prefix(word,s,Suffix.valid_tail(w,word ++ s,valid))
  +letter : Utf8.scalars(Model.byte.text(p)) = (%Equal.sym(String,Model.byte.text(p),word,same) : Utf8.scalars(_); number_chars)
  +word_fit = Doc.payload_size(p,n,lim,G.ascii_number(num),Suffix.run_room(p,tail,t,n,k,U32.to_nat(n),mid,N.le_refl(U32.to_nat(n))),size)
  +pos = Packed.nonempty(p,G.valid(num))
  +count = Scan.len(p)
  +bound = head_bound(w,num,word,white,same)
  +steps = Hub.steps(p,0)
  +cost : Nat = 1n+steps
  +left : Nat = Nat.sub(pf,cost)
  +charge = N.le_trans(cost,Nat.mul(4n,count),Nat.mul(4n,Scan.len(Wire.bytes(h))),
    charge_nonempty(cost,count,pos,N.succ_le_succ(steps,1n+count,Packed.steps(p,0))),N.mul_le_mul_left(count,Scan.len(Wire.bytes(h)),4n,bound))
  +v : J.Val = J.Num{word}
  +rv : V.Value = V.Num{p}
  +positive : N.le(1n,String.length(h)) = N.succ_le_of_lt(0n,String.length(h),Doc.nonempty_append(w,word,
    (%same : N.lt(0n,String.length(_)); (%Equal.sym(Nat,String.length(Model.byte.text(p)),count,Seg.text.len(p)) : N.lt(0n,_); pos))))
  +cf : N.lt(Nat.add(U32.to_nat(o),String.length(wire)),lim) = (%eq : N.lt(Nat.add(U32.to_nat(o),String.length(_)),lim); fit)
  +ct : Scan.Cur(Wire.bytes(wire),t,n,i) = (%eq : Scan.Cur(Wire.bytes(_),t,n,i); cur)
  with_bill(h,s,o,i,j,t,n,lim,g,sf,pf,up,dom,fit,cur,cap,size,room,sr,pr,depth,rv,v,cost,
    Doc.payload_spelling(p,word,lim,cap,(letter,word_fit),G.ascii_number(num),same),positive,end,
    Quote.normalize(src,wire,o,v,Context.text_end(w,neg,z,fr,ex,s,o),Leaf.dest(h,s,o),Equal.sym(String,src,wire,eq),cursor(w,word,s,o),
      Context.string(w,neg,z,fr,ex,s,o,lim,cap,white,cf,si,fs,es)),
    Context.packed(w,neg,z,fr,ex,s,left,g,t,n,i,State.depth(up),State.packed_stack(up),lim,cap,size,room,white,valid,ct,si,fs,es),
    Ledger.packed(h,s,cost,pf,pr,charge))
