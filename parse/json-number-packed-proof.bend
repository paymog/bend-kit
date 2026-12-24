import Base
import ./json-number-grammar-proof.bend as Grammar
import ./json-whitespace-proof.bend as Space
import ./json-input-cursor-proof.bend as Input
import ./json-valid.bend as Domain
import ./json-payload-proof.bend as Payload
import ./json-reference.bend as Project
import ./json.bend as J
import ../json/hub/number-proof.bend as Num
import ../json/hub/number-scan-proof.bend as Hub
import ../json/hub/scan-proof.bend as HubScan
import ../json/number-proof.bend as Delimiter
import ../json/number-scan-proof.bend as Shared
import ../json/scan-proof.bend as Scan
import ../json/value-model.bend as Model
import ../encoding/encoding.bend as E
import ../encoding/utf8-spec.bend as Utf8
import ../bits/bits.bend as Bits
import ../bits/field-proof.bend as Field
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/list.bend as ListProof

def wire_text(xs: List<&2,U32>,ok: Grammar.Ascii(xs)) -> {Utf8.encode(Model.byte.text(xs)) == Model.byte.text(xs) : String}:
  match xs:
    case Nil{}: {==}
    case Con{+h,+t}:
      (yes,more) = ok
      +x = Utf8.encode(Model.byte.text(t))
      %Equal.sym(Bool,U32.is_lt(h,128),True{},yes) : {Utf8.point(_,h,x) == Model.byte.text(h <> t) : String}
      Equal.cong(String,String,s => SCon{Chr{h},s},x,Model.byte.text(t),wire_text(t,more))

def text_codes(xs: List<&2,U32>) -> {Domain.codes(Model.byte.text(xs)) == xs : List<&2,U32>}:
  match xs:
    case Nil{}: {==}
    case Con{+h,+t}:
      Equal.cong(List<&2,U32>,List<&2,U32>,s => h <> s,Domain.codes(Model.byte.text(t)),t,text_codes(t))

def mask(+c: U32,+w: U32,+cap: Nat,+value: U32,power: {L.pow2(U32.to_nat(w)) == cap : Nat},
    mask: {Bits.mask(w) == value : U32},small: N.lt(U32.to_nat(c),cap),width: N.le(U32.to_nat(w),32n)) ->
    {U32.and(c,value) == c : U32}:
  %mask : {U32.and(c,_) == c : U32}
  Field.and_mask_small(c,w,width,(%Equal.sym(Nat,L.pow2(U32.to_nat(w)),cap,power) : N.lt(U32.to_nat(c),_); small))

def octet(+c: U32,small: {U32.is_lt(c,128) == True{} : Bool}) -> {Bytes.b8(c) == c : U32}:
  +bound : N.lt(U32.to_nat(c),128n) = (%L.u32_is_lt_nat(c,128) : {_ == True{} : Bool}; small)
  mask(c,8,256n,255,{==},{==},N.lt_trans(U32.to_nat(c),128n,256n,bound,{==}),{==})

def octets(xs: List<&2,U32>,ok: Grammar.Ascii(xs)) -> Model.octets(xs):
  match xs:
    case Nil{}: Unit{}
    case Con{h,t}:
      (yes,more) = ok
      (octet(h,yes),octets(t,more))

def budget_pick(b: Bool,+x: Nat,+y: Nat,+cap: Nat,h: N.le(x,cap),k: N.le(y,cap)) -> N.le(Bool.pick(Nat,b,x,y),cap):
  match b:
    case True{}: h
    case False{}: k

def steps(xs: List<&2,U32>,+st: U32) -> N.le(Hub.steps(xs,st),1n+Scan.len(xs)):
  match xs:
    case Nil{}: {==}
    case Con{+h,+t}:
      +x = Hub.steps(t,st)
      +n = Ref.num.trans(st,h)
      +y : Nat = 1n+Hub.steps(t,n)
      +cap : Nat = 2n+Scan.len(t)
      budget_pick(Bool.and(Shared.loop(st),Ref.digit(h)),x,y,cap,
        N.le_trans(x,1n+Scan.len(t),cap,steps(t,st),N.le_succ(1n+Scan.len(t))),steps(t,n))

def at_least(+n: Nat) -> N.le(n,Nat.mul(n,4n)):
  %N.mul_one(n) : N.le(_,Nat.mul(n,4n))
  N.mul_le_mul_left(1n,4n,n,{==})

def one_more(n: Nat,nonempty: N.lt(0n,n)) -> N.le(1n+n,Nat.mul(n,4n)):
  match n:
    case 0n: Empty.absurd(N.le(1n,0n),Shared.false_true(nonempty))
    case 1n+ +p:
      +m = Nat.mul(p,4n)
      +q = Nat.mul(1n+p,4n)
      +fit : N.le(2n+p,2n+m) = at_least(p)
      +wide : N.le(2n+m,q) = (%Equal.sym(Nat,q,Nat.add(m,4n),N.succ_mul(p,4n)) : N.le(2n+m,_)
        %Equal.sym(Nat,Nat.add(m,4n),Nat.add(4n,m),N.add_comm(m,4n)) : N.le(2n+m,_)
        N.le_trans(m,1n+m,2n+m,N.le_succ(m),N.le_succ(1n+m)))
      N.le_trans(2n+p,2n+m,q,fit,wide)

def enough(+p: List<&2,U32>,+n: U32,+g: Nat,+ls: {Scan.len(p) == U32.to_nat(n) : Nat},
    +budget: {Space.fuel(n) == g : Nat},nonempty: N.lt(0n,Scan.len(p))) -> N.le(1n+Nat.add(Hub.steps(p,0),3n),g):
  +k = Hub.steps(p,0)
  +m = U32.to_nat(n)
  +f = Nat.mul(m,4n)
  +bound : N.le(1n+m,f) = (%ls : N.le(1n+_,Nat.mul(_,4n)); one_more(Scan.len(p),nonempty))
  +steps : N.le(k,1n+m) = (%ls : N.le(k,1n+_); steps(p,0))
  %budget : N.le(1n+Nat.add(k,3n),_)
  %N.add_succ(k,3n) : N.le(_,Nat.add(f,4n))
  N.add_le_add_right(k,f,4n,N.le_trans(k,1n+m,f,steps,bound))

def count_eq(+p: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,cur: Scan.Cur(List.append(&2,U32,p,Nil{}),t,n,0)) ->
    {Scan.len(p) == U32.to_nat(n) : Nat}:
  +all = List.append(&2,U32,p,Nil{})
  +k = Scan.len(all)
  +m = Scan.len(p)
  +e = Equal.trans(Nat,k,Nat.add(m,0n),m,Scan.len.append(p,Nil{}),N.add_zero(m))
  %e : {_ == U32.to_nat(n) : Nat}
  %N.add_zero(k) : {_ == U32.to_nat(n) : Nat}
  Scan.cur.len(all,t,n,0,cur)

def nonempty(p: List<&2,U32>,valid: Num.valid(p,0)) -> N.lt(0n,Scan.len(p)):
  match p:
    case Nil{}: Empty.absurd(N.lt(0n,0n),Shared.false_true(valid))
    case Con{h,t}: {==}

def finish(+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,-v: Ref.Val,cur: Scan.Cur(Nil{},t,n,n)) ->
    {Space.run(3n+f,g,t,n,Ref.BAfter{v,n,Nil{}},0) == Some{v} : Maybe<&1,Ref.Val>}:
  %Equal.sym(Array<U32> & U32 & U32,Ref.run(~Ref.is_ws,g,Tree.reify(U32,t),n,n),(Tree.reify(U32,t),n,256),
    HubScan.run.stop(~Ref.is_ws,g,Nil{},t,n,n,cur,{==})) :
    {Ref.runb(1n+f,g,Ref.level.r(0,Ref.end.r(v,_)),n,False{},n) == Some{v} : Maybe<&1,Ref.Val>}
  {==}

def parse_at(+p: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    fit: N.lt(Nat.add(String.length(Model.byte.text(p)),3n),lim),+asci: Grammar.Ascii(p),+valid: Num.valid(p,0),
    +cur: Scan.Cur(List.append(&2,U32,p,Nil{}),t,n,0)) ->
    {Ref.parse.bytes(Bytes.Bytes{n,Tree.reify(U32,t)}) == Some{Ref.Num{Model.pack(p)}} : Maybe<&1,Ref.Val>}:
  +g = Space.fuel(n)
  +k = Hub.steps(p,0)
  +need : Nat = 1n+Nat.add(k,3n)
  +extra = Nat.sub(g,need)
  +f : Nat = 3n+extra
  +ok = enough(p,n,g,count_eq(p,t,n,cur),{==},nonempty(p,valid))
  +sum = N.sub_add_cancel(g,need,ok)
  +budget : {g == 1n+Nat.add(k,f) : Nat} =
    Equal.trans(Nat,g,Nat.add(extra,need),1n+Nat.add(k,f),Equal.sym(Nat,Nat.add(extra,need),g,sum),
      Equal.trans(Nat,Nat.add(extra,need),Nat.add(need,extra),1n+Nat.add(k,f),N.add_comm(extra,need),
        Equal.cong(Nat,Nat,x => 1n+x,Nat.add(Nat.add(k,3n),extra),Nat.add(k,f),N.add_assoc(k,3n,extra))))
  %Equal.sym(Nat,g,1n+Nat.add(k,f),budget) : {Space.run(_,g,t,n,Ref.BValue{0,Nil{}},0) == Some{Ref.Num{Model.pack(p)}} : Maybe<&1,Ref.Val>}
  Equal.trans(Maybe<&1,Ref.Val>,Space.run(1n+Nat.add(k,f),g,t,n,Ref.BValue{0,Nil{}},0),Space.run(f,g,t,n,Ref.BAfter{Ref.Num{Model.pack(p)},n,Nil{}},0),Some{Ref.Num{Model.pack(p)}},
    Hub.number(Shared.Loose{},p,Nil{},t,n,g,0,n,f,lim,cap,octets(p,asci),fit,Nil{},0,cur,{==},valid,
      Num.boundary.delimiter(p,0,Delimiter.AtEof{}),Space.run_room(p,t,n,cur)),
    finish(extra,g,t,n,Ref.Num{Model.pack(p)},Scan.cur.drop(p,Nil{},t,n,0,n,cur,{==})))

def document(+number: Grammar.Number,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+txt: Domain.Text(Model.byte.text(Grammar.render(number)),lim)) ->
    {Ref.parse.bytes(Ref.utf8(Model.byte.text(Grammar.render(number)))) == Some{Ref.Num{Model.pack(Grammar.render(number))}} : Maybe<&1,Ref.Val>}:
  (+valid,+size) = txt
  +p = Grammar.render(number)
  +s = Model.byte.text(p)
  +asc = Grammar.ascii_number(number)
  +eq = wire_text(p,asc)
  +t = Input.tree(s)
  +n = Input.count(s)
  +bound : N.lt(Nat.add(String.length(s),3n),lim) = (%eq : N.lt(Nat.add(String.length(_),3n),lim); size)
  +ec = Equal.trans(List<&2,U32>,Domain.codes(Utf8.encode(s)),Domain.codes(s),p,
    Equal.cong(String,List<&2,U32>,Domain.codes,Utf8.encode(s),s,eq),text_codes(p))
  cur : Scan.Cur(List.append(&2,U32,p,Nil{}),t,n,0) =
    (%Equal.sym(List<&2,U32>,List.append(&2,U32,p,Nil{}),p,ListProof.append_nil(&2,U32,p)) : Scan.Cur(_,t,n,0)
     %ec : Scan.Cur(_,t,n,0)
     Input.cursor(s,lim,cap,(valid,size)))
  %Equal.sym(Bytes.Bytes,Ref.utf8(s),Bytes.Bytes{n,Tree.reify(U32,t)},Input.bytes(s,lim,cap,(valid,size))) :
    {Ref.parse.bytes(_) == Some{Ref.Num{Model.pack(p)}} : Maybe<&1,Ref.Val>}
  parse_at(p,t,n,lim,cap,bound,asc,Grammar.valid(number),cur)

def payload_eq(-a: Bytes.Bytes,-b: Bytes.Bytes,+s: String,
    bytes: {a == b : Bytes.Bytes},text: {E.utf8.decode(a) == s : String}) ->
    {Project.result(Some{Ref.Num{b}}) == Some{J.Num{s}} : Maybe<&2,J.Val>}:
  Equal.trans(Maybe<&2,J.Val>,Project.result(Some{Ref.Num{b}}),Some{J.Num{E.utf8.decode(a)}},Some{J.Num{s}},
    Equal.cong(Bytes.Bytes,Maybe<&2,J.Val>,v => Some{J.Num{E.utf8.decode(v)}},b,a,Equal.sym(Bytes.Bytes,a,b,bytes)),
    Equal.cong(String,Maybe<&2,J.Val>,w => Some{J.Num{w}},E.utf8.decode(a),s,text))

def encode_eq(+r: String,+s: String,-a: Bytes.Bytes,
    packed: {a == Bytes.from_string(r) : Bytes.Bytes},ascii: {r == s : String}) ->
    {a == Bytes.from_string(s) : Bytes.Bytes}:
  %ascii : {a == Bytes.from_string(_) : Bytes.Bytes}
  packed

def payload(+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+txt: Domain.Text(s,lim),ascii: {Utf8.encode(s) == s : String}) ->
    {Project.result(Some{Ref.Num{Bytes.from_string(s)}}) == Some{J.Num{s}} : Maybe<&2,J.Val>}:
  payload_eq(Ref.utf8(s),Bytes.from_string(s),s,
    encode_eq(Utf8.encode(s),s,Ref.utf8(s),Payload.packed(s,lim,cap,txt),ascii),Payload.readback(s,lim,cap,txt))

def projected(+number: Grammar.Number,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+txt: Domain.Text(Model.byte.text(Grammar.render(number)),lim)) ->
    {Project.result(Ref.parse.bytes(Ref.utf8(Model.byte.text(Grammar.render(number))))) == Some{J.Num{Model.byte.text(Grammar.render(number))}} :
      Maybe<&2,J.Val>}:
  +p = Grammar.render(number)
  +s = Model.byte.text(p)
  -got = Ref.parse.bytes(Ref.utf8(s))
  -number_val : Maybe<&1,Ref.Val> = Some{Ref.Num{Model.pack(p)}}
  Equal.trans(Maybe<&2,J.Val>,Project.result(got),Project.result(number_val),Some{J.Num{s}},
    Equal.cong(Maybe<&1,Ref.Val>,Maybe<&2,J.Val>,Project.result,got,number_val,document(number,lim,cap,txt)),
    payload(s,lim,cap,txt,wire_text(p,Grammar.ascii_number(number))))
