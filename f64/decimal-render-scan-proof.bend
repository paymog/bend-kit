import Base
import ./f64.bend as F
import ./decimal-digit-replay-proof.bend as Replay
import ./decimal-read-proof.bend as Read
import ./decimal-render-layout-proof.bend as Layout
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../bytes/append-proof.bend as StringProof
import bend-mathlib@0.8.0.0/nat.bend as N
import ./decimal-render-exponent-proof.bend as Exponent

def empty() -> F.Dec: F.Dec{Nil{},0,0,0}
def frac_text(+whole: List<&2,U32>,+frac: List<&2,U32>,+tail: String) -> String:
  F.Sh.chars(whole) ++ SCon{'.',F.Sh.chars(frac) ++ tail}

def frac_acc(+whole: List<&2,U32>,+frac: List<&2,U32>) -> F.Dec:
  Replay.push_all(frac,True{},Replay.push_all(whole,False{},empty()))

def fraction(+neg: Bool,+d: U32,+whole: List<&2,U32>,+frac: List<&2,U32>,+tail: String,+cap: Nat,
    +word: {L.pow2(32n) == cap : Nat},+room: N.lt(58n,cap),+first: N.lt(U32.to_nat(d),10n),whole_ok: Replay.digits(whole),
    frac_ok: Replay.digits(frac),end: Read.fence(tail)) ->
  {F.F64.read(F.Sh.sign(neg,frac_text(Con{d,whole},frac,tail))) == F.Rd.exp(F.u01(neg),tail,frac_acc(Con{d,whole},frac)) : Maybe<&2,F.F64>}:
  +head : List<&2,U32> = d <> whole
  +rest = F.Sh.chars(whole) ++ SCon{'.',F.Sh.chars(frac) ++ tail}
  +text = frac_text(head,frac,tail)
  +sign = F.u01(neg)
  Equal.trans(Maybe<&2,F.F64>,F.F64.read(F.Sh.sign(neg,text)),F.Rd.dot(sign,F.Rd.digits(text,False{},empty())),F.Rd.exp(sign,tail,frac_acc(head,frac)),
    Replay.signed_digit(neg,d,rest,cap,word,room,first),Replay.fraction(sign,head,frac,tail,empty(),cap,word,room,(first,whole_ok),frac_ok,end))

def replace(+negative: Bool,+a: String,+b: String,+target: Maybe<&2,F.F64>,layout: {a == b : String},
    scan: {F.F64.read(F.Sh.sign(negative,b)) == target : Maybe<&2,F.F64>}) ->
  {F.F64.read(F.Sh.sign(negative,a)) == target : Maybe<&2,F.F64>}:
  %Equal.sym(String,a,b,layout) : {F.F64.read(F.Sh.sign(negative,_)) == target : Maybe<&2,F.F64>}
  scan

def frac_end(+whole: List<&2,U32>,+frac: List<&2,U32>) ->
    {F.Sh.chars(whole) ++ SCon{'.',F.Sh.chars(frac)} == frac_text(whole,frac,SNil{}) : String}:
  +s = F.Sh.chars(frac)
  Equal.cong(String,String,t => F.Sh.chars(whole) ++ SCon{'.',t},s,s ++ SNil{},Equal.sym(String,s ++ SNil{},s,StringProof.append_nil(s)))

def last_fraction(+a: String,+whole: List<&2,U32>,+frac: List<&2,U32>,layout: {a == F.Sh.chars(whole) ++ SCon{'.',F.Sh.chars(frac)} : String}) ->
    {a == frac_text(whole,frac,SNil{}) : String}:
  Equal.trans(String,a,F.Sh.chars(whole) ++ SCon{'.',F.Sh.chars(frac)},frac_text(whole,frac,SNil{}),layout,frac_end(whole,frac))

def small(+neg: Bool,+ds: List<&2,U32>,+k: U32,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+room: N.lt(58n,cap),valid: Replay.digits(ds)) ->
  {F.F64.read(F.Sh.sign(neg,F.Sh.fixed(False{},F.Sh.chars(ds),k))) ==
    F.Rd.done(F.u01(neg),frac_acc(0 <> Nil{},Layout.append(Layout.zeros(U32.to_nat(U32.sub(400,k))),ds)),False{},0) : Maybe<&2,F.F64>}:
  +n = U32.to_nat(U32.sub(400,k))
  +digits = Layout.append(Layout.zeros(n),ds)
  +head : List<&2,U32> = 0 <> Nil{}
  replace(neg,F.Sh.fixed(False{},F.Sh.chars(ds),k),frac_text(head,digits,SNil{}),F.Rd.done(F.u01(neg),frac_acc(head,digits),False{},0),
    last_fraction(F.Sh.fixed(False{},F.Sh.chars(ds),k),head,digits,Layout.small(ds,k)),
    fraction(neg,0,Nil{},digits,SNil{},cap,word,room,{==},Unit{},Layout.valid_append(Layout.zeros(n),ds,Layout.zero_digits(n),valid),Unit{}))

def split_layout(+d: U32,+ds: List<&2,U32>,+n: Nat) ->
    {F.Sh.fixed.big(False{},F.Sh.chars(d <> ds),1n+n) ==
      frac_text(d <> Layout.take(n,ds),Layout.drop(n,ds),SNil{}) : String}:
  last_fraction(F.Sh.fixed.big(False{},F.Sh.chars(d <> ds),1n+n),d <> Layout.take(n,ds),Layout.drop(n,ds),Layout.split(d <> ds,1n+n))

def split_at(+neg: Bool,+d: U32,+ds: List<&2,U32>,+n: Nat,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+room: N.lt(58n,cap),
    first: N.lt(U32.to_nat(d),10n),valid: Replay.digits(Layout.take(n,ds)) & Replay.digits(Layout.drop(n,ds))) ->
  {F.F64.read(F.Sh.sign(neg,F.Sh.fixed.big(False{},F.Sh.chars(d <> ds),1n+n))) ==
    F.Rd.done(F.u01(neg),frac_acc(d <> Layout.take(n,ds),Layout.drop(n,ds)),False{},0) : Maybe<&2,F.F64>}:
  (left,right) = valid
  +whole = Layout.take(n,ds)
  +frac = Layout.drop(n,ds)
  +text = frac_text(d <> whole,frac,SNil{})
  +target = F.Rd.done(F.u01(neg),frac_acc(d <> whole,frac),False{},0)
  replace(neg,F.Sh.fixed.big(False{},F.Sh.chars(d <> ds),1n+n),text,target,split_layout(d,ds,n),
    fraction(neg,d,whole,frac,SNil{},cap,word,room,first,left,right,Unit{}))

def split(+neg: Bool,+d: U32,+ds: List<&2,U32>,+n: Nat,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+room: N.lt(58n,cap),
    first: N.lt(U32.to_nat(d),10n),valid: Replay.digits(ds)) ->
  {F.F64.read(F.Sh.sign(neg,F.Sh.fixed.big(False{},F.Sh.chars(d <> ds),1n+n))) ==
    F.Rd.done(F.u01(neg),frac_acc(d <> Layout.take(n,ds),Layout.drop(n,ds)),False{},0) : Maybe<&2,F.F64>}:
  split_at(neg,d,ds,n,cap,word,room,first,Layout.partition_valid(n,ds,valid))

def padded(+neg: Bool,+d: U32,+ds: List<&2,U32>,+n: Nat,+m: Nat,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+room: N.lt(58n,cap),
    length: {m == Nat.sub(n,String.length(F.Sh.chars(d <> ds))) : Nat},first: N.lt(U32.to_nat(d),10n),valid: Replay.digits(ds)) ->
  {F.F64.read(F.Sh.sign(neg,F.Sh.fixed.big(True{},F.Sh.chars(d <> ds),n))) ==
    F.Rd.done(F.u01(neg),frac_acc(d <> Layout.append(ds,Layout.zeros(m)),0 <> Nil{}),False{},0) : Maybe<&2,F.F64>}:
  +whole = Layout.append(ds,Layout.zeros(m))
  +tail : List<&2,U32> = 0 <> Nil{}
  +text = frac_text(d <> whole,tail,SNil{})
  +target = F.Rd.done(F.u01(neg),frac_acc(d <> whole,tail),False{},0)
  replace(neg,F.Sh.fixed.big(True{},F.Sh.chars(d <> ds),n),text,target,Layout.padded(d <> ds,n,m,length),
    fraction(neg,d,whole,tail,SNil{},cap,word,room,first,Layout.valid_append(ds,Layout.zeros(m),valid,Layout.zero_digits(m)),({==},Unit{}),Unit{}))

def integer(+neg: Bool,+d: U32,+tail: String,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+room: N.lt(58n,cap),+digit: N.lt(U32.to_nat(d),10n),
    end: Read.fence(tail),sep: Replay.no_dot(tail)) ->
    {F.F64.read(F.Sh.sign(neg,SCon{Chr{U32.add(48,d)},tail})) == F.Rd.exp(F.u01(neg),tail,F.Dec.push(False{},d,empty())) : Maybe<&2,F.F64>}:
  +s : String = SCon{Chr{U32.add(48,d)},tail}
  +sign = F.u01(neg)
  Equal.trans(Maybe<&2,F.F64>,F.F64.read(F.Sh.sign(neg,s)),F.Rd.dot(sign,F.Rd.digits(s,False{},empty())),F.Rd.exp(sign,tail,F.Dec.push(False{},d,empty())),
    Replay.signed_digit(neg,d,tail,cap,word,room,digit),Replay.integer(sign,d <> Nil{},tail,empty(),cap,word,room,(digit,Unit{}),end,sep))

def magnitude(+k: U32) -> U32:
  U32.sub(U32.max(k,401),U32.min(k,401))

def exponent_text(+k: U32) -> String:
  +e = magnitude(k)
  F.Sh.exp.if(U32.is_lt(e,10),e)

def exponent_tail(+k: U32) -> String:
  SCon{'e',Replay.signed_exp(U32.is_lt(k,401),exponent_text(k))}

def exp_sign(neg: Bool,+e: U32) ->
    {F.Sh.exp(neg,e) == Replay.signed_exp(neg,F.Sh.exp.if(U32.is_lt(e,10),e)) : String}:
  match neg:
    case True{}: {==}
    case False{}: {==}

def sci_acc(+d: U32,ds: List<&2,U32>) -> F.Dec:
  match ds:
    case Nil{}: F.Dec.push(False{},d,empty())
    case Con{x,t}: frac_acc(d <> Nil{}, x <> t)

def scientific_digits(+neg: Bool,+d: U32,ds: List<&2,U32>,+s: String,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+room: N.lt(58n,cap),
    first: N.lt(U32.to_nat(d),10n),valid: Replay.digits(ds)) ->
  {F.F64.read(F.Sh.sign(neg,SCon{Chr{U32.add(48,d)},F.Sh.frac(F.Sh.chars(ds)) ++ SCon{'e',s}})) ==
    F.Rd.exp(F.u01(neg),SCon{'e',s},sci_acc(d,ds)) : Maybe<&2,F.F64>}:
  match ds:
    case Nil{}: integer(neg,d,SCon{'e',s},cap,word,room,first,{==},{==})
    case Con{+x,+t}: fraction(neg,d,Nil{},x <> t,SCon{'e',s},cap,word,room,first,Unit{},valid,{==})

def scientific_layout(+d: U32,+ds: List<&2,U32>,+k: U32) ->
    {F.Sh.sci(F.Sh.chars(d <> ds),k) == SCon{Chr{U32.add(48,d)},F.Sh.frac(F.Sh.chars(ds)) ++ exponent_tail(k)} : String}:
  +negative = U32.is_lt(k,401)
  +mag = U32.sub(U32.max(k,401),U32.min(k,401))
  Equal.cong(String,String,t => SCon{Chr{U32.add(48,d)},F.Sh.frac(F.Sh.chars(ds)) ++ SCon{'e',t}},
    F.Sh.exp(negative,mag),Replay.signed_exp(negative,exponent_text(k)),exp_sign(negative,mag))

def scientific_end(+neg: Bool,+d: U32,+ds: List<&2,U32>,+k: U32,+e: U32,
    scan: {F.Rd.expo(exponent_text(k),0,False{}) == F.Ex{SNil{},e,True{}} : F.Ex}) ->
    {F.Rd.exp(F.u01(neg),exponent_tail(k),sci_acc(d,ds)) == F.Rd.done(F.u01(neg),sci_acc(d,ds),U32.is_lt(k,401),e) : Maybe<&2,F.F64>}:
  Replay.scientific_tail(U32.is_lt(k,401),exponent_text(k),F.u01(neg),sci_acc(d,ds),e,scan)

def scientific_body(+neg: Bool,+d: U32,+ds: List<&2,U32>,+k: U32,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+room: N.lt(58n,cap),
    first: N.lt(U32.to_nat(d),10n),valid: Replay.digits(ds)) ->
    {F.F64.read(F.Sh.sign(neg,F.Sh.sci(F.Sh.chars(d <> ds),k))) == F.Rd.exp(F.u01(neg),exponent_tail(k),sci_acc(d,ds)) : Maybe<&2,F.F64>}:
  +s = Replay.signed_exp(U32.is_lt(k,401),exponent_text(k))
  +text : String = SCon{Chr{U32.add(48,d)},F.Sh.frac(F.Sh.chars(ds)) ++ SCon{'e',s}}
  replace(neg,F.Sh.sci(F.Sh.chars(d <> ds),k),text,F.Rd.exp(F.u01(neg),exponent_tail(k),sci_acc(d,ds)),
    scientific_layout(d,ds,k),scientific_digits(neg,d,ds,s,cap,word,room,first,valid))

def scientific(+neg: Bool,+d: U32,+ds: List<&2,U32>,+k: U32,+e: U32,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+room: N.lt(58n,cap),
    first: N.lt(U32.to_nat(d),10n),valid: Replay.digits(ds),
    scan: {F.Rd.expo(exponent_text(k),0,False{}) == F.Ex{SNil{},e,True{}} : F.Ex}) ->
  {F.F64.read(F.Sh.sign(neg,F.Sh.sci(F.Sh.chars(d <> ds),k))) ==
    F.Rd.done(F.u01(neg),sci_acc(d,ds),U32.is_lt(k,401),e) : Maybe<&2,F.F64>}:
  +sign = F.u01(neg)
  +a = sci_acc(d,ds)
  Equal.trans(Maybe<&2,F.F64>,F.F64.read(F.Sh.sign(neg,F.Sh.sci(F.Sh.chars(d <> ds),k))),
    F.Rd.exp(sign,exponent_tail(k),a),F.Rd.done(sign,a,U32.is_lt(k,401),e),
    scientific_body(neg,d,ds,k,cap,word,room,first,valid),scientific_end(neg,d,ds,k,e,scan))

def scientific_exact(+neg: Bool,+d: U32,+ds: List<&2,U32>,+k: U32,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+room: N.lt(58n,cap),
    first: N.lt(U32.to_nat(d),10n),valid: Replay.digits(ds),
    fuel: N.lt(U32.to_nat(magnitude(k)),Nat.pow(10n,10n)),fit: N.lt(U32.to_nat(magnitude(k)),U32.to_nat(999999))) ->
  {F.F64.read(F.Sh.sign(neg,F.Sh.sci(F.Sh.chars(d <> ds),k))) ==
    F.Rd.done(F.u01(neg),sci_acc(d,ds),U32.is_lt(k,401),magnitude(k)) : Maybe<&2,F.F64>}:
  +e = magnitude(k)
  scientific(neg,d,ds,k,e,cap,word,room,first,valid,Exponent.scan_exp(U32.is_lt(e,10),e,cap,word,room,fuel,fit))
