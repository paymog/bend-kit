import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./pause-proof.bend as Pause
import ./decode-wire-num-proof.bend as Num
import ./decode-wire-path-proof.bend as Path
import ./decode-wire-cursor-proof.bend as C
import ./decode-wire-reads-proof.bend as Read
import ./trace-buffer-proof.bend as B
import ../bytes/append-proof.bend as P
import ./decode-wire-line-proof.bend as Line
import ./blob-prefix-proof.bend as Bounds
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as BoolProof

def neq(test: Bool,+n: U32,+limit: U32,+other: U32,flag: {U32.is_eq(n,other) == test : Bool},
    small: {U32.is_lt(n,limit) == True{} : Bool},large: {U32.is_lt(other,limit) == False{} : Bool}) -> {U32.is_eq(n,other) == False{} : Bool}:
  match test:
    case False{}: flag
    case True{}:
      +same : {n == other : U32} = L.u32_to_nat_inj(n,other,N.eq_of_is_eq(U32.to_nat(n),U32.to_nat(other),(%L.u32_is_eq_nat(n,other) : {_ == True{} : Bool}; flag)))
      +bad : {U32.is_lt(other,limit) == True{} : Bool} = (%same : {U32.is_lt(_,limit) == True{} : Bool}; small)
      Empty.absurd({U32.is_eq(n,other) == False{} : Bool},BoolProof.false_ne_true()(Equal.trans(Bool,False{},U32.is_lt(other,limit),True{},
        Equal.sym(Bool,U32.is_lt(other,limit),False{},large),bad)))

def not_sentinel(+n: U32,+code: U32,+small: {U32.is_lt(n,2147483648) == True{} : Bool},high: {U32.is_lt(code,2147483648) == False{} : Bool}) ->
    {U32.is_eq(n,code) == False{} : Bool}:
  neq(U32.is_eq(n,code),n,2147483648,code,{==},small,high)

def fits(+len: U32,+i: U32,+n: U32,room: N.le(Nat.add(U32.to_nat(i),U32.to_nat(n)),U32.to_nat(len))) -> {Bytes.fits(len,i,n) == True{} : Bool}:
  %Equal.sym(Bool,Bytes.fits(len,i,n),Nat.is_le(Nat.add(U32.to_nat(i),U32.to_nat(n)),U32.to_nat(len)),Pause.fits(len,i,n)) : {_ == True{} : Bool}
  room

def crlf(+len: U32,+a: Tree.Tree<U32>,+i: U32,reads: P.Reads("\r\n",a,i)) -> {R.crlf.at(D.Buf(len,a),i) == (D.Buf(len,a),True{}) : Bytes.Bytes & Bool}:
  (h,t) = reads
  (k,end) = t
  %Equal.sym(Bytes.Bytes & Bool,R.crlf.at(D.Buf(len,a),i),(D.Buf(len,a),Hub.find_match("\r\n",a,i)),D.crlf_bridge(len,a,i)) : {_ == (D.Buf(len,a),True{}) : Bytes.Bytes & Bool}
  %Equal.sym(U32,P.peek(a,i),13,h) : {(D.Buf(len,a),Bool.and(U32.is_eq(_,13),Bool.and(U32.is_eq(P.peek(a,U32.add(i,1)),10),True{}))) == (D.Buf(len,a),True{}) : Bytes.Bytes & Bool}
  %Equal.sym(U32,P.peek(a,U32.add(i,1)),10,k) : {(D.Buf(len,a),Bool.and(U32.is_eq(_,10),True{})) == (D.Buf(len,a),True{}) : Bytes.Bytes & Bool}
  {==}

def body(+kind: U32,+len: U32,+a: Tree.Tree<U32>,+start: U32,+n: U32,-stack: List<&1,R.Frame>,-out: Path.Phase,
    ready: {Bytes.fits(len,start,U32.add(n,2)) == True{} : Bool},end: {R.crlf.at(D.Buf(len,a),U32.add(start,n)) == (D.Buf(len,a),True{}) : Bytes.Bytes & Bool},
    value: {R.blob.val(kind,n,start,stack,D.Buf(len,a)) == out : Path.Phase}) ->
    {R.blob.room(kind,n,start,stack,Bytes.length(D.Buf(len,a))) == out : Path.Phase}:
  %Equal.sym(Bool,Bytes.fits(len,start,U32.add(n,2)),True{},ready) :
    {R.blob.fit(_,kind,n,start,stack,D.Buf(len,a)) == out : Path.Phase}
  %Equal.sym(Bytes.Bytes & Bool,R.crlf.at(D.Buf(len,a),U32.add(start,n)),(D.Buf(len,a),True{}),end) :
    {R.blob.crlf(kind,n,start,stack,_) == out : Path.Phase}
  value

def header(+kind: U32,+n: U32,+start: U32,+len: U32,+a: Tree.Tree<U32>,-stack: List<&1,R.Frame>,-out: Path.Phase,
    +valid: {U32.is_lt(n,2147483648) == True{} : Bool},
    parsed: {R.blob.room(kind,n,start,stack,Bytes.length(D.Buf(len,a))) == out : Path.Phase}) ->
    {R.blob.st(kind,start,stack,(D.Buf(len,a),R.Num{False{},0,n,True{}})) == out : Path.Phase}:
  +q = R.len.of(R.Num{False{},0,n,True{}})
  %Equal.sym(U32,q,n,Num.unsigned_length(n,valid)) : {R.blob.nil(U32.is_eq(_,4294967295),kind,_,start,stack,D.Buf(len,a)) == out : Path.Phase}
  %Equal.sym(Bool,U32.is_eq(n,4294967295),False{},not_sentinel(n,4294967295,valid,{==})) : {R.blob.nil(_,kind,n,start,stack,D.Buf(len,a)) == out : Path.Phase}
  %Equal.sym(Bool,U32.is_eq(n,4294967294),False{},not_sentinel(n,4294967294,valid,{==})) : {R.blob.bad(_,kind,n,start,stack,D.Buf(len,a)) == out : Path.Phase}
  parsed

def plain(error: Bool,+start: U32,+n: U32,-buf: Bytes.Bytes,-data: Bytes.Bytes,-stack: List<&1,R.Frame>,
    same: {Bytes.slice(buf,start,n) == (buf,data) : Bytes.Bytes & Bytes.Bytes}) ->
    {R.blob.val(Bool.pick(U32,error,1,0),n,start,stack,buf) == (buf,R.SDone{R.blob.mk(Bool.pick(U32,error,1,0),data),U32.add(U32.add(start,n),2),stack}) : Path.Phase}:
  match error:
    case False{}: %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(buf,start,n),(buf,data),same) :
      {R.blob.done(0,U32.add(U32.add(start,n),2),stack,_) == (buf,R.SDone{R.Bulk{data},U32.add(U32.add(start,n),2),stack}) : Path.Phase}; {==}
    case True{}: %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(buf,start,n),(buf,data),same) :
      {R.blob.done(1,U32.add(U32.add(start,n),2),stack,_) == (buf,R.SDone{R.BulkError{data},U32.add(U32.add(start,n),2),stack}) : Path.Phase}; {==}

type PayloadWindow<-prefix: String,-payload: String,-len: U32,-a: Tree.Tree<U32>,-n: U32> is Data:
  PayloadWindow{room: {Bytes.fits(len,C.pos(prefix),U32.add(n,2)) == True{} : Bool},
    end: {R.crlf.at(D.Buf(len,a),U32.add(C.pos(prefix),n)) == (D.Buf(len,a),True{}) : Bytes.Bytes & Bool},
    cursor: {U32.add(U32.add(C.pos(prefix),n),2) == C.pos((prefix ++ payload) ++ "\r\n") : U32}}

def payload_window(+prefix: String,+payload: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,+n: U32,+limit: Nat,
    env0: C.Buffer<len,a,limit>,+size: {U32.to_nat(n) == String.length(payload) : Nat},
    +split: {prefix ++ (payload ++ ("\r\n" ++ tail)) == B.Text(len,a) : String}) -> PayloadWindow<prefix,payload,len,a,n>:
  C.Buffer{+valid,+cap,+needle} = env0
  +env : C.Buffer<len,a,limit> = C.Buffer{valid,cap,needle}
  +p = prefix ++ payload
  +line = p ++ "\r\n"
  +rest = "\r\n" ++ tail
  +x = C.pos(prefix)
  +y = C.pos(p)
  +wire = B.Text(len,a)
  +after = C.trailing(prefix,payload,rest,len,a,split)
  +done = C.trailing(p,"\r\n",tail,len,a,after)
  +at = C.offset(prefix,payload ++ rest,len,a,limit,env,split)
  +end = C.offset(p,rest,len,a,limit,env,after)
  +room = C.within(line,tail,len,a,limit,env,done)
  +want = Nat.add(U32.to_nat(n),2n)
  +sum : {Nat.add(U32.to_nat(x),want) == String.length(line) : Nat} = (
    %at : {Nat.add(_,Nat.add(U32.to_nat(n),2n)) == String.length(line) : Nat}
    %Equal.sym(Nat,U32.to_nat(n),String.length(payload),size) : {Nat.add(String.length(prefix),Nat.add(_,2n)) == String.length(line) : Nat}
    Equal.trans(Nat,Nat.add(String.length(prefix),Nat.add(String.length(payload),2n)),Nat.add(Nat.add(String.length(prefix),String.length(payload)),2n),String.length(line),
      Equal.sym(Nat,Nat.add(Nat.add(String.length(prefix),String.length(payload)),2n),Nat.add(String.length(prefix),Nat.add(String.length(payload),2n)),
        N.add_assoc(String.length(prefix),String.length(payload),2n)),
      (%P.length_append(prefix,payload) : {Nat.add(_,2n) == String.length(line) : Nat}
        Equal.sym(Nat,String.length(line),Nat.add(String.length(p),2n),P.length_append(p,"\r\n")))))
  +fit : N.le(Nat.add(U32.to_nat(x),want),U32.to_nat(len)) =
    (%Equal.sym(Nat,Nat.add(U32.to_nat(x),want),String.length(line),sum) : N.le(_,U32.to_nat(len)); room)
  +change = Bounds.add_bounded(n,2,len,N.le_trans(want,Nat.add(U32.to_nat(x),want),U32.to_nat(len),N.le_add_left(want,U32.to_nat(x)),fit))
  +later = C.append_position(prefix,payload,rest,len,a,n,limit,env,split,size)
  +lf : {R.crlf.at(D.Buf(len,a),y) == (D.Buf(len,a),True{}) : Bytes.Bytes & Bool} =
    crlf(len,a,y,Read.reads("\r\n",tail,p,len,a,y,limit,cap,valid,after,end))
  PayloadWindow{fits(len,x,U32.add(n,2),(%Equal.sym(Nat,U32.to_nat(U32.add(n,2)),want,change) : N.le(Nat.add(U32.to_nat(x),_),U32.to_nat(len)); fit)),
    (%Equal.sym(U32,U32.add(x,n),y,later) : {R.crlf.at(D.Buf(len,a),_) == (D.Buf(len,a),True{}) : Bytes.Bytes & Bool}; lf),
    (%Equal.sym(U32,U32.add(x,n),y,later) : {U32.add(_,2) == C.pos(line) : U32}
      C.append_position(p,"\r\n",tail,len,a,2,limit,env,after,{==}))}
