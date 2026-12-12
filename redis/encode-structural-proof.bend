import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./trace-buffer-proof.bend as B
import ./encode-view.bend as V
import ./roundtrip-wire.bend as W
import ./roundtrip-packed-proof.bend as P
import ./encode-wire-proof.bend as E
import ./encode-count-proof.bend as C
import ./render-octets-proof.bend as O
import ../bytes/append-proof.bend as Text
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def head_octets(+tag: String,+digits: String,one: O.Octets(tag),dec: O.Octets(digits)) -> O.Octets(tag ++ digits ++ "\r\n"):
  O.append(tag,digits ++ "\r\n",one,O.append(digits,"\r\n",dec,{==}))

def bool_octets(b: Bool) -> O.Octets("#" ++ R.boolean(b)):
  match b:
    case True{}: {==}
    case False{}: {==}

def agg_prefix(+prefix: String,+head: String,+body: String,+tail: String) ->
    {((prefix ++ head) ++ body) ++ tail == prefix ++ (head ++ (body ++ tail)) : String}:
  %Text.append_assoc(prefix,head,body ++ tail) : {((prefix ++ head) ++ body) ++ tail == _ : String}
  Text.append_assoc(prefix ++ head,body,tail)

def agg_room(+prefix: String,+head: String,+body: String,+tail: String,+limit: Nat,
    room: P.Room(prefix ++ (head ++ (body ++ tail)),limit)) -> P.Room(((prefix ++ head) ++ body) ++ tail,limit):
  %Equal.sym(String,((prefix ++ head) ++ body) ++ tail,prefix ++ (head ++ (body ++ tail)),agg_prefix(prefix,head,body,tail)) : P.Room(_,limit)
  room

def before(-st: R.E,-at: R.E,+prefix: String,+limit: Nat,e: {at == st : R.E},past: E.Written(st,prefix,limit)) -> E.Written(at,prefix,limit):
  %Equal.sym(R.E,at,st,e) : E.Written(_,prefix,limit)
  past

type Bounds<-lim: Nat> is Data:
  Bounds{cap: N.le(lim,L.pow2(32n)),empty: N.lt(3n,lim)}

def max_of(+lim: Nat,b: Bounds<lim>) -> N.le(lim,L.pow2(32n)):
  Bounds{cap,empty} = b
  cap

def empty_of(+lim: Nat,b: Bounds<lim>) -> N.lt(3n,lim):
  Bounds{cap,empty} = b
  empty

def run(+xs: List<&2,V.V>,+prefix: String,+limit: Nat,+bounds: Bounds<limit>,-st: R.E,
    sv: V.StateView(st),domain: W.Domain(xs,limit),room: P.Room(prefix ++ W.wire(xs),limit),past: E.Written(st,prefix,limit)) ->
    E.Written(R.enc(V.unpack(xs),st),prefix ++ W.wire(xs),limit):
  match xs sv:
    case Nil{} _:
      %Equal.sym(String,prefix ++ "",prefix,Text.append_nil(prefix)) : E.Written(st,_,limit)
      past
    case Con{V.Simple{V.Buf{+n,+a}},+t} Tuple{+s,e0}:
      (v,d) = domain
      +e : {V.state(s) == st : R.E} = e0
      +head : String = "+"
      +body = B.Text(n,a)
      +text = E.after_put(prefix,head,body)
      +rest = W.wire(t)
      +cap = E.put_room(prefix,head,body,rest,limit,room)
      -at = V.state(s)
      -next = R.line(at,head,R.clean(D.Buf(n,a)))
      %e : E.Written(R.enc(V.unpack(xs),_),prefix ++ W.wire(xs),limit)
      %E.put_prefix(prefix,head,body,rest) : E.Written(R.enc(V.unpack(t),next),_,limit)
      run(t,text,limit,bounds,next,V.state_view(R.line(V.state(s),head,R.clean(D.Buf(n,a)))),d,cap,
        E.line(V.state(s),n,a,prefix,"+",limit,max_of(limit,bounds),P.left_room(text,rest,limit,cap),{==},
          before(st,at,prefix,limit,e,past),v))
    case Con{V.Error{V.Buf{+n,+a}},+t} Tuple{+s,e0}:
      (v,d) = domain
      +e : {V.state(s) == st : R.E} = e0
      +head : String = "-"
      +body = B.Text(n,a)
      +text = E.after_put(prefix,head,body)
      +rest = W.wire(t)
      +cap = E.put_room(prefix,head,body,rest,limit,room)
      -at = V.state(s)
      -next = R.line(at,head,R.clean(D.Buf(n,a)))
      %e : E.Written(R.enc(V.unpack(xs),_),prefix ++ W.wire(xs),limit)
      %E.put_prefix(prefix,head,body,rest) : E.Written(R.enc(V.unpack(t),next),_,limit)
      run(t,text,limit,bounds,next,V.state_view(R.line(V.state(s),head,R.clean(D.Buf(n,a)))),d,cap,
        E.line(V.state(s),n,a,prefix,"-",limit,max_of(limit,bounds),P.left_room(text,rest,limit,cap),{==},
          before(st,at,prefix,limit,e,past),v))
    case Con{V.Double{V.Buf{+n,+a}},+t} Tuple{+s,e0}:
      (v,d) = domain
      +e : {V.state(s) == st : R.E} = e0
      +head : String = ","
      +body = B.Text(n,a)
      +text = E.after_put(prefix,head,body)
      +rest = W.wire(t)
      +cap = E.put_room(prefix,head,body,rest,limit,room)
      -at = V.state(s)
      -next = R.line(at,head,R.clean(D.Buf(n,a)))
      %e : E.Written(R.enc(V.unpack(xs),_),prefix ++ W.wire(xs),limit)
      %E.put_prefix(prefix,head,body,rest) : E.Written(R.enc(V.unpack(t),next),_,limit)
      run(t,text,limit,bounds,next,V.state_view(R.line(V.state(s),head,R.clean(D.Buf(n,a)))),d,cap,
        E.line(V.state(s),n,a,prefix,",",limit,max_of(limit,bounds),P.left_room(text,rest,limit,cap),{==},
          before(st,at,prefix,limit,e,past),v))
    case Con{V.BigNum{V.Buf{+n,+a}},+t} Tuple{+s,e0}:
      (v,d) = domain
      +e : {V.state(s) == st : R.E} = e0
      +head : String = "("
      +body = B.Text(n,a)
      +text = E.after_put(prefix,head,body)
      +rest = W.wire(t)
      +cap = E.put_room(prefix,head,body,rest,limit,room)
      -at = V.state(s)
      -next = R.line(at,head,R.clean(D.Buf(n,a)))
      %e : E.Written(R.enc(V.unpack(xs),_),prefix ++ W.wire(xs),limit)
      %E.put_prefix(prefix,head,body,rest) : E.Written(R.enc(V.unpack(t),next),_,limit)
      run(t,text,limit,bounds,next,V.state_view(R.line(V.state(s),head,R.clean(D.Buf(n,a)))),d,cap,
        E.line(V.state(s),n,a,prefix,"(",limit,max_of(limit,bounds),P.left_room(text,rest,limit,cap),{==},
          before(st,at,prefix,limit,e,past),v))
    case Con{V.Bulk{V.Buf{+n,+a}},+t} Tuple{+s,e0}:
      (v,(header,d)) = domain
      +e : {V.state(s) == st : R.E} = e0
      +head = "$" ++ U32.show(n) ++ "\r\n"
      +body = B.Text(n,a)
      +text = E.after_put(prefix,head,body)
      +rest = W.wire(t)
      +cap = E.put_room(prefix,head,body,rest,limit,room)
      -at = V.state(s)
      -next = R.blob(at,"$",D.Buf(n,a))
      %e : E.Written(R.enc(V.unpack(xs),_),prefix ++ W.wire(xs),limit)
      %E.put_prefix(prefix,head,body,rest) : E.Written(R.enc(V.unpack(t),next),_,limit)
      run(t,text,limit,bounds,next,V.state_view(R.blob(V.state(s),"$",D.Buf(n,a))),d,cap,
        E.blob(V.state(s),n,a,prefix,"$",limit,max_of(limit,bounds),P.left_room(text,rest,limit,cap),head_octets("$",U32.show(n),{==},O.u32(n)),
          before(st,at,prefix,limit,e,past),v))
    case Con{V.BulkError{V.Buf{+n,+a}},+t} Tuple{+s,e0}:
      (v,(header,d)) = domain
      +e : {V.state(s) == st : R.E} = e0
      +head = "!" ++ U32.show(n) ++ "\r\n"
      +body = B.Text(n,a)
      +text = E.after_put(prefix,head,body)
      +rest = W.wire(t)
      +cap = E.put_room(prefix,head,body,rest,limit,room)
      -at = V.state(s)
      -next = R.blob(at,"!",D.Buf(n,a))
      %e : E.Written(R.enc(V.unpack(xs),_),prefix ++ W.wire(xs),limit)
      %E.put_prefix(prefix,head,body,rest) : E.Written(R.enc(V.unpack(t),next),_,limit)
      run(t,text,limit,bounds,next,V.state_view(R.blob(V.state(s),"!",D.Buf(n,a))),d,cap,
        E.blob(V.state(s),n,a,prefix,"!",limit,max_of(limit,bounds),P.left_room(text,rest,limit,cap),head_octets("!",U32.show(n),{==},O.u32(n)),
          before(st,at,prefix,limit,e,past),v))
    case Con{V.Null{},+t} Tuple{+s,e0}:
      d = domain
      +e : {V.state(s) == st : R.E} = e0
      +head : String = "_"
      +text = E.after_put(prefix,head,"")
      +rest = W.wire(t)
      +cap = E.put_room(prefix,head,"",rest,limit,room)
      -at = V.state(s)
      -next = R.put(at,head,Bytes.new(0),True{})
      %e : E.Written(R.enc(V.unpack(xs),_),prefix ++ W.wire(xs),limit)
      %E.put_prefix(prefix,head,"",rest) : E.Written(R.enc(V.unpack(t),next),_,limit)
      run(t,text,limit,bounds,next,V.state_view(R.put(V.state(s),head,Bytes.new(0),True{})),d,cap,
        E.chunk(V.state(s),prefix,head,limit,max_of(limit,bounds),P.left_room(text,rest,limit,cap),{==},before(st,at,prefix,limit,e,past)))
    case Con{V.Boolean{+b},+t} Tuple{+s,e0}:
      d = domain
      +e : {V.state(s) == st : R.E} = e0
      +head = "#" ++ R.boolean(b)
      +text = E.after_put(prefix,head,"")
      +rest = W.wire(t)
      +cap = E.put_room(prefix,head,"",rest,limit,room)
      -at = V.state(s)
      -next = R.put(at,head,Bytes.new(0),True{})
      %e : E.Written(R.enc(V.unpack(xs),_),prefix ++ W.wire(xs),limit)
      %E.put_prefix(prefix,head,"",rest) : E.Written(R.enc(V.unpack(t),next),_,limit)
      run(t,text,limit,bounds,next,V.state_view(R.put(V.state(s),head,Bytes.new(0),True{})),d,cap,
        E.chunk(V.state(s),prefix,head,limit,max_of(limit,bounds),P.left_room(text,rest,limit,cap),bool_octets(b),before(st,at,prefix,limit,e,past)))
    case Con{V.Int{+hi,+lo},+t} Tuple{+s,e0}:
      d = domain
      +e : {V.state(s) == st : R.E} = e0
      +head = ":" ++ R.i64.show(hi,lo)
      +text = E.after_put(prefix,head,"")
      +rest = W.wire(t)
      +cap = E.put_room(prefix,head,"",rest,limit,room)
      -at = V.state(s)
      -next = R.put(at,head,Bytes.new(0),True{})
      %e : E.Written(R.enc(V.unpack(xs),_),prefix ++ W.wire(xs),limit)
      %E.put_prefix(prefix,head,"",rest) : E.Written(R.enc(V.unpack(t),next),_,limit)
      run(t,text,limit,bounds,next,V.state_view(R.put(V.state(s),head,Bytes.new(0),True{})),d,cap,
        E.chunk(V.state(s),prefix,head,limit,max_of(limit,bounds),P.left_room(text,rest,limit,cap),O.append(":",R.i64.show(hi,lo),{==},O.signed(hi,lo)),before(st,at,prefix,limit,e,past)))
    case Con{V.Verbatim{V.Buf{+fn,+fa},V.Buf{+n,+a}},+t} Tuple{+s,e0}:
      (vf,(vt,(header,d))) = domain
      +e : {V.state(s) == st : R.E} = e0
      +m = U32.add(n,4)
      +head = "=" ++ U32.show(m) ++ "\r\n"
      +body = (B.Text(fn,fa) ++ ":") ++ B.Text(n,a)
      +text = E.after_put(prefix,head,body)
      +rest = W.wire(t)
      +cap = E.put_room(prefix,head,body,rest,limit,room)
      -at = V.state(s)
      -next = R.verbatim(at,D.Buf(fn,fa),D.Buf(n,a))
      %e : E.Written(R.enc(V.unpack(xs),_),prefix ++ W.wire(xs),limit)
      %E.put_prefix(prefix,head,body,rest) : E.Written(R.enc(V.unpack(t),next),_,limit)
      run(t,text,limit,bounds,next,V.state_view(R.verbatim(V.state(s),D.Buf(fn,fa),D.Buf(n,a))),d,cap,
        E.verbatim(V.state(s),fn,fa,n,a,prefix,limit,max_of(limit,bounds),P.left_room(text,rest,limit,cap),head_octets("=",U32.show(m),{==},O.u32(m)),
          before(st,at,prefix,limit,e,past),vf,vt))
    case Con{V.Arr{+items},+t} Tuple{+s,e0}:
      (header,(di,dt)) = domain
      +e : {V.state(s) == st : R.E} = e0
      +n = W.count(items)
      +head = E.agg_head(0,n)
      +body = W.wire(items)
      +text = (prefix ++ head) ++ body
      +rest = W.wire(t)
      +cap = agg_room(prefix,head,body,rest,limit,room)
      +whole = P.left_room(text,rest,limit,cap)
      -at = V.state(s)
      -sub = R.enc(V.unpack(items),R.fresh())
      -next = R.agg(at,0,sub)
      %e : E.Written(R.enc(V.unpack(xs),_),prefix ++ W.wire(xs),limit)
      %agg_prefix(prefix,head,body,rest) : E.Written(R.enc(V.unpack(t),next),_,limit)
      run(t,text,limit,bounds,next,V.state_view(R.agg(V.state(s),0,R.enc(V.unpack(items),R.fresh()))),dt,cap,
        E.agg(V.state(s),R.enc(V.unpack(items),R.fresh()),0,n,prefix,body,limit,max_of(limit,bounds),C.count(items),whole,
          head_octets(R.kind.tag(0),U32.show(R.agg.count(0,n)),{==},O.u32(R.agg.count(0,n))),
          before(st,at,prefix,limit,e,past),run(items,"",limit,bounds,R.fresh(),V.state_view(R.fresh()),di,
            P.right_room(prefix ++ head,body,limit,whole),E.fresh(limit,empty_of(limit,bounds)))))
    case Con{V.Dict{+items},+t} Tuple{+s,e0}:
      (header,(di,dt)) = domain
      +e : {V.state(s) == st : R.E} = e0
      +n = W.count(items)
      +head = E.agg_head(1,n)
      +body = W.wire(items)
      +text = (prefix ++ head) ++ body
      +rest = W.wire(t)
      +cap = agg_room(prefix,head,body,rest,limit,room)
      +whole = P.left_room(text,rest,limit,cap)
      -at = V.state(s)
      -sub = R.enc(V.unpack(items),R.fresh())
      -next = R.agg(at,1,sub)
      %e : E.Written(R.enc(V.unpack(xs),_),prefix ++ W.wire(xs),limit)
      %agg_prefix(prefix,head,body,rest) : E.Written(R.enc(V.unpack(t),next),_,limit)
      run(t,text,limit,bounds,next,V.state_view(R.agg(V.state(s),1,R.enc(V.unpack(items),R.fresh()))),dt,cap,
        E.agg(V.state(s),R.enc(V.unpack(items),R.fresh()),1,n,prefix,body,limit,max_of(limit,bounds),C.count(items),whole,
          head_octets(R.kind.tag(1),U32.show(R.agg.count(1,n)),{==},O.u32(R.agg.count(1,n))),
          before(st,at,prefix,limit,e,past),run(items,"",limit,bounds,R.fresh(),V.state_view(R.fresh()),di,
            P.right_room(prefix ++ head,body,limit,whole),E.fresh(limit,empty_of(limit,bounds)))))
    case Con{V.Set{+items},+t} Tuple{+s,e0}:
      (header,(di,dt)) = domain
      +e : {V.state(s) == st : R.E} = e0
      +n = W.count(items)
      +head = E.agg_head(2,n)
      +body = W.wire(items)
      +text = (prefix ++ head) ++ body
      +rest = W.wire(t)
      +cap = agg_room(prefix,head,body,rest,limit,room)
      +whole = P.left_room(text,rest,limit,cap)
      -at = V.state(s)
      -sub = R.enc(V.unpack(items),R.fresh())
      -next = R.agg(at,2,sub)
      %e : E.Written(R.enc(V.unpack(xs),_),prefix ++ W.wire(xs),limit)
      %agg_prefix(prefix,head,body,rest) : E.Written(R.enc(V.unpack(t),next),_,limit)
      run(t,text,limit,bounds,next,V.state_view(R.agg(V.state(s),2,R.enc(V.unpack(items),R.fresh()))),dt,cap,
        E.agg(V.state(s),R.enc(V.unpack(items),R.fresh()),2,n,prefix,body,limit,max_of(limit,bounds),C.count(items),whole,
          head_octets(R.kind.tag(2),U32.show(R.agg.count(2,n)),{==},O.u32(R.agg.count(2,n))),
          before(st,at,prefix,limit,e,past),run(items,"",limit,bounds,R.fresh(),V.state_view(R.fresh()),di,
            P.right_room(prefix ++ head,body,limit,whole),E.fresh(limit,empty_of(limit,bounds)))))
    case Con{V.Attr{+items},+t} Tuple{+s,e0}:
      (header,(di,dt)) = domain
      +e : {V.state(s) == st : R.E} = e0
      +n = W.count(items)
      +head = E.agg_head(3,n)
      +body = W.wire(items)
      +text = (prefix ++ head) ++ body
      +rest = W.wire(t)
      +cap = agg_room(prefix,head,body,rest,limit,room)
      +whole = P.left_room(text,rest,limit,cap)
      -at = V.state(s)
      -sub = R.enc(V.unpack(items),R.fresh())
      -next = R.agg(at,3,sub)
      %e : E.Written(R.enc(V.unpack(xs),_),prefix ++ W.wire(xs),limit)
      %agg_prefix(prefix,head,body,rest) : E.Written(R.enc(V.unpack(t),next),_,limit)
      run(t,text,limit,bounds,next,V.state_view(R.agg(V.state(s),3,R.enc(V.unpack(items),R.fresh()))),dt,cap,
        E.agg(V.state(s),R.enc(V.unpack(items),R.fresh()),3,n,prefix,body,limit,max_of(limit,bounds),C.count(items),whole,
          head_octets(R.kind.tag(3),U32.show(R.agg.count(3,n)),{==},O.u32(R.agg.count(3,n))),
          before(st,at,prefix,limit,e,past),run(items,"",limit,bounds,R.fresh(),V.state_view(R.fresh()),di,
            P.right_room(prefix ++ head,body,limit,whole),E.fresh(limit,empty_of(limit,bounds)))))
    case Con{V.Push{+items},+t} Tuple{+s,e0}:
      (header,(di,dt)) = domain
      +e : {V.state(s) == st : R.E} = e0
      +n = W.count(items)
      +head = E.agg_head(4,n)
      +body = W.wire(items)
      +text = (prefix ++ head) ++ body
      +rest = W.wire(t)
      +cap = agg_room(prefix,head,body,rest,limit,room)
      +whole = P.left_room(text,rest,limit,cap)
      -at = V.state(s)
      -sub = R.enc(V.unpack(items),R.fresh())
      -next = R.agg(at,4,sub)
      %e : E.Written(R.enc(V.unpack(xs),_),prefix ++ W.wire(xs),limit)
      %agg_prefix(prefix,head,body,rest) : E.Written(R.enc(V.unpack(t),next),_,limit)
      run(t,text,limit,bounds,next,V.state_view(R.agg(V.state(s),4,R.enc(V.unpack(items),R.fresh()))),dt,cap,
        E.agg(V.state(s),R.enc(V.unpack(items),R.fresh()),4,n,prefix,body,limit,max_of(limit,bounds),C.count(items),whole,
          head_octets(R.kind.tag(4),U32.show(R.agg.count(4,n)),{==},O.u32(R.agg.count(4,n))),
          before(st,at,prefix,limit,e,past),run(items,"",limit,bounds,R.fresh(),V.state_view(R.fresh()),di,
            P.right_room(prefix ++ head,body,limit,whole),E.fresh(limit,empty_of(limit,bounds)))))

def emit(+xs: List<&2,V.V>,-bytes: Bytes.Bytes,+limit: Nat,+bounds: Bounds<limit>,domain: W.Domain(xs,limit),
    room: W.Fits(xs,limit),eq: {R.encode.done(R.enc(V.unpack(xs),R.fresh())) == Some{bytes} : Maybe<&1,Bytes.Bytes>}) ->
    P.TextOf(bytes,W.wire(xs),limit):
  E.checked(R.enc(V.unpack(xs),R.fresh()),bytes,W.wire(xs),limit,
    run(xs,"",limit,bounds,R.fresh(),V.state_view(R.fresh()),domain,room,E.fresh(limit,empty_of(limit,bounds))),eq)

def encoded(-v: R.Val,+xs: List<&2,V.V>,-bytes: Bytes.Bytes,+limit: Nat,bounds: Bounds<limit>,domain: W.Domain(xs,limit),
    room: W.Fits(xs,limit),view: {V.unpack(xs) == Con{v,Nil{}} : V.Values},accepted: {R.encode(v) == Some{bytes} : Maybe<&1,Bytes.Bytes>}) ->
    P.TextOf(bytes,W.wire(xs),limit):
  emit(xs,bytes,limit,bounds,domain,room,
    (%Equal.sym(V.Values,V.unpack(xs),Con{v,Nil{}},view) :
      {R.encode.done(R.enc(_,R.fresh())) == Some{bytes} : Maybe<&1,Bytes.Bytes>}; accepted))
