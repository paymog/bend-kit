import Base
import ./pure.bend as R
import ./encode-domain.bend as M
import ./encode-view.bend as V
import ./encode-count-proof.bend as Count
import ./encode-admission-proof.bend as Enc
import ./roundtrip-wire.bend as W
import ./roundtrip-admission.bend as Admit
import ./roundtrip-clean-proof.bend as Clean
import ./decode-wire-line-proof.bend as Line
import ./decode-wire-leaf-proof.bend as Leaf
import ../bits/huff-reverse-proof.bend as Bit
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as BoolProof

def before(a: Bool,+b: Bool,p: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: p

def after(a: Bool,+b: Bool,p: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: p
    case False{}: Empty.absurd({b == True{} : Bool},BoolProof.false_ne_true()(p))

def word_eq(+a: U32,+b: U32,p: {U32.is_eq(a,b) == True{} : Bool}) -> {a == b : U32}:
  L.u32_to_nat_inj(a,b,N.eq_of_is_eq(U32.to_nat(a),U32.to_nat(b),(%L.u32_is_eq_nat(a,b) : {_ == True{} : Bool}; p)))

def neg_flag(x: Bool,p: {Bool.not(x) == True{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},BoolProof.false_ne_true()(p))

def even(+w: U32,p: {M.count_ok(1,w) == True{} : Bool}) -> {U32.and(w,1) == 0 : U32}:
  %Equal.sym(U32,U32.and(w,1),Bit.word_bit(Bit.low_bit(w)),Bit.extract(w)) : {_ == 0 : U32}
  %Equal.sym(Bool,Bit.low_bit(w),False{},neg_flag(Bit.low_bit(w),p)) : {Bit.word_bit(_) == 0 : U32}
  {==}

def odd(+w: U32,p: {M.count_ok(3,w) == True{} : Bool}) -> {U32.and(w,1) == 1 : U32}:
  word_eq(U32.and(w,1),1,p)

def Scanned(+xs: List<&2,V.V>,+initial: Bool) -> Type:
  Admit.Framed(xs) & {initial == True{} : Bool}

def line(+b: V.Buf,+t: List<&2,V.V>,+ok: Bool,+limit: Nat,+cap: Line.Capacity<limit>,width: N.lt(1n,limit),valid: W.Payload(b,limit),
    r: Scanned(t,Bool.and(ok,M.no_eol(V.pack(b))))) -> (Line.NoCR(W.content(b)) & Admit.Framed(t)) & {ok == True{} : Bool}:
  V.Buf{+n,+a} = b
  (framed,end0) = r
  +end : {Bool.and(ok,M.no_eol(V.pack(b))) == True{} : Bool} = end0
  +good = after(ok,M.no_eol(V.pack(b)),end)
  ((Clean.field(n,a,limit,valid,cap,width,good),framed),before(ok,M.no_eol(V.pack(b)),end))

def verbatim(+b: V.Buf,+t: List<&2,V.V>,+ok: Bool,r: Scanned(t,Bool.and(ok,U32.is_eq(W.size(b),3)))) ->
    ({W.size(b) == 3 : U32} & Admit.Framed(t)) & {ok == True{} : Bool}:
  (framed,end0) = r
  +end : {Bool.and(ok,U32.is_eq(W.size(b),3)) == True{} : Bool} = end0
  ((word_eq(W.size(b),3,after(ok,U32.is_eq(W.size(b),3),end)),framed),before(ok,U32.is_eq(W.size(b),3),end))

def harmless(+t: List<&2,V.V>,+ok: Bool,r: Scanned(t,Bool.and(ok,True{}))) -> Scanned(t,ok):
  (framed,end) = r
  (framed,before(ok,True{},end))

def child(+items: List<&2,V.V>) -> M.Flags:
  M.scan(V.unpack(items),(True{},0))

def aggregate_state(+k: U32,+ok: Bool,+n: U32,+flags: M.Flags) ->
    {M.aggregate(k,(ok,n),flags) == (Bool.and(ok,Bool.and(M.valid(flags),M.count_ok(k,Count.counter(flags)))),U32.add(n,1)) : M.Flags}:
  (u,m) = flags
  {==}

def flags(+k: U32,+ok: Bool,+n: U32,+items: List<&2,V.V>) ->
    {M.aggregate(k,(ok,n),child(items)) == (Bool.and(ok,Bool.and(M.valid(child(items)),M.count_ok(k,W.count(items)))),U32.add(n,1)) : M.Flags}:
  %Count.count_scan(items,(True{},0)) :
    {M.aggregate(k,(ok,n),child(items)) == (Bool.and(ok,Bool.and(M.valid(child(items)),M.count_ok(k,_))),U32.add(n,1)) : M.Flags}
  aggregate_state(k,ok,n,child(items))

def get_framed(+items: List<&2,V.V>,r: Scanned(items,True{})) -> Admit.Framed(items):
  (h,e) = r
  h

def finish_agg(+kind: U32,+items: List<&2,V.V>,+t: List<&2,V.V>,+ok: Bool,
    found: Scanned(t,Bool.and(ok,Bool.and(M.valid(child(items)),M.count_ok(kind,W.count(items))))),
    sub: {M.valid(child(items)) == True{} : Bool} -> Admit.Framed(items)) ->
    (Admit.Framed(items) & Admit.Framed(t)) & {ok == True{} : Bool}:
  (tail,yes0) = found
  +body = M.valid(child(items))
  +gate = M.count_ok(kind,W.count(items))
  +g = Bool.and(body,gate)
  +yes : {Bool.and(ok,g) == True{} : Bool} = yes0
  ((sub(before(body,gate,after(ok,g,yes))),tail),before(ok,g,yes))

def finish_map(+items: List<&2,V.V>,+t: List<&2,V.V>,+ok: Bool,
    found: Scanned(t,Bool.and(ok,Bool.and(M.valid(child(items)),M.count_ok(1,W.count(items))))),
    sub: {M.valid(child(items)) == True{} : Bool} -> Admit.Framed(items)) ->
    ({U32.and(W.count(items),1) == 0 : U32} & Admit.Framed(items) & Admit.Framed(t)) & {ok == True{} : Bool}:
  (tail,yes0) = found
  +body = M.valid(child(items))
  +gate = M.count_ok(1,W.count(items))
  +g = Bool.and(body,gate)
  +yes : {Bool.and(ok,g) == True{} : Bool} = yes0
  +admitted = after(ok,g,yes)
  ((even(W.count(items),after(body,gate,admitted)),sub(before(body,gate,admitted)),tail),before(ok,g,yes))

def finish_attr(+items: List<&2,V.V>,+t: List<&2,V.V>,+ok: Bool,
    found: Scanned(t,Bool.and(ok,Bool.and(M.valid(child(items)),M.count_ok(3,W.count(items))))),
    sub: {M.valid(child(items)) == True{} : Bool} -> Admit.Framed(items)) ->
    ({U32.and(W.count(items),1) == 1 : U32} & Admit.Framed(items) & Admit.Framed(t)) & {ok == True{} : Bool}:
  (tail,yes0) = found
  +body = M.valid(child(items))
  +gate = M.count_ok(3,W.count(items))
  +g = Bool.and(body,gate)
  +yes : {Bool.and(ok,g) == True{} : Bool} = yes0
  +admitted = after(ok,g,yes)
  ((odd(W.count(items),after(body,gate,admitted)),sub(before(body,gate,admitted)),tail),before(ok,g,yes))

def scan(+xs: List<&2,V.V>,+ok: Bool,+n: U32,+limit: Nat,+cap: Line.Capacity<limit>,+width: N.lt(1n,limit),
    domain: W.Domain(xs,limit),good: {M.valid(M.scan(V.unpack(xs),(ok,n))) == True{} : Bool}) -> Scanned(xs,ok):
  match xs:
    case Nil{}: (Unit{},good)
    case Con{V.Simple{+buf},+t}:
      (valid,rest) = domain
      line(buf,t,ok,limit,cap,width,valid,scan(t,Bool.and(ok,M.no_eol(V.pack(buf))),U32.add(n,1),limit,cap,width,rest,good))
    case Con{V.Error{+buf},+t}:
      (valid,rest) = domain
      line(buf,t,ok,limit,cap,width,valid,scan(t,Bool.and(ok,M.no_eol(V.pack(buf))),U32.add(n,1),limit,cap,width,rest,good))
    case Con{V.Double{+buf},+t}:
      (valid,rest) = domain
      line(buf,t,ok,limit,cap,width,valid,scan(t,Bool.and(ok,M.no_eol(V.pack(buf))),U32.add(n,1),limit,cap,width,rest,good))
    case Con{V.BigNum{+buf},+t}:
      (valid,rest) = domain
      line(buf,t,ok,limit,cap,width,valid,scan(t,Bool.and(ok,M.no_eol(V.pack(buf))),U32.add(n,1),limit,cap,width,rest,good))
    case Con{V.Verbatim{V.Buf{+fn,+fa},b},+t}:
      (vf,vb,sz,rest) = domain
      verbatim(V.Buf{fn,fa},t,ok,scan(t,Bool.and(ok,U32.is_eq(fn,3)),U32.add(n,1),limit,cap,width,rest,good))
    case Con{V.Int{hi,lo},+t}:
      rest = domain
      harmless(t,ok,scan(t,Bool.and(ok,True{}),U32.add(n,1),limit,cap,width,rest,good))
    case Con{V.Null{},+t}:
      rest = domain
      harmless(t,ok,scan(t,Bool.and(ok,True{}),U32.add(n,1),limit,cap,width,rest,good))
    case Con{V.Boolean{b},+t}:
      rest = domain
      harmless(t,ok,scan(t,Bool.and(ok,True{}),U32.add(n,1),limit,cap,width,rest,good))
    case Con{V.Bulk{b},+t}:
      (valid,sz,rest) = domain
      harmless(t,ok,scan(t,Bool.and(ok,True{}),U32.add(n,1),limit,cap,width,rest,good))
    case Con{V.BulkError{b},+t}:
      (valid,sz,rest) = domain
      harmless(t,ok,scan(t,Bool.and(ok,True{}),U32.add(n,1),limit,cap,width,rest,good))
    case Con{V.Arr{+items},+t}:
      (sz,sub,rest) = domain
      +g = Bool.and(ok,Bool.and(M.valid(child(items)),M.count_ok(0,W.count(items))))
      tail : {M.valid(M.scan(V.unpack(t),(g,U32.add(n,1)))) == True{} : Bool} = (
        %flags(0,ok,n,items) : {M.valid(M.scan(V.unpack(t),_)) == True{} : Bool}
        good)
      finish_agg(0,items,t,ok,scan(t,g,U32.add(n,1),limit,cap,width,rest,tail),
        yes => get_framed(items,scan(items,True{},0,limit,cap,width,sub,yes)))
    case Con{V.Dict{+items},+t}:
      (sz,sub,rest) = domain
      +g = Bool.and(ok,Bool.and(M.valid(child(items)),M.count_ok(1,W.count(items))))
      tail : {M.valid(M.scan(V.unpack(t),(g,U32.add(n,1)))) == True{} : Bool} = (
        %flags(1,ok,n,items) : {M.valid(M.scan(V.unpack(t),_)) == True{} : Bool}
        good)
      finish_map(items,t,ok,scan(t,g,U32.add(n,1),limit,cap,width,rest,tail),
        yes => get_framed(items,scan(items,True{},0,limit,cap,width,sub,yes)))
    case Con{V.Set{+items},+t}:
      (sz,sub,rest) = domain
      +g = Bool.and(ok,Bool.and(M.valid(child(items)),M.count_ok(2,W.count(items))))
      tail : {M.valid(M.scan(V.unpack(t),(g,U32.add(n,1)))) == True{} : Bool} = (
        %flags(2,ok,n,items) : {M.valid(M.scan(V.unpack(t),_)) == True{} : Bool}
        good)
      finish_agg(2,items,t,ok,scan(t,g,U32.add(n,1),limit,cap,width,rest,tail),
        yes => get_framed(items,scan(items,True{},0,limit,cap,width,sub,yes)))
    case Con{V.Attr{+items},+t}:
      (sz,sub,rest) = domain
      +g = Bool.and(ok,Bool.and(M.valid(child(items)),M.count_ok(3,W.count(items))))
      tail : {M.valid(M.scan(V.unpack(t),(g,U32.add(n,1)))) == True{} : Bool} = (
        %flags(3,ok,n,items) : {M.valid(M.scan(V.unpack(t),_)) == True{} : Bool}
        good)
      finish_attr(items,t,ok,scan(t,g,U32.add(n,1),limit,cap,width,rest,tail),
        yes => get_framed(items,scan(items,True{},0,limit,cap,width,sub,yes)))
    case Con{V.Push{+items},+t}:
      (sz,sub,rest) = domain
      +g = Bool.and(ok,Bool.and(M.valid(child(items)),M.count_ok(4,W.count(items))))
      tail : {M.valid(M.scan(V.unpack(t),(g,U32.add(n,1)))) == True{} : Bool} = (
        %flags(4,ok,n,items) : {M.valid(M.scan(V.unpack(t),_)) == True{} : Bool}
        good)
      finish_agg(4,items,t,ok,scan(t,g,U32.add(n,1),limit,cap,width,rest,tail),
        yes => get_framed(items,scan(items,True{},0,limit,cap,width,sub,yes)))

def accepted(+xs: List<&2,V.V>,-b: Bytes.Bytes,+limit: Nat,+cap: Line.Capacity<limit>,width: N.lt(1n,limit),domain: W.Domain(xs,limit),
    success: {R.encode.done(R.enc(V.unpack(xs),R.fresh())) == Some{b} : Maybe<&1,Bytes.Bytes>}) -> Admit.Framed(xs):
  +good : {M.valid(M.scan(V.unpack(xs),(True{},0))) == True{} : Bool} = (
    %Enc.exact_view(xs) : {_ == True{} : Bool}
    %Equal.sym(Maybe<&1,Bytes.Bytes>,R.encode.done(R.enc(V.unpack(xs),R.fresh())),Some{b},success) : {M.present(_) == True{} : Bool}
    {==})
  get_framed(xs,scan(xs,True{},0,limit,cap,width,domain,good))
