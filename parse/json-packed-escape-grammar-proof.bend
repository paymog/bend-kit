import Base
import ./json.bend as J
import ./json-valid.bend as Text
import ./json-string-grammar-proof.bend as Grammar
import ./json-string-spans-proof.bend as Spans
import ./json-unicode-unit-proof.bend as U
import ./json-packed-short-proof.bend as Short
import ./json-packed-unicode-proof.bend as Unicode
import ./json-packed-string-trace-proof.bend as Trace
import ./json-packed-string-proof.bend as Packed
import ./json-packed-raw-proof.bend as Raw
import ../encoding/utf8-spec.bend as Utf8
import bend-kit-json@0.7.3.3/json.bend as Ref
import ../json/scan-proof.bend as Scan
import ../json/hub/writer-proof.bend as Writer
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N

def run(g: Spans.Glyph,p: List<&2,U32>) -> Trace.Run:
  Spans.Glyph{c,w,v} = g
  Trace.Run{p,c,Text.codes(w),v}

def glyph(g: Grammar.ScalarPiece) -> Spans.Glyph:
  match g:
    case Grammar.Direct{c}: Raw.glyph(c)
    case _: Grammar.glyph(g)

type NotLow<-xs: List<&2,U32>> is Type:
  NoBytes{form: {xs == Nil{} : List<&2,U32>}}
  NoPrefix{head: U32,tail: List<&2,U32>,form: {xs == head <> tail : List<&2,U32>},
    miss: {Bool.and(U32.is_eq(head,92),U32.is_eq(Scan.first(tail),117)) == False{} : Bool}}
  OtherUnit{a: U32,b: U32,c: U32,d: U32,tail: List<&2,U32>,form: {xs == 92 <> 117 <> a <> b <> c <> d <> tail : List<&2,U32>},
    digits: U.digits(U.Quad{a,b,c,d}),not_low: {J.is_lo(U.value(U.Quad{a,b,c,d})) == False{} : Bool}}

def allowed(g: Grammar.ScalarPiece,+rest: List<&2,U32>) -> Type:
  match g:
    case Grammar.Direct{+c}: {U32.is_lt(c,128) == False{} : Bool} & Utf8.scalar(c)
    case Grammar.ShortForm{e}: {J.is_simple(e) == True{} : Bool}
    case Grammar.HexScalar{+q}: U.digits(q) & {J.is_hi(U.value(q)) == False{} : Bool} & {J.is_lo(U.value(q)) == False{} : Bool}
    case Grammar.LoneLow{+q}: U.digits(q) & {J.is_hi(U.value(q)) == False{} : Bool} & {J.is_lo(U.value(q)) == True{} : Bool}
    case Grammar.LoneHigh{+q}: U.digits(q) & {J.is_hi(U.value(q)) == True{} : Bool} & NotLow<rest>
    case Grammar.SurrogatePair{+q,+r}: U.digits(q) & U.digits(r) & {J.is_hi(U.value(q)) == True{} : Bool} & {J.is_lo(U.value(r)) == True{} : Bool}

def high(+q: U.Quad,+rest: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,
    cur: Scan.Cur(Raw.input(Grammar.glyph(Grammar.LoneHigh{q}),rest),t,n,i),good: allowed(Grammar.LoneHigh{q},rest)) ->
    Raw.hit(Grammar.glyph(Grammar.LoneHigh{q}),t,n,i,acc,key,stack):
  U.Quad{+a,+b,+c,+d} = q
  (digits,hi,next) = good
  match next:
    case NoBytes{form}:
      Unicode.high_before_eof(a,b,c,d,t,n,i,acc,key,stack,
        (%form : Scan.Cur(92 <> 117 <> a <> b <> c <> d <> _,t,n,i); cur),digits,hi)
    case NoPrefix{+e,+tail,form,miss}:
      Unicode.high_before_non_unicode(a,b,c,d,e,tail,t,n,i,acc,key,stack,
        (%form : Scan.Cur(92 <> 117 <> a <> b <> c <> d <> _,t,n,i); cur),digits,hi,miss)
    case OtherUnit{+e,+f,+g,+h,+tail,form,next_digits,not_low}:
      Unicode.look(a,b,c,d,e,f,g,h,tail,t,n,i,acc,key,stack,False{},
        (%form : Scan.Cur(92 <> 117 <> a <> b <> c <> d <> _,t,n,i); cur),
        digits,next_digits,hi,not_low)

def step(g: Grammar.ScalarPiece,+rest: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,
    cur: Scan.Cur(Raw.input(glyph(g),rest),t,n,i),good: allowed(g,rest)) -> Raw.stop(glyph(g)) & Raw.hit(glyph(g),t,n,i,acc,key,stack):
  match g:
    case Grammar.Direct{+c}:
      (not_ascii,scalar) = good
      Raw.step(c,rest,t,n,i,acc,key,stack,cur,not_ascii,scalar)
    case Grammar.ShortForm{+e}: ({==},Short.known(e,rest,t,n,i,acc,key,stack,cur,good))
    case Grammar.HexScalar{U.Quad{+a,+b,+c,+d}}:
      ((ha,hb,hc,hd),hi,lo) = good
      ({==},Unicode.plain(a,b,c,d,rest,t,n,i,acc,key,stack,cur,ha,hb,hc,hd,hi,lo))
    case Grammar.LoneLow{U.Quad{+a,+b,+c,+d}}:
      ((ha,hb,hc,hd),hi,lo) = good
      ({==},Unicode.low(a,b,c,d,rest,t,n,i,acc,key,stack,cur,ha,hb,hc,hd,hi,lo))
    case Grammar.LoneHigh{+q}: ({==},high(q,rest,t,n,i,acc,key,stack,cur,good))
    case Grammar.SurrogatePair{U.Quad{+a,+b,+c,+d},U.Quad{+e,+f,+g,+h}}:
      (qa,qb,hi,lo) = good
      ({==},Unicode.look(a,b,c,d,e,f,g,h,rest,t,n,i,acc,key,stack,True{},cur,qa,qb,hi,lo))

type EscapeRun is Data:
  EscapeRun{plain: List<&2,U32>,escape: Grammar.ScalarPiece}

def runs(xs: List<&2,EscapeRun>) -> List<&2,Trace.Run>:
  match xs:
    case Nil{}: Nil{}
    case Con{EscapeRun{p,x},t}: run(glyph(x),p) <> runs(t)

def valid(xs: List<&2,EscapeRun>,+plain: List<&2,U32>,+tail: List<&2,U32>) -> Type:
  match xs:
    case Nil{}: Scan.Oks(~Ref.plain,plain)
    case Con{EscapeRun{p,x},+t}:
      Scan.Oks(~Ref.plain,p) & allowed(x,Trace.wire(runs(t),plain,tail)) & valid(t,plain,tail)

def bytes(g: Spans.Glyph) -> List<&2,U32>:
  Spans.Glyph{c,w,v} = g
  c <> Text.codes(w)

def wire_cons(g: Spans.Glyph,+p: List<&2,U32>,+t: List<&2,Trace.Run>,+plain: List<&2,U32>,+tail: List<&2,U32>) ->
    {Trace.wire(run(g,p) <> t,plain,tail) ==
      List.append(&2,U32,p,Raw.input(g,Trace.wire(t,plain,tail))) : List<&2,U32>}:
  Spans.Glyph{c,w,v} = g
  {==}

def after(g: Spans.Glyph,+rest: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    cur: Scan.Cur(Raw.input(g,rest),t,n,i)) -> Scan.Cur(rest,t,n,U32.add(i,U32.from_nat(Scan.len(bytes(g))))):
  Spans.Glyph{c,w,v} = g
  Trace.skip(c <> Text.codes(w),rest,t,n,i,cur)

def stay_cons(g: Spans.Glyph,+p: List<&2,U32>,+ts: List<&2,Trace.Run>,+plain: List<&2,U32>,+tail: List<&2,U32>,
    +t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,oks: Scan.Oks(~Ref.plain,p),
    step_ok: Raw.stop(g) & Raw.hit(g,t,n,U32.add(i,U32.from_nat(Scan.len(p))),Writer.feed(p,acc),key,stack),
    rest: Trace.stay(ts,plain,tail,t,n,U32.add(U32.add(i,U32.from_nat(Scan.len(p))),U32.from_nat(Scan.len(bytes(g)))),
      Raw.writer(g,Writer.feed(p,acc)),key,stack)) ->
    Trace.stay(run(g,p) <> ts,plain,tail,t,n,i,acc,key,stack):
  Spans.Glyph{c,w,v} = g
  (stop,ok) = step_ok
  (oks,stop,ok,rest)

def stay(xs: List<&2,EscapeRun>,+plain: List<&2,U32>,+tail: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,cur: Scan.Cur(Trace.wire(runs(xs),plain,tail),t,n,i),good: valid(xs,plain,tail)) ->
    Trace.stay(runs(xs),plain,tail,t,n,i,acc,key,stack):
  match xs:
    case Nil{}: good
    case Con{EscapeRun{+p,+x},+ts}:
      (oks,h,more) = good
      +g = glyph(x)
      +rs = runs(ts)
      +r = Trace.wire(rs,plain,tail)
      +j = U32.add(i,U32.from_nat(Scan.len(p)))
      +k = U32.add(j,U32.from_nat(Scan.len(bytes(g))))
      -pre = Writer.feed(p,acc)
      +spelling = Raw.input(g,r)
      +cur0 : Scan.Cur(List.append(&2,U32,p,spelling),t,n,i) = (%wire_cons(g,p,rs,plain,tail) : Scan.Cur(_,t,n,i); cur)
      +cur1 = Trace.skip(p,spelling,t,n,i,cur0)
      stay_cons(g,p,rs,plain,tail,t,n,i,acc,key,stack,oks,step(x,r,t,n,j,pre,key,stack,cur1,h),
        stay(ts,plain,tail,t,n,k,Raw.writer(g,pre),key,stack,after(g,r,t,n,j,cur1),more))

def body(+xs: List<&2,EscapeRun>,+plain: List<&2,U32>,+tail: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+g: Nat,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32,+f: Nat,
    cap: N.le(U32.to_nat(n),g),+cur: Scan.Cur(Trace.wire(runs(xs),plain,tail),t,n,i),good: valid(xs,plain,tail)) ->
    {Packed.R(Trace.fuel(runs(xs),f),g,t,n,Ref.BEsc{i,acc,key,stack},depth) ==
      Packed.R(f,g,t,n,Ref.str.b.done(key,Ref.w.done(Trace.append(runs(xs),plain,acc)),Trace.advance(runs(xs),plain,i),stack),depth) : Maybe<&1,Ref.Val>}:
  Trace.replay(runs(xs),plain,tail,t,n,g,i,acc,key,stack,depth,f,cap,cur,stay(xs,plain,tail,t,n,i,acc,key,stack,cur,good))
