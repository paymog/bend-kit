import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-container-proof.bend as Cur
import ./json-token-proof.bend as Token
import ./json-container-punctuation-proof.bend as Punct
import ./json-container-evidence-proof.bend as Evidence
import ./json-punctuation-wire-proof.bend as Miss
import ./json-quote-string-failure-proof.bend as Fail
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-whitespace-proof.bend as Space
import ./json-key-reject-agreement-proof.bend as Key
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-packed-string-trace-proof.bend as Trace
import ./json-packed-container-space-proof.bend as White
import ./json-packed-container-open-proof.bend as Packed
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-mathlib@0.8.0.0/nat.bend as N

def array_body(+s: String,+o: U32,+n: Nat,fail: Fail.Failure<U32,J.tok(93,P.Cur{s,U32.add(o,1),P.dec(n)})>) ->
    {J.arr.open(P.Cur{SCon{Chr{91},s},o,n}) == P.Ok{P.Open{J.FArr{Nil{}}},P.Cur{s,U32.add(o,1),P.dec(n)}} : P.Res<P.Step<J.Val,J.Fr>>}:
  Fail.Failed{at,msg,eq} = fail
  Cur.array_begin(s,o,n,at,msg,eq)

def string(+p: String,+q: String,+r: String,+o: U32,+n: Nat,white: Token.All(~J.is_ws,p),post: Token.All(~J.is_ws,q),
    stop: Suffix.nonspace(r),bad: Punct.Missing<93,r>) ->
    {J.open(P.Cur{p ++ SCon{Chr{91},q ++ r},o,n}) ==
      P.Ok{P.Open{J.FArr{Nil{}}},Cur.after(q ++ r,Cur.at(p,SCon{Chr{91},q ++ r},o,n))} : P.Res<P.Step<J.Val,J.Fr>>}:
  +s = q ++ r
  +bracket : String = SCon{Chr{91},s}
  +start : P.Cur = P.Cur{p ++ bracket,o,n}
  +middle = Cur.at(p,bracket,o,n)
  +end = Cur.after(s,middle)
  +i = P.off(middle)
  +left = P.fuel(middle)
  Cur.arr_route(start,middle,end,p,P.Open{J.FArr{Nil{}}},Cur.space_run(p,bracket,o,n,white,{==}),
    array_body(s,i,left,Punct.miss(93,s,q,r,U32.add(i,1),P.dec(left),{==},post,Suffix.string_stop(r,stop),bad)))

def packed(+p: String,+q: String,+r: String,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),+post: Scan.Oks(~J.is_ws,Domain.codes(q)),stop: Suffix.nonspace(r),+valid: Utf8.scalars(r),
    +cap: N.le(U32.to_nat(n),g),room: {U32.is_lt(d,n) == True{} : Bool},
    cur: Scan.Cur(Wire.bytes(p ++ SCon{Chr{91},q ++ r}),t,n,i),miss_arr: Punct.Missing<93,r>,miss_obj: Punct.Missing<125,r>) ->
    {Space.run(2n+f,g,t,n,Ref.BValue{i,up},d) ==
      Space.run(f,g,t,n,Ref.BValue{U32.add(White.after(Domain.codes(p),i),1),Ref.OArr{Nil{}} <> up},U32.add(d,1)) : Maybe<&1,Ref.Val>}:
  +s = q ++ r
  +pre = Domain.codes(p)
  +tail = Domain.codes(q)
  +xs = Wire.bytes(r)
  +wire = Wire.bytes(s)
  +open : List<&2,U32> = 91 <> wire
  +j = White.after(pre,i)
  +k = U32.add(j,1)
  +start = Key.ready(p,SCon{Chr{91},s},t,n,i,Space.chars_ok(p,white),cur)
  +inside = Scan.cur.next(91,wire,t,n,j,Trace.skip(pre,open,t,n,i,start))
  +post_eq = Space.codes(q,r,Space.chars_ok(q,post))
  +after : Scan.Cur(List.append(&2,U32,tail,xs),t,n,k) = (%post_eq : Scan.Cur(_,t,n,k); inside)
  -arr : Ref.Open = Ref.OArr{Nil{}}
  -mid = Space.run(1n+f,g,t,n,Ref.BFirst{k,arr,up},d)
  -last = Space.run(f,g,t,n,Ref.BValue{k,arr <> up},U32.add(d,1))
  Equal.trans(Maybe<&1,Ref.Val>,Space.run(2n+f,g,t,n,Ref.BValue{i,up},d),mid,last,
    Packed.array(pre,wire,1n+f,g,t,n,i,d,up,start,Space.bytes_ok(p,Space.chars_ok(p,white)),cap),
    Packed.array_items(tail,xs,f,g,t,n,k,d,up,after,Space.bytes_ok(q,Space.chars_ok(q,post)),cap,
      Suffix.wire_stop(r,Suffix.string_stop(r,stop),valid),Miss.absent(r,93,{==},valid,miss_arr),Miss.absent(r,125,{==},valid,miss_obj),room,Evidence.octets(r,valid)))
