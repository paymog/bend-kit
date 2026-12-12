import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-whitespace-proof.bend as Space
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-container-proof.bend as Cur
import ./json-token-proof.bend as Token
import ./json-leaf-proof.bend as Leaf
import ./json-keyword-rejection-proof.bend as Keyword
import ./json-key-reject-agreement-proof.bend as Key
import ./json-container-evidence-proof.bend as Evidence
import ./json-punctuation-wire-proof.bend as Punct
import ./json-ascii-dispatch-proof.bend as Ascii
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-number-boundary-proof.bend as Num
import ./json-number-string-proof.bend as Text
import ./json-number-miss-proof.bend as NumText
import ./json-quote-string-failure-proof.bend as Fail
import ./json-packed-value-reject-proof.bend as Packed
import ./json-packed-value-dispatch-proof.bend as Dispatch
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-mathlib@0.8.0.0/nat.bend as N

def lift(+s: String,+ok: Utf8.scalars(s),bad: Dispatch.NonValue<Ascii.first(s)>) -> Dispatch.NonValue<Ascii.wire_head(s)>:
  Dispatch.NonValue{q,a,f,n,t,o} = bad
  Dispatch.NonValue{Punct.absent_at(s,34,{==},ok,q),Punct.absent_at(s,91,{==},ok,a),Punct.absent_at(s,102,{==},ok,f),
    Punct.absent_at(s,110,{==},ok,n),Punct.absent_at(s,116,{==},ok,t),Punct.absent_at(s,123,{==},ok,o)}

def string(s: String,+p: String,+o: U32,+n: Nat,white: Token.All(~J.is_ws,p),stop: Token.Stopped(~J.is_ws,s),
    bad: Dispatch.NonValue<Ascii.first(s)>,minus: {U32.is_eq(Ascii.first(s),45) == False{} : Bool},+digit: Text.no_digit(s)) ->
    Fail.Failure<P.Step<J.Val,J.Fr>,J.open(P.Cur{p ++ s,o,n})>:
  match s:
    case SNil{}:
      +j = P.off(Token.advance(p,SNil{},o,n))
      +r = Equal.trans(P.Res<P.Step<J.Val,J.Fr>>,J.open(P.Cur{p ++ SNil{},o,n}),Space.string_body(Token.advance(p,SNil{},o,n)),P.Err{j,Space.eof_want()},
        Space.string_open(p,SNil{},o,n,white,stop),
        Space.advance_eof(p,o,n))
      Fail.Failed{j,Space.eof_want(),r}
    case SCon{Chr{+h},+r}:
      match bad:
        case Dispatch.NonValue{q,a,f,nl,tr,b}:
          +s0 : String = SCon{Chr{h},r}
          +base : P.Cur = P.Cur{p ++ s0,o,n}
          +mid = Cur.at(p,s0,o,n)
          +j = P.off(mid)
          +k = P.fuel(mid)
          +e = Keyword.string_fails(base,p,h,r,j,k,Cur.space_run(p,s0,o,n,white,stop),a,b,q,minus,
            NumText.zero_miss(U32.is_eq(h,48),h,{==},digit),NumText.digit1_miss(J.is_digit1(h),h,{==},digit),
            Leaf.miss(110,"ull",h,r,j,k,nl),Leaf.miss(116,"rue",h,r,j,k,tr),Leaf.miss(102,"alse",h,r,j,k,f))
          Fail.Failed{j,Space.eof_want(),e}

def both(+p: String,+s: String,+o: U32,+n0: Nat,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-stack: List<&1,Ref.Open>,
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),+stop: Suffix.nonspace(s),+valid: Utf8.scalars(s),cap: N.le(U32.to_nat(n),g),
    cur: Scan.Cur(Wire.bytes(p ++ s),t,n,i),+bad: Dispatch.NonValue<Ascii.first(s)>,
    +minus: {U32.is_eq(Ascii.first(s),45) == False{} : Bool},+digit: Text.no_digit(s)) ->
    Fail.Failure<P.Step<J.Val,J.Fr>,J.open(P.Cur{p ++ s,o,n0})> &
      {Space.run(1n+f,g,t,n,Ref.BValue{i,stack},d) == None{} : Maybe<&1,Ref.Val>}:
  (string(s,p,o,n0,Space.chars_ok(p,white),Suffix.string_stop(s,stop),bad,minus,digit),
    Packed.reject(Domain.codes(p),Wire.bytes(s),f,g,t,n,i,d,stack,Key.ready(p,s,t,n,i,Space.chars_ok(p,white),cur),
      Space.bytes_ok(p,Space.chars_ok(p,white)),cap,Suffix.wire_stop(s,Suffix.string_stop(s,stop),valid),lift(s,valid,bad),
      Evidence.octets(s,valid),Punct.absent_at(s,45,{==},valid,minus),Num.wire_digit(s,valid,digit)))
