import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-token-proof.bend as Token
import ./json-number-string-proof.bend as Number
import ./json-whitespace-proof.bend as Space
import ./json-suffix-agreement-proof.bend as Suffix
import ../encoding/utf8-spec.bend as Utf8
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def width_three(b: Bool,+c: U32,+t: String) -> N.le(1n+String.length(t),String.length(Utf8.point.three(b,c,t))):
  match b:
    case True{}:
      +n = String.length(t)
      N.le_trans(1n+n,2n+n,3n+n,N.le_succ(1n+n),N.le_succ(2n+n))
    case False{}:
      +n = String.length(t)
      N.le_trans(1n+n,2n+n,4n+n,N.le_succ(1n+n),N.le_trans(2n+n,3n+n,4n+n,N.le_succ(2n+n),N.le_succ(3n+n)))

def width_two(b: Bool,+c: U32,+t: String) -> N.le(1n+String.length(t),String.length(Utf8.point.two(b,c,t))):
  match b:
    case True{}: N.le_succ(1n+String.length(t))
    case False{}: width_three(U32.is_lt(c,65536),c,t)

def width_one(b: Bool,+c: U32,+t: String) -> N.le(1n+String.length(t),String.length(Utf8.point(b,c,t))):
  match b:
    case True{}: N.le_refl(1n+String.length(t))
    case False{}: width_two(U32.is_lt(c,2048),c,t)

def char_bound(s: String) -> N.le(String.length(s),String.length(Utf8.encode(s))):
  match s:
    case SNil{}: {==}
    case SCon{Chr{+h},+t}:
      +r = Utf8.encode(t)
      N.le_trans(1n+String.length(t),1n+String.length(r),String.length(Utf8.point(U32.is_lt(h,128),h,r)),char_bound(t),
        width_one(U32.is_lt(h,128),h,r))

def char_fits(+s: String,+lim: Nat,fit: N.lt(Nat.add(String.length(Utf8.encode(s)),3n),lim)) -> N.lt(String.length(s),lim):
  +a = String.length(s)
  +b = String.length(Utf8.encode(s))
  N.lt_of_le_of_lt(a,Nat.add(b,3n),lim,N.le_trans(a,b,Nat.add(b,3n),char_bound(s),N.le_add_right(b,3n)),fit)

def replay(+c: P.Cur,+v: J.Val,+s: String,+at: U32,+left: Nat,
    leaf: {J.open(c) == P.Ok{P.Leaf{v},P.Cur{s,at,left}} : P.Res<P.Step<J.Val,J.Fr>>},
    go: {U32.is_lt(P.off(c),at) == True{} : Bool}) ->
    {P.rec(~J.Val,~J.Fr,~J.open,~J.next,c) == P.Ok{v,P.Cur{s,at,left}} : P.Res<J.Val>}:
  +end : P.Cur = P.Cur{s,at,left}
  %Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,J.open(c),P.Ok{P.Leaf{v},end},leaf) :
    {P.rec.go(~J.Val,~J.Fr,~J.open,~J.next,1n+P.fuel(c),P.progress(P.Step<J.Val,J.Fr>,P.off(c),_),Nil{}) == P.Ok{v,end} : P.Res<J.Val>}
  %Equal.sym(Bool,U32.is_lt(P.off(c),at),True{},go) :
    {P.rec.go(~J.Val,~J.Fr,~J.open,~J.next,1n+P.fuel(c),P.progress.if(P.Step<J.Val,J.Fr>,_,P.Leaf{v},end,at),Nil{}) == P.Ok{v,end} : P.Res<J.Val>}
  {==}

def skip_before(+w: String,+s: String,+o: U32,+left: Nat,
    white: Token.All(~J.is_ws,w),+stop: Suffix.nonspace(s)) ->
    {J.open(P.Cur{w ++ s,o,left}) == J.open(Number.place(s,Token.advance(w,s,o,left))) : P.Res<P.Step<J.Val,J.Fr>>}:
  +mid = Token.advance(w,s,o,left)
  +placed = Number.place(s,mid)
  +a = Space.string_open(w,s,o,left,white,Suffix.string_stop(s,stop))
  +b = Space.string_open(SNil{},s,P.off(mid),P.fuel(mid),Unit{},Suffix.string_stop(s,stop))
  Equal.trans(P.Res<P.Step<J.Val,J.Fr>>,J.open(P.Cur{w ++ s,o,left}),Space.string_body(mid),J.open(placed),a,
    Equal.trans(P.Res<P.Step<J.Val,J.Fr>>,Space.string_body(mid),Space.string_body(placed),J.open(placed),
      Equal.cong(P.Cur,P.Res<P.Step<J.Val,J.Fr>>,Space.string_body,mid,placed,Number.at_tail(w,s,o,left)),
      Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,J.open(placed),Space.string_body(placed),b)))
