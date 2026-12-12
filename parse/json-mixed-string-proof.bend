import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-string-run-proof.bend as Run
import ./json-string-wrapper-proof.bend as Wrapper
import ./json-simple-escape-proof.bend as Escape
import bend-mathlib@0.8.0.0/list.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Piece is Data:
  RawChar{code: U32}
  ShortEscape{code: U32}

def wire(p: Piece,+tail: String) -> String:
  match p:
    case RawChar{c}: SCon{Chr{c},tail}
    case ShortEscape{c}: SCon{Chr{92},SCon{Chr{c},tail}}

def code(p: Piece) -> U32:
  match p:
    case RawChar{c}: c
    case ShortEscape{c}: J.esc.simple(c)

def offset(p: Piece,+o: U32) -> U32:
  match p:
    case RawChar{c}: U32.add(o,1)
    case ShortEscape{c}: U32.add(U32.add(o,1),1)

def dec(p: Piece,+n: Nat) -> Nat:
  match p:
    case RawChar{c}: P.dec(n)
    case ShortEscape{c}: P.dec(P.dec(n))

def rest(+p: Piece,tail: String,o: U32,n: Nat) -> P.Cur:
  P.Cur{tail,offset(p,o),dec(p,n)}

def valid(p: Piece) -> Type:
  match p:
    case RawChar{c}: {J.is_plain(c) == True{} : Bool}
    case ShortEscape{c}: {U32.is_eq(c,117) == False{} : Bool} & {J.is_simple(c) == True{} : Bool}

def step(p: Piece,+tail: String,+o: U32,+n: Nat,h: valid(p)) ->
    {J.str.char(P.Cur{wire(p,tail),o,n}) == P.Ok{code(p),rest(p,tail,o,n)} : P.Res<U32>}:
  match p:
    case RawChar{+c}: Run.plain_char(c,tail,o,n,h)
    case ShortEscape{+c}:
      (not_u,known) = h
      Escape.simple(c,tail,o,n,not_u,known)

def spelling(ps: List<&2,Piece>,tail: String) -> String:
  match ps:
    case Nil{}: tail
    case Con{p,more}: wire(p,spelling(more,tail))

def end_at(ps: List<&2,Piece>,+tail: String,+o: U32,+n: Nat) -> P.Cur:
  match ps:
    case Nil{}: P.Cur{tail,o,n}
    case Con{+p,+more}: end_at(more,tail,offset(p,o),dec(p,n))

def evidence(ps: List<&2,Piece>,+o: U32) -> Type:
  match ps:
    case Nil{}: Unit
    case Con{+p,+more}:
      +j = offset(p,o)
      valid(p) & {U32.is_lt(o,j) == True{} : Bool} & evidence(more,j)

def codes(ps: List<&2,Piece>) -> List<&2,U32>:
  match ps:
    case Nil{}: Nil{}
    case Con{p,more}: Con{code(p),codes(more)}

def progress(+c: P.Cur,+d: P.Cur,+v: U32,ok: {U32.is_lt(P.off(c),P.off(d)) == True{} : Bool},
    h: {J.str.char(c) == P.Ok{v,d} : P.Res<U32>}) ->
    {P.progress(U32,P.off(c),J.str.char(c)) == P.Ok{v,d} : P.Res<U32>}:
  P.Cur{+s,+j,+n} = d
  %Equal.sym(P.Res<U32>,J.str.char(c),P.Ok{v,P.Cur{s,j,n}},h) : {P.progress(U32,P.off(c),_) == P.Ok{v,P.Cur{s,j,n}} : P.Res<U32>}
  %Equal.sym(Bool,U32.is_lt(P.off(c),j),True{},ok) : {P.progress.if(U32,_,v,P.Cur{s,j,n},j) == P.Ok{v,P.Cur{s,j,n}} : P.Res<U32>}
  {==}

def go(ps: List<&2,Piece>,+tail: String,+o: U32,+n: Nat,+spare: Nat,+acc: List<&2,U32>,ready: evidence(ps,o),
    fence: Run.Fence(end_at(ps,SCon{Chr{34},tail},o,n))) ->
    {P.many.go(~U32,~J.str.char,Nat.add(List.length(&2,Piece,ps),spare),P.Cur{spelling(ps,SCon{Chr{34},tail}),o,n},acc,
      P.progress(U32,o,J.str.char(P.Cur{spelling(ps,SCon{Chr{34},tail}),o,n}))) ==
      P.Ok{List.reverse(&2,U32,List.reverse.go(&2,U32,codes(ps),acc)),end_at(ps,SCon{Chr{34},tail},o,n)} : P.Res<List<&2,U32>>}:
  match ps:
    case Nil{}: Run.stop(spare,P.Cur{SCon{Chr{34},tail},o,n},acc,fence)
    case Con{+p,+more}:
      (validity,advance,next_ready) = ready
      +suffix = spelling(more,SCon{Chr{34},tail})
      +at : P.Cur = P.Cur{wire(p,suffix),o,n}
      +j = offset(p,o)
      +k = dec(p,n)
      +next : P.Cur = P.Cur{suffix,j,k}
      +v = code(p)
      +parsed = step(p,suffix,o,n,validity)
      +fuel = Nat.add(List.length(&2,Piece,more),spare)
      %Equal.sym(P.Res<U32>,P.progress(U32,o,J.str.char(at)),P.Ok{v,next},progress(at,next,v,advance,parsed)) :
        {P.many.go(~U32,~J.str.char,1n+fuel,at,acc,_) ==
          P.Ok{List.reverse(&2,U32,List.reverse.go(&2,U32,codes(more),Con{v,acc})),end_at(more,SCon{Chr{34},tail},j,k)} : P.Res<List<&2,U32>>}
      go(more,tail,j,k,spare,Con{v,acc},next_ready,fence)

def excess(ps: List<&2,Piece>,+base: Nat) -> Nat:
  match ps:
    case Nil{}: base
    case Con{RawChar{c},more}: excess(more,base)
    case Con{ShortEscape{c},more}: 1n+excess(more,base)

def wire_fuel(ps: List<&2,Piece>,+tail: String) ->
    {String.length(spelling(ps,tail)) == Nat.add(List.length(&2,Piece,ps),excess(ps,String.length(tail))) : Nat}:
  match ps:
    case Nil{}: {==}
    case Con{RawChar{c},+more}:
      Equal.cong(Nat,Nat,x => 1n+x,String.length(spelling(more,tail)),
        Nat.add(List.length(&2,Piece,more),excess(more,String.length(tail))),wire_fuel(more,tail))
    case Con{ShortEscape{c},+more}:
      +len = List.length(&2,Piece,more)
      +spare = excess(more,String.length(tail))
      %Equal.sym(Nat,Nat.add(len,1n+spare),1n+Nat.add(len,spare),N.add_succ(len,spare)) :
        {2n+String.length(spelling(more,tail)) == 1n+_ : Nat}
      Equal.cong(Nat,Nat,x => 2n+x,String.length(spelling(more,tail)),Nat.add(len,spare),wire_fuel(more,tail))

def fence_at(ps: List<&2,Piece>,+tail: String,+o: U32,+n: Nat) ->
    Run.Fence(end_at(ps,SCon{Chr{34},tail},o,n)):
  match ps:
    case Nil{}: Run.quote_fence(tail,o,n)
    case Con{+p,more}: fence_at(more,tail,offset(p,o),dec(p,n))

def closing(ps: List<&2,Piece>,+tail: String,+o: U32,+n: Nat) -> P.Cur:
  match ps:
    case Nil{}: P.Cur{tail,U32.add(o,1),P.dec(n)}
    case Con{+p,more}: closing(more,tail,offset(p,o),dec(p,n))

def closing_quote(ps: List<&2,Piece>,+tail: String,+o: U32,+n: Nat) ->
    {P.char(34,end_at(ps,SCon{Chr{34},tail},o,n)) == P.Ok{34,closing(ps,tail,o,n)} : P.Res<U32>}:
  match ps:
    case Nil{}: {==}
    case Con{+p,more}: closing_quote(more,tail,offset(p,o),dec(p,n))

def many_at(+ps: List<&2,Piece>,+tail: String,+o: U32,+n: Nat,+spare: Nat,ready: evidence(ps,o),
    fuel: {n == Nat.add(List.length(&2,Piece,ps),spare) : Nat}) ->
    {P.many(~U32,~J.str.char,P.Cur{spelling(ps,SCon{Chr{34},tail}),o,n}) ==
      P.Ok{codes(ps),end_at(ps,SCon{Chr{34},tail},o,n)} : P.Res<List<&2,U32>>}:
  +c : P.Cur = P.Cur{spelling(ps,SCon{Chr{34},tail}),o,n}
  +end = end_at(ps,SCon{Chr{34},tail},o,n)
  %Equal.sym(Nat,n,Nat.add(List.length(&2,Piece,ps),spare),fuel) :
    {P.many.go(~U32,~J.str.char,_,c,Nil{},P.progress(U32,o,J.str.char(c))) == P.Ok{codes(ps),end} : P.Res<List<&2,U32>>}
  %L.reverse_reverse(&2,U32,codes(ps)) :
    {P.many.go(~U32,~J.str.char,Nat.add(List.length(&2,Piece,ps),spare),c,Nil{},P.progress(U32,o,J.str.char(c))) == P.Ok{_,end} : P.Res<List<&2,U32>>}
  go(ps,tail,o,n,spare,Nil{},ready,fence_at(ps,tail,o,n))

def string(+ps: List<&2,Piece>,+tail: String,+o: U32,ready: evidence(ps,U32.add(o,1))) ->
    {J.str(P.Cur{SCon{Chr{34},spelling(ps,SCon{Chr{34},tail})},o,1n+String.length(spelling(ps,SCon{Chr{34},tail}))}) ==
      P.Ok{J.chars(codes(ps)),closing(ps,tail,U32.add(o,1),String.length(spelling(ps,SCon{Chr{34},tail})))} : P.Res<String>}:
  +r : String = SCon{Chr{34},tail}
  +s = spelling(ps,r)
  +n = String.length(s)
  +j = U32.add(o,1)
  +first : P.Cur = P.Cur{SCon{Chr{34},s},o,1n+n}
  +inside : P.Cur = P.Cur{s,j,n}
  +mid = end_at(ps,r,j,n)
  +last = closing(ps,tail,j,n)
  +result = codes(ps)
  Wrapper.opened(first,inside,last,result,{==},Wrapper.close(inside,mid,last,result,
    many_at(ps,tail,j,n,excess(ps,String.length(r)),ready,wire_fuel(ps,r)),closing_quote(ps,tail,j,n)))
