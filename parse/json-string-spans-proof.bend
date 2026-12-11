import Base
import ./json.bend as J
import ./parse.bend as P
import ./json-container-proof.bend as Cur
import ./json-string-run-proof.bend as Run
import ./json-string-wrapper-proof.bend as Wrapper
import ./json-mixed-string-proof.bend as Mixed
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/list.bend as ListFacts
import bend-mathlib@0.8.0.0/nat.bend as N

type Glyph is Data:
  Glyph{first: U32,more: String,value: U32}

def spelling(xs: List<&2,Glyph>,tail: String) -> String:
  match xs:
    case Nil{}: tail
    case Con{Glyph{c,w,v},t}: SCon{Chr{c},w ++ spelling(t,tail)}

def codes(xs: List<&2,Glyph>) -> List<&2,U32>:
  match xs:
    case Nil{}: Nil{}
    case Con{Glyph{c,w,v},t}: Con{v,codes(t)}

def skip(+c: U32,+w: String,+o: U32,+n: Nat) -> P.Cur:
  Cur.at(SCon{Chr{c},w},SNil{},o,n)

def end_at(xs: List<&2,Glyph>,+tail: String,+o: U32,+n: Nat) -> P.Cur:
  match xs:
    case Nil{}: P.Cur{tail,o,n}
    case Con{Glyph{+c,+w,v},t}:
      +next = skip(c,w,o,n)
      end_at(t,tail,P.off(next),P.fuel(next))

def moves(xs: List<&2,Glyph>,+tail: String,+o: U32,+n: Nat) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{Glyph{+c,+w,+v},+t}:
      +s = spelling(t,tail)
      +next = skip(c,w,o,n)
      +j = P.off(next)
      +k = P.fuel(next)
      {J.str.char(P.Cur{SCon{Chr{c},w ++ s},o,n}) == P.Ok{v,P.Cur{s,j,k}} : P.Res<U32>} &
        {U32.is_lt(o,j) == True{} : Bool} & moves(t,tail,j,k)

def run(xs: List<&2,Glyph>,+tail: String,+o: U32,+n: Nat,+spare: Nat,+acc: List<&2,U32>,
    steps: moves(xs,SCon{Chr{34},tail},o,n),fence: Run.Fence(end_at(xs,SCon{Chr{34},tail},o,n))) ->
    {P.many.go(~U32,~J.str.char,Nat.add(List.length(&2,Glyph,xs),spare),P.Cur{spelling(xs,SCon{Chr{34},tail}),o,n},acc,
      P.progress(U32,o,J.str.char(P.Cur{spelling(xs,SCon{Chr{34},tail}),o,n}))) ==
      P.Ok{List.reverse(&2,U32,List.reverse.go(&2,U32,codes(xs),acc)),end_at(xs,SCon{Chr{34},tail},o,n)} : P.Res<List<&2,U32>>}:
  match xs:
    case Nil{}: Run.stop(spare,P.Cur{SCon{Chr{34},tail},o,n},acc,fence)
    case Con{Glyph{+c,+w,+v},+t}:
      (parsed,advance,rest) = steps
      +s = spelling(t,SCon{Chr{34},tail})
      +start : P.Cur = P.Cur{SCon{Chr{c},w ++ s},o,n}
      +next = skip(c,w,o,n)
      +j = P.off(next)
      +k = P.fuel(next)
      +mid : P.Cur = P.Cur{s,j,k}
      %Equal.sym(P.Res<U32>,P.progress(U32,o,J.str.char(start)),P.Ok{v,mid},Mixed.progress(start,mid,v,advance,parsed)) :
        {P.many.go(~U32,~J.str.char,1n+Nat.add(List.length(&2,Glyph,t),spare),start,acc,_) ==
          P.Ok{List.reverse(&2,U32,List.reverse.go(&2,U32,codes(t),Con{v,acc})),end_at(t,SCon{Chr{34},tail},j,k)} : P.Res<List<&2,U32>>}
      run(t,tail,j,k,spare,Con{v,acc},rest,fence)

def surplus(xs: List<&2,Glyph>,+base: Nat) -> Nat:
  match xs:
    case Nil{}: base
    case Con{Glyph{c,w,v},t}: Nat.add(String.length(w),surplus(t,base))

def spell_length(xs: List<&2,Glyph>,+tail: String) ->
    {String.length(spelling(xs,tail)) == Nat.add(List.length(&2,Glyph,xs),surplus(xs,String.length(tail))) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{Glyph{c,+w,v},+t}:
      +s = spelling(t,tail)
      +n = String.length(w)
      +m = List.length(&2,Glyph,t)
      +z = surplus(t,String.length(tail))
      %Equal.sym(Nat,String.length(w ++ s),Nat.add(n,String.length(s)),Packed.length_append(w,s)) :
        {1n+_ == 1n+Nat.add(m,Nat.add(n,z)) : Nat}
      %Equal.sym(Nat,String.length(s),Nat.add(m,z),spell_length(t,tail)) :
        {1n+Nat.add(n,_) == 1n+Nat.add(m,Nat.add(n,z)) : Nat}
      %N.add_assoc(n,m,z) :
        {1n+_ == 1n+Nat.add(m,Nat.add(n,z)) : Nat}
      %N.add_comm(m,n) : {1n+Nat.add(_,z) == 1n+Nat.add(m,Nat.add(n,z)) : Nat}
      Equal.cong(Nat,Nat,x => 1n+x,Nat.add(Nat.add(m,n),z),Nat.add(m,Nat.add(n,z)),N.add_assoc(m,n,z))

def finish_at(xs: List<&2,Glyph>,+tail: String,+o: U32,+n: Nat) -> P.Cur:
  match xs:
    case Nil{}: P.Cur{tail,U32.add(o,1),P.dec(n)}
    case Con{Glyph{+c,+w,v},t}:
      +next = skip(c,w,o,n)
      finish_at(t,tail,P.off(next),P.fuel(next))

def fence_at(xs: List<&2,Glyph>,+tail: String,+o: U32,+n: Nat) -> Run.Fence(end_at(xs,SCon{Chr{34},tail},o,n)):
  match xs:
    case Nil{}: Run.quote_fence(tail,o,n)
    case Con{Glyph{+c,+w,v},t}:
      +next = skip(c,w,o,n)
      fence_at(t,tail,P.off(next),P.fuel(next))

def quote_at(xs: List<&2,Glyph>,+tail: String,+o: U32,+n: Nat) ->
    {P.char(34,end_at(xs,SCon{Chr{34},tail},o,n)) == P.Ok{34,finish_at(xs,tail,o,n)} : P.Res<U32>}:
  match xs:
    case Nil{}: {==}
    case Con{Glyph{+c,+w,v},t}:
      +next = skip(c,w,o,n)
      quote_at(t,tail,P.off(next),P.fuel(next))

def many_at(+xs: List<&2,Glyph>,+tail: String,+o: U32,+n: Nat,+spare: Nat,steps: moves(xs,SCon{Chr{34},tail},o,n),
    fuel: {n == Nat.add(List.length(&2,Glyph,xs),spare) : Nat}) ->
    {P.many(~U32,~J.str.char,P.Cur{spelling(xs,SCon{Chr{34},tail}),o,n}) ==
      P.Ok{codes(xs),end_at(xs,SCon{Chr{34},tail},o,n)} : P.Res<List<&2,U32>>}:
  +c : P.Cur = P.Cur{spelling(xs,SCon{Chr{34},tail}),o,n}
  +end = end_at(xs,SCon{Chr{34},tail},o,n)
  %Equal.sym(Nat,n,Nat.add(List.length(&2,Glyph,xs),spare),fuel) :
    {P.many.go(~U32,~J.str.char,_,c,Nil{},P.progress(U32,o,J.str.char(c))) == P.Ok{codes(xs),end} : P.Res<List<&2,U32>>}
  %ListFacts.reverse_reverse(&2,U32,codes(xs)) :
    {P.many.go(~U32,~J.str.char,Nat.add(List.length(&2,Glyph,xs),spare),c,Nil{},P.progress(U32,o,J.str.char(c))) == P.Ok{_,end} : P.Res<List<&2,U32>>}
  run(xs,tail,o,n,spare,Nil{},steps,fence_at(xs,tail,o,n))

def quoted(+xs: List<&2,Glyph>,+tail: String,+o: U32,
    steps: moves(xs,SCon{Chr{34},tail},U32.add(o,1),String.length(spelling(xs,SCon{Chr{34},tail})))) ->
    {J.str(P.Cur{SCon{Chr{34},spelling(xs,SCon{Chr{34},tail})},o,1n+String.length(spelling(xs,SCon{Chr{34},tail}))}) ==
      P.Ok{J.chars(codes(xs)),finish_at(xs,tail,U32.add(o,1),String.length(spelling(xs,SCon{Chr{34},tail})))} : P.Res<String>}:
  +r : String = SCon{Chr{34},tail}
  +s = spelling(xs,r)
  +n = String.length(s)
  +j = U32.add(o,1)
  +first : P.Cur = P.Cur{SCon{Chr{34},s},o,1n+n}
  +inside : P.Cur = P.Cur{s,j,n}
  +mid = end_at(xs,r,j,n)
  +last = finish_at(xs,tail,j,n)
  +text = codes(xs)
  Wrapper.opened(first,inside,last,text,{==},Wrapper.close(inside,mid,last,text,
    many_at(xs,tail,j,n,surplus(xs,String.length(r)),steps,spell_length(xs,r)),quote_at(xs,tail,j,n)))

def at_append(p: String,+q: String,+s: String,+o: U32,+n: Nat) ->
    {Cur.at(p ++ q,s,o,n) == Cur.at(q,s,P.off(Cur.at(p,SNil{},o,n)),P.fuel(Cur.at(p,SNil{},o,n))) : P.Cur}:
  match p:
    case SNil{}: {==}
    case SCon{x,t}: at_append(t,q,s,U32.add(o,1),P.dec(n))

def finish_spelling(xs: List<&2,Glyph>,+tail: String,+o: U32,+n: Nat) ->
    {finish_at(xs,tail,o,n) == Cur.at(spelling(xs,SCon{Chr{34},SNil{}}),tail,o,n) : P.Cur}:
  match xs:
    case Nil{}: {==}
    case Con{Glyph{+c,+w,v},+t}:
      +d = skip(c,w,o,n)
      +s = spelling(t,SCon{Chr{34},SNil{}})
      %Equal.sym(P.Cur,Cur.at(w ++ s,tail,U32.add(o,1),P.dec(n)),Cur.at(s,tail,P.off(d),P.fuel(d)),
        at_append(w,s,tail,U32.add(o,1),P.dec(n))) :
        {finish_at(t,tail,P.off(d),P.fuel(d)) == _ : P.Cur}
      finish_spelling(t,tail,P.off(d),P.fuel(d))
