import Base
import ./parse.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def same_word(+x: U32) -> {U32.is_eq(x,x) == True{} : Bool}:
  +n = U32.to_nat(x)
  Equal.trans(Bool,U32.is_eq(x,x),Nat.is_eq(n,n),True{},L.u32_is_eq_nat(x,x),N.is_eq_refl(n))

def same_char(c: Char) -> {Char.is_eq(c,c) == True{} : Bool}:
  match c:
    case Chr{+x}: same_word(x)

def prefix(p: String, +tail: String) -> {String.starts_with(p ++ tail,p) == True{} : Bool}:
  match p:
    case SNil{}: {==}
    case SCon{+h,+t}:
      %Equal.sym(Bool,Char.is_eq(h,h),True{},same_char(h)) : {String.starts_with.go.if(t,t ++ tail,_) == True{} : Bool}
      prefix(t,tail)

def drop_zero(s: String) -> {String.drop(s,0n) == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{h,t}: {==}

def drop(p: String, +tail: String) -> {String.drop(p ++ tail,String.length(p)) == tail : String}:
  match p:
    case SNil{}: drop_zero(tail)
    case SCon{h,+t}: drop(t,tail)

def literal(+p: String, +tail: String, +off: U32, +left: Nat) ->
    {P.lit(p,P.Cur{p ++ tail,off,left}) ==
      P.Ok{p,P.Cur{tail,U32.add(off,U32.from_nat(String.length(p))),Nat.sub(left,String.length(p))}} : P.Res<String>}:
  +k = String.length(p)
  %Equal.sym(Bool,String.starts_with(p ++ tail,p),True{},prefix(p,tail)) :
    {P.lit.if(_,p,p ++ tail,off,left) == P.Ok{p,P.Cur{tail,U32.add(off,U32.from_nat(k)),Nat.sub(left,k)}} : P.Res<String>}
  Equal.cong(String,P.Res<String>,s => P.Ok{p,P.Cur{s,U32.add(off,U32.from_nat(k)),Nat.sub(left,k)}},String.drop(p ++ tail,k),tail,drop(p,tail))

def All(~f: @+c: U32 -> Bool, s: String) -> Type:
  match s:
    case SNil{}: Unit
    case SCon{Chr{c},t}: {f(c) == True{} : Bool} & All(~f,t)

def Stopped(~f: @+c: U32 -> Bool, s: String) -> Type:
  match s:
    case SNil{}: Unit
    case SCon{Chr{c},t}: {f(c) == False{} : Bool}

def advance(p: String, tail: String, off: U32, n: Nat) -> P.Cur:
  match p:
    case SNil{}: P.Cur{tail,off,n}
    case SCon{c,t}: advance(t,tail,U32.add(off,1),P.dec(n))

def reverse_suffix(xs: String, +a: String, +b: String) ->
    {String.reverse.go(xs,a) ++ b == String.reverse.go(xs,a ++ b) : String}:
  match xs:
    case SNil{}: {==}
    case SCon{+x,t}: reverse_suffix(t,SCon{x,a},b)

def reverse_one(+acc: String, +c: Char) ->
    {String.reverse(SCon{c,acc}) == String.reverse(acc) ++ SCon{c,SNil{}} : String}:
  Equal.sym(String,String.reverse(acc) ++ SCon{c,SNil{}},String.reverse(SCon{c,acc}),reverse_suffix(acc,SNil{},SCon{c,SNil{}}))

def append_assoc(a: String, +b: String, +c: String) -> {(a ++ b) ++ c == a ++ (b ++ c) : String}:
  match a:
    case SNil{}: {==}
    case SCon{+x,+t}: Equal.cong(String,String,s => SCon{x,s},(t ++ b) ++ c,t ++ (b ++ c),append_assoc(t,b,c))

def advance_capture(+acc: String, +c: Char, +s: String) ->
    {String.reverse(SCon{c,acc}) ++ s == String.reverse(acc) ++ SCon{c,s} : String}:
  %Equal.sym(String,String.reverse(SCon{c,acc}),String.reverse(acc) ++ SCon{c,SNil{}},reverse_one(acc,c)) :
    {_ ++ s == String.reverse(acc) ++ SCon{c,s} : String}
  append_assoc(String.reverse(acc),SCon{c,SNil{}},s)

def append_empty(s: String) -> {s ++ SNil{} == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{+c,+t}: Equal.cong(String,String,x => SCon{c,x},t ++ SNil{},t,append_empty(t))

def stop_scan(~f: @+c: U32 -> Bool, t: String, +h: U32, +o: U32, +n: Nat, +acc: String) ->
    {P.take_while.go(~f,t,h,o,n,acc,False{}) == P.Ok{String.reverse(acc),P.Cur{SCon{Chr{h},t},o,n}} : P.Res<String>}:
  match t:
    case SNil{}: {==}
    case SCon{Chr{d},u}: {==}

def scan_done(~f: @+c: U32 -> Bool, tail: String, +h: U32, +o: U32, +n: Nat, +acc: String, fence: Stopped(~f,tail)) ->
    {P.take_while.go(~f,tail,h,o,n,acc,True{}) ==
      P.Ok{String.reverse(SCon{Chr{h},acc}),P.Cur{tail,U32.add(o,1),P.dec(n)}} : P.Res<String>}:
  match tail:
    case SNil{}: {==}
    case SCon{Chr{+c},+t}:
      +a : String = SCon{Chr{h},acc}
      +co : P.Cur = P.Cur{SCon{Chr{c},t},U32.add(o,1),P.dec(n)}
      %Equal.sym(Bool,f(c),False{},fence) :
        {P.take_while.go(~f,t,c,U32.add(o,1),P.dec(n),a,_) == P.Ok{String.reverse(a),co} : P.Res<String>}
      stop_scan(~f,t,c,U32.add(o,1),P.dec(n),a)

def scan_run(~f: @+c: U32 -> Bool, p: String, +tail: String, +h: U32, +o: U32, +n: Nat, +acc: String,
    run: All(~f,p), fence: Stopped(~f,tail)) ->
    {P.take_while.go(~f,p ++ tail,h,o,n,acc,True{}) ==
      P.Ok{String.reverse(acc) ++ SCon{Chr{h},p},advance(p,tail,U32.add(o,1),P.dec(n))} : P.Res<String>}:
  match p:
    case SNil{}:
      +co : P.Cur = P.Cur{tail,U32.add(o,1),P.dec(n)}
      %reverse_one(acc,Chr{h}) :
        {P.take_while.go(~f,tail,h,o,n,acc,True{}) == P.Ok{_,co} : P.Res<String>}
      scan_done(~f,tail,h,o,n,acc,fence)
    case SCon{Chr{+c},+t}:
      (ec,rest) = run
      +a : String = SCon{Chr{h},acc}
      +o1 = U32.add(o,1)
      +n1 = P.dec(n)
      +got : String = SCon{Chr{c},t}
      +co = advance(t,tail,U32.add(o1,1),P.dec(n1))
      %Equal.sym(Bool,f(c),True{},ec) :
        {P.take_while.go(~f,t ++ tail,c,o1,n1,a,_) == P.Ok{String.reverse(acc) ++ SCon{Chr{h},got},co} : P.Res<String>}
      %advance_capture(acc,Chr{h},got) :
        {P.take_while.go(~f,t ++ tail,c,o1,n1,a,True{}) == P.Ok{_,co} : P.Res<String>}
      scan_run(~f,t,tail,c,o1,n1,a,rest,fence)

def scan_empty(~f: @+c: U32 -> Bool, tail: String, +o: U32, +n: Nat, fence: Stopped(~f,tail)) ->
    {P.take_while(~f,P.Cur{tail,o,n}) == P.Ok{SNil{},P.Cur{tail,o,n}} : P.Res<String>}:
  match tail:
    case SNil{}: {==}
    case SCon{Chr{+h},+t}:
      %Equal.sym(Bool,f(h),False{},fence) :
        {P.take_while.go(~f,t,h,o,n,SNil{},_) == P.Ok{SNil{},P.Cur{SCon{Chr{h},t},o,n}} : P.Res<String>}
      stop_scan(~f,t,h,o,n,SNil{})

def scan(~f: @+c: U32 -> Bool, p: String, +tail: String, +o: U32, +n: Nat, run: All(~f,p), fence: Stopped(~f,tail)) ->
    {P.take_while(~f,P.Cur{p ++ tail,o,n}) == P.Ok{p,advance(p,tail,o,n)} : P.Res<String>}:
  match p:
    case SNil{}: scan_empty(~f,tail,o,n,fence)
    case SCon{Chr{+h},+t}:
      (eh,rest) = run
      %Equal.sym(Bool,f(h),True{},eh) :
        {P.take_while.go(~f,t ++ tail,h,o,n,SNil{},_) == P.Ok{SCon{Chr{h},t},advance(SCon{Chr{h},t},tail,o,n)} : P.Res<String>}
      scan_run(~f,t,tail,h,o,n,SNil{},rest,fence)

def take_empty(s: String) -> {String.take(s,0n) == SNil{} : String}:
  match s:
    case SNil{}: {==}
    case SCon{c,t}: {==}

def take_prefix(p: String, +tail: String) -> {String.take(p ++ tail,String.length(p)) == p : String}:
  match p:
    case SNil{}: take_empty(tail)
    case SCon{+c,+t}:
      Equal.cong(String,String,s => SCon{c,s},String.take(t ++ tail,String.length(t)),t,take_prefix(t,tail))
