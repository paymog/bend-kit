import Base
import ./pure.bend as T
import ./civil-epoch-proof.bend as E
import ./timestamp-word-value-proof.bend as V
import ./timestamp-narrow-proof.bend as Narrow
import bend-kit-int@0.2.0.0/int.bend as I

def run(+a: Word(64n),+b: Word(64n),+n: U32) -> Maybe<&2,T.DateTime>:
  +q : I.I64 = I.I64{I.Int.div(64n,True{},a,b)}
  +r : I.I64 = I.I64{I.Int.mod(64n,True{},a,b)}
  T.DateTime.floor(I.I64.is_neg(r),q,r,n)

def apply(+a: Word(64n),+b: Word(64n),+q: Word(64n),+r: Word(64n),+n: U32,
  e: {I.Int.divmod(64n,True{},a,b) == (q,r) : Word(64n) & Word(64n)}) ->
  {run(a,b,n) == T.DateTime.floor(I.I64.is_neg(I.I64{r}),I.I64{q},I.I64{r},n) : Maybe<&2,T.DateTime>}:
  %Equal.sym(Word(64n) & Word(64n),I.Int.divmod(64n,True{},a,b),(q,r),e) :
    {T.DateTime.floor(I.I64.is_neg(I.I64{I.Int.snd(64n,_)}),I.I64{I.Int.fst(64n,_)},I.I64{I.Int.snd(64n,_)},n) == T.DateTime.floor(I.I64.is_neg(I.I64{r}),I.I64{q},I.I64{r},n) : Maybe<&2,T.DateTime>}
  {==}

def day_word() -> Word(64n): V.bits(T.i64(86400))
def one_word() -> Word(64n): V.bits(T.i64(1))

def widen_narrow(+x: U32) -> {I.I64.to_u32(I.I64{V.bits(T.i64(x))}) == x : U32}:
  match x:
    case U32{+w}: E.widen.roundtrip(U32{w})

def positive(+a: Word(64n),+q: Word(64n),+r: U32,+n: U32,
  e: {I.Int.divmod(64n,True{},a,day_word()) == (q,V.bits(T.i64(r))) : Word(64n) & Word(64n)},
  sn: {I.Int.msb(64n,V.bits(T.i64(r))) == False{} : Bool}) ->
  {run(a,day_word(),n) == T.DateTime.at(T.Date.of_days(I.I64{q}),r,n) : Maybe<&2,T.DateTime>}:
  +rem = V.bits(T.i64(r))
  +k = T.DateTime.floor(I.I64.is_neg(I.I64{rem}),I.I64{q},I.I64{rem},n)
  +out = T.DateTime.at(T.Date.of_days(I.I64{q}),r,n)
  Equal.trans(Maybe<&2,T.DateTime>,run(a,day_word(),n),k,out,apply(a,day_word(),q,rem,n,e),
    (%Equal.sym(Bool,I.Int.msb(64n,rem),False{},sn) : {T.DateTime.floor(_,I.I64{q},I.I64{rem},n) == out : Maybe<&2,T.DateTime>};
     Equal.cong(U32,Maybe<&2,T.DateTime>,v => T.DateTime.at(T.Date.of_days(I.I64{q}),v,n),I.I64.to_u32(I.I64{rem}),r,widen_narrow(r))))

def rest(+r: Word(64n),+s: U32,eq: {Word.add(64n,r,day_word()) == V.bits(T.i64(s)) : Word(64n)}) ->
  {U32.add(I.I64.to_u32(I.I64{r}),86400) == s : U32}:
  +b = day_word()
  +t = I.I64.to_u32(I.I64{r})
  %E.widen.roundtrip(86400) : {U32.add(t,_) == s : U32}
  %Narrow.add(r,b) : {_ == s : U32}
  %Equal.sym(Word(64n),Word.add(64n,r,b),V.bits(T.i64(s)),eq) : {I.I64.to_u32(I.I64{_}) == s : U32}
  widen_narrow(s)

def negative(+a: Word(64n),+q: Word(64n),+r: Word(64n),+d: Word(64n),+s: U32,+n: U32,
  e: {I.Int.divmod(64n,True{},a,day_word()) == (q,r) : Word(64n) & Word(64n)},
  sg: {I.Int.msb(64n,r) == True{} : Bool},dq: {Word.sub(64n,q,one_word()) == d : Word(64n)},
  rs: {Word.add(64n,r,day_word()) == V.bits(T.i64(s)) : Word(64n)}) ->
  {run(a,day_word(),n) == T.DateTime.at(T.Date.of_days(I.I64{d}),s,n) : Maybe<&2,T.DateTime>}:
  +k = T.DateTime.floor(I.I64.is_neg(I.I64{r}),I.I64{q},I.I64{r},n)
  +dest = T.DateTime.at(T.Date.of_days(I.I64{d}),s,n)
  Equal.trans(Maybe<&2,T.DateTime>,run(a,day_word(),n),k,dest,apply(a,day_word(),q,r,n,e),
    (%Equal.sym(Bool,I.Int.msb(64n,r),True{},sg) : {T.DateTime.floor(_,I.I64{q},I.I64{r},n) == dest : Maybe<&2,T.DateTime>};
     %Equal.sym(Word(64n),Word.sub(64n,q,one_word()),d,dq) :
       {T.DateTime.at(T.Date.of_days(I.I64{_}),U32.add(I.I64.to_u32(I.I64{r}),86400),n) == dest : Maybe<&2,T.DateTime>};
     Equal.cong(U32,Maybe<&2,T.DateTime>,v => T.DateTime.at(T.Date.of_days(I.I64{d}),v,n),U32.add(I.I64.to_u32(I.I64{r}),86400),s,rest(r,s,rs))))
