import Base
import ./pure.bend as T
import ./timestamp-word-value-proof.bend as V
import bend-kit-int@0.3.2.0/int.bend as I
import ../int/word-model.bend as M
import ./word64-proof.bend as B64

def run(+a: Word(64n),+b: Word(64n),+n: U32) -> Maybe<&2,T.DateTime>:
  +q : I.I64 = B64.of(M.Int.div(64n,True{},a,b))
  +r : I.I64 = B64.of(M.Int.mod(64n,True{},a,b))
  T.DateTime.floor(I.I64.is_neg(r),q,r,n)

def apply(+a: Word(64n),+b: Word(64n),+q: Word(64n),+r: Word(64n),+n: U32,
  e: {M.Int.divmod(64n,True{},a,b) == (q,r) : Word(64n) & Word(64n)}) ->
  {run(a,b,n) == T.DateTime.floor(I.I64.is_neg(B64.of(r)),B64.of(q),B64.of(r),n) : Maybe<&2,T.DateTime>}:
  %Equal.sym(Word(64n) & Word(64n),M.Int.divmod(64n,True{},a,b),(q,r),e) :
    {T.DateTime.floor(I.I64.is_neg(B64.of(M.Int.snd(64n,_))),B64.of(M.Int.fst(64n,_)),B64.of(M.Int.snd(64n,_)),n) == T.DateTime.floor(I.I64.is_neg(B64.of(r)),B64.of(q),B64.of(r),n) : Maybe<&2,T.DateTime>}
  {==}

def day_word() -> Word(64n): V.bits(T.i64(86400))
def one_word() -> Word(64n): V.bits(T.i64(1))

def widen_narrow(+x: U32) -> {I.I64.to_u32(B64.of(V.bits(T.i64(x)))) == x : U32}:
  %Equal.sym(I.I64,B64.of(V.bits(T.i64(x))),T.i64(x),B64.of_bits(T.i64(x))) : {I.I64.to_u32(_) == x : U32}
  {==}

def positive(+a: Word(64n),+q: Word(64n),+r: U32,+n: U32,
  e: {M.Int.divmod(64n,True{},a,day_word()) == (q,V.bits(T.i64(r))) : Word(64n) & Word(64n)},
  sn: {M.Int.msb(64n,V.bits(T.i64(r))) == False{} : Bool}) ->
  {run(a,day_word(),n) == T.DateTime.at(T.Date.of_days(B64.of(q)),r,n) : Maybe<&2,T.DateTime>}:
  +rem = V.bits(T.i64(r))
  +k = T.DateTime.floor(I.I64.is_neg(B64.of(rem)),B64.of(q),B64.of(rem),n)
  +out = T.DateTime.at(T.Date.of_days(B64.of(q)),r,n)
  Equal.trans(Maybe<&2,T.DateTime>,run(a,day_word(),n),k,out,apply(a,day_word(),q,rem,n,e),
    (%Equal.sym(Bool,I.I64.is_neg(B64.of(rem)),False{},Equal.trans(Bool,I.I64.is_neg(B64.of(rem)),M.Int.msb(64n,rem),False{},B64.is_neg(rem),sn)) : {T.DateTime.floor(_,B64.of(q),B64.of(rem),n) == out : Maybe<&2,T.DateTime>};
     Equal.cong(U32,Maybe<&2,T.DateTime>,v => T.DateTime.at(T.Date.of_days(B64.of(q)),v,n),I.I64.to_u32(B64.of(rem)),r,widen_narrow(r))))

def rest(+r: Word(64n),+s: U32,eq: {Word.add(64n,r,day_word()) == V.bits(T.i64(s)) : Word(64n)}) ->
  {U32.add(I.I64.to_u32(B64.of(r)),86400) == s : U32}:
  +b = day_word()
  +t = I.I64.to_u32(B64.of(r))
  %widen_narrow(86400) : {U32.add(t,_) == s : U32}
  %B64.low_add(B64.of(r),B64.of(b)) : {_ == s : U32}
  %B64.add_of(r,b) : {I.I64.to_u32(_) == s : U32}
  %Equal.sym(Word(64n),Word.add(64n,r,b),V.bits(T.i64(s)),eq) : {I.I64.to_u32(B64.of(_)) == s : U32}
  widen_narrow(s)

def negative(+a: Word(64n),+q: Word(64n),+r: Word(64n),+d: Word(64n),+s: U32,+n: U32,
  e: {M.Int.divmod(64n,True{},a,day_word()) == (q,r) : Word(64n) & Word(64n)},
  sg: {M.Int.msb(64n,r) == True{} : Bool},dq: {Word.sub(64n,q,one_word()) == d : Word(64n)},
  rs: {Word.add(64n,r,day_word()) == V.bits(T.i64(s)) : Word(64n)}) ->
  {run(a,day_word(),n) == T.DateTime.at(T.Date.of_days(B64.of(d)),s,n) : Maybe<&2,T.DateTime>}:
  +k = T.DateTime.floor(I.I64.is_neg(B64.of(r)),B64.of(q),B64.of(r),n)
  +dest = T.DateTime.at(T.Date.of_days(B64.of(d)),s,n)
  Equal.trans(Maybe<&2,T.DateTime>,run(a,day_word(),n),k,dest,apply(a,day_word(),q,r,n,e),
    (%Equal.sym(Bool,I.I64.is_neg(B64.of(r)),True{},Equal.trans(Bool,I.I64.is_neg(B64.of(r)),M.Int.msb(64n,r),True{},B64.is_neg(r),sg)) :
       {T.DateTime.floor(_,B64.of(q),B64.of(r),n) == dest : Maybe<&2,T.DateTime>};
     %Equal.sym(I.I64,I.I64.sub(B64.of(q),T.i64(1)),B64.of(Word.sub(64n,q,one_word())),B64.sub_right(q,T.i64(1))) :
       {T.DateTime.at(T.Date.of_days(_),U32.add(I.I64.to_u32(B64.of(r)),86400),n) == dest : Maybe<&2,T.DateTime>};
     %Equal.sym(Word(64n),Word.sub(64n,q,one_word()),d,dq) :
       {T.DateTime.at(T.Date.of_days(B64.of(_)),U32.add(I.I64.to_u32(B64.of(r)),86400),n) == dest : Maybe<&2,T.DateTime>};
     Equal.cong(U32,Maybe<&2,T.DateTime>,v => T.DateTime.at(T.Date.of_days(B64.of(d)),v,n),U32.add(I.I64.to_u32(B64.of(r)),86400),s,rest(r,s,rs))))

# of_instant divides the seconds of an instant by the seconds of a day.
def projections(qr: I.W64 & I.W64,+n: U32) ->
  {T.DateTime.split(qr,n) == T.DateTime.floor(I.I64.is_neg(I.I64{I.W64.snd(qr)}),I.I64{I.W64.fst(qr)},I.I64{I.W64.snd(qr)},n) : Maybe<&2,T.DateTime>}:
  (q,r) = qr
  {==}

def split(+v: I.I64,+n: U32) ->
  {T.DateTime.of_instant(T.Instant{v,n}) == T.DateTime.floor(I.I64.is_neg(I.I64.mod(v,T.i64(86400))),I.I64.div(v,T.i64(86400)),I.I64.mod(v,T.i64(86400)),n) : Maybe<&2,T.DateTime>}:
  match v:
    case I.I64{x}: projections(I.W64.divmod(True{},x,I.W64{0,86400}),n)

def instant(+v: I.I64,+n: U32) -> {T.DateTime.of_instant(T.Instant{v,n}) == run(V.bits(v),day_word(),n) : Maybe<&2,T.DateTime>}:
  +p = T.i64(86400)
  +q = I.I64.div(v,p)
  +r = I.I64.mod(v,p)
  %B64.result(q,M.Int.div(64n,True{},V.bits(v),day_word()),B64.div(v,p)) :
    {T.DateTime.of_instant(T.Instant{v,n}) == T.DateTime.floor(I.I64.is_neg(B64.of(M.Int.mod(64n,True{},V.bits(v),day_word()))),_,B64.of(M.Int.mod(64n,True{},V.bits(v),day_word())),n) : Maybe<&2,T.DateTime>}
  %B64.result(r,M.Int.mod(64n,True{},V.bits(v),day_word()),B64.mod(v,p)) :
    {T.DateTime.of_instant(T.Instant{v,n}) == T.DateTime.floor(I.I64.is_neg(_),q,_,n) : Maybe<&2,T.DateTime>}
  split(v,n)
