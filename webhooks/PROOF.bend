import Base
import ./LAWS.bend as Laws
import ./pure.bend as W
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/canonical-model.bend as B
import bend-kit-time@0.3.0.6/pure.bend as Time
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./decimal-proof.bend as Decimal
import ./window.bend as Window
import ./window-proof.bend as WindowProof

def fresh_result(c: Cmp) ->
    {Laws.fresh(W.window.pick(Cmp.is_gt(c),Cmp.is_lt(c))) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def Laws.window_exact(tol,now,ns,t):
  +c = Window.check(tol,now,t)
  Equal.trans(Bool,Laws.fresh(W.window(tol,Time.Instant{now,ns},t)),Cmp.is_eq(c),
    Nat.is_le(Laws.distance(Laws.rank(now),Laws.rank(t)),U32.to_nat(tol)),fresh_result(c),WindowProof.exact(tol,now,t))

def Laws.timestamp_decimal_roundtrip(w, nonnegative, representable):
  Decimal.timestamp(w,nonnegative,representable)

def HeaderResult() -> Type:
  Result<&1,&1,W.Err,String & String & List<&2,String>>

def checked(+tol: U32, +now: Time.Instant, +id: String, +ts: String, +sig: String, +t: Int.I64,
    a: {W.id.check(id) == Done{Unit{}} : Result<&1,&1,W.Err,Unit>},
    b: {W.ts.read(ts) == Done{t} : Result<&1,&1,W.Err,Int.I64>},
    c: {W.window(tol,now,t) == Done{Unit{}} : Result<&1,&1,W.Err,Unit>}) ->
    {W.std.checked(tol,now,id,ts,sig) == Done{(id,id ++ "." ++ ts ++ ".",W.std.sigs(String.split(sig,' ')))} : HeaderResult}:
  -out : String & String & List<&2,String> = (id,id ++ "." ++ ts ++ ".",W.std.sigs(String.split(sig,' ')))
  %Equal.sym(Result<&1,&1,W.Err,Unit>,W.id.check(id),Done{Unit{}},a) :
    {Result.bind(&1,&1,W.Err,Unit,String & String & List<&2,String>,_,
      u => Result.bind(&1,&1,W.Err,Int.I64,String & String & List<&2,String>,W.ts.read(ts),
        n => Result.bind(&1,&1,W.Err,Unit,String & String & List<&2,String>,W.window(tol,now,n),w => Done{out}))) == Done{out} : HeaderResult}
  %Equal.sym(Result<&1,&1,W.Err,Int.I64>,W.ts.read(ts),Done{t},b) :
    {Result.bind(&1,&1,W.Err,Int.I64,String & String & List<&2,String>,_,
      n => Result.bind(&1,&1,W.Err,Unit,String & String & List<&2,String>,W.window(tol,now,n),w => Done{out})) == Done{out} : HeaderResult}
  %Equal.sym(Result<&1,&1,W.Err,Unit>,W.window(tol,now,t),Done{Unit{}},c) :
    {Result.bind(&1,&1,W.Err,Unit,String & String & List<&2,String>,_,w => Done{out}) == Done{out} : HeaderResult}
  {==}

def signed_headers(+tol: U32, +now: Time.Instant, +id: String, +ts: String, +sig: String) ->
    {W.std.check(tol,now,W.sign.headers(id,ts,sig)) == W.std.checked(tol,now,id,ts,"v1," ++ sig) : HeaderResult}:
  {==}

def frame_agreement(+id: String,+ts: String,+sig: String,+t: Int.I64,+now: Time.Instant,+tol: U32,body: Bytes.Bytes,
    good_id: {W.id.check(id) == Done{Unit{}} : Result<&1,&1,W.Err,Unit>},
    readback: {W.ts.read(ts) == Done{t} : Result<&1,&1,W.Err,Int.I64>},
    fresh: {W.window(tol,now,t) == Done{Unit{}} : Result<&1,&1,W.Err,Unit>}) ->
    {Laws.verified_frame(W.std.check(tol,now,W.sign.headers(id,ts,sig)),body) ==
      Done{W.sign.frame(id,ts,body)} : Result<&1,&1,W.Err,Bytes.Bytes>}:
  %Equal.sym(HeaderResult,W.std.check(tol,now,W.sign.headers(id,ts,sig)),
      W.std.checked(tol,now,id,ts,"v1," ++ sig),signed_headers(tol,now,id,ts,sig)) :
    {Laws.verified_frame(_,body) == Done{W.sign.frame(id,ts,body)} : Result<&1,&1,W.Err,Bytes.Bytes>}
  %Equal.sym(HeaderResult,W.std.checked(tol,now,id,ts,"v1," ++ sig),
      Done{(id,id ++ "." ++ ts ++ ".",W.std.sigs(String.split("v1," ++ sig,' ')))},
      checked(tol,now,id,ts,"v1," ++ sig,t,good_id,readback,fresh)) :
    {Laws.verified_frame(_,body) == Done{W.sign.frame(id,ts,body)} : Result<&1,&1,W.Err,Bytes.Bytes>}
  {==}

def Laws.sign_verify_frame(id,t,ts,sig,now,tol,body,good_id,prepared,readback,in_window):
  %Equal.sym(Result<&1,&1,W.Err,String & String>,W.sign.check(id,t),Done{(id,ts)},prepared) :
    {Laws.verified_frame(W.std.check(tol,now,W.sign.headers(id,ts,sig)),body) ==
      Laws.signed_frame(_,body) : Result<&1,&1,W.Err,Bytes.Bytes>}
  frame_agreement(id,ts,sig,t,now,tol,body,good_id,readback,in_window)

def digit_parts(+s: String, +c: U32,
    +range: {Bool.and(U32.is_le(48,c),U32.is_le(c,57)) == True{} : Bool},
    rest: Laws.AsciiDigits(s)) -> Laws.AsciiDigits(SCon{Chr{c},s}):
  (B.and_left(U32.is_le(48,c),U32.is_le(c,57),range),
    (B.and_right(U32.is_le(48,c),U32.is_le(c,57),range),rest))

def digits(s: String, e: {W.digits(s) == True{} : Bool}) -> Laws.AsciiDigits(s):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+c},+tail}:
      +range = Bool.and(U32.is_le(48,c),U32.is_le(c,57))
      +both = e
      digit_parts(tail,c,B.and_left(range,W.digits(tail),both),digits(tail,B.and_right(range,W.digits(tail),both)))

def ts_done(r: Result<&1,&1,W.Err,Int.I64>) -> Bool:
  match r:
    case Done{t}: True{}
    case Fail{e}: False{}

def accepted_syntax(ok: Bool, -m: Maybe<&2,Int.I64>, -t: Int.I64,
    e: {W.ts.some(ok,m) == Done{t} : Result<&1,&1,W.Err,Int.I64>}) -> {ok == True{} : Bool}:
  match ok:
    case True{}: {==}
    case False{}:
      Equal.cong(Result<&1,&1,W.Err,Int.I64>,Bool,ts_done,Fail{W.BadTimestamp{}},Done{t},e)

def length_parts(+n: Nat, +h: {Bool.and(Nat.is_lt(0n,n),Nat.is_le(n,18n)) == True{} : Bool}) ->
    N.lt(0n,n) & N.le(n,18n):
  (B.and_left(Nat.is_lt(0n,n),Nat.is_le(n,18n),h),B.and_right(Nat.is_lt(0n,n),Nat.is_le(n,18n),h))

def syntax_parts(+s: String, length: N.lt(0n,String.length(s)) & N.le(String.length(s),18n), ds: Laws.AsciiDigits(s)) ->
    N.lt(0n,String.length(s)) & N.le(String.length(s),18n) & Laws.AsciiDigits(s):
  (nonempty,at_most) = length
  (nonempty,(at_most,ds))

def syntax(+s: String, +h: {Bool.and(Bool.and(Nat.is_lt(0n,String.length(s)),Nat.is_le(String.length(s),18n)),W.digits(s)) == True{} : Bool}) ->
    N.lt(0n,String.length(s)) & N.le(String.length(s),18n) & Laws.AsciiDigits(s):
  +n = String.length(s)
  +length_ok = Bool.and(Nat.is_lt(0n,n),Nat.is_le(n,18n))
  syntax_parts(s,length_parts(n,B.and_left(length_ok,W.digits(s),h)),digits(s,B.and_right(length_ok,W.digits(s),h)))

def Laws.timestamp_syntax(s,t,accepted):
  +n = String.length(s)
  syntax(s,accepted_syntax(Bool.and(Bool.and(Nat.is_lt(0n,n),Nat.is_le(n,18n)),W.digits(s)),Int.I64.read(s),t,accepted))

def Laws.window_extremes_keep_direction():
  ({==},{==})

def Laws.id_empty():
  {==}

def Laws.id_dot():
  {==}

def Laws.std_sigs():
  {==}

def Laws.std_frame_rotated():
  {==}

def Laws.std_missing_id():
  {==}

def Laws.std_missing_signature():
  {==}

def Laws.std_bad_id():
  {==}

def Laws.std_bad_timestamp():
  {==}

def Laws.std_too_old():
  {==}

def Laws.std_too_new():
  {==}

def Laws.sign_check_negative():
  {==}

def Laws.sign_rejects_out_of_range_timestamp():
  {==}

def Laws.sign_check_bad_id():
  {==}

def Laws.stripe_frame():
  {==}

def Laws.stripe_no_t():
  {==}

def Laws.stripe_two_t():
  {==}

def Laws.stripe_too_old():
  {==}

def Laws.stripe_too_new():
  {==}

def Laws.stripe_missing():
  {==}

def Laws.github_frame():
  {==}

def Laws.github_no_prefix():
  {==}

def Laws.github_missing():
  {==}
