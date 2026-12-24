import Base
import ./pure.bend as W
import bend-kit-time@0.5.0.0/pure.bend as Time
import bend-kit-int@0.3.0.0/int.bend as Int
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
import ../int/LAWS.bend as IntModel

def rank(t: Int.I64) -> Nat:
  match t:
    case Int.I64{Int.W64{U32{hi},lo}}: Nat.add(U32.to_nat(lo),Int.W64.scale(32n,IntModel.signed_rank(31n,hi)))

def distance(+a: Nat, +b: Nat) -> Nat:
  Nat.add(Nat.sub(a,b),Nat.sub(b,a))

def fresh(r: Result<&1,&1,W.Err,Unit>) -> Bool:
  match r:
    case Done{u}: True{}
    case Fail{e}: False{}

# Signed ranks differ by exactly the same amount as the underlying Unix seconds.
law window_exact:
  for +tol: U32
  for +now: Int.I64
  for +ns: U32
  for +t: Int.I64
  {fresh(W.window(tol,Time.Instant{now,ns},t)) == Nat.is_le(distance(rank(now),rank(t)),U32.to_nat(tol)) : Bool}

# The signing reader and writer agree throughout the admitted Unix-second range.
law timestamp_decimal_roundtrip:
  for +w: Int.W64
  for nonnegative: {Int.I64.is_neg(Int.I64{w}) == False{} : Bool}
  for representable: N.lt(Int.W64.to_nat(w),Nat.pow(10n,18n))
  {W.ts.read(Int.I64.show(Int.I64{w})) == Done{Int.I64{w}} : Result<&1,&1,W.Err,Int.I64>}

def verified_frame(r: Result<&1,&1,W.Err,String & String & List<&2,String>>, body: Bytes.Bytes) -> Result<&1,&1,W.Err,Bytes.Bytes>:
  match r:
    case Fail{e}: Fail{e}
    case Done{(id,prefix,sigs)}: Done{W.verify.frame(prefix,body)}

def signed_frame(r: Result<&1,&1,W.Err,String & String>, body: Bytes.Bytes) -> Result<&1,&1,W.Err,Bytes.Bytes>:
  match r:
    case Fail{e}: Fail{e}
    case Done{(id,ts)}: Done{W.sign.frame(id,ts,body)}

# Under the header and freshness checks, the signer and verifier MAC the same octets.
# No assumption about the body or the MAC value is needed.
law sign_verify_frame:
  for +id: String
  for +t: Int.I64
  for +ts: String
  for +sig: String
  for +now: Time.Instant
  for +tol: U32
  for body: Bytes.Bytes
  for good_id: {W.id.check(id) == Done{Unit{}} : Result<&1,&1,W.Err,Unit>}
  for prepared: {W.sign.check(id,t) == Done{(id,ts)} : Result<&1,&1,W.Err,String & String>}
  for readback: {W.ts.read(ts) == Done{t} : Result<&1,&1,W.Err,Int.I64>}
  for in_window: {W.window(tol,now,t) == Done{Unit{}} : Result<&1,&1,W.Err,Unit>}
  {verified_frame(W.std.check(tol,now,W.sign.headers(id,ts,sig)),body) ==
    signed_frame(W.sign.check(id,t),body) : Result<&1,&1,W.Err,Bytes.Bytes>}

def AsciiDigits(s: String) -> Type:
  match s:
    case SNil{}: Unit
    case SCon{Chr{+c},tail}:
      {U32.is_le(48,c) == True{} : Bool} & {U32.is_le(c,57) == True{} : Bool} & AsciiDigits(tail)

law timestamp_syntax:
  for +s: String
  for t: Int.I64
  for accepted: {W.ts.read(s) == Done{t} : Result<&1,&1,W.Err,Int.I64>}
  N.lt(0n,String.length(s)) & N.le(String.length(s),18n) & AsciiDigits(s)

def verdict(old: Bool, ahead: Bool) -> Result<&1,&1,W.Err,Unit>:
  match old ahead:
    case True{} _: Fail{W.TooOld{}}
    case False{} True{}: Fail{W.TooNew{}}
    case False{} False{}: Done{Unit{}}

# TooOld exactly when now - t > tol, and TooNew exactly when t - now > tol.
law window_direction:
  for +tol: U32
  for +now: Int.I64
  for +ns: U32
  for +t: Int.I64
  {W.window(tol,Time.Instant{now,ns},t) ==
    verdict(Nat.is_gt(Nat.sub(rank(now),rank(t)),U32.to_nat(tol)),Nat.is_gt(Nat.sub(rank(t),rank(now)),U32.to_nat(tol))) : Result<&1,&1,W.Err,Unit>}
