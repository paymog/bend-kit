import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./text-magnitude-proof.bend as Text

def expand(q: B.Mag.Quads) -> M.Limbs:
  match q:
    case B.End{}: Nil{}
    case B.Quad{a,b,c,d,t}: a <> b <> c <> d <> expand(t)

def unpack0(+q: B.Mag.Quads) ->
  {B.Mag.unpack0(q) == B.Mag.group(expand(q)) : M.Limbs}:
  match q:
    case B.End{}: {==}
    case B.Quad{+a,+b,+c,+d,+t}:
      Equal.cong(M.Limbs,M.Limbs,r => B.Mag.four(a,b,c,d) <> r,
        B.Mag.unpack0(t),B.Mag.group(expand(t)),unpack0(t))

def unpack1(+q: B.Mag.Quads,+x: U32) ->
  {B.Mag.unpack1(q,x) == B.Mag.group(x <> expand(q)) : M.Limbs}:
  match q:
    case B.End{}: {==}
    case B.Quad{+a,+b,+c,+d,+t}:
      Equal.cong(M.Limbs,M.Limbs,r => B.Mag.four(x,a,b,c) <> r,
        B.Mag.unpack1(t,d),B.Mag.group(d <> expand(t)),unpack1(t,d))

def unpack2(+q: B.Mag.Quads,+x: U32,+y: U32) ->
  {B.Mag.unpack2(q,x,y) == B.Mag.group(x <> y <> expand(q)) : M.Limbs}:
  match q:
    case B.End{}: {==}
    case B.Quad{+a,+b,+c,+d,+t}:
      Equal.cong(M.Limbs,M.Limbs,r => B.Mag.four(x,y,a,b) <> r,
        B.Mag.unpack2(t,c,d),B.Mag.group(c <> d <> expand(t)),unpack2(t,c,d))

def unpack3(+q: B.Mag.Quads,+x: U32,+y: U32,+z: U32) ->
  {B.Mag.unpack3(q,x,y,z) == B.Mag.group(x <> y <> z <> expand(q)) : M.Limbs}:
  match q:
    case B.End{}: {==}
    case B.Quad{+a,+b,+c,+d,+t}:
      Equal.cong(M.Limbs,M.Limbs,r => B.Mag.four(x,y,z,a) <> r,
        B.Mag.unpack3(t,b,c,d),B.Mag.group(b <> c <> d <> expand(t)),unpack3(t,b,c,d))

def scan(+s: String,+ok: Bool,+q: B.Mag.Quads) ->
  {B.Mag.scan(s,ok,q) == Text.decoded(B.Mag.digits(s,ok,expand(q))) : Bool & M.Limbs}:
  match s:
    case SNil{}:
      +v = ok
      Equal.cong(M.Limbs,Bool & M.Limbs,r => (v,r),B.Mag.unpack0(q),B.Mag.group(expand(q)),unpack0(q))
    case SCon{Chr{+a},SNil{}}:
      +w = (a - 48 : U32)
      +v = Bool.and(ok,U32.is_lt(w,10))
      Equal.cong(M.Limbs,Bool & M.Limbs,r => (v,r),B.Mag.unpack1(q,w),B.Mag.group(w <> expand(q)),unpack1(q,w))
    case SCon{Chr{+a},SCon{Chr{+b},SNil{}}}:
      +w = (a - 48 : U32)
      +x = (b - 48 : U32)
      +v = Bool.and(Bool.and(ok,U32.is_lt(w,10)),U32.is_lt(x,10))
      Equal.cong(M.Limbs,Bool & M.Limbs,r => (v,r),B.Mag.unpack2(q,x,w),B.Mag.group(x <> w <> expand(q)),unpack2(q,x,w))
    case SCon{Chr{+a},SCon{Chr{+b},SCon{Chr{+c},SNil{}}}}:
      +w = (a - 48 : U32)
      +x = (b - 48 : U32)
      +y = (c - 48 : U32)
      +v = Bool.and(Bool.and(Bool.and(ok,U32.is_lt(w,10)),U32.is_lt(x,10)),U32.is_lt(y,10))
      Equal.cong(M.Limbs,Bool & M.Limbs,r => (v,r),B.Mag.unpack3(q,y,x,w),B.Mag.group(y <> x <> w <> expand(q)),unpack3(q,y,x,w))
    case SCon{Chr{+a},SCon{Chr{+b},SCon{Chr{+c},SCon{Chr{+d},+t}}}}:
      +w = (a - 48 : U32)
      +x = (b - 48 : U32)
      +y = (c - 48 : U32)
      +z = (d - 48 : U32)
      scan(t,Bool.and(Bool.and(Bool.and(Bool.and(ok,U32.is_lt(w,10)),U32.is_lt(x,10)),U32.is_lt(y,10)),U32.is_lt(z,10)),B.Quad{z,y,x,w,q})
