import Base
import ./netip.bend as Netip
import ./show-roundtrip-proof.bend as Address
import ./show-string-proof.bend as S
import ./show-v4-proof.bend as V4
import ./show-octet-proof.bend as Octet
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def valid(+p: Netip.Prefix) -> Bool:
  match p:
    case Netip.Prefix{Netip.V4{w}, bits}:
      U32.is_le(bits, 32)
    case Netip.Prefix{Netip.V6{a, b, c, d}, bits}:
      U32.is_le(bits, 128)



def limit(+a: Netip.Addr, +n: U32, h: {valid(Netip.Prefix{a, n}) == True{} : Bool}) ->
  {Netip.prefix.limit(a, n) == Some{Netip.Prefix{a, n}} : Maybe<&2, Netip.Prefix>}:
  match a:
    case Netip.V4{+w}:
      Equal.cong(Bool, Maybe<&2, Netip.Prefix>, b => Bool.pick(Maybe<&2, Netip.Prefix>, b, Some{Netip.Prefix{Netip.V4{w}, n}}, None{}),
        U32.is_le(n, 32), True{}, h)
    case Netip.V6{+w, +x, +y, +z}:
      Equal.cong(Bool, Maybe<&2, Netip.Prefix>, b => Bool.pick(Maybe<&2, Netip.Prefix>, b, Some{Netip.Prefix{Netip.V6{w, x, y, z}, n}}, None{}),
        U32.is_le(n, 128), True{}, h)

def bound(+n: U32, +k: U32, h: {U32.is_le(n, k) == True{} : Bool}, hn: N.le(U32.to_nat(k), 255n)) ->
  {U32.is_le(n, 255) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(n, 255), Nat.is_le(U32.to_nat(n), 255n), L.u32_is_le_nat(n, 255)) : {_ == True{} : Bool}
  N.le_trans(U32.to_nat(n), U32.to_nat(k), 255n, (%L.u32_is_le_nat(n, k) : {_ == True{} : Bool}; h), hn)

def fits(+a: Netip.Addr, +n: U32, h: {valid(Netip.Prefix{a, n}) == True{} : Bool}) -> {U32.is_le(n, 255) == True{} : Bool}:
  match a:
    case Netip.V4{w}:
      bound(n, 32, h, {==})
    case Netip.V6{a, b, c, d}:
      bound(n, 128, h, {==})

def slash(+st: Netip.State, +f: Netip.Field, +g: Netip.Field) ->
  {Netip.prefix.finish((Netip.slash(st, f), g)) == Netip.prefix.addr(Netip.finish(st, f), g) : Maybe<&2, Netip.Prefix>}:
  match st:
    case Netip.Groups{w}:
      {==}
    case Netip.Leading{}:
      {==}
    case Netip.Dots{w, n, a, b, c}:
      {==}
    case Netip.Width{prev, last}:
      {==}
    case Netip.Bad{}:
      {==}

def suffix(+u: Netip.Cursor(), +n: U32) ->
  {Netip.prefix.finish(Netip.scan(SCon{Chr{47}, U32.show(n)}, u)) == Netip.prefix.addr(Netip.address(u), S.field(U32.show(n))) : Maybe<&2, Netip.Prefix>}:
  (+st, +f) = u
  +s = U32.show(n)
  +q = Netip.slash(st, f)
  %Equal.sym(Netip.Cursor(), Netip.scan(s, (q, Netip.Blank{})), (q, S.field(s)), V4.digits(n, q)) :
    {Netip.prefix.finish(_) == Netip.prefix.addr(Netip.finish(st, f), S.field(s)) : Maybe<&2, Netip.Prefix>}
  slash(st, f, S.field(s))

def parse(+a: Netip.Addr, +n: U32, +good: {valid(Netip.Prefix{a, n}) == True{} : Bool}) ->
  {Netip.prefix.parse(Netip.prefix.show(Netip.Prefix{a, n})) == Some{Netip.Prefix{a, n}} : Maybe<&2, Netip.Prefix>}:
  +s = Netip.show(a)
  +t = U32.show(n)
  +u = Netip.read(s)
  +tail : String = SCon{Chr{47}, t}
  %Equal.sym(Netip.Cursor(), Netip.read(s ++ tail), Netip.scan(tail, u), S.append.scan(s, tail, (Netip.Groups{Netip.start()}, Netip.Blank{}))) :
    {Netip.prefix.finish(_) == Some{Netip.Prefix{a, n}} : Maybe<&2, Netip.Prefix>}
  %Equal.sym(Maybe<&2, Netip.Prefix>, Netip.prefix.finish(Netip.scan(tail, u)), Netip.prefix.addr(Netip.address(u), S.field(t)), suffix(u, n)) :
    {_ == Some{Netip.Prefix{a, n}} : Maybe<&2, Netip.Prefix>}
  %Equal.sym(Maybe<&2, Netip.Addr>, Netip.parse(s), Some{a}, Address.parse(a)) :
    {Netip.prefix.addr(_, S.field(t)) == Some{Netip.Prefix{a, n}} : Maybe<&2, Netip.Prefix>}
  %Equal.sym(Maybe<&2, U32>, Octet.octet(t), Some{n}, Octet.parse(n, fits(a, n, good))) :
    {Netip.prefix.number(a, _) == Some{Netip.Prefix{a, n}} : Maybe<&2, Netip.Prefix>}
  limit(a, n, good)

def roundtrip(+p: Netip.Prefix, width: {valid(p) == True{} : Bool}) -> {Netip.prefix.parse(Netip.prefix.show(p)) == Some{p} : Maybe<&2, Netip.Prefix>}:
  match p:
    case Netip.Prefix{+a, +n}:
      parse(a, n, width)
