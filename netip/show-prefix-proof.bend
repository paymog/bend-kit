import Base
import ./netip.bend as Netip
import ./show-roundtrip-proof.bend as Address
import ./v6-roundtrip-proof.bend as V6
import ./show-string-proof.bend as S
import ./show-digit-proof.bend as Digit
import ./show-octet-proof.bend as Octet
import ../bytes/decimal-proof.bend as D
import bend-mathlib@0.8.0.0/bool.bend as B

def valid(+p: Netip.Prefix) -> Bool:
  match p:
    case Netip.Prefix{Netip.V4{w}, bits}:
      U32.is_le(bits, 32)
    case Netip.Prefix{Netip.V6{a, b, c, d}, bits}:
      U32.is_le(bits, 128)

def order.eq(c: Cmp, h: {Cmp.is_eq(c) == True{} : Bool}) -> {c == EQ{} : Cmp}:
  match c:
    case LT{}:
      Empty.absurd({LT{} == EQ{} : Cmp}, B.false_ne_true()(h))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({GT{} == EQ{} : Cmp}, B.false_ne_true()(h))

def order.refl(+s: String) -> {String.order(s, s) == EQ{} : Cmp}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      %Equal.sym(Cmp, U32.cmp(c, c), EQ{}, order.eq(U32.cmp(c, c), D.eq_refl(c))) : {String.order.go(t, t, _) == EQ{} : Cmp}
      order.refl(t)

def eq.refl(+s: String) -> {String.eq(s, s) == True{} : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), String.order(s, s), EQ{}, order.refl(s))

def limit(+a: Netip.Addr, +n: U32, h: {valid(Netip.Prefix{a, n}) == True{} : Bool}) ->
  {Netip.prefix.limit(a, n) == Some{Netip.Prefix{a, n}} : Maybe<&2, Netip.Prefix>}:
  match a:
    case Netip.V4{+w}:
      Equal.cong(Bool, Maybe<&2, Netip.Prefix>, b => Bool.pick(Maybe<&2, Netip.Prefix>, b, Some{Netip.Prefix{Netip.V4{w}, n}}, None{}),
        U32.is_le(n, 32), True{}, h)
    case Netip.V6{+w, +x, +y, +z}:
      Equal.cong(Bool, Maybe<&2, Netip.Prefix>, b => Bool.pick(Maybe<&2, Netip.Prefix>, b, Some{Netip.Prefix{Netip.V6{w, x, y, z}, n}}, None{}),
        U32.is_le(n, 128), True{}, h)

def parse.number(+a: Netip.Addr, +n: U32, h: {valid(Netip.Prefix{a, n}) == True{} : Bool}) ->
  {Netip.prefix.number(a, U32.show(n), U32.read(U32.show(n))) == Some{Netip.Prefix{a, n}} : Maybe<&2, Netip.Prefix>}:
  +s = U32.show(n)
  %Equal.sym(Maybe<&2, U32>, U32.read(s), Some{n}, Octet.number(n)) : {Netip.prefix.number(a, s, _) == Some{Netip.Prefix{a, n}} : Maybe<&2, Netip.Prefix>}
  %Equal.sym(Bool, Netip.prefix.digits(s), True{}, Digit.show.digits(n)) : {Netip.prefix.valid(a, n, Bool.and(_, String.eq(s, s))) == Some{Netip.Prefix{a, n}} : Maybe<&2, Netip.Prefix>}
  %Equal.sym(Bool, String.eq(s, s), True{}, eq.refl(s)) : {Netip.prefix.valid(a, n, _) == Some{Netip.Prefix{a, n}} : Maybe<&2, Netip.Prefix>}
  limit(a, n, h)

def parse(+a: Netip.Addr, +n: U32, good: {valid(Netip.Prefix{a, n}) == True{} : Bool},
  addr: {Netip.parse(Netip.show(a)) == Some{a} : Maybe<&2, Netip.Addr>}, clean: S.Clean(Chr{47}, Netip.show(a))) ->
  {Netip.prefix.parse(Netip.prefix.show(Netip.Prefix{a, n})) == Some{Netip.Prefix{a, n}} : Maybe<&2, Netip.Prefix>}:
  +s = Netip.show(a)
  +t = U32.show(n)
  +fields = S.split.field(Chr{47}, s, t, [t], clean, {==}, S.split.one(Chr{47}, t, Digit.clean(n, 47, Inl{{==}})))
  %Equal.sym(List<&2, String>, String.split(s ++ "/" ++ t, '/'), [s, t], fields) :
    {Netip.prefix.parts(_) == Some{Netip.Prefix{a, n}} : Maybe<&2, Netip.Prefix>}
  %Equal.sym(Maybe<&2, Netip.Addr>, Netip.parse(s), Some{a}, addr) :
    {Netip.prefix.addr(s, t, _) == Some{Netip.Prefix{a, n}} : Maybe<&2, Netip.Prefix>}
  parse.number(a, n, good)

def parse.address(+a: Netip.Addr, +n: U32, width: {valid(Netip.Prefix{a, n}) == True{} : Bool}, q: V6.AddressText(a, Netip.show(a))) ->
  {Netip.prefix.parse(Netip.prefix.show(Netip.Prefix{a, n})) == Some{Netip.Prefix{a, n}} : Maybe<&2, Netip.Prefix>}:
  (rd, clean) = q
  parse(a, n, width, rd, clean)

def roundtrip(+p: Netip.Prefix, width: {valid(p) == True{} : Bool}) -> {Netip.prefix.parse(Netip.prefix.show(p)) == Some{p} : Maybe<&2, Netip.Prefix>}:
  match p:
    case Netip.Prefix{+a, +n}:
      parse.address(a, n, width, Address.address(a))
