import Base
import ./pure.bend as J
import ./wire-model.bend as W
import ./wire-proof.bend as P
import ./wire-body-proof.bend as Body
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/list.bend as ListProof

def Octets() -> Data:
  List<&2, U32>

def Step() -> Type:
  J.Step<Octets(), Octets()>

def verdict(ok: Bool, +payload: Octets(), +rest: Octets(), +after: Octets()) -> Step():
  match ok:
    case False{}:
      J.Bad{"checksum mismatch", rest}
    case True{}:
      J.Got{payload, after}

def whole(ok: Bool, +fuel: Nat, +xs: Octets()) -> Step():
  match ok:
    case False{}:
      J.Short{W.lift(fuel, xs)}
    case True{}:
      +payload = W.take(W.drop(xs, 12n), U32.to_nat(W.field(xs)))
      verdict(U32.is_eq(J.list.crc(payload), W.field(W.drop(xs, 8n))), payload, W.lift(fuel, xs), Body.after(fuel, xs))

def size(over: Bool, +fuel: Nat, +xs: Octets()) -> Step():
  match over:
    case True{}:
      J.Bad{"length over max", W.lift(fuel, xs)}
    case False{}:
      whole(Nat.is_le(Nat.add(12n, U32.to_nat(W.field(xs))), W.len(xs)), fuel, xs)

def head(ok: Bool, +fuel: Nat, +max: U32, +xs: Octets()) -> Step():
  match ok:
    case False{}:
      J.Bad{"length check mismatch", W.lift(fuel, xs)}
    case True{}:
      size(U32.is_gt(W.field(xs), max), fuel, xs)

def start(both: Bool, +fuel: Nat, +max: U32, +xs: Octets()) -> Step():
  match both:
    case False{}:
      J.Short{W.lift(fuel, xs)}
    case True{}:
      head(U32.is_eq(W.field(W.drop(xs, 4n)), U32.not(W.field(xs))), fuel, max, xs)

def any(some: Bool, +fuel: Nat, +max: U32, +xs: Octets()) -> Step():
  match some:
    case False{}:
      J.End{W.lift(fuel, xs)}
    case True{}:
      start(Nat.is_le(8n, W.len(xs)), fuel, max, xs)

def scan(+fuel: Nat, +max: U32, +xs: Octets()) -> Step():
  any(Nat.is_le(1n, W.len(xs)), fuel, max, xs)

def model_verdict(ok: Bool, +n: U32, +s: Octets(), +p: Octets()) -> Step():
  J.next.verdict(~Octets(), ~Octets(), ~J.list.skip, ok, n, s, p)

def model_whole(ok: Bool, +n: U32, +s: Octets()) -> Step():
  J.next.body(~Octets(), ~Octets(), ~J.list.u32, ~J.list.cut, ~J.list.skip, ~J.list.sum, n, (s, ok))

def model_size(over: Bool, +n: U32, +s: Octets()) -> Step():
  J.next.size(~Octets(), ~Octets(), ~J.list.fits, ~J.list.u32, ~J.list.cut, ~J.list.skip, ~J.list.sum, over, n, s)

def model_head(ok: Bool, +max: U32, +n: U32, +s: Octets()) -> Step():
  J.next.head(~Octets(), ~Octets(), ~J.list.fits, ~J.list.u32, ~J.list.cut, ~J.list.skip, ~J.list.sum, ok, max, n, s)

def model_start(both: Bool, +max: U32, +s: Octets()) -> Step():
  J.next.start(~Octets(), ~Octets(), ~J.list.fits, ~J.list.u32, ~J.list.cut, ~J.list.skip, ~J.list.sum, max, (s, both))

def model_any(some: Bool, +max: U32, +s: Octets()) -> Step():
  J.next.any(~Octets(), ~Octets(), ~J.list.fits, ~J.list.u32, ~J.list.cut, ~J.list.skip, ~J.list.sum, max, (s, some))

def verdict_step(ok: Bool, +fuel: Nat, +xs: Octets(), +p: Octets(), h: N.le(Nat.add(12n, U32.to_nat(W.field(xs))), W.len(xs))) ->
    {verdict(ok, p, W.lift(fuel, xs), Body.after(fuel, xs)) == model_verdict(ok, W.field(xs), W.lift(fuel, xs), p) : Step()}:
  match ok:
    case False{}:
      {==}
    case True{}:
      +s = W.lift(fuel, xs)
      +k = U32.to_nat(W.field(xs))
      Equal.cong(Octets(), Step(), r => J.Got{p, r}, Body.after(fuel, xs), W.drop(s, Nat.add(12n, k)),
        Equal.sym(Octets(), W.drop(s, Nat.add(12n, k)), Body.after(fuel, xs), Body.lifted_skip(fuel, xs, h)))

def third(+fuel: Nat, +xs: Octets(), h: N.le(12n, W.len(xs))) ->
    {J.list.field(W.drop(W.lift(fuel, xs), 8n)) == W.field(W.drop(xs, 8n)) : U32}:
  %Equal.sym(Octets(), W.lift(fuel, xs), W.cat(W.header(xs), Body.body(fuel, xs)), Body.lift_body(fuel, xs)) : {J.list.field(W.drop(_, 8n)) == W.field(W.drop(xs, 8n)) : U32}
  P.last_field(xs, Body.body(fuel, xs), h)

def whole_step(ok: Bool, +fuel: Nat, +xs: Octets(), e: {Nat.is_le(Nat.add(12n, U32.to_nat(W.field(xs))), W.len(xs)) == ok : Bool}) ->
    {whole(ok, fuel, xs) == model_whole(ok, W.field(xs), W.lift(fuel, xs)) : Step()}:
  match ok:
    case False{}:
      {==}
    case True{}:
      +n = W.field(xs)
      +s = W.lift(fuel, xs)
      +p = W.take(W.drop(xs, 12n), U32.to_nat(n))
      +sum = W.field(W.drop(xs, 8n))
      +h : N.le(Nat.add(12n, U32.to_nat(n)), W.len(xs)) = e
      +q = W.take(W.drop(s, 12n), U32.to_nat(n))
      %Equal.sym(U32, J.list.field(W.drop(s, 8n)), sum, third(fuel, xs, Body.full_header(xs, U32.to_nat(n), h))) : {whole(True{}, fuel, xs) == model_verdict(U32.is_eq(J.list.crc(q), _), n, s, q) : Step()}
      %Equal.sym(Octets(), q, p, Body.lifted_payload(fuel, xs, h)) : {whole(True{}, fuel, xs) == model_verdict(U32.is_eq(J.list.crc(_), sum), n, s, _) : Step()}
      verdict_step(U32.is_eq(J.list.crc(p), sum), fuel, xs, p, h)

def size_step(over: Bool, +fuel: Nat, +xs: Octets()) ->
    {size(over, fuel, xs) == model_size(over, W.field(xs), W.lift(fuel, xs)) : Step()}:
  match over:
    case True{}:
      {==}
    case False{}:
      +n = W.field(xs)
      +ok = Nat.is_le(Nat.add(12n, U32.to_nat(n)), W.len(xs))
      %Equal.sym(Nat, W.len(W.lift(fuel, xs)), W.len(xs), P.lift_length(fuel, xs)) : {size(False{}, fuel, xs) == model_whole(Nat.is_le(Nat.add(12n, U32.to_nat(n)), _), n, W.lift(fuel, xs)) : Step()}
      whole_step(ok, fuel, xs, {==})

def head_step(ok: Bool, +fuel: Nat, +max: U32, +xs: Octets()) ->
    {head(ok, fuel, max, xs) == model_head(ok, max, W.field(xs), W.lift(fuel, xs)) : Step()}:
  match ok:
    case False{}:
      {==}
    case True{}:
      size_step(U32.is_gt(W.field(xs), max), fuel, xs)

def fields(+fuel: Nat, +xs: Octets(), +h: N.le(8n, W.len(xs))) ->
    {J.list.field(W.lift(fuel, xs)) == W.field(xs) : U32} & {J.list.field(W.drop(W.lift(fuel, xs), 4n)) == W.field(W.drop(xs, 4n)) : U32}:
  +b = Body.body(fuel, xs)
  %Equal.sym(Octets(), W.lift(fuel, xs), W.cat(W.header(xs), b), Body.lift_body(fuel, xs)) :
    ({J.list.field(_) == W.field(xs) : U32} & {J.list.field(W.drop(_, 4n)) == W.field(W.drop(xs, 4n)) : U32})
  (P.first_field(xs, b, h), P.second_field(xs, b, h))

def start_fields(+fuel: Nat, +max: U32, +xs: Octets(), es: {J.list.field(W.lift(fuel, xs)) == W.field(xs) : U32} & {J.list.field(W.drop(W.lift(fuel, xs), 4n)) == W.field(W.drop(xs, 4n)) : U32}) ->
    {start(True{}, fuel, max, xs) == model_start(True{}, max, W.lift(fuel, xs)) : Step()}:
  (en, ei) = es
  +s = W.lift(fuel, xs)
  +n = W.field(xs)
  +inv = W.field(W.drop(xs, 4n))
  %ListProof.drop_zero_sym(&2, U32, s) : {start(True{}, fuel, max, xs) == model_head(U32.is_eq(J.list.field(W.drop(s, 4n)), U32.not(J.list.field(_))), max, J.list.field(_), s) : Step()}
  %Equal.sym(U32, J.list.field(s), n, en) : {start(True{}, fuel, max, xs) == model_head(U32.is_eq(J.list.field(W.drop(s, 4n)), U32.not(_)), max, _, s) : Step()}
  %Equal.sym(U32, J.list.field(W.drop(s, 4n)), inv, ei) : {start(True{}, fuel, max, xs) == model_head(U32.is_eq(_, U32.not(n)), max, n, s) : Step()}
  head_step(U32.is_eq(inv, U32.not(n)), fuel, max, xs)

def start_step(both: Bool, +fuel: Nat, +max: U32, +xs: Octets(), e: {Nat.is_le(8n, W.len(xs)) == both : Bool}) ->
    {start(both, fuel, max, xs) == model_start(both, max, W.lift(fuel, xs)) : Step()}:
  match both:
    case False{}:
      {==}
    case True{}:
      start_fields(fuel, max, xs, fields(fuel, xs, e))

def any_step(some: Bool, +fuel: Nat, +max: U32, +xs: Octets()) ->
    {any(some, fuel, max, xs) == model_any(some, max, W.lift(fuel, xs)) : Step()}:
  match some:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Nat, W.len(W.lift(fuel, xs)), W.len(xs), P.lift_length(fuel, xs)) : {any(True{}, fuel, max, xs) == model_start(Nat.is_le(8n, _), max, W.lift(fuel, xs)) : Step()}
      start_step(Nat.is_le(8n, W.len(xs)), fuel, max, xs, {==})

def scan_step(+fuel: Nat, +max: U32, +xs: Octets()) ->
    {scan(fuel, max, xs) == J.list.next(max, W.lift(fuel, xs)) : Step()}:
  %Equal.sym(Nat, W.len(W.lift(fuel, xs)), W.len(xs), P.lift_length(fuel, xs)) : {scan(fuel, max, xs) == model_any(Nat.is_le(1n, _), max, W.lift(fuel, xs)) : Step()}
  any_step(Nat.is_le(1n, W.len(xs)), fuel, max, xs)
