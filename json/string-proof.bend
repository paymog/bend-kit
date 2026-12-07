import Base
import ./json.bend as Json
import ./number-proof.bend as Lex
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

type Role is Data:
  Quote{}
  Backslash{}
  Control{}
  Raw{}

def role.of(q: Bool, b: Bool, ctl: Bool) -> Role:
  match q b ctl:
    case True{} _ _:
      Quote{}
    case False{} True{} _:
      Backslash{}
    case False{} False{} True{}:
      Control{}
    case False{} False{} False{}:
      Raw{}

def role(+c: U32) -> Role:
  role.of(U32.is_eq(c, 34), U32.is_eq(c, 92), U32.is_lt(c, 32))

def short(+c: U32) -> U32:
  Bool.pick(U32, U32.is_eq(c, 9), 116, Bool.pick(U32, U32.is_eq(c, 10), 110, Bool.pick(U32, U32.is_eq(c, 13), 114, 117)))

def emit.control.of(hex: Bool, code: U32, +c: U32, tail: List<&2, U32>) -> List<&2, U32>:
  match hex:
    case False{}:
      92 <> code <> tail
    case True{}:
      92 <> 117 <> 48 <> 48 <> Json.w.hex(U32.shrn(c, 4n)) <> Json.w.hex(U32.and(c, 15)) <> tail

def emit.control(+c: U32, tail: List<&2, U32>) -> List<&2, U32>:
  +code = short(c)
  emit.control.of(U32.is_eq(code, 117), code, c, tail)

def emit.of(r: Role, c: U32, tail: List<&2, U32>) -> List<&2, U32>:
  match r:
    case Quote{}:
      92 <> 34 <> tail
    case Backslash{}:
      92 <> 92 <> tail
    case Control{}:
      emit.control(c, tail)
    case Raw{}:
      c <> tail

def emit(+c: U32, tail: List<&2, U32>) -> List<&2, U32>:
  emit.of(role(c), c, tail)

def quoted.body(xs: List<&2, U32>, tail: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      34 <> tail
    case c <> t:
      emit(c, quoted.body(t, tail))

def quoted(xs: List<&2, U32>, tail: List<&2, U32>) -> List<&2, U32>:
  34 <> quoted.body(xs, tail)

type Atom is Data:
  End{rest: List<&2, U32>}
  More{c: U32, rest: List<&2, U32>}
  Invalid{}

def accept(ok: Bool, c: U32, t: List<&2, U32>) -> Atom:
  match ok:
    case True{}:
      More{c, t}
    case False{}:
      Invalid{}

def unhex(xs: List<&2, U32>) -> Atom:
  match xs:
    case 48 <> 48 <> +hi <> +lo <> t:
      +x = Json.hexd(hi)
      +y = Json.hexd(lo)
      accept(Bool.and(U32.is_ne(x, 99), U32.is_ne(y, 99)), U32.add(U32.mul(x, 16), y), t)
    case _:
      Invalid{}

def unescape(xs: List<&2, U32>) -> Atom:
  match xs:
    case Nil{}:
      Invalid{}
    case 117 <> t:
      unhex(t)
    case c <> t:
      +d = Json.esc.simple(c)
      accept(U32.is_ne(d, 99), d, t)

def atom.of(r: Role, c: U32, tail: List<&2, U32>) -> Atom:
  match r:
    case Quote{}:
      End{tail}
    case Backslash{}:
      unescape(tail)
    case Control{}:
      Invalid{}
    case Raw{}:
      More{c, tail}

def atom(xs: List<&2, U32>) -> Atom:
  match xs:
    case Nil{}:
      Invalid{}
    case +c <> t:
      atom.of(role(c), c, t)

def read.go(fuel: Nat, a: Atom) -> Lex.Read:
  match fuel a:
    case 0n _:
      None{}
    case 1n+f End{rest}:
      Some{Lex.Span{Nil{}, rest}}
    case 1n+f More{c, rest}:
      Lex.add(c, read.go(f, atom(rest)))
    case 1n+f Invalid{}:
      None{}

def read(fuel: Nat, xs: List<&2, U32>) -> Lex.Read:
  match xs:
    case 34 <> t:
      read.go(fuel, atom(t))
    case _:
      None{}

def choose_empty(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def false_true(e: {False{} == True{} : Bool}) -> Empty:
  %e : choose_empty(_)
  Unit{}

# There are exactly 32 control octets. Evaluating their encodings also
# covers the three short escapes, not just the hexadecimal arithmetic.
def control.nat(+n: Nat, +t: List<&2, U32>, h: {Nat.is_lt(n, 32n) == True{} : Bool}) -> {atom(emit.control(U32.from_nat(n), t)) == More{U32.from_nat(n), t} : Atom}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n:
      {==}
    case 25n:
      {==}
    case 26n:
      {==}
    case 27n:
      {==}
    case 28n:
      {==}
    case 29n:
      {==}
    case 30n:
      {==}
    case 31n:
      {==}
    case 32n:
      Empty.absurd({atom(emit.control(U32.from_nat(n), t)) == More{U32.from_nat(n), t} : Atom}, false_true(h))
    case 33n+p:
      Empty.absurd({atom(emit.control(U32.from_nat(n), t)) == More{U32.from_nat(n), t} : Atom}, false_true(h))

def control.roundtrip(+c: U32, +t: List<&2, U32>, h: {U32.is_lt(c, 32) == True{} : Bool}) -> {atom(emit.control(c, t)) == More{c, t} : Atom}:
  %Lemmas.u32_from_to_nat(c) : {atom(emit.control(_, t)) == More{_, t} : Atom}
  control.nat(U32.to_nat(c), t, Equal.trans(Bool, Nat.is_lt(U32.to_nat(c), 32n), U32.is_lt(c, 32), True{}, Equal.sym(Bool, U32.is_lt(c, 32), Nat.is_lt(U32.to_nat(c), 32n), Lemmas.u32_is_lt_nat(c, 32)), h))

def literal(+c: U32, +k: U32, e: {U32.is_eq(c, k) == True{} : Bool}) -> {k == c : U32}:
  Equal.sym(U32, c, k, Lemmas.u32_to_nat_inj(c, k, MNat.eq_of_is_eq(U32.to_nat(c), U32.to_nat(k), Equal.trans(Bool, Nat.is_eq(U32.to_nat(c), U32.to_nat(k)), U32.is_eq(c, k), True{}, Equal.sym(Bool, U32.is_eq(c, k), Nat.is_eq(U32.to_nat(c), U32.to_nat(k)), Lemmas.u32_is_eq_nat(c, k)), e))))

def atom.roundtrip.of(q: Bool, b: Bool, ctl: Bool, +c: U32, +t: List<&2, U32>, eq: {q == U32.is_eq(c, 34) : Bool}, eb: {b == U32.is_eq(c, 92) : Bool}, ec: {ctl == U32.is_lt(c, 32) : Bool}) -> {atom(emit.of(role.of(q, b, ctl), c, t)) == More{c, t} : Atom}:
  match q b ctl:
    case True{} _ _:
      %literal(c, 34, Equal.sym(Bool, True{}, U32.is_eq(c, 34), eq)) : {atom(92 <> 34 <> t) == More{_, t} : Atom}
      {==}
    case False{} True{} _:
      %literal(c, 92, Equal.sym(Bool, True{}, U32.is_eq(c, 92), eb)) : {atom(92 <> 92 <> t) == More{_, t} : Atom}
      {==}
    case False{} False{} True{}:
      control.roundtrip(c, t, Equal.sym(Bool, True{}, U32.is_lt(c, 32), ec))
    case False{} False{} False{}:
      %eq : {atom.of(role.of(_, U32.is_eq(c, 92), U32.is_lt(c, 32)), c, t) == More{c, t} : Atom}
      %eb : {atom.of(role.of(False{}, _, U32.is_lt(c, 32)), c, t) == More{c, t} : Atom}
      %ec : {atom.of(role.of(False{}, False{}, _), c, t) == More{c, t} : Atom}
      {==}

def atom.roundtrip(+c: U32, +t: List<&2, U32>) -> {atom(emit(c, t)) == More{c, t} : Atom}:
  atom.roundtrip.of(U32.is_eq(c, 34), U32.is_eq(c, 92), U32.is_lt(c, 32), c, t, {==}, {==}, {==})

def body.roundtrip(+xs: List<&2, U32>, +rest: List<&2, U32>, +extra: Nat) -> {read.go(Nat.add(List.length(&2, U32, xs), 1n+extra), atom(quoted.body(xs, rest))) == Some{Lex.Span{xs, rest}} : Lex.Read}:
  match xs:
    case Nil{}:
      {==}
    case +c <> +t:
      +f = Nat.add(List.length(&2, U32, t), 1n+extra)
      +source = quoted.body(t, rest)
      %Equal.sym(Atom, atom(emit(c, source)), More{c, source}, atom.roundtrip(c, source)) : {read.go(1n+f, _) == Some{Lex.Span{c <> t, rest}} : Lex.Read}
      %Equal.sym(Lex.Read, read.go(f, atom(source)), Some{Lex.Span{t, rest}}, body.roundtrip(t, rest, extra)) : {Lex.add(c, _) == Some{Lex.Span{c <> t, rest}} : Lex.Read}
      {==}

def roundtrip(+xs: List<&2, U32>, +rest: List<&2, U32>, +extra: Nat) -> {read(Nat.add(List.length(&2, U32, xs), 1n+extra), quoted(xs, rest)) == Some{Lex.Span{xs, rest}} : Lex.Read}:
  body.roundtrip(xs, rest, extra)

def len(xs: List<&2, U32>) -> Nat:
  List.length(&2, U32, xs)

def min.control(hex: Bool, code: U32, c: U32, +t: List<&2, U32>) -> MNat.le(1n+len(t), len(emit.control.of(hex, code, c, t))):
  match hex:
    case True{}:
      MNat.le_add_left(1n+len(t), 5n)
    case False{}:
      MNat.le_add_left(1n+len(t), 1n)

def min.emit(r: Role, +c: U32, +t: List<&2, U32>) -> MNat.le(1n+len(t), len(emit.of(r, c, t))):
  match r:
    case Quote{}:
      MNat.le_add_left(1n+len(t), 1n)
    case Backslash{}:
      MNat.le_add_left(1n+len(t), 1n)
    case Control{}:
      min.control(U32.is_eq(short(c), 117), short(c), c, t)
    case Raw{}:
      MNat.le_refl(1n+len(t))

def min.body(+xs: List<&2, U32>, +rest: List<&2, U32>) -> MNat.le(1n+len(xs), len(quoted.body(xs, rest))):
  match xs:
    case Nil{}:
      MNat.zero_le(len(rest))
    case +c <> +t:
      +out = quoted.body(t, rest)
      MNat.le_trans(2n+len(t), 1n+len(out), len(emit(c, out)), min.body(t, rest), min.emit(role(c), c, out))

def fuel.exact(+n: Nat, +k: Nat, h: MNat.le(1n+n, k)) -> {Nat.add(n, 1n+Nat.sub(k, 1n+n)) == k : Nat}:
  %MNat.add_succ_sym(n, Nat.sub(k, 1n+n)) : {_ == k : Nat}
  %MNat.add_comm(Nat.sub(k, 1n+n), 1n+n) : {_ == k : Nat}
  MNat.sub_add_cancel(k, 1n+n, h)

def scan(xs: List<&2, U32>) -> Lex.Read:
  match xs:
    case 34 <> +t:
      read.go(len(t), atom(t))
    case _:
      None{}

def scan.roundtrip(+xs: List<&2, U32>, +rest: List<&2, U32>) -> {scan(quoted(xs, rest)) == Some{Lex.Span{xs, rest}} : Lex.Read}:
  +body = quoted.body(xs, rest)
  %fuel.exact(len(xs), len(body), min.body(xs, rest)) : {read.go(_, atom(body)) == Some{Lex.Span{xs, rest}} : Lex.Read}
  body.roundtrip(xs, rest, Nat.sub(len(body), 1n+len(xs)))
