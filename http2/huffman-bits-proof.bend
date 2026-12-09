import Base
import ./huffman.bend as H
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def emit(n: Nat, +code: U32, rest: List<&2, Bool>) -> List<&2, Bool>:
  match n:
    case 0n:
      rest
    case 1n+p:
      +p = p
      Bool.pick(Bool, U32.is_eq(U32.and(U32.shrn(code, p), 1), 1), True{}, False{}) <> emit(p, code, rest)

def take(n: Nat, bits: List<&2, Bool>, +acc: U32) -> U32 & List<&2, Bool>:
  match n bits:
    case 0n rest:
      (acc, rest)
    case 1n+p Nil{}:
      (acc, Nil{})
    case 1n+p Con{b, rest}:
      take(p, rest, U32.or(U32.shln(acc, 1n), Bool.pick(U32, b, 1, 0)))

def pad(bits: List<&2, Bool>, n: Nat) -> Bool:
  match bits n:
    case Nil{} _:
      True{}
    case Con{False{}, rest} _:
      False{}
    case Con{True{}, rest} 0n:
      False{}
    case Con{True{}, rest} 1n+p:
      pad(rest, p)

def ended(ok: Bool) -> Maybe<&2, String>:
  match ok:
    case True{}:
      Some{SNil{}}
    case False{}:
      None{}

def join(same: Bool, +c: U32, m: Maybe<&2, String>) -> Maybe<&2, String>:
  match same m:
    case True{} Some{tail}:
      Some{SCon{Chr{c}, tail}}
    case _ _:
      None{}

def found(m: Maybe<&2, U32>, +c: U32, tail: Maybe<&2, String>) -> Maybe<&2, String>:
  match m:
    case Some{+out}:
      join(U32.is_eq(out, c), c, tail)
    case None{}:
      None{}

def step(r: U32 & List<&2, Bool>, +w: U32, +c: U32, k: List<&2, Bool> -> Maybe<&2, String>) -> Maybe<&2, String>:
  (acc, rest) = r
  found(H.symbol(w, acc), c, k(rest))

def decode(s: String, bits: List<&2, Bool>) -> Maybe<&2, String>:
  match s:
    case SNil{}:
      ended(pad(bits, 7n))
    case SCon{Chr{+c}, t}:
      +w = H.width(c)
      step(take(U32.to_nat(w), bits, 0), w, c, rest => decode(t, rest))

def code_bits(c: H.Code) -> U32:
  match c:
    case H.Code{+bits, width}:
      bits

def go255(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 255n+n : Nat}, h: MNat.le(255n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 255, Lemmas.u32_to_nat_inj(c, 255, Equal.trans(Nat, U32.to_nat(c), 255n, U32.to_nat(255), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 255, _) == Some{SCon{Chr{255}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      Empty.absurd({decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}, MBool.false_ne_true()(h))

def go254(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 254n+n : Nat}, h: MNat.le(254n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 254, Lemmas.u32_to_nat_inj(c, 254, Equal.trans(Nat, U32.to_nat(c), 254n, U32.to_nat(254), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 254, _) == Some{SCon{Chr{254}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go255(p, c, t, bits, e, h, tail)

def go253(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 253n+n : Nat}, h: MNat.le(253n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 253, Lemmas.u32_to_nat_inj(c, 253, Equal.trans(Nat, U32.to_nat(c), 253n, U32.to_nat(253), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 253, _) == Some{SCon{Chr{253}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go254(p, c, t, bits, e, h, tail)

def go252(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 252n+n : Nat}, h: MNat.le(252n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 252, Lemmas.u32_to_nat_inj(c, 252, Equal.trans(Nat, U32.to_nat(c), 252n, U32.to_nat(252), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 252, _) == Some{SCon{Chr{252}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go253(p, c, t, bits, e, h, tail)

def go251(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 251n+n : Nat}, h: MNat.le(251n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 251, Lemmas.u32_to_nat_inj(c, 251, Equal.trans(Nat, U32.to_nat(c), 251n, U32.to_nat(251), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 251, _) == Some{SCon{Chr{251}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go252(p, c, t, bits, e, h, tail)

def go250(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 250n+n : Nat}, h: MNat.le(250n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 250, Lemmas.u32_to_nat_inj(c, 250, Equal.trans(Nat, U32.to_nat(c), 250n, U32.to_nat(250), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 250, _) == Some{SCon{Chr{250}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go251(p, c, t, bits, e, h, tail)

def go249(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 249n+n : Nat}, h: MNat.le(249n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 249, Lemmas.u32_to_nat_inj(c, 249, Equal.trans(Nat, U32.to_nat(c), 249n, U32.to_nat(249), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 249, _) == Some{SCon{Chr{249}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go250(p, c, t, bits, e, h, tail)

def go248(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 248n+n : Nat}, h: MNat.le(248n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 248, Lemmas.u32_to_nat_inj(c, 248, Equal.trans(Nat, U32.to_nat(c), 248n, U32.to_nat(248), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 248, _) == Some{SCon{Chr{248}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go249(p, c, t, bits, e, h, tail)

def go247(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 247n+n : Nat}, h: MNat.le(247n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 247, Lemmas.u32_to_nat_inj(c, 247, Equal.trans(Nat, U32.to_nat(c), 247n, U32.to_nat(247), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 247, _) == Some{SCon{Chr{247}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go248(p, c, t, bits, e, h, tail)

def go246(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 246n+n : Nat}, h: MNat.le(246n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 246, Lemmas.u32_to_nat_inj(c, 246, Equal.trans(Nat, U32.to_nat(c), 246n, U32.to_nat(246), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 246, _) == Some{SCon{Chr{246}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go247(p, c, t, bits, e, h, tail)

def go245(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 245n+n : Nat}, h: MNat.le(245n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 245, Lemmas.u32_to_nat_inj(c, 245, Equal.trans(Nat, U32.to_nat(c), 245n, U32.to_nat(245), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 245, _) == Some{SCon{Chr{245}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go246(p, c, t, bits, e, h, tail)

def go244(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 244n+n : Nat}, h: MNat.le(244n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 244, Lemmas.u32_to_nat_inj(c, 244, Equal.trans(Nat, U32.to_nat(c), 244n, U32.to_nat(244), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 244, _) == Some{SCon{Chr{244}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go245(p, c, t, bits, e, h, tail)

def go243(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 243n+n : Nat}, h: MNat.le(243n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 243, Lemmas.u32_to_nat_inj(c, 243, Equal.trans(Nat, U32.to_nat(c), 243n, U32.to_nat(243), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 243, _) == Some{SCon{Chr{243}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go244(p, c, t, bits, e, h, tail)

def go242(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 242n+n : Nat}, h: MNat.le(242n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 242, Lemmas.u32_to_nat_inj(c, 242, Equal.trans(Nat, U32.to_nat(c), 242n, U32.to_nat(242), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 242, _) == Some{SCon{Chr{242}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go243(p, c, t, bits, e, h, tail)

def go241(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 241n+n : Nat}, h: MNat.le(241n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 241, Lemmas.u32_to_nat_inj(c, 241, Equal.trans(Nat, U32.to_nat(c), 241n, U32.to_nat(241), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 241, _) == Some{SCon{Chr{241}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go242(p, c, t, bits, e, h, tail)

def go240(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 240n+n : Nat}, h: MNat.le(240n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 240, Lemmas.u32_to_nat_inj(c, 240, Equal.trans(Nat, U32.to_nat(c), 240n, U32.to_nat(240), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 240, _) == Some{SCon{Chr{240}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go241(p, c, t, bits, e, h, tail)

def go239(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 239n+n : Nat}, h: MNat.le(239n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 239, Lemmas.u32_to_nat_inj(c, 239, Equal.trans(Nat, U32.to_nat(c), 239n, U32.to_nat(239), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 239, _) == Some{SCon{Chr{239}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go240(p, c, t, bits, e, h, tail)

def go238(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 238n+n : Nat}, h: MNat.le(238n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 238, Lemmas.u32_to_nat_inj(c, 238, Equal.trans(Nat, U32.to_nat(c), 238n, U32.to_nat(238), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 238, _) == Some{SCon{Chr{238}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go239(p, c, t, bits, e, h, tail)

def go237(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 237n+n : Nat}, h: MNat.le(237n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 237, Lemmas.u32_to_nat_inj(c, 237, Equal.trans(Nat, U32.to_nat(c), 237n, U32.to_nat(237), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 237, _) == Some{SCon{Chr{237}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go238(p, c, t, bits, e, h, tail)

def go236(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 236n+n : Nat}, h: MNat.le(236n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 236, Lemmas.u32_to_nat_inj(c, 236, Equal.trans(Nat, U32.to_nat(c), 236n, U32.to_nat(236), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 236, _) == Some{SCon{Chr{236}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go237(p, c, t, bits, e, h, tail)

def go235(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 235n+n : Nat}, h: MNat.le(235n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 235, Lemmas.u32_to_nat_inj(c, 235, Equal.trans(Nat, U32.to_nat(c), 235n, U32.to_nat(235), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 235, _) == Some{SCon{Chr{235}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go236(p, c, t, bits, e, h, tail)

def go234(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 234n+n : Nat}, h: MNat.le(234n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 234, Lemmas.u32_to_nat_inj(c, 234, Equal.trans(Nat, U32.to_nat(c), 234n, U32.to_nat(234), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 234, _) == Some{SCon{Chr{234}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go235(p, c, t, bits, e, h, tail)

def go233(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 233n+n : Nat}, h: MNat.le(233n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 233, Lemmas.u32_to_nat_inj(c, 233, Equal.trans(Nat, U32.to_nat(c), 233n, U32.to_nat(233), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 233, _) == Some{SCon{Chr{233}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go234(p, c, t, bits, e, h, tail)

def go232(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 232n+n : Nat}, h: MNat.le(232n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 232, Lemmas.u32_to_nat_inj(c, 232, Equal.trans(Nat, U32.to_nat(c), 232n, U32.to_nat(232), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 232, _) == Some{SCon{Chr{232}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go233(p, c, t, bits, e, h, tail)

def go231(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 231n+n : Nat}, h: MNat.le(231n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 231, Lemmas.u32_to_nat_inj(c, 231, Equal.trans(Nat, U32.to_nat(c), 231n, U32.to_nat(231), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 231, _) == Some{SCon{Chr{231}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go232(p, c, t, bits, e, h, tail)

def go230(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 230n+n : Nat}, h: MNat.le(230n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 230, Lemmas.u32_to_nat_inj(c, 230, Equal.trans(Nat, U32.to_nat(c), 230n, U32.to_nat(230), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 230, _) == Some{SCon{Chr{230}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go231(p, c, t, bits, e, h, tail)

def go229(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 229n+n : Nat}, h: MNat.le(229n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 229, Lemmas.u32_to_nat_inj(c, 229, Equal.trans(Nat, U32.to_nat(c), 229n, U32.to_nat(229), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 229, _) == Some{SCon{Chr{229}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go230(p, c, t, bits, e, h, tail)

def go228(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 228n+n : Nat}, h: MNat.le(228n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 228, Lemmas.u32_to_nat_inj(c, 228, Equal.trans(Nat, U32.to_nat(c), 228n, U32.to_nat(228), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 228, _) == Some{SCon{Chr{228}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go229(p, c, t, bits, e, h, tail)

def go227(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 227n+n : Nat}, h: MNat.le(227n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 227, Lemmas.u32_to_nat_inj(c, 227, Equal.trans(Nat, U32.to_nat(c), 227n, U32.to_nat(227), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 227, _) == Some{SCon{Chr{227}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go228(p, c, t, bits, e, h, tail)

def go226(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 226n+n : Nat}, h: MNat.le(226n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 226, Lemmas.u32_to_nat_inj(c, 226, Equal.trans(Nat, U32.to_nat(c), 226n, U32.to_nat(226), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 226, _) == Some{SCon{Chr{226}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go227(p, c, t, bits, e, h, tail)

def go225(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 225n+n : Nat}, h: MNat.le(225n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 225, Lemmas.u32_to_nat_inj(c, 225, Equal.trans(Nat, U32.to_nat(c), 225n, U32.to_nat(225), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 225, _) == Some{SCon{Chr{225}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go226(p, c, t, bits, e, h, tail)

def go224(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 224n+n : Nat}, h: MNat.le(224n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 224, Lemmas.u32_to_nat_inj(c, 224, Equal.trans(Nat, U32.to_nat(c), 224n, U32.to_nat(224), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 224, _) == Some{SCon{Chr{224}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go225(p, c, t, bits, e, h, tail)

def go223(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 223n+n : Nat}, h: MNat.le(223n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 223, Lemmas.u32_to_nat_inj(c, 223, Equal.trans(Nat, U32.to_nat(c), 223n, U32.to_nat(223), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 223, _) == Some{SCon{Chr{223}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go224(p, c, t, bits, e, h, tail)

def go222(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 222n+n : Nat}, h: MNat.le(222n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 222, Lemmas.u32_to_nat_inj(c, 222, Equal.trans(Nat, U32.to_nat(c), 222n, U32.to_nat(222), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 222, _) == Some{SCon{Chr{222}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go223(p, c, t, bits, e, h, tail)

def go221(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 221n+n : Nat}, h: MNat.le(221n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 221, Lemmas.u32_to_nat_inj(c, 221, Equal.trans(Nat, U32.to_nat(c), 221n, U32.to_nat(221), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 221, _) == Some{SCon{Chr{221}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go222(p, c, t, bits, e, h, tail)

def go220(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 220n+n : Nat}, h: MNat.le(220n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 220, Lemmas.u32_to_nat_inj(c, 220, Equal.trans(Nat, U32.to_nat(c), 220n, U32.to_nat(220), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 220, _) == Some{SCon{Chr{220}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go221(p, c, t, bits, e, h, tail)

def go219(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 219n+n : Nat}, h: MNat.le(219n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 219, Lemmas.u32_to_nat_inj(c, 219, Equal.trans(Nat, U32.to_nat(c), 219n, U32.to_nat(219), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 219, _) == Some{SCon{Chr{219}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go220(p, c, t, bits, e, h, tail)

def go218(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 218n+n : Nat}, h: MNat.le(218n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 218, Lemmas.u32_to_nat_inj(c, 218, Equal.trans(Nat, U32.to_nat(c), 218n, U32.to_nat(218), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 218, _) == Some{SCon{Chr{218}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go219(p, c, t, bits, e, h, tail)

def go217(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 217n+n : Nat}, h: MNat.le(217n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 217, Lemmas.u32_to_nat_inj(c, 217, Equal.trans(Nat, U32.to_nat(c), 217n, U32.to_nat(217), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 217, _) == Some{SCon{Chr{217}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go218(p, c, t, bits, e, h, tail)

def go216(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 216n+n : Nat}, h: MNat.le(216n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 216, Lemmas.u32_to_nat_inj(c, 216, Equal.trans(Nat, U32.to_nat(c), 216n, U32.to_nat(216), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 216, _) == Some{SCon{Chr{216}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go217(p, c, t, bits, e, h, tail)

def go215(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 215n+n : Nat}, h: MNat.le(215n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 215, Lemmas.u32_to_nat_inj(c, 215, Equal.trans(Nat, U32.to_nat(c), 215n, U32.to_nat(215), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 215, _) == Some{SCon{Chr{215}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go216(p, c, t, bits, e, h, tail)

def go214(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 214n+n : Nat}, h: MNat.le(214n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 214, Lemmas.u32_to_nat_inj(c, 214, Equal.trans(Nat, U32.to_nat(c), 214n, U32.to_nat(214), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 214, _) == Some{SCon{Chr{214}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go215(p, c, t, bits, e, h, tail)

def go213(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 213n+n : Nat}, h: MNat.le(213n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 213, Lemmas.u32_to_nat_inj(c, 213, Equal.trans(Nat, U32.to_nat(c), 213n, U32.to_nat(213), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 213, _) == Some{SCon{Chr{213}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go214(p, c, t, bits, e, h, tail)

def go212(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 212n+n : Nat}, h: MNat.le(212n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 212, Lemmas.u32_to_nat_inj(c, 212, Equal.trans(Nat, U32.to_nat(c), 212n, U32.to_nat(212), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 212, _) == Some{SCon{Chr{212}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go213(p, c, t, bits, e, h, tail)

def go211(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 211n+n : Nat}, h: MNat.le(211n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 211, Lemmas.u32_to_nat_inj(c, 211, Equal.trans(Nat, U32.to_nat(c), 211n, U32.to_nat(211), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 211, _) == Some{SCon{Chr{211}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go212(p, c, t, bits, e, h, tail)

def go210(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 210n+n : Nat}, h: MNat.le(210n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 210, Lemmas.u32_to_nat_inj(c, 210, Equal.trans(Nat, U32.to_nat(c), 210n, U32.to_nat(210), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 210, _) == Some{SCon{Chr{210}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go211(p, c, t, bits, e, h, tail)

def go209(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 209n+n : Nat}, h: MNat.le(209n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 209, Lemmas.u32_to_nat_inj(c, 209, Equal.trans(Nat, U32.to_nat(c), 209n, U32.to_nat(209), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 209, _) == Some{SCon{Chr{209}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go210(p, c, t, bits, e, h, tail)

def go208(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 208n+n : Nat}, h: MNat.le(208n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 208, Lemmas.u32_to_nat_inj(c, 208, Equal.trans(Nat, U32.to_nat(c), 208n, U32.to_nat(208), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 208, _) == Some{SCon{Chr{208}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go209(p, c, t, bits, e, h, tail)

def go207(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 207n+n : Nat}, h: MNat.le(207n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 207, Lemmas.u32_to_nat_inj(c, 207, Equal.trans(Nat, U32.to_nat(c), 207n, U32.to_nat(207), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 207, _) == Some{SCon{Chr{207}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go208(p, c, t, bits, e, h, tail)

def go206(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 206n+n : Nat}, h: MNat.le(206n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 206, Lemmas.u32_to_nat_inj(c, 206, Equal.trans(Nat, U32.to_nat(c), 206n, U32.to_nat(206), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 206, _) == Some{SCon{Chr{206}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go207(p, c, t, bits, e, h, tail)

def go205(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 205n+n : Nat}, h: MNat.le(205n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 205, Lemmas.u32_to_nat_inj(c, 205, Equal.trans(Nat, U32.to_nat(c), 205n, U32.to_nat(205), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 205, _) == Some{SCon{Chr{205}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go206(p, c, t, bits, e, h, tail)

def go204(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 204n+n : Nat}, h: MNat.le(204n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 204, Lemmas.u32_to_nat_inj(c, 204, Equal.trans(Nat, U32.to_nat(c), 204n, U32.to_nat(204), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 204, _) == Some{SCon{Chr{204}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go205(p, c, t, bits, e, h, tail)

def go203(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 203n+n : Nat}, h: MNat.le(203n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 203, Lemmas.u32_to_nat_inj(c, 203, Equal.trans(Nat, U32.to_nat(c), 203n, U32.to_nat(203), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 203, _) == Some{SCon{Chr{203}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go204(p, c, t, bits, e, h, tail)

def go202(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 202n+n : Nat}, h: MNat.le(202n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 202, Lemmas.u32_to_nat_inj(c, 202, Equal.trans(Nat, U32.to_nat(c), 202n, U32.to_nat(202), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 202, _) == Some{SCon{Chr{202}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go203(p, c, t, bits, e, h, tail)

def go201(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 201n+n : Nat}, h: MNat.le(201n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 201, Lemmas.u32_to_nat_inj(c, 201, Equal.trans(Nat, U32.to_nat(c), 201n, U32.to_nat(201), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 201, _) == Some{SCon{Chr{201}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go202(p, c, t, bits, e, h, tail)

def go200(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 200n+n : Nat}, h: MNat.le(200n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 200, Lemmas.u32_to_nat_inj(c, 200, Equal.trans(Nat, U32.to_nat(c), 200n, U32.to_nat(200), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 200, _) == Some{SCon{Chr{200}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go201(p, c, t, bits, e, h, tail)

def go199(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 199n+n : Nat}, h: MNat.le(199n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 199, Lemmas.u32_to_nat_inj(c, 199, Equal.trans(Nat, U32.to_nat(c), 199n, U32.to_nat(199), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 199, _) == Some{SCon{Chr{199}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go200(p, c, t, bits, e, h, tail)

def go198(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 198n+n : Nat}, h: MNat.le(198n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 198, Lemmas.u32_to_nat_inj(c, 198, Equal.trans(Nat, U32.to_nat(c), 198n, U32.to_nat(198), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 198, _) == Some{SCon{Chr{198}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go199(p, c, t, bits, e, h, tail)

def go197(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 197n+n : Nat}, h: MNat.le(197n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 197, Lemmas.u32_to_nat_inj(c, 197, Equal.trans(Nat, U32.to_nat(c), 197n, U32.to_nat(197), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 197, _) == Some{SCon{Chr{197}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go198(p, c, t, bits, e, h, tail)

def go196(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 196n+n : Nat}, h: MNat.le(196n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 196, Lemmas.u32_to_nat_inj(c, 196, Equal.trans(Nat, U32.to_nat(c), 196n, U32.to_nat(196), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 196, _) == Some{SCon{Chr{196}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go197(p, c, t, bits, e, h, tail)

def go195(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 195n+n : Nat}, h: MNat.le(195n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 195, Lemmas.u32_to_nat_inj(c, 195, Equal.trans(Nat, U32.to_nat(c), 195n, U32.to_nat(195), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 195, _) == Some{SCon{Chr{195}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go196(p, c, t, bits, e, h, tail)

def go194(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 194n+n : Nat}, h: MNat.le(194n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 194, Lemmas.u32_to_nat_inj(c, 194, Equal.trans(Nat, U32.to_nat(c), 194n, U32.to_nat(194), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 194, _) == Some{SCon{Chr{194}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go195(p, c, t, bits, e, h, tail)

def go193(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 193n+n : Nat}, h: MNat.le(193n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 193, Lemmas.u32_to_nat_inj(c, 193, Equal.trans(Nat, U32.to_nat(c), 193n, U32.to_nat(193), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 193, _) == Some{SCon{Chr{193}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go194(p, c, t, bits, e, h, tail)

def go192(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 192n+n : Nat}, h: MNat.le(192n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 192, Lemmas.u32_to_nat_inj(c, 192, Equal.trans(Nat, U32.to_nat(c), 192n, U32.to_nat(192), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 192, _) == Some{SCon{Chr{192}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go193(p, c, t, bits, e, h, tail)

def go191(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 191n+n : Nat}, h: MNat.le(191n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 191, Lemmas.u32_to_nat_inj(c, 191, Equal.trans(Nat, U32.to_nat(c), 191n, U32.to_nat(191), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 191, _) == Some{SCon{Chr{191}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go192(p, c, t, bits, e, h, tail)

def go190(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 190n+n : Nat}, h: MNat.le(190n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 190, Lemmas.u32_to_nat_inj(c, 190, Equal.trans(Nat, U32.to_nat(c), 190n, U32.to_nat(190), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 190, _) == Some{SCon{Chr{190}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go191(p, c, t, bits, e, h, tail)

def go189(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 189n+n : Nat}, h: MNat.le(189n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 189, Lemmas.u32_to_nat_inj(c, 189, Equal.trans(Nat, U32.to_nat(c), 189n, U32.to_nat(189), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 189, _) == Some{SCon{Chr{189}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go190(p, c, t, bits, e, h, tail)

def go188(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 188n+n : Nat}, h: MNat.le(188n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 188, Lemmas.u32_to_nat_inj(c, 188, Equal.trans(Nat, U32.to_nat(c), 188n, U32.to_nat(188), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 188, _) == Some{SCon{Chr{188}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go189(p, c, t, bits, e, h, tail)

def go187(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 187n+n : Nat}, h: MNat.le(187n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 187, Lemmas.u32_to_nat_inj(c, 187, Equal.trans(Nat, U32.to_nat(c), 187n, U32.to_nat(187), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 187, _) == Some{SCon{Chr{187}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go188(p, c, t, bits, e, h, tail)

def go186(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 186n+n : Nat}, h: MNat.le(186n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 186, Lemmas.u32_to_nat_inj(c, 186, Equal.trans(Nat, U32.to_nat(c), 186n, U32.to_nat(186), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 186, _) == Some{SCon{Chr{186}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go187(p, c, t, bits, e, h, tail)

def go185(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 185n+n : Nat}, h: MNat.le(185n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 185, Lemmas.u32_to_nat_inj(c, 185, Equal.trans(Nat, U32.to_nat(c), 185n, U32.to_nat(185), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 185, _) == Some{SCon{Chr{185}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go186(p, c, t, bits, e, h, tail)

def go184(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 184n+n : Nat}, h: MNat.le(184n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 184, Lemmas.u32_to_nat_inj(c, 184, Equal.trans(Nat, U32.to_nat(c), 184n, U32.to_nat(184), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 184, _) == Some{SCon{Chr{184}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go185(p, c, t, bits, e, h, tail)

def go183(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 183n+n : Nat}, h: MNat.le(183n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 183, Lemmas.u32_to_nat_inj(c, 183, Equal.trans(Nat, U32.to_nat(c), 183n, U32.to_nat(183), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 183, _) == Some{SCon{Chr{183}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go184(p, c, t, bits, e, h, tail)

def go182(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 182n+n : Nat}, h: MNat.le(182n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 182, Lemmas.u32_to_nat_inj(c, 182, Equal.trans(Nat, U32.to_nat(c), 182n, U32.to_nat(182), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 182, _) == Some{SCon{Chr{182}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go183(p, c, t, bits, e, h, tail)

def go181(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 181n+n : Nat}, h: MNat.le(181n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 181, Lemmas.u32_to_nat_inj(c, 181, Equal.trans(Nat, U32.to_nat(c), 181n, U32.to_nat(181), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 181, _) == Some{SCon{Chr{181}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go182(p, c, t, bits, e, h, tail)

def go180(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 180n+n : Nat}, h: MNat.le(180n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 180, Lemmas.u32_to_nat_inj(c, 180, Equal.trans(Nat, U32.to_nat(c), 180n, U32.to_nat(180), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 180, _) == Some{SCon{Chr{180}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go181(p, c, t, bits, e, h, tail)

def go179(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 179n+n : Nat}, h: MNat.le(179n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 179, Lemmas.u32_to_nat_inj(c, 179, Equal.trans(Nat, U32.to_nat(c), 179n, U32.to_nat(179), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 179, _) == Some{SCon{Chr{179}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go180(p, c, t, bits, e, h, tail)

def go178(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 178n+n : Nat}, h: MNat.le(178n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 178, Lemmas.u32_to_nat_inj(c, 178, Equal.trans(Nat, U32.to_nat(c), 178n, U32.to_nat(178), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 178, _) == Some{SCon{Chr{178}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go179(p, c, t, bits, e, h, tail)

def go177(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 177n+n : Nat}, h: MNat.le(177n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 177, Lemmas.u32_to_nat_inj(c, 177, Equal.trans(Nat, U32.to_nat(c), 177n, U32.to_nat(177), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 177, _) == Some{SCon{Chr{177}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go178(p, c, t, bits, e, h, tail)

def go176(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 176n+n : Nat}, h: MNat.le(176n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 176, Lemmas.u32_to_nat_inj(c, 176, Equal.trans(Nat, U32.to_nat(c), 176n, U32.to_nat(176), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 176, _) == Some{SCon{Chr{176}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go177(p, c, t, bits, e, h, tail)

def go175(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 175n+n : Nat}, h: MNat.le(175n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 175, Lemmas.u32_to_nat_inj(c, 175, Equal.trans(Nat, U32.to_nat(c), 175n, U32.to_nat(175), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 175, _) == Some{SCon{Chr{175}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go176(p, c, t, bits, e, h, tail)

def go174(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 174n+n : Nat}, h: MNat.le(174n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 174, Lemmas.u32_to_nat_inj(c, 174, Equal.trans(Nat, U32.to_nat(c), 174n, U32.to_nat(174), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 174, _) == Some{SCon{Chr{174}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go175(p, c, t, bits, e, h, tail)

def go173(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 173n+n : Nat}, h: MNat.le(173n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 173, Lemmas.u32_to_nat_inj(c, 173, Equal.trans(Nat, U32.to_nat(c), 173n, U32.to_nat(173), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 173, _) == Some{SCon{Chr{173}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go174(p, c, t, bits, e, h, tail)

def go172(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 172n+n : Nat}, h: MNat.le(172n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 172, Lemmas.u32_to_nat_inj(c, 172, Equal.trans(Nat, U32.to_nat(c), 172n, U32.to_nat(172), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 172, _) == Some{SCon{Chr{172}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go173(p, c, t, bits, e, h, tail)

def go171(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 171n+n : Nat}, h: MNat.le(171n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 171, Lemmas.u32_to_nat_inj(c, 171, Equal.trans(Nat, U32.to_nat(c), 171n, U32.to_nat(171), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 171, _) == Some{SCon{Chr{171}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go172(p, c, t, bits, e, h, tail)

def go170(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 170n+n : Nat}, h: MNat.le(170n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 170, Lemmas.u32_to_nat_inj(c, 170, Equal.trans(Nat, U32.to_nat(c), 170n, U32.to_nat(170), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 170, _) == Some{SCon{Chr{170}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go171(p, c, t, bits, e, h, tail)

def go169(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 169n+n : Nat}, h: MNat.le(169n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 169, Lemmas.u32_to_nat_inj(c, 169, Equal.trans(Nat, U32.to_nat(c), 169n, U32.to_nat(169), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 169, _) == Some{SCon{Chr{169}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go170(p, c, t, bits, e, h, tail)

def go168(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 168n+n : Nat}, h: MNat.le(168n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 168, Lemmas.u32_to_nat_inj(c, 168, Equal.trans(Nat, U32.to_nat(c), 168n, U32.to_nat(168), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 168, _) == Some{SCon{Chr{168}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go169(p, c, t, bits, e, h, tail)

def go167(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 167n+n : Nat}, h: MNat.le(167n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 167, Lemmas.u32_to_nat_inj(c, 167, Equal.trans(Nat, U32.to_nat(c), 167n, U32.to_nat(167), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 167, _) == Some{SCon{Chr{167}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go168(p, c, t, bits, e, h, tail)

def go166(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 166n+n : Nat}, h: MNat.le(166n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 166, Lemmas.u32_to_nat_inj(c, 166, Equal.trans(Nat, U32.to_nat(c), 166n, U32.to_nat(166), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 166, _) == Some{SCon{Chr{166}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go167(p, c, t, bits, e, h, tail)

def go165(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 165n+n : Nat}, h: MNat.le(165n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 165, Lemmas.u32_to_nat_inj(c, 165, Equal.trans(Nat, U32.to_nat(c), 165n, U32.to_nat(165), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 165, _) == Some{SCon{Chr{165}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go166(p, c, t, bits, e, h, tail)

def go164(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 164n+n : Nat}, h: MNat.le(164n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 164, Lemmas.u32_to_nat_inj(c, 164, Equal.trans(Nat, U32.to_nat(c), 164n, U32.to_nat(164), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 164, _) == Some{SCon{Chr{164}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go165(p, c, t, bits, e, h, tail)

def go163(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 163n+n : Nat}, h: MNat.le(163n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 163, Lemmas.u32_to_nat_inj(c, 163, Equal.trans(Nat, U32.to_nat(c), 163n, U32.to_nat(163), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 163, _) == Some{SCon{Chr{163}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go164(p, c, t, bits, e, h, tail)

def go162(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 162n+n : Nat}, h: MNat.le(162n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 162, Lemmas.u32_to_nat_inj(c, 162, Equal.trans(Nat, U32.to_nat(c), 162n, U32.to_nat(162), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 162, _) == Some{SCon{Chr{162}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go163(p, c, t, bits, e, h, tail)

def go161(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 161n+n : Nat}, h: MNat.le(161n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 161, Lemmas.u32_to_nat_inj(c, 161, Equal.trans(Nat, U32.to_nat(c), 161n, U32.to_nat(161), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 161, _) == Some{SCon{Chr{161}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go162(p, c, t, bits, e, h, tail)

def go160(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 160n+n : Nat}, h: MNat.le(160n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 160, Lemmas.u32_to_nat_inj(c, 160, Equal.trans(Nat, U32.to_nat(c), 160n, U32.to_nat(160), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 160, _) == Some{SCon{Chr{160}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go161(p, c, t, bits, e, h, tail)

def go159(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 159n+n : Nat}, h: MNat.le(159n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 159, Lemmas.u32_to_nat_inj(c, 159, Equal.trans(Nat, U32.to_nat(c), 159n, U32.to_nat(159), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 159, _) == Some{SCon{Chr{159}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go160(p, c, t, bits, e, h, tail)

def go158(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 158n+n : Nat}, h: MNat.le(158n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 158, Lemmas.u32_to_nat_inj(c, 158, Equal.trans(Nat, U32.to_nat(c), 158n, U32.to_nat(158), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 158, _) == Some{SCon{Chr{158}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go159(p, c, t, bits, e, h, tail)

def go157(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 157n+n : Nat}, h: MNat.le(157n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 157, Lemmas.u32_to_nat_inj(c, 157, Equal.trans(Nat, U32.to_nat(c), 157n, U32.to_nat(157), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 157, _) == Some{SCon{Chr{157}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go158(p, c, t, bits, e, h, tail)

def go156(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 156n+n : Nat}, h: MNat.le(156n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 156, Lemmas.u32_to_nat_inj(c, 156, Equal.trans(Nat, U32.to_nat(c), 156n, U32.to_nat(156), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 156, _) == Some{SCon{Chr{156}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go157(p, c, t, bits, e, h, tail)

def go155(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 155n+n : Nat}, h: MNat.le(155n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 155, Lemmas.u32_to_nat_inj(c, 155, Equal.trans(Nat, U32.to_nat(c), 155n, U32.to_nat(155), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 155, _) == Some{SCon{Chr{155}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go156(p, c, t, bits, e, h, tail)

def go154(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 154n+n : Nat}, h: MNat.le(154n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 154, Lemmas.u32_to_nat_inj(c, 154, Equal.trans(Nat, U32.to_nat(c), 154n, U32.to_nat(154), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 154, _) == Some{SCon{Chr{154}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go155(p, c, t, bits, e, h, tail)

def go153(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 153n+n : Nat}, h: MNat.le(153n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 153, Lemmas.u32_to_nat_inj(c, 153, Equal.trans(Nat, U32.to_nat(c), 153n, U32.to_nat(153), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 153, _) == Some{SCon{Chr{153}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go154(p, c, t, bits, e, h, tail)

def go152(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 152n+n : Nat}, h: MNat.le(152n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 152, Lemmas.u32_to_nat_inj(c, 152, Equal.trans(Nat, U32.to_nat(c), 152n, U32.to_nat(152), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 152, _) == Some{SCon{Chr{152}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go153(p, c, t, bits, e, h, tail)

def go151(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 151n+n : Nat}, h: MNat.le(151n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 151, Lemmas.u32_to_nat_inj(c, 151, Equal.trans(Nat, U32.to_nat(c), 151n, U32.to_nat(151), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 151, _) == Some{SCon{Chr{151}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go152(p, c, t, bits, e, h, tail)

def go150(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 150n+n : Nat}, h: MNat.le(150n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 150, Lemmas.u32_to_nat_inj(c, 150, Equal.trans(Nat, U32.to_nat(c), 150n, U32.to_nat(150), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 150, _) == Some{SCon{Chr{150}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go151(p, c, t, bits, e, h, tail)

def go149(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 149n+n : Nat}, h: MNat.le(149n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 149, Lemmas.u32_to_nat_inj(c, 149, Equal.trans(Nat, U32.to_nat(c), 149n, U32.to_nat(149), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 149, _) == Some{SCon{Chr{149}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go150(p, c, t, bits, e, h, tail)

def go148(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 148n+n : Nat}, h: MNat.le(148n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 148, Lemmas.u32_to_nat_inj(c, 148, Equal.trans(Nat, U32.to_nat(c), 148n, U32.to_nat(148), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 148, _) == Some{SCon{Chr{148}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go149(p, c, t, bits, e, h, tail)

def go147(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 147n+n : Nat}, h: MNat.le(147n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 147, Lemmas.u32_to_nat_inj(c, 147, Equal.trans(Nat, U32.to_nat(c), 147n, U32.to_nat(147), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 147, _) == Some{SCon{Chr{147}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go148(p, c, t, bits, e, h, tail)

def go146(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 146n+n : Nat}, h: MNat.le(146n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 146, Lemmas.u32_to_nat_inj(c, 146, Equal.trans(Nat, U32.to_nat(c), 146n, U32.to_nat(146), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 146, _) == Some{SCon{Chr{146}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go147(p, c, t, bits, e, h, tail)

def go145(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 145n+n : Nat}, h: MNat.le(145n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 145, Lemmas.u32_to_nat_inj(c, 145, Equal.trans(Nat, U32.to_nat(c), 145n, U32.to_nat(145), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 145, _) == Some{SCon{Chr{145}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go146(p, c, t, bits, e, h, tail)

def go144(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 144n+n : Nat}, h: MNat.le(144n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 144, Lemmas.u32_to_nat_inj(c, 144, Equal.trans(Nat, U32.to_nat(c), 144n, U32.to_nat(144), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 144, _) == Some{SCon{Chr{144}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go145(p, c, t, bits, e, h, tail)

def go143(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 143n+n : Nat}, h: MNat.le(143n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 143, Lemmas.u32_to_nat_inj(c, 143, Equal.trans(Nat, U32.to_nat(c), 143n, U32.to_nat(143), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 143, _) == Some{SCon{Chr{143}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go144(p, c, t, bits, e, h, tail)

def go142(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 142n+n : Nat}, h: MNat.le(142n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 142, Lemmas.u32_to_nat_inj(c, 142, Equal.trans(Nat, U32.to_nat(c), 142n, U32.to_nat(142), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 142, _) == Some{SCon{Chr{142}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go143(p, c, t, bits, e, h, tail)

def go141(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 141n+n : Nat}, h: MNat.le(141n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 141, Lemmas.u32_to_nat_inj(c, 141, Equal.trans(Nat, U32.to_nat(c), 141n, U32.to_nat(141), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 141, _) == Some{SCon{Chr{141}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go142(p, c, t, bits, e, h, tail)

def go140(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 140n+n : Nat}, h: MNat.le(140n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 140, Lemmas.u32_to_nat_inj(c, 140, Equal.trans(Nat, U32.to_nat(c), 140n, U32.to_nat(140), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 140, _) == Some{SCon{Chr{140}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go141(p, c, t, bits, e, h, tail)

def go139(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 139n+n : Nat}, h: MNat.le(139n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 139, Lemmas.u32_to_nat_inj(c, 139, Equal.trans(Nat, U32.to_nat(c), 139n, U32.to_nat(139), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 139, _) == Some{SCon{Chr{139}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go140(p, c, t, bits, e, h, tail)

def go138(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 138n+n : Nat}, h: MNat.le(138n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 138, Lemmas.u32_to_nat_inj(c, 138, Equal.trans(Nat, U32.to_nat(c), 138n, U32.to_nat(138), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 138, _) == Some{SCon{Chr{138}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go139(p, c, t, bits, e, h, tail)

def go137(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 137n+n : Nat}, h: MNat.le(137n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 137, Lemmas.u32_to_nat_inj(c, 137, Equal.trans(Nat, U32.to_nat(c), 137n, U32.to_nat(137), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 137, _) == Some{SCon{Chr{137}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go138(p, c, t, bits, e, h, tail)

def go136(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 136n+n : Nat}, h: MNat.le(136n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 136, Lemmas.u32_to_nat_inj(c, 136, Equal.trans(Nat, U32.to_nat(c), 136n, U32.to_nat(136), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 136, _) == Some{SCon{Chr{136}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go137(p, c, t, bits, e, h, tail)

def go135(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 135n+n : Nat}, h: MNat.le(135n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 135, Lemmas.u32_to_nat_inj(c, 135, Equal.trans(Nat, U32.to_nat(c), 135n, U32.to_nat(135), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 135, _) == Some{SCon{Chr{135}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go136(p, c, t, bits, e, h, tail)

def go134(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 134n+n : Nat}, h: MNat.le(134n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 134, Lemmas.u32_to_nat_inj(c, 134, Equal.trans(Nat, U32.to_nat(c), 134n, U32.to_nat(134), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 134, _) == Some{SCon{Chr{134}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go135(p, c, t, bits, e, h, tail)

def go133(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 133n+n : Nat}, h: MNat.le(133n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 133, Lemmas.u32_to_nat_inj(c, 133, Equal.trans(Nat, U32.to_nat(c), 133n, U32.to_nat(133), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 133, _) == Some{SCon{Chr{133}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go134(p, c, t, bits, e, h, tail)

def go132(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 132n+n : Nat}, h: MNat.le(132n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 132, Lemmas.u32_to_nat_inj(c, 132, Equal.trans(Nat, U32.to_nat(c), 132n, U32.to_nat(132), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 132, _) == Some{SCon{Chr{132}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go133(p, c, t, bits, e, h, tail)

def go131(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 131n+n : Nat}, h: MNat.le(131n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 131, Lemmas.u32_to_nat_inj(c, 131, Equal.trans(Nat, U32.to_nat(c), 131n, U32.to_nat(131), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 131, _) == Some{SCon{Chr{131}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go132(p, c, t, bits, e, h, tail)

def go130(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 130n+n : Nat}, h: MNat.le(130n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 130, Lemmas.u32_to_nat_inj(c, 130, Equal.trans(Nat, U32.to_nat(c), 130n, U32.to_nat(130), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 130, _) == Some{SCon{Chr{130}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go131(p, c, t, bits, e, h, tail)

def go129(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 129n+n : Nat}, h: MNat.le(129n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 129, Lemmas.u32_to_nat_inj(c, 129, Equal.trans(Nat, U32.to_nat(c), 129n, U32.to_nat(129), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 129, _) == Some{SCon{Chr{129}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go130(p, c, t, bits, e, h, tail)

def go128(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 128n+n : Nat}, h: MNat.le(128n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 128, Lemmas.u32_to_nat_inj(c, 128, Equal.trans(Nat, U32.to_nat(c), 128n, U32.to_nat(128), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 128, _) == Some{SCon{Chr{128}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go129(p, c, t, bits, e, h, tail)

def go127(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 127n+n : Nat}, h: MNat.le(127n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 127, Lemmas.u32_to_nat_inj(c, 127, Equal.trans(Nat, U32.to_nat(c), 127n, U32.to_nat(127), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 127, _) == Some{SCon{Chr{127}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go128(p, c, t, bits, e, h, tail)

def go126(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 126n+n : Nat}, h: MNat.le(126n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 126, Lemmas.u32_to_nat_inj(c, 126, Equal.trans(Nat, U32.to_nat(c), 126n, U32.to_nat(126), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 126, _) == Some{SCon{Chr{126}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go127(p, c, t, bits, e, h, tail)

def go125(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 125n+n : Nat}, h: MNat.le(125n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 125, Lemmas.u32_to_nat_inj(c, 125, Equal.trans(Nat, U32.to_nat(c), 125n, U32.to_nat(125), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 125, _) == Some{SCon{Chr{125}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go126(p, c, t, bits, e, h, tail)

def go124(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 124n+n : Nat}, h: MNat.le(124n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 124, Lemmas.u32_to_nat_inj(c, 124, Equal.trans(Nat, U32.to_nat(c), 124n, U32.to_nat(124), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 124, _) == Some{SCon{Chr{124}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go125(p, c, t, bits, e, h, tail)

def go123(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 123n+n : Nat}, h: MNat.le(123n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 123, Lemmas.u32_to_nat_inj(c, 123, Equal.trans(Nat, U32.to_nat(c), 123n, U32.to_nat(123), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 123, _) == Some{SCon{Chr{123}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go124(p, c, t, bits, e, h, tail)

def go122(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 122n+n : Nat}, h: MNat.le(122n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 122, Lemmas.u32_to_nat_inj(c, 122, Equal.trans(Nat, U32.to_nat(c), 122n, U32.to_nat(122), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 122, _) == Some{SCon{Chr{122}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go123(p, c, t, bits, e, h, tail)

def go121(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 121n+n : Nat}, h: MNat.le(121n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 121, Lemmas.u32_to_nat_inj(c, 121, Equal.trans(Nat, U32.to_nat(c), 121n, U32.to_nat(121), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 121, _) == Some{SCon{Chr{121}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go122(p, c, t, bits, e, h, tail)

def go120(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 120n+n : Nat}, h: MNat.le(120n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 120, Lemmas.u32_to_nat_inj(c, 120, Equal.trans(Nat, U32.to_nat(c), 120n, U32.to_nat(120), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 120, _) == Some{SCon{Chr{120}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go121(p, c, t, bits, e, h, tail)

def go119(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 119n+n : Nat}, h: MNat.le(119n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 119, Lemmas.u32_to_nat_inj(c, 119, Equal.trans(Nat, U32.to_nat(c), 119n, U32.to_nat(119), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 119, _) == Some{SCon{Chr{119}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go120(p, c, t, bits, e, h, tail)

def go118(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 118n+n : Nat}, h: MNat.le(118n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 118, Lemmas.u32_to_nat_inj(c, 118, Equal.trans(Nat, U32.to_nat(c), 118n, U32.to_nat(118), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 118, _) == Some{SCon{Chr{118}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go119(p, c, t, bits, e, h, tail)

def go117(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 117n+n : Nat}, h: MNat.le(117n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 117, Lemmas.u32_to_nat_inj(c, 117, Equal.trans(Nat, U32.to_nat(c), 117n, U32.to_nat(117), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 117, _) == Some{SCon{Chr{117}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go118(p, c, t, bits, e, h, tail)

def go116(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 116n+n : Nat}, h: MNat.le(116n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 116, Lemmas.u32_to_nat_inj(c, 116, Equal.trans(Nat, U32.to_nat(c), 116n, U32.to_nat(116), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 116, _) == Some{SCon{Chr{116}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go117(p, c, t, bits, e, h, tail)

def go115(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 115n+n : Nat}, h: MNat.le(115n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 115, Lemmas.u32_to_nat_inj(c, 115, Equal.trans(Nat, U32.to_nat(c), 115n, U32.to_nat(115), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 115, _) == Some{SCon{Chr{115}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go116(p, c, t, bits, e, h, tail)

def go114(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 114n+n : Nat}, h: MNat.le(114n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 114, Lemmas.u32_to_nat_inj(c, 114, Equal.trans(Nat, U32.to_nat(c), 114n, U32.to_nat(114), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 114, _) == Some{SCon{Chr{114}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go115(p, c, t, bits, e, h, tail)

def go113(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 113n+n : Nat}, h: MNat.le(113n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 113, Lemmas.u32_to_nat_inj(c, 113, Equal.trans(Nat, U32.to_nat(c), 113n, U32.to_nat(113), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 113, _) == Some{SCon{Chr{113}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go114(p, c, t, bits, e, h, tail)

def go112(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 112n+n : Nat}, h: MNat.le(112n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 112, Lemmas.u32_to_nat_inj(c, 112, Equal.trans(Nat, U32.to_nat(c), 112n, U32.to_nat(112), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 112, _) == Some{SCon{Chr{112}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go113(p, c, t, bits, e, h, tail)

def go111(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 111n+n : Nat}, h: MNat.le(111n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 111, Lemmas.u32_to_nat_inj(c, 111, Equal.trans(Nat, U32.to_nat(c), 111n, U32.to_nat(111), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 111, _) == Some{SCon{Chr{111}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go112(p, c, t, bits, e, h, tail)

def go110(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 110n+n : Nat}, h: MNat.le(110n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 110, Lemmas.u32_to_nat_inj(c, 110, Equal.trans(Nat, U32.to_nat(c), 110n, U32.to_nat(110), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 110, _) == Some{SCon{Chr{110}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go111(p, c, t, bits, e, h, tail)

def go109(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 109n+n : Nat}, h: MNat.le(109n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 109, Lemmas.u32_to_nat_inj(c, 109, Equal.trans(Nat, U32.to_nat(c), 109n, U32.to_nat(109), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 109, _) == Some{SCon{Chr{109}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go110(p, c, t, bits, e, h, tail)

def go108(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 108n+n : Nat}, h: MNat.le(108n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 108, Lemmas.u32_to_nat_inj(c, 108, Equal.trans(Nat, U32.to_nat(c), 108n, U32.to_nat(108), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 108, _) == Some{SCon{Chr{108}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go109(p, c, t, bits, e, h, tail)

def go107(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 107n+n : Nat}, h: MNat.le(107n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 107, Lemmas.u32_to_nat_inj(c, 107, Equal.trans(Nat, U32.to_nat(c), 107n, U32.to_nat(107), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 107, _) == Some{SCon{Chr{107}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go108(p, c, t, bits, e, h, tail)

def go106(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 106n+n : Nat}, h: MNat.le(106n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 106, Lemmas.u32_to_nat_inj(c, 106, Equal.trans(Nat, U32.to_nat(c), 106n, U32.to_nat(106), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 106, _) == Some{SCon{Chr{106}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go107(p, c, t, bits, e, h, tail)

def go105(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 105n+n : Nat}, h: MNat.le(105n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 105, Lemmas.u32_to_nat_inj(c, 105, Equal.trans(Nat, U32.to_nat(c), 105n, U32.to_nat(105), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 105, _) == Some{SCon{Chr{105}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go106(p, c, t, bits, e, h, tail)

def go104(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 104n+n : Nat}, h: MNat.le(104n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 104, Lemmas.u32_to_nat_inj(c, 104, Equal.trans(Nat, U32.to_nat(c), 104n, U32.to_nat(104), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 104, _) == Some{SCon{Chr{104}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go105(p, c, t, bits, e, h, tail)

def go103(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 103n+n : Nat}, h: MNat.le(103n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 103, Lemmas.u32_to_nat_inj(c, 103, Equal.trans(Nat, U32.to_nat(c), 103n, U32.to_nat(103), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 103, _) == Some{SCon{Chr{103}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go104(p, c, t, bits, e, h, tail)

def go102(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 102n+n : Nat}, h: MNat.le(102n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 102, Lemmas.u32_to_nat_inj(c, 102, Equal.trans(Nat, U32.to_nat(c), 102n, U32.to_nat(102), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 102, _) == Some{SCon{Chr{102}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go103(p, c, t, bits, e, h, tail)

def go101(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 101n+n : Nat}, h: MNat.le(101n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 101, Lemmas.u32_to_nat_inj(c, 101, Equal.trans(Nat, U32.to_nat(c), 101n, U32.to_nat(101), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 101, _) == Some{SCon{Chr{101}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go102(p, c, t, bits, e, h, tail)

def go100(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 100n+n : Nat}, h: MNat.le(100n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 100, Lemmas.u32_to_nat_inj(c, 100, Equal.trans(Nat, U32.to_nat(c), 100n, U32.to_nat(100), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 100, _) == Some{SCon{Chr{100}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go101(p, c, t, bits, e, h, tail)

def go99(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 99n+n : Nat}, h: MNat.le(99n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 99, Lemmas.u32_to_nat_inj(c, 99, Equal.trans(Nat, U32.to_nat(c), 99n, U32.to_nat(99), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 99, _) == Some{SCon{Chr{99}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go100(p, c, t, bits, e, h, tail)

def go98(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 98n+n : Nat}, h: MNat.le(98n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 98, Lemmas.u32_to_nat_inj(c, 98, Equal.trans(Nat, U32.to_nat(c), 98n, U32.to_nat(98), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 98, _) == Some{SCon{Chr{98}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go99(p, c, t, bits, e, h, tail)

def go97(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 97n+n : Nat}, h: MNat.le(97n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 97, Lemmas.u32_to_nat_inj(c, 97, Equal.trans(Nat, U32.to_nat(c), 97n, U32.to_nat(97), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 97, _) == Some{SCon{Chr{97}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go98(p, c, t, bits, e, h, tail)

def go96(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 96n+n : Nat}, h: MNat.le(96n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 96, Lemmas.u32_to_nat_inj(c, 96, Equal.trans(Nat, U32.to_nat(c), 96n, U32.to_nat(96), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 96, _) == Some{SCon{Chr{96}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go97(p, c, t, bits, e, h, tail)

def go95(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 95n+n : Nat}, h: MNat.le(95n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 95, Lemmas.u32_to_nat_inj(c, 95, Equal.trans(Nat, U32.to_nat(c), 95n, U32.to_nat(95), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 95, _) == Some{SCon{Chr{95}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go96(p, c, t, bits, e, h, tail)

def go94(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 94n+n : Nat}, h: MNat.le(94n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 94, Lemmas.u32_to_nat_inj(c, 94, Equal.trans(Nat, U32.to_nat(c), 94n, U32.to_nat(94), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 94, _) == Some{SCon{Chr{94}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go95(p, c, t, bits, e, h, tail)

def go93(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 93n+n : Nat}, h: MNat.le(93n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 93, Lemmas.u32_to_nat_inj(c, 93, Equal.trans(Nat, U32.to_nat(c), 93n, U32.to_nat(93), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 93, _) == Some{SCon{Chr{93}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go94(p, c, t, bits, e, h, tail)

def go92(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 92n+n : Nat}, h: MNat.le(92n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 92, Lemmas.u32_to_nat_inj(c, 92, Equal.trans(Nat, U32.to_nat(c), 92n, U32.to_nat(92), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 92, _) == Some{SCon{Chr{92}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go93(p, c, t, bits, e, h, tail)

def go91(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 91n+n : Nat}, h: MNat.le(91n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 91, Lemmas.u32_to_nat_inj(c, 91, Equal.trans(Nat, U32.to_nat(c), 91n, U32.to_nat(91), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 91, _) == Some{SCon{Chr{91}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go92(p, c, t, bits, e, h, tail)

def go90(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 90n+n : Nat}, h: MNat.le(90n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 90, Lemmas.u32_to_nat_inj(c, 90, Equal.trans(Nat, U32.to_nat(c), 90n, U32.to_nat(90), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 90, _) == Some{SCon{Chr{90}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go91(p, c, t, bits, e, h, tail)

def go89(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 89n+n : Nat}, h: MNat.le(89n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 89, Lemmas.u32_to_nat_inj(c, 89, Equal.trans(Nat, U32.to_nat(c), 89n, U32.to_nat(89), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 89, _) == Some{SCon{Chr{89}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go90(p, c, t, bits, e, h, tail)

def go88(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 88n+n : Nat}, h: MNat.le(88n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 88, Lemmas.u32_to_nat_inj(c, 88, Equal.trans(Nat, U32.to_nat(c), 88n, U32.to_nat(88), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 88, _) == Some{SCon{Chr{88}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go89(p, c, t, bits, e, h, tail)

def go87(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 87n+n : Nat}, h: MNat.le(87n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 87, Lemmas.u32_to_nat_inj(c, 87, Equal.trans(Nat, U32.to_nat(c), 87n, U32.to_nat(87), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 87, _) == Some{SCon{Chr{87}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go88(p, c, t, bits, e, h, tail)

def go86(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 86n+n : Nat}, h: MNat.le(86n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 86, Lemmas.u32_to_nat_inj(c, 86, Equal.trans(Nat, U32.to_nat(c), 86n, U32.to_nat(86), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 86, _) == Some{SCon{Chr{86}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go87(p, c, t, bits, e, h, tail)

def go85(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 85n+n : Nat}, h: MNat.le(85n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 85, Lemmas.u32_to_nat_inj(c, 85, Equal.trans(Nat, U32.to_nat(c), 85n, U32.to_nat(85), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 85, _) == Some{SCon{Chr{85}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go86(p, c, t, bits, e, h, tail)

def go84(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 84n+n : Nat}, h: MNat.le(84n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 84, Lemmas.u32_to_nat_inj(c, 84, Equal.trans(Nat, U32.to_nat(c), 84n, U32.to_nat(84), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 84, _) == Some{SCon{Chr{84}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go85(p, c, t, bits, e, h, tail)

def go83(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 83n+n : Nat}, h: MNat.le(83n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 83, Lemmas.u32_to_nat_inj(c, 83, Equal.trans(Nat, U32.to_nat(c), 83n, U32.to_nat(83), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 83, _) == Some{SCon{Chr{83}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go84(p, c, t, bits, e, h, tail)

def go82(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 82n+n : Nat}, h: MNat.le(82n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 82, Lemmas.u32_to_nat_inj(c, 82, Equal.trans(Nat, U32.to_nat(c), 82n, U32.to_nat(82), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 82, _) == Some{SCon{Chr{82}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go83(p, c, t, bits, e, h, tail)

def go81(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 81n+n : Nat}, h: MNat.le(81n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 81, Lemmas.u32_to_nat_inj(c, 81, Equal.trans(Nat, U32.to_nat(c), 81n, U32.to_nat(81), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 81, _) == Some{SCon{Chr{81}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go82(p, c, t, bits, e, h, tail)

def go80(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 80n+n : Nat}, h: MNat.le(80n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 80, Lemmas.u32_to_nat_inj(c, 80, Equal.trans(Nat, U32.to_nat(c), 80n, U32.to_nat(80), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 80, _) == Some{SCon{Chr{80}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go81(p, c, t, bits, e, h, tail)

def go79(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 79n+n : Nat}, h: MNat.le(79n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 79, Lemmas.u32_to_nat_inj(c, 79, Equal.trans(Nat, U32.to_nat(c), 79n, U32.to_nat(79), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 79, _) == Some{SCon{Chr{79}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go80(p, c, t, bits, e, h, tail)

def go78(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 78n+n : Nat}, h: MNat.le(78n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 78, Lemmas.u32_to_nat_inj(c, 78, Equal.trans(Nat, U32.to_nat(c), 78n, U32.to_nat(78), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 78, _) == Some{SCon{Chr{78}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go79(p, c, t, bits, e, h, tail)

def go77(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 77n+n : Nat}, h: MNat.le(77n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 77, Lemmas.u32_to_nat_inj(c, 77, Equal.trans(Nat, U32.to_nat(c), 77n, U32.to_nat(77), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 77, _) == Some{SCon{Chr{77}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go78(p, c, t, bits, e, h, tail)

def go76(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 76n+n : Nat}, h: MNat.le(76n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 76, Lemmas.u32_to_nat_inj(c, 76, Equal.trans(Nat, U32.to_nat(c), 76n, U32.to_nat(76), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 76, _) == Some{SCon{Chr{76}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go77(p, c, t, bits, e, h, tail)

def go75(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 75n+n : Nat}, h: MNat.le(75n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 75, Lemmas.u32_to_nat_inj(c, 75, Equal.trans(Nat, U32.to_nat(c), 75n, U32.to_nat(75), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 75, _) == Some{SCon{Chr{75}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go76(p, c, t, bits, e, h, tail)

def go74(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 74n+n : Nat}, h: MNat.le(74n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 74, Lemmas.u32_to_nat_inj(c, 74, Equal.trans(Nat, U32.to_nat(c), 74n, U32.to_nat(74), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 74, _) == Some{SCon{Chr{74}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go75(p, c, t, bits, e, h, tail)

def go73(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 73n+n : Nat}, h: MNat.le(73n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 73, Lemmas.u32_to_nat_inj(c, 73, Equal.trans(Nat, U32.to_nat(c), 73n, U32.to_nat(73), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 73, _) == Some{SCon{Chr{73}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go74(p, c, t, bits, e, h, tail)

def go72(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 72n+n : Nat}, h: MNat.le(72n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 72, Lemmas.u32_to_nat_inj(c, 72, Equal.trans(Nat, U32.to_nat(c), 72n, U32.to_nat(72), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 72, _) == Some{SCon{Chr{72}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go73(p, c, t, bits, e, h, tail)

def go71(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 71n+n : Nat}, h: MNat.le(71n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 71, Lemmas.u32_to_nat_inj(c, 71, Equal.trans(Nat, U32.to_nat(c), 71n, U32.to_nat(71), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 71, _) == Some{SCon{Chr{71}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go72(p, c, t, bits, e, h, tail)

def go70(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 70n+n : Nat}, h: MNat.le(70n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 70, Lemmas.u32_to_nat_inj(c, 70, Equal.trans(Nat, U32.to_nat(c), 70n, U32.to_nat(70), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 70, _) == Some{SCon{Chr{70}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go71(p, c, t, bits, e, h, tail)

def go69(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 69n+n : Nat}, h: MNat.le(69n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 69, Lemmas.u32_to_nat_inj(c, 69, Equal.trans(Nat, U32.to_nat(c), 69n, U32.to_nat(69), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 69, _) == Some{SCon{Chr{69}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go70(p, c, t, bits, e, h, tail)

def go68(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 68n+n : Nat}, h: MNat.le(68n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 68, Lemmas.u32_to_nat_inj(c, 68, Equal.trans(Nat, U32.to_nat(c), 68n, U32.to_nat(68), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 68, _) == Some{SCon{Chr{68}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go69(p, c, t, bits, e, h, tail)

def go67(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 67n+n : Nat}, h: MNat.le(67n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 67, Lemmas.u32_to_nat_inj(c, 67, Equal.trans(Nat, U32.to_nat(c), 67n, U32.to_nat(67), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 67, _) == Some{SCon{Chr{67}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go68(p, c, t, bits, e, h, tail)

def go66(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 66n+n : Nat}, h: MNat.le(66n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 66, Lemmas.u32_to_nat_inj(c, 66, Equal.trans(Nat, U32.to_nat(c), 66n, U32.to_nat(66), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 66, _) == Some{SCon{Chr{66}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go67(p, c, t, bits, e, h, tail)

def go65(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 65n+n : Nat}, h: MNat.le(65n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 65, Lemmas.u32_to_nat_inj(c, 65, Equal.trans(Nat, U32.to_nat(c), 65n, U32.to_nat(65), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 65, _) == Some{SCon{Chr{65}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go66(p, c, t, bits, e, h, tail)

def go64(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 64n+n : Nat}, h: MNat.le(64n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 64, Lemmas.u32_to_nat_inj(c, 64, Equal.trans(Nat, U32.to_nat(c), 64n, U32.to_nat(64), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 64, _) == Some{SCon{Chr{64}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go65(p, c, t, bits, e, h, tail)

def go63(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 63n+n : Nat}, h: MNat.le(63n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 63, Lemmas.u32_to_nat_inj(c, 63, Equal.trans(Nat, U32.to_nat(c), 63n, U32.to_nat(63), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 63, _) == Some{SCon{Chr{63}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go64(p, c, t, bits, e, h, tail)

def go62(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 62n+n : Nat}, h: MNat.le(62n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 62, Lemmas.u32_to_nat_inj(c, 62, Equal.trans(Nat, U32.to_nat(c), 62n, U32.to_nat(62), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 62, _) == Some{SCon{Chr{62}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go63(p, c, t, bits, e, h, tail)

def go61(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 61n+n : Nat}, h: MNat.le(61n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 61, Lemmas.u32_to_nat_inj(c, 61, Equal.trans(Nat, U32.to_nat(c), 61n, U32.to_nat(61), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 61, _) == Some{SCon{Chr{61}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go62(p, c, t, bits, e, h, tail)

def go60(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 60n+n : Nat}, h: MNat.le(60n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 60, Lemmas.u32_to_nat_inj(c, 60, Equal.trans(Nat, U32.to_nat(c), 60n, U32.to_nat(60), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 60, _) == Some{SCon{Chr{60}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go61(p, c, t, bits, e, h, tail)

def go59(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 59n+n : Nat}, h: MNat.le(59n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 59, Lemmas.u32_to_nat_inj(c, 59, Equal.trans(Nat, U32.to_nat(c), 59n, U32.to_nat(59), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 59, _) == Some{SCon{Chr{59}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go60(p, c, t, bits, e, h, tail)

def go58(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 58n+n : Nat}, h: MNat.le(58n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 58, Lemmas.u32_to_nat_inj(c, 58, Equal.trans(Nat, U32.to_nat(c), 58n, U32.to_nat(58), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 58, _) == Some{SCon{Chr{58}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go59(p, c, t, bits, e, h, tail)

def go57(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 57n+n : Nat}, h: MNat.le(57n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 57, Lemmas.u32_to_nat_inj(c, 57, Equal.trans(Nat, U32.to_nat(c), 57n, U32.to_nat(57), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 57, _) == Some{SCon{Chr{57}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go58(p, c, t, bits, e, h, tail)

def go56(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 56n+n : Nat}, h: MNat.le(56n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 56, Lemmas.u32_to_nat_inj(c, 56, Equal.trans(Nat, U32.to_nat(c), 56n, U32.to_nat(56), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 56, _) == Some{SCon{Chr{56}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go57(p, c, t, bits, e, h, tail)

def go55(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 55n+n : Nat}, h: MNat.le(55n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 55, Lemmas.u32_to_nat_inj(c, 55, Equal.trans(Nat, U32.to_nat(c), 55n, U32.to_nat(55), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 55, _) == Some{SCon{Chr{55}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go56(p, c, t, bits, e, h, tail)

def go54(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 54n+n : Nat}, h: MNat.le(54n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 54, Lemmas.u32_to_nat_inj(c, 54, Equal.trans(Nat, U32.to_nat(c), 54n, U32.to_nat(54), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 54, _) == Some{SCon{Chr{54}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go55(p, c, t, bits, e, h, tail)

def go53(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 53n+n : Nat}, h: MNat.le(53n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 53, Lemmas.u32_to_nat_inj(c, 53, Equal.trans(Nat, U32.to_nat(c), 53n, U32.to_nat(53), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 53, _) == Some{SCon{Chr{53}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go54(p, c, t, bits, e, h, tail)

def go52(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 52n+n : Nat}, h: MNat.le(52n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 52, Lemmas.u32_to_nat_inj(c, 52, Equal.trans(Nat, U32.to_nat(c), 52n, U32.to_nat(52), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 52, _) == Some{SCon{Chr{52}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go53(p, c, t, bits, e, h, tail)

def go51(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 51n+n : Nat}, h: MNat.le(51n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 51, Lemmas.u32_to_nat_inj(c, 51, Equal.trans(Nat, U32.to_nat(c), 51n, U32.to_nat(51), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 51, _) == Some{SCon{Chr{51}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go52(p, c, t, bits, e, h, tail)

def go50(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 50n+n : Nat}, h: MNat.le(50n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 50, Lemmas.u32_to_nat_inj(c, 50, Equal.trans(Nat, U32.to_nat(c), 50n, U32.to_nat(50), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 50, _) == Some{SCon{Chr{50}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go51(p, c, t, bits, e, h, tail)

def go49(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 49n+n : Nat}, h: MNat.le(49n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 49, Lemmas.u32_to_nat_inj(c, 49, Equal.trans(Nat, U32.to_nat(c), 49n, U32.to_nat(49), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 49, _) == Some{SCon{Chr{49}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go50(p, c, t, bits, e, h, tail)

def go48(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 48n+n : Nat}, h: MNat.le(48n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 48, Lemmas.u32_to_nat_inj(c, 48, Equal.trans(Nat, U32.to_nat(c), 48n, U32.to_nat(48), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 48, _) == Some{SCon{Chr{48}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go49(p, c, t, bits, e, h, tail)

def go47(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 47n+n : Nat}, h: MNat.le(47n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 47, Lemmas.u32_to_nat_inj(c, 47, Equal.trans(Nat, U32.to_nat(c), 47n, U32.to_nat(47), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 47, _) == Some{SCon{Chr{47}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go48(p, c, t, bits, e, h, tail)

def go46(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 46n+n : Nat}, h: MNat.le(46n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 46, Lemmas.u32_to_nat_inj(c, 46, Equal.trans(Nat, U32.to_nat(c), 46n, U32.to_nat(46), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 46, _) == Some{SCon{Chr{46}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go47(p, c, t, bits, e, h, tail)

def go45(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 45n+n : Nat}, h: MNat.le(45n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 45, Lemmas.u32_to_nat_inj(c, 45, Equal.trans(Nat, U32.to_nat(c), 45n, U32.to_nat(45), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 45, _) == Some{SCon{Chr{45}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go46(p, c, t, bits, e, h, tail)

def go44(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 44n+n : Nat}, h: MNat.le(44n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 44, Lemmas.u32_to_nat_inj(c, 44, Equal.trans(Nat, U32.to_nat(c), 44n, U32.to_nat(44), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 44, _) == Some{SCon{Chr{44}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go45(p, c, t, bits, e, h, tail)

def go43(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 43n+n : Nat}, h: MNat.le(43n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 43, Lemmas.u32_to_nat_inj(c, 43, Equal.trans(Nat, U32.to_nat(c), 43n, U32.to_nat(43), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 43, _) == Some{SCon{Chr{43}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go44(p, c, t, bits, e, h, tail)

def go42(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 42n+n : Nat}, h: MNat.le(42n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 42, Lemmas.u32_to_nat_inj(c, 42, Equal.trans(Nat, U32.to_nat(c), 42n, U32.to_nat(42), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 42, _) == Some{SCon{Chr{42}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go43(p, c, t, bits, e, h, tail)

def go41(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 41n+n : Nat}, h: MNat.le(41n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 41, Lemmas.u32_to_nat_inj(c, 41, Equal.trans(Nat, U32.to_nat(c), 41n, U32.to_nat(41), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 41, _) == Some{SCon{Chr{41}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go42(p, c, t, bits, e, h, tail)

def go40(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 40n+n : Nat}, h: MNat.le(40n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 40, Lemmas.u32_to_nat_inj(c, 40, Equal.trans(Nat, U32.to_nat(c), 40n, U32.to_nat(40), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 40, _) == Some{SCon{Chr{40}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go41(p, c, t, bits, e, h, tail)

def go39(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 39n+n : Nat}, h: MNat.le(39n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 39, Lemmas.u32_to_nat_inj(c, 39, Equal.trans(Nat, U32.to_nat(c), 39n, U32.to_nat(39), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 39, _) == Some{SCon{Chr{39}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go40(p, c, t, bits, e, h, tail)

def go38(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 38n+n : Nat}, h: MNat.le(38n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 38, Lemmas.u32_to_nat_inj(c, 38, Equal.trans(Nat, U32.to_nat(c), 38n, U32.to_nat(38), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 38, _) == Some{SCon{Chr{38}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go39(p, c, t, bits, e, h, tail)

def go37(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 37n+n : Nat}, h: MNat.le(37n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 37, Lemmas.u32_to_nat_inj(c, 37, Equal.trans(Nat, U32.to_nat(c), 37n, U32.to_nat(37), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 37, _) == Some{SCon{Chr{37}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go38(p, c, t, bits, e, h, tail)

def go36(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 36n+n : Nat}, h: MNat.le(36n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 36, Lemmas.u32_to_nat_inj(c, 36, Equal.trans(Nat, U32.to_nat(c), 36n, U32.to_nat(36), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 36, _) == Some{SCon{Chr{36}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go37(p, c, t, bits, e, h, tail)

def go35(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 35n+n : Nat}, h: MNat.le(35n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 35, Lemmas.u32_to_nat_inj(c, 35, Equal.trans(Nat, U32.to_nat(c), 35n, U32.to_nat(35), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 35, _) == Some{SCon{Chr{35}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go36(p, c, t, bits, e, h, tail)

def go34(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 34n+n : Nat}, h: MNat.le(34n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 34, Lemmas.u32_to_nat_inj(c, 34, Equal.trans(Nat, U32.to_nat(c), 34n, U32.to_nat(34), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 34, _) == Some{SCon{Chr{34}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go35(p, c, t, bits, e, h, tail)

def go33(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 33n+n : Nat}, h: MNat.le(33n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 33, Lemmas.u32_to_nat_inj(c, 33, Equal.trans(Nat, U32.to_nat(c), 33n, U32.to_nat(33), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 33, _) == Some{SCon{Chr{33}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go34(p, c, t, bits, e, h, tail)

def go32(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 32n+n : Nat}, h: MNat.le(32n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 32, Lemmas.u32_to_nat_inj(c, 32, Equal.trans(Nat, U32.to_nat(c), 32n, U32.to_nat(32), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 32, _) == Some{SCon{Chr{32}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go33(p, c, t, bits, e, h, tail)

def go31(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 31n+n : Nat}, h: MNat.le(31n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 31, Lemmas.u32_to_nat_inj(c, 31, Equal.trans(Nat, U32.to_nat(c), 31n, U32.to_nat(31), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 31, _) == Some{SCon{Chr{31}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go32(p, c, t, bits, e, h, tail)

def go30(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 30n+n : Nat}, h: MNat.le(30n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 30, Lemmas.u32_to_nat_inj(c, 30, Equal.trans(Nat, U32.to_nat(c), 30n, U32.to_nat(30), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 30, _) == Some{SCon{Chr{30}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go31(p, c, t, bits, e, h, tail)

def go29(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 29n+n : Nat}, h: MNat.le(29n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 29, Lemmas.u32_to_nat_inj(c, 29, Equal.trans(Nat, U32.to_nat(c), 29n, U32.to_nat(29), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 29, _) == Some{SCon{Chr{29}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go30(p, c, t, bits, e, h, tail)

def go28(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 28n+n : Nat}, h: MNat.le(28n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 28, Lemmas.u32_to_nat_inj(c, 28, Equal.trans(Nat, U32.to_nat(c), 28n, U32.to_nat(28), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 28, _) == Some{SCon{Chr{28}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go29(p, c, t, bits, e, h, tail)

def go27(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 27n+n : Nat}, h: MNat.le(27n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 27, Lemmas.u32_to_nat_inj(c, 27, Equal.trans(Nat, U32.to_nat(c), 27n, U32.to_nat(27), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 27, _) == Some{SCon{Chr{27}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go28(p, c, t, bits, e, h, tail)

def go26(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 26n+n : Nat}, h: MNat.le(26n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 26, Lemmas.u32_to_nat_inj(c, 26, Equal.trans(Nat, U32.to_nat(c), 26n, U32.to_nat(26), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 26, _) == Some{SCon{Chr{26}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go27(p, c, t, bits, e, h, tail)

def go25(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 25n+n : Nat}, h: MNat.le(25n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 25, Lemmas.u32_to_nat_inj(c, 25, Equal.trans(Nat, U32.to_nat(c), 25n, U32.to_nat(25), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 25, _) == Some{SCon{Chr{25}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go26(p, c, t, bits, e, h, tail)

def go24(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 24n+n : Nat}, h: MNat.le(24n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 24, Lemmas.u32_to_nat_inj(c, 24, Equal.trans(Nat, U32.to_nat(c), 24n, U32.to_nat(24), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 24, _) == Some{SCon{Chr{24}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go25(p, c, t, bits, e, h, tail)

def go23(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 23n+n : Nat}, h: MNat.le(23n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 23, Lemmas.u32_to_nat_inj(c, 23, Equal.trans(Nat, U32.to_nat(c), 23n, U32.to_nat(23), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 23, _) == Some{SCon{Chr{23}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go24(p, c, t, bits, e, h, tail)

def go22(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 22n+n : Nat}, h: MNat.le(22n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 22, Lemmas.u32_to_nat_inj(c, 22, Equal.trans(Nat, U32.to_nat(c), 22n, U32.to_nat(22), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 22, _) == Some{SCon{Chr{22}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go23(p, c, t, bits, e, h, tail)

def go21(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 21n+n : Nat}, h: MNat.le(21n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 21, Lemmas.u32_to_nat_inj(c, 21, Equal.trans(Nat, U32.to_nat(c), 21n, U32.to_nat(21), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 21, _) == Some{SCon{Chr{21}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go22(p, c, t, bits, e, h, tail)

def go20(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 20n+n : Nat}, h: MNat.le(20n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 20, Lemmas.u32_to_nat_inj(c, 20, Equal.trans(Nat, U32.to_nat(c), 20n, U32.to_nat(20), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 20, _) == Some{SCon{Chr{20}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go21(p, c, t, bits, e, h, tail)

def go19(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 19n+n : Nat}, h: MNat.le(19n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 19, Lemmas.u32_to_nat_inj(c, 19, Equal.trans(Nat, U32.to_nat(c), 19n, U32.to_nat(19), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 19, _) == Some{SCon{Chr{19}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go20(p, c, t, bits, e, h, tail)

def go18(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 18n+n : Nat}, h: MNat.le(18n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 18, Lemmas.u32_to_nat_inj(c, 18, Equal.trans(Nat, U32.to_nat(c), 18n, U32.to_nat(18), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 18, _) == Some{SCon{Chr{18}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go19(p, c, t, bits, e, h, tail)

def go17(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 17n+n : Nat}, h: MNat.le(17n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 17, Lemmas.u32_to_nat_inj(c, 17, Equal.trans(Nat, U32.to_nat(c), 17n, U32.to_nat(17), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 17, _) == Some{SCon{Chr{17}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go18(p, c, t, bits, e, h, tail)

def go16(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 16n+n : Nat}, h: MNat.le(16n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 16, Lemmas.u32_to_nat_inj(c, 16, Equal.trans(Nat, U32.to_nat(c), 16n, U32.to_nat(16), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 16, _) == Some{SCon{Chr{16}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go17(p, c, t, bits, e, h, tail)

def go15(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 15n+n : Nat}, h: MNat.le(15n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 15, Lemmas.u32_to_nat_inj(c, 15, Equal.trans(Nat, U32.to_nat(c), 15n, U32.to_nat(15), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 15, _) == Some{SCon{Chr{15}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go16(p, c, t, bits, e, h, tail)

def go14(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 14n+n : Nat}, h: MNat.le(14n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 14, Lemmas.u32_to_nat_inj(c, 14, Equal.trans(Nat, U32.to_nat(c), 14n, U32.to_nat(14), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 14, _) == Some{SCon{Chr{14}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go15(p, c, t, bits, e, h, tail)

def go13(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 13n+n : Nat}, h: MNat.le(13n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 13, Lemmas.u32_to_nat_inj(c, 13, Equal.trans(Nat, U32.to_nat(c), 13n, U32.to_nat(13), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 13, _) == Some{SCon{Chr{13}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go14(p, c, t, bits, e, h, tail)

def go12(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 12n+n : Nat}, h: MNat.le(12n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 12, Lemmas.u32_to_nat_inj(c, 12, Equal.trans(Nat, U32.to_nat(c), 12n, U32.to_nat(12), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 12, _) == Some{SCon{Chr{12}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go13(p, c, t, bits, e, h, tail)

def go11(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 11n+n : Nat}, h: MNat.le(11n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 11, Lemmas.u32_to_nat_inj(c, 11, Equal.trans(Nat, U32.to_nat(c), 11n, U32.to_nat(11), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 11, _) == Some{SCon{Chr{11}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go12(p, c, t, bits, e, h, tail)

def go10(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 10n+n : Nat}, h: MNat.le(10n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 10, Lemmas.u32_to_nat_inj(c, 10, Equal.trans(Nat, U32.to_nat(c), 10n, U32.to_nat(10), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 10, _) == Some{SCon{Chr{10}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go11(p, c, t, bits, e, h, tail)

def go9(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 9n+n : Nat}, h: MNat.le(9n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 9, Lemmas.u32_to_nat_inj(c, 9, Equal.trans(Nat, U32.to_nat(c), 9n, U32.to_nat(9), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 9, _) == Some{SCon{Chr{9}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go10(p, c, t, bits, e, h, tail)

def go8(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 8n+n : Nat}, h: MNat.le(8n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 8, Lemmas.u32_to_nat_inj(c, 8, Equal.trans(Nat, U32.to_nat(c), 8n, U32.to_nat(8), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 8, _) == Some{SCon{Chr{8}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go9(p, c, t, bits, e, h, tail)

def go7(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 7n+n : Nat}, h: MNat.le(7n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 7, Lemmas.u32_to_nat_inj(c, 7, Equal.trans(Nat, U32.to_nat(c), 7n, U32.to_nat(7), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 7, _) == Some{SCon{Chr{7}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go8(p, c, t, bits, e, h, tail)

def go6(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 6n+n : Nat}, h: MNat.le(6n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 6, Lemmas.u32_to_nat_inj(c, 6, Equal.trans(Nat, U32.to_nat(c), 6n, U32.to_nat(6), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 6, _) == Some{SCon{Chr{6}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go7(p, c, t, bits, e, h, tail)

def go5(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 5n+n : Nat}, h: MNat.le(5n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 5, Lemmas.u32_to_nat_inj(c, 5, Equal.trans(Nat, U32.to_nat(c), 5n, U32.to_nat(5), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 5, _) == Some{SCon{Chr{5}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go6(p, c, t, bits, e, h, tail)

def go4(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 4n+n : Nat}, h: MNat.le(4n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 4, Lemmas.u32_to_nat_inj(c, 4, Equal.trans(Nat, U32.to_nat(c), 4n, U32.to_nat(4), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 4, _) == Some{SCon{Chr{4}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go5(p, c, t, bits, e, h, tail)

def go3(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 3n+n : Nat}, h: MNat.le(3n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 3, Lemmas.u32_to_nat_inj(c, 3, Equal.trans(Nat, U32.to_nat(c), 3n, U32.to_nat(3), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 3, _) == Some{SCon{Chr{3}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go4(p, c, t, bits, e, h, tail)

def go2(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 2n+n : Nat}, h: MNat.le(2n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 2, Lemmas.u32_to_nat_inj(c, 2, Equal.trans(Nat, U32.to_nat(c), 2n, U32.to_nat(2), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 2, _) == Some{SCon{Chr{2}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go3(p, c, t, bits, e, h, tail)

def go1(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == 1n+n : Nat}, h: MNat.le(1n+n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 1, Lemmas.u32_to_nat_inj(c, 1, Equal.trans(Nat, U32.to_nat(c), 1n, U32.to_nat(1), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 1, _) == Some{SCon{Chr{1}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go2(p, c, t, bits, e, h, tail)

def go0(n: Nat, +c: U32, t: String, bits: List<&2, Bool>, e: {U32.to_nat(c) == n : Nat}, h: MNat.le(n, 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  match n:
    case 0n:
      %Equal.sym(U32, c, 0, Lemmas.u32_to_nat_inj(c, 0, Equal.trans(Nat, U32.to_nat(c), 0n, U32.to_nat(0), e, {==}))) : {decode(SCon{Chr{_}, t}, emit(U32.to_nat(H.width(_)), code_bits(H.code(_)), bits)) == Some{SCon{Chr{_}, t}} : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, String>, decode(t, bits), Some{t}, tail) : {join(True{}, 0, _) == Some{SCon{Chr{0}, t}} : Maybe<&2, String>}
      {==}
    case 1n+p:
      go1(p, c, t, bits, e, h, tail)

def round_char(+c: U32, t: String, bits: List<&2, Bool>, h: MNat.le(U32.to_nat(c), 255n), tail: {decode(t, bits) == Some{t} : Maybe<&2, String>}) ->
    {decode(SCon{Chr{c}, t}, emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), bits)) == Some{SCon{Chr{c}, t}} : Maybe<&2, String>}:
  go0(U32.to_nat(c), c, t, bits, {==}, h, tail)

def emit_string(s: String, pad: List<&2, Bool>) -> List<&2, Bool>:
  match s:
    case SNil{}:
      pad
    case SCon{Chr{+c}, t}:
      emit(U32.to_nat(H.width(c)), code_bits(H.code(c)), emit_string(t, pad))

def Octets(s: String) -> Type:
  match s:
    case SNil{}:
      Unit
    case SCon{Chr{+c}, t}:
      MNat.le(U32.to_nat(c), 255n) & Octets(t)

def round(s: String, +pad: List<&2, Bool>, o: Octets(s), end: {decode(SNil{}, pad) == Some{SNil{}} : Maybe<&2, String>}) ->
    {decode(s, emit_string(s, pad)) == Some{s} : Maybe<&2, String>}:
  match s o:
    case SNil{} _:
      end
    case SCon{Chr{+c}, +t} pair:
      match pair:
        case (hc, ot):
          round_char(c, t, emit_string(t, pad), hc, round(t, pad, ot, end))
