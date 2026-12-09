import Base
import ./huffman.bend as H
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def symbol_of(c: H.Code) -> Maybe<&2, U32>:
  match c:
    case H.Code{+bits, +width}:
      H.symbol(width, bits)

def go255(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 255n+n : Nat}, h: MNat.le(255n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 255, Lemmas.u32_to_nat_inj(octet, 255, Equal.trans(Nat, U32.to_nat(octet), 255n, U32.to_nat(255), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      Empty.absurd({symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}, MBool.false_ne_true()(h))

def go254(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 254n+n : Nat}, h: MNat.le(254n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 254, Lemmas.u32_to_nat_inj(octet, 254, Equal.trans(Nat, U32.to_nat(octet), 254n, U32.to_nat(254), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go255(p, octet, e, h)

def go253(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 253n+n : Nat}, h: MNat.le(253n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 253, Lemmas.u32_to_nat_inj(octet, 253, Equal.trans(Nat, U32.to_nat(octet), 253n, U32.to_nat(253), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go254(p, octet, e, h)

def go252(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 252n+n : Nat}, h: MNat.le(252n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 252, Lemmas.u32_to_nat_inj(octet, 252, Equal.trans(Nat, U32.to_nat(octet), 252n, U32.to_nat(252), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go253(p, octet, e, h)

def go251(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 251n+n : Nat}, h: MNat.le(251n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 251, Lemmas.u32_to_nat_inj(octet, 251, Equal.trans(Nat, U32.to_nat(octet), 251n, U32.to_nat(251), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go252(p, octet, e, h)

def go250(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 250n+n : Nat}, h: MNat.le(250n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 250, Lemmas.u32_to_nat_inj(octet, 250, Equal.trans(Nat, U32.to_nat(octet), 250n, U32.to_nat(250), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go251(p, octet, e, h)

def go249(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 249n+n : Nat}, h: MNat.le(249n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 249, Lemmas.u32_to_nat_inj(octet, 249, Equal.trans(Nat, U32.to_nat(octet), 249n, U32.to_nat(249), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go250(p, octet, e, h)

def go248(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 248n+n : Nat}, h: MNat.le(248n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 248, Lemmas.u32_to_nat_inj(octet, 248, Equal.trans(Nat, U32.to_nat(octet), 248n, U32.to_nat(248), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go249(p, octet, e, h)

def go247(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 247n+n : Nat}, h: MNat.le(247n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 247, Lemmas.u32_to_nat_inj(octet, 247, Equal.trans(Nat, U32.to_nat(octet), 247n, U32.to_nat(247), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go248(p, octet, e, h)

def go246(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 246n+n : Nat}, h: MNat.le(246n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 246, Lemmas.u32_to_nat_inj(octet, 246, Equal.trans(Nat, U32.to_nat(octet), 246n, U32.to_nat(246), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go247(p, octet, e, h)

def go245(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 245n+n : Nat}, h: MNat.le(245n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 245, Lemmas.u32_to_nat_inj(octet, 245, Equal.trans(Nat, U32.to_nat(octet), 245n, U32.to_nat(245), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go246(p, octet, e, h)

def go244(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 244n+n : Nat}, h: MNat.le(244n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 244, Lemmas.u32_to_nat_inj(octet, 244, Equal.trans(Nat, U32.to_nat(octet), 244n, U32.to_nat(244), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go245(p, octet, e, h)

def go243(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 243n+n : Nat}, h: MNat.le(243n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 243, Lemmas.u32_to_nat_inj(octet, 243, Equal.trans(Nat, U32.to_nat(octet), 243n, U32.to_nat(243), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go244(p, octet, e, h)

def go242(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 242n+n : Nat}, h: MNat.le(242n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 242, Lemmas.u32_to_nat_inj(octet, 242, Equal.trans(Nat, U32.to_nat(octet), 242n, U32.to_nat(242), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go243(p, octet, e, h)

def go241(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 241n+n : Nat}, h: MNat.le(241n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 241, Lemmas.u32_to_nat_inj(octet, 241, Equal.trans(Nat, U32.to_nat(octet), 241n, U32.to_nat(241), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go242(p, octet, e, h)

def go240(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 240n+n : Nat}, h: MNat.le(240n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 240, Lemmas.u32_to_nat_inj(octet, 240, Equal.trans(Nat, U32.to_nat(octet), 240n, U32.to_nat(240), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go241(p, octet, e, h)

def go239(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 239n+n : Nat}, h: MNat.le(239n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 239, Lemmas.u32_to_nat_inj(octet, 239, Equal.trans(Nat, U32.to_nat(octet), 239n, U32.to_nat(239), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go240(p, octet, e, h)

def go238(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 238n+n : Nat}, h: MNat.le(238n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 238, Lemmas.u32_to_nat_inj(octet, 238, Equal.trans(Nat, U32.to_nat(octet), 238n, U32.to_nat(238), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go239(p, octet, e, h)

def go237(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 237n+n : Nat}, h: MNat.le(237n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 237, Lemmas.u32_to_nat_inj(octet, 237, Equal.trans(Nat, U32.to_nat(octet), 237n, U32.to_nat(237), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go238(p, octet, e, h)

def go236(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 236n+n : Nat}, h: MNat.le(236n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 236, Lemmas.u32_to_nat_inj(octet, 236, Equal.trans(Nat, U32.to_nat(octet), 236n, U32.to_nat(236), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go237(p, octet, e, h)

def go235(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 235n+n : Nat}, h: MNat.le(235n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 235, Lemmas.u32_to_nat_inj(octet, 235, Equal.trans(Nat, U32.to_nat(octet), 235n, U32.to_nat(235), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go236(p, octet, e, h)

def go234(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 234n+n : Nat}, h: MNat.le(234n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 234, Lemmas.u32_to_nat_inj(octet, 234, Equal.trans(Nat, U32.to_nat(octet), 234n, U32.to_nat(234), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go235(p, octet, e, h)

def go233(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 233n+n : Nat}, h: MNat.le(233n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 233, Lemmas.u32_to_nat_inj(octet, 233, Equal.trans(Nat, U32.to_nat(octet), 233n, U32.to_nat(233), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go234(p, octet, e, h)

def go232(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 232n+n : Nat}, h: MNat.le(232n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 232, Lemmas.u32_to_nat_inj(octet, 232, Equal.trans(Nat, U32.to_nat(octet), 232n, U32.to_nat(232), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go233(p, octet, e, h)

def go231(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 231n+n : Nat}, h: MNat.le(231n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 231, Lemmas.u32_to_nat_inj(octet, 231, Equal.trans(Nat, U32.to_nat(octet), 231n, U32.to_nat(231), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go232(p, octet, e, h)

def go230(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 230n+n : Nat}, h: MNat.le(230n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 230, Lemmas.u32_to_nat_inj(octet, 230, Equal.trans(Nat, U32.to_nat(octet), 230n, U32.to_nat(230), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go231(p, octet, e, h)

def go229(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 229n+n : Nat}, h: MNat.le(229n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 229, Lemmas.u32_to_nat_inj(octet, 229, Equal.trans(Nat, U32.to_nat(octet), 229n, U32.to_nat(229), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go230(p, octet, e, h)

def go228(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 228n+n : Nat}, h: MNat.le(228n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 228, Lemmas.u32_to_nat_inj(octet, 228, Equal.trans(Nat, U32.to_nat(octet), 228n, U32.to_nat(228), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go229(p, octet, e, h)

def go227(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 227n+n : Nat}, h: MNat.le(227n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 227, Lemmas.u32_to_nat_inj(octet, 227, Equal.trans(Nat, U32.to_nat(octet), 227n, U32.to_nat(227), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go228(p, octet, e, h)

def go226(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 226n+n : Nat}, h: MNat.le(226n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 226, Lemmas.u32_to_nat_inj(octet, 226, Equal.trans(Nat, U32.to_nat(octet), 226n, U32.to_nat(226), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go227(p, octet, e, h)

def go225(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 225n+n : Nat}, h: MNat.le(225n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 225, Lemmas.u32_to_nat_inj(octet, 225, Equal.trans(Nat, U32.to_nat(octet), 225n, U32.to_nat(225), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go226(p, octet, e, h)

def go224(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 224n+n : Nat}, h: MNat.le(224n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 224, Lemmas.u32_to_nat_inj(octet, 224, Equal.trans(Nat, U32.to_nat(octet), 224n, U32.to_nat(224), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go225(p, octet, e, h)

def go223(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 223n+n : Nat}, h: MNat.le(223n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 223, Lemmas.u32_to_nat_inj(octet, 223, Equal.trans(Nat, U32.to_nat(octet), 223n, U32.to_nat(223), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go224(p, octet, e, h)

def go222(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 222n+n : Nat}, h: MNat.le(222n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 222, Lemmas.u32_to_nat_inj(octet, 222, Equal.trans(Nat, U32.to_nat(octet), 222n, U32.to_nat(222), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go223(p, octet, e, h)

def go221(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 221n+n : Nat}, h: MNat.le(221n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 221, Lemmas.u32_to_nat_inj(octet, 221, Equal.trans(Nat, U32.to_nat(octet), 221n, U32.to_nat(221), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go222(p, octet, e, h)

def go220(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 220n+n : Nat}, h: MNat.le(220n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 220, Lemmas.u32_to_nat_inj(octet, 220, Equal.trans(Nat, U32.to_nat(octet), 220n, U32.to_nat(220), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go221(p, octet, e, h)

def go219(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 219n+n : Nat}, h: MNat.le(219n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 219, Lemmas.u32_to_nat_inj(octet, 219, Equal.trans(Nat, U32.to_nat(octet), 219n, U32.to_nat(219), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go220(p, octet, e, h)

def go218(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 218n+n : Nat}, h: MNat.le(218n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 218, Lemmas.u32_to_nat_inj(octet, 218, Equal.trans(Nat, U32.to_nat(octet), 218n, U32.to_nat(218), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go219(p, octet, e, h)

def go217(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 217n+n : Nat}, h: MNat.le(217n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 217, Lemmas.u32_to_nat_inj(octet, 217, Equal.trans(Nat, U32.to_nat(octet), 217n, U32.to_nat(217), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go218(p, octet, e, h)

def go216(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 216n+n : Nat}, h: MNat.le(216n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 216, Lemmas.u32_to_nat_inj(octet, 216, Equal.trans(Nat, U32.to_nat(octet), 216n, U32.to_nat(216), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go217(p, octet, e, h)

def go215(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 215n+n : Nat}, h: MNat.le(215n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 215, Lemmas.u32_to_nat_inj(octet, 215, Equal.trans(Nat, U32.to_nat(octet), 215n, U32.to_nat(215), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go216(p, octet, e, h)

def go214(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 214n+n : Nat}, h: MNat.le(214n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 214, Lemmas.u32_to_nat_inj(octet, 214, Equal.trans(Nat, U32.to_nat(octet), 214n, U32.to_nat(214), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go215(p, octet, e, h)

def go213(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 213n+n : Nat}, h: MNat.le(213n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 213, Lemmas.u32_to_nat_inj(octet, 213, Equal.trans(Nat, U32.to_nat(octet), 213n, U32.to_nat(213), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go214(p, octet, e, h)

def go212(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 212n+n : Nat}, h: MNat.le(212n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 212, Lemmas.u32_to_nat_inj(octet, 212, Equal.trans(Nat, U32.to_nat(octet), 212n, U32.to_nat(212), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go213(p, octet, e, h)

def go211(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 211n+n : Nat}, h: MNat.le(211n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 211, Lemmas.u32_to_nat_inj(octet, 211, Equal.trans(Nat, U32.to_nat(octet), 211n, U32.to_nat(211), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go212(p, octet, e, h)

def go210(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 210n+n : Nat}, h: MNat.le(210n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 210, Lemmas.u32_to_nat_inj(octet, 210, Equal.trans(Nat, U32.to_nat(octet), 210n, U32.to_nat(210), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go211(p, octet, e, h)

def go209(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 209n+n : Nat}, h: MNat.le(209n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 209, Lemmas.u32_to_nat_inj(octet, 209, Equal.trans(Nat, U32.to_nat(octet), 209n, U32.to_nat(209), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go210(p, octet, e, h)

def go208(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 208n+n : Nat}, h: MNat.le(208n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 208, Lemmas.u32_to_nat_inj(octet, 208, Equal.trans(Nat, U32.to_nat(octet), 208n, U32.to_nat(208), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go209(p, octet, e, h)

def go207(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 207n+n : Nat}, h: MNat.le(207n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 207, Lemmas.u32_to_nat_inj(octet, 207, Equal.trans(Nat, U32.to_nat(octet), 207n, U32.to_nat(207), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go208(p, octet, e, h)

def go206(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 206n+n : Nat}, h: MNat.le(206n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 206, Lemmas.u32_to_nat_inj(octet, 206, Equal.trans(Nat, U32.to_nat(octet), 206n, U32.to_nat(206), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go207(p, octet, e, h)

def go205(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 205n+n : Nat}, h: MNat.le(205n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 205, Lemmas.u32_to_nat_inj(octet, 205, Equal.trans(Nat, U32.to_nat(octet), 205n, U32.to_nat(205), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go206(p, octet, e, h)

def go204(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 204n+n : Nat}, h: MNat.le(204n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 204, Lemmas.u32_to_nat_inj(octet, 204, Equal.trans(Nat, U32.to_nat(octet), 204n, U32.to_nat(204), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go205(p, octet, e, h)

def go203(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 203n+n : Nat}, h: MNat.le(203n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 203, Lemmas.u32_to_nat_inj(octet, 203, Equal.trans(Nat, U32.to_nat(octet), 203n, U32.to_nat(203), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go204(p, octet, e, h)

def go202(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 202n+n : Nat}, h: MNat.le(202n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 202, Lemmas.u32_to_nat_inj(octet, 202, Equal.trans(Nat, U32.to_nat(octet), 202n, U32.to_nat(202), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go203(p, octet, e, h)

def go201(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 201n+n : Nat}, h: MNat.le(201n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 201, Lemmas.u32_to_nat_inj(octet, 201, Equal.trans(Nat, U32.to_nat(octet), 201n, U32.to_nat(201), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go202(p, octet, e, h)

def go200(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 200n+n : Nat}, h: MNat.le(200n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 200, Lemmas.u32_to_nat_inj(octet, 200, Equal.trans(Nat, U32.to_nat(octet), 200n, U32.to_nat(200), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go201(p, octet, e, h)

def go199(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 199n+n : Nat}, h: MNat.le(199n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 199, Lemmas.u32_to_nat_inj(octet, 199, Equal.trans(Nat, U32.to_nat(octet), 199n, U32.to_nat(199), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go200(p, octet, e, h)

def go198(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 198n+n : Nat}, h: MNat.le(198n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 198, Lemmas.u32_to_nat_inj(octet, 198, Equal.trans(Nat, U32.to_nat(octet), 198n, U32.to_nat(198), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go199(p, octet, e, h)

def go197(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 197n+n : Nat}, h: MNat.le(197n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 197, Lemmas.u32_to_nat_inj(octet, 197, Equal.trans(Nat, U32.to_nat(octet), 197n, U32.to_nat(197), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go198(p, octet, e, h)

def go196(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 196n+n : Nat}, h: MNat.le(196n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 196, Lemmas.u32_to_nat_inj(octet, 196, Equal.trans(Nat, U32.to_nat(octet), 196n, U32.to_nat(196), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go197(p, octet, e, h)

def go195(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 195n+n : Nat}, h: MNat.le(195n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 195, Lemmas.u32_to_nat_inj(octet, 195, Equal.trans(Nat, U32.to_nat(octet), 195n, U32.to_nat(195), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go196(p, octet, e, h)

def go194(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 194n+n : Nat}, h: MNat.le(194n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 194, Lemmas.u32_to_nat_inj(octet, 194, Equal.trans(Nat, U32.to_nat(octet), 194n, U32.to_nat(194), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go195(p, octet, e, h)

def go193(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 193n+n : Nat}, h: MNat.le(193n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 193, Lemmas.u32_to_nat_inj(octet, 193, Equal.trans(Nat, U32.to_nat(octet), 193n, U32.to_nat(193), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go194(p, octet, e, h)

def go192(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 192n+n : Nat}, h: MNat.le(192n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 192, Lemmas.u32_to_nat_inj(octet, 192, Equal.trans(Nat, U32.to_nat(octet), 192n, U32.to_nat(192), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go193(p, octet, e, h)

def go191(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 191n+n : Nat}, h: MNat.le(191n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 191, Lemmas.u32_to_nat_inj(octet, 191, Equal.trans(Nat, U32.to_nat(octet), 191n, U32.to_nat(191), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go192(p, octet, e, h)

def go190(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 190n+n : Nat}, h: MNat.le(190n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 190, Lemmas.u32_to_nat_inj(octet, 190, Equal.trans(Nat, U32.to_nat(octet), 190n, U32.to_nat(190), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go191(p, octet, e, h)

def go189(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 189n+n : Nat}, h: MNat.le(189n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 189, Lemmas.u32_to_nat_inj(octet, 189, Equal.trans(Nat, U32.to_nat(octet), 189n, U32.to_nat(189), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go190(p, octet, e, h)

def go188(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 188n+n : Nat}, h: MNat.le(188n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 188, Lemmas.u32_to_nat_inj(octet, 188, Equal.trans(Nat, U32.to_nat(octet), 188n, U32.to_nat(188), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go189(p, octet, e, h)

def go187(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 187n+n : Nat}, h: MNat.le(187n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 187, Lemmas.u32_to_nat_inj(octet, 187, Equal.trans(Nat, U32.to_nat(octet), 187n, U32.to_nat(187), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go188(p, octet, e, h)

def go186(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 186n+n : Nat}, h: MNat.le(186n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 186, Lemmas.u32_to_nat_inj(octet, 186, Equal.trans(Nat, U32.to_nat(octet), 186n, U32.to_nat(186), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go187(p, octet, e, h)

def go185(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 185n+n : Nat}, h: MNat.le(185n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 185, Lemmas.u32_to_nat_inj(octet, 185, Equal.trans(Nat, U32.to_nat(octet), 185n, U32.to_nat(185), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go186(p, octet, e, h)

def go184(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 184n+n : Nat}, h: MNat.le(184n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 184, Lemmas.u32_to_nat_inj(octet, 184, Equal.trans(Nat, U32.to_nat(octet), 184n, U32.to_nat(184), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go185(p, octet, e, h)

def go183(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 183n+n : Nat}, h: MNat.le(183n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 183, Lemmas.u32_to_nat_inj(octet, 183, Equal.trans(Nat, U32.to_nat(octet), 183n, U32.to_nat(183), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go184(p, octet, e, h)

def go182(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 182n+n : Nat}, h: MNat.le(182n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 182, Lemmas.u32_to_nat_inj(octet, 182, Equal.trans(Nat, U32.to_nat(octet), 182n, U32.to_nat(182), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go183(p, octet, e, h)

def go181(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 181n+n : Nat}, h: MNat.le(181n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 181, Lemmas.u32_to_nat_inj(octet, 181, Equal.trans(Nat, U32.to_nat(octet), 181n, U32.to_nat(181), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go182(p, octet, e, h)

def go180(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 180n+n : Nat}, h: MNat.le(180n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 180, Lemmas.u32_to_nat_inj(octet, 180, Equal.trans(Nat, U32.to_nat(octet), 180n, U32.to_nat(180), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go181(p, octet, e, h)

def go179(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 179n+n : Nat}, h: MNat.le(179n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 179, Lemmas.u32_to_nat_inj(octet, 179, Equal.trans(Nat, U32.to_nat(octet), 179n, U32.to_nat(179), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go180(p, octet, e, h)

def go178(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 178n+n : Nat}, h: MNat.le(178n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 178, Lemmas.u32_to_nat_inj(octet, 178, Equal.trans(Nat, U32.to_nat(octet), 178n, U32.to_nat(178), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go179(p, octet, e, h)

def go177(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 177n+n : Nat}, h: MNat.le(177n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 177, Lemmas.u32_to_nat_inj(octet, 177, Equal.trans(Nat, U32.to_nat(octet), 177n, U32.to_nat(177), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go178(p, octet, e, h)

def go176(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 176n+n : Nat}, h: MNat.le(176n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 176, Lemmas.u32_to_nat_inj(octet, 176, Equal.trans(Nat, U32.to_nat(octet), 176n, U32.to_nat(176), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go177(p, octet, e, h)

def go175(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 175n+n : Nat}, h: MNat.le(175n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 175, Lemmas.u32_to_nat_inj(octet, 175, Equal.trans(Nat, U32.to_nat(octet), 175n, U32.to_nat(175), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go176(p, octet, e, h)

def go174(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 174n+n : Nat}, h: MNat.le(174n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 174, Lemmas.u32_to_nat_inj(octet, 174, Equal.trans(Nat, U32.to_nat(octet), 174n, U32.to_nat(174), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go175(p, octet, e, h)

def go173(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 173n+n : Nat}, h: MNat.le(173n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 173, Lemmas.u32_to_nat_inj(octet, 173, Equal.trans(Nat, U32.to_nat(octet), 173n, U32.to_nat(173), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go174(p, octet, e, h)

def go172(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 172n+n : Nat}, h: MNat.le(172n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 172, Lemmas.u32_to_nat_inj(octet, 172, Equal.trans(Nat, U32.to_nat(octet), 172n, U32.to_nat(172), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go173(p, octet, e, h)

def go171(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 171n+n : Nat}, h: MNat.le(171n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 171, Lemmas.u32_to_nat_inj(octet, 171, Equal.trans(Nat, U32.to_nat(octet), 171n, U32.to_nat(171), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go172(p, octet, e, h)

def go170(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 170n+n : Nat}, h: MNat.le(170n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 170, Lemmas.u32_to_nat_inj(octet, 170, Equal.trans(Nat, U32.to_nat(octet), 170n, U32.to_nat(170), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go171(p, octet, e, h)

def go169(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 169n+n : Nat}, h: MNat.le(169n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 169, Lemmas.u32_to_nat_inj(octet, 169, Equal.trans(Nat, U32.to_nat(octet), 169n, U32.to_nat(169), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go170(p, octet, e, h)

def go168(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 168n+n : Nat}, h: MNat.le(168n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 168, Lemmas.u32_to_nat_inj(octet, 168, Equal.trans(Nat, U32.to_nat(octet), 168n, U32.to_nat(168), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go169(p, octet, e, h)

def go167(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 167n+n : Nat}, h: MNat.le(167n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 167, Lemmas.u32_to_nat_inj(octet, 167, Equal.trans(Nat, U32.to_nat(octet), 167n, U32.to_nat(167), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go168(p, octet, e, h)

def go166(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 166n+n : Nat}, h: MNat.le(166n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 166, Lemmas.u32_to_nat_inj(octet, 166, Equal.trans(Nat, U32.to_nat(octet), 166n, U32.to_nat(166), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go167(p, octet, e, h)

def go165(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 165n+n : Nat}, h: MNat.le(165n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 165, Lemmas.u32_to_nat_inj(octet, 165, Equal.trans(Nat, U32.to_nat(octet), 165n, U32.to_nat(165), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go166(p, octet, e, h)

def go164(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 164n+n : Nat}, h: MNat.le(164n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 164, Lemmas.u32_to_nat_inj(octet, 164, Equal.trans(Nat, U32.to_nat(octet), 164n, U32.to_nat(164), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go165(p, octet, e, h)

def go163(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 163n+n : Nat}, h: MNat.le(163n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 163, Lemmas.u32_to_nat_inj(octet, 163, Equal.trans(Nat, U32.to_nat(octet), 163n, U32.to_nat(163), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go164(p, octet, e, h)

def go162(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 162n+n : Nat}, h: MNat.le(162n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 162, Lemmas.u32_to_nat_inj(octet, 162, Equal.trans(Nat, U32.to_nat(octet), 162n, U32.to_nat(162), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go163(p, octet, e, h)

def go161(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 161n+n : Nat}, h: MNat.le(161n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 161, Lemmas.u32_to_nat_inj(octet, 161, Equal.trans(Nat, U32.to_nat(octet), 161n, U32.to_nat(161), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go162(p, octet, e, h)

def go160(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 160n+n : Nat}, h: MNat.le(160n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 160, Lemmas.u32_to_nat_inj(octet, 160, Equal.trans(Nat, U32.to_nat(octet), 160n, U32.to_nat(160), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go161(p, octet, e, h)

def go159(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 159n+n : Nat}, h: MNat.le(159n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 159, Lemmas.u32_to_nat_inj(octet, 159, Equal.trans(Nat, U32.to_nat(octet), 159n, U32.to_nat(159), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go160(p, octet, e, h)

def go158(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 158n+n : Nat}, h: MNat.le(158n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 158, Lemmas.u32_to_nat_inj(octet, 158, Equal.trans(Nat, U32.to_nat(octet), 158n, U32.to_nat(158), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go159(p, octet, e, h)

def go157(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 157n+n : Nat}, h: MNat.le(157n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 157, Lemmas.u32_to_nat_inj(octet, 157, Equal.trans(Nat, U32.to_nat(octet), 157n, U32.to_nat(157), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go158(p, octet, e, h)

def go156(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 156n+n : Nat}, h: MNat.le(156n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 156, Lemmas.u32_to_nat_inj(octet, 156, Equal.trans(Nat, U32.to_nat(octet), 156n, U32.to_nat(156), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go157(p, octet, e, h)

def go155(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 155n+n : Nat}, h: MNat.le(155n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 155, Lemmas.u32_to_nat_inj(octet, 155, Equal.trans(Nat, U32.to_nat(octet), 155n, U32.to_nat(155), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go156(p, octet, e, h)

def go154(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 154n+n : Nat}, h: MNat.le(154n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 154, Lemmas.u32_to_nat_inj(octet, 154, Equal.trans(Nat, U32.to_nat(octet), 154n, U32.to_nat(154), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go155(p, octet, e, h)

def go153(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 153n+n : Nat}, h: MNat.le(153n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 153, Lemmas.u32_to_nat_inj(octet, 153, Equal.trans(Nat, U32.to_nat(octet), 153n, U32.to_nat(153), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go154(p, octet, e, h)

def go152(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 152n+n : Nat}, h: MNat.le(152n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 152, Lemmas.u32_to_nat_inj(octet, 152, Equal.trans(Nat, U32.to_nat(octet), 152n, U32.to_nat(152), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go153(p, octet, e, h)

def go151(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 151n+n : Nat}, h: MNat.le(151n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 151, Lemmas.u32_to_nat_inj(octet, 151, Equal.trans(Nat, U32.to_nat(octet), 151n, U32.to_nat(151), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go152(p, octet, e, h)

def go150(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 150n+n : Nat}, h: MNat.le(150n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 150, Lemmas.u32_to_nat_inj(octet, 150, Equal.trans(Nat, U32.to_nat(octet), 150n, U32.to_nat(150), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go151(p, octet, e, h)

def go149(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 149n+n : Nat}, h: MNat.le(149n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 149, Lemmas.u32_to_nat_inj(octet, 149, Equal.trans(Nat, U32.to_nat(octet), 149n, U32.to_nat(149), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go150(p, octet, e, h)

def go148(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 148n+n : Nat}, h: MNat.le(148n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 148, Lemmas.u32_to_nat_inj(octet, 148, Equal.trans(Nat, U32.to_nat(octet), 148n, U32.to_nat(148), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go149(p, octet, e, h)

def go147(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 147n+n : Nat}, h: MNat.le(147n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 147, Lemmas.u32_to_nat_inj(octet, 147, Equal.trans(Nat, U32.to_nat(octet), 147n, U32.to_nat(147), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go148(p, octet, e, h)

def go146(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 146n+n : Nat}, h: MNat.le(146n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 146, Lemmas.u32_to_nat_inj(octet, 146, Equal.trans(Nat, U32.to_nat(octet), 146n, U32.to_nat(146), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go147(p, octet, e, h)

def go145(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 145n+n : Nat}, h: MNat.le(145n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 145, Lemmas.u32_to_nat_inj(octet, 145, Equal.trans(Nat, U32.to_nat(octet), 145n, U32.to_nat(145), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go146(p, octet, e, h)

def go144(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 144n+n : Nat}, h: MNat.le(144n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 144, Lemmas.u32_to_nat_inj(octet, 144, Equal.trans(Nat, U32.to_nat(octet), 144n, U32.to_nat(144), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go145(p, octet, e, h)

def go143(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 143n+n : Nat}, h: MNat.le(143n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 143, Lemmas.u32_to_nat_inj(octet, 143, Equal.trans(Nat, U32.to_nat(octet), 143n, U32.to_nat(143), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go144(p, octet, e, h)

def go142(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 142n+n : Nat}, h: MNat.le(142n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 142, Lemmas.u32_to_nat_inj(octet, 142, Equal.trans(Nat, U32.to_nat(octet), 142n, U32.to_nat(142), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go143(p, octet, e, h)

def go141(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 141n+n : Nat}, h: MNat.le(141n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 141, Lemmas.u32_to_nat_inj(octet, 141, Equal.trans(Nat, U32.to_nat(octet), 141n, U32.to_nat(141), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go142(p, octet, e, h)

def go140(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 140n+n : Nat}, h: MNat.le(140n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 140, Lemmas.u32_to_nat_inj(octet, 140, Equal.trans(Nat, U32.to_nat(octet), 140n, U32.to_nat(140), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go141(p, octet, e, h)

def go139(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 139n+n : Nat}, h: MNat.le(139n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 139, Lemmas.u32_to_nat_inj(octet, 139, Equal.trans(Nat, U32.to_nat(octet), 139n, U32.to_nat(139), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go140(p, octet, e, h)

def go138(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 138n+n : Nat}, h: MNat.le(138n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 138, Lemmas.u32_to_nat_inj(octet, 138, Equal.trans(Nat, U32.to_nat(octet), 138n, U32.to_nat(138), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go139(p, octet, e, h)

def go137(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 137n+n : Nat}, h: MNat.le(137n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 137, Lemmas.u32_to_nat_inj(octet, 137, Equal.trans(Nat, U32.to_nat(octet), 137n, U32.to_nat(137), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go138(p, octet, e, h)

def go136(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 136n+n : Nat}, h: MNat.le(136n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 136, Lemmas.u32_to_nat_inj(octet, 136, Equal.trans(Nat, U32.to_nat(octet), 136n, U32.to_nat(136), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go137(p, octet, e, h)

def go135(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 135n+n : Nat}, h: MNat.le(135n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 135, Lemmas.u32_to_nat_inj(octet, 135, Equal.trans(Nat, U32.to_nat(octet), 135n, U32.to_nat(135), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go136(p, octet, e, h)

def go134(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 134n+n : Nat}, h: MNat.le(134n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 134, Lemmas.u32_to_nat_inj(octet, 134, Equal.trans(Nat, U32.to_nat(octet), 134n, U32.to_nat(134), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go135(p, octet, e, h)

def go133(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 133n+n : Nat}, h: MNat.le(133n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 133, Lemmas.u32_to_nat_inj(octet, 133, Equal.trans(Nat, U32.to_nat(octet), 133n, U32.to_nat(133), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go134(p, octet, e, h)

def go132(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 132n+n : Nat}, h: MNat.le(132n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 132, Lemmas.u32_to_nat_inj(octet, 132, Equal.trans(Nat, U32.to_nat(octet), 132n, U32.to_nat(132), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go133(p, octet, e, h)

def go131(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 131n+n : Nat}, h: MNat.le(131n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 131, Lemmas.u32_to_nat_inj(octet, 131, Equal.trans(Nat, U32.to_nat(octet), 131n, U32.to_nat(131), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go132(p, octet, e, h)

def go130(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 130n+n : Nat}, h: MNat.le(130n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 130, Lemmas.u32_to_nat_inj(octet, 130, Equal.trans(Nat, U32.to_nat(octet), 130n, U32.to_nat(130), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go131(p, octet, e, h)

def go129(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 129n+n : Nat}, h: MNat.le(129n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 129, Lemmas.u32_to_nat_inj(octet, 129, Equal.trans(Nat, U32.to_nat(octet), 129n, U32.to_nat(129), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go130(p, octet, e, h)

def go128(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 128n+n : Nat}, h: MNat.le(128n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 128, Lemmas.u32_to_nat_inj(octet, 128, Equal.trans(Nat, U32.to_nat(octet), 128n, U32.to_nat(128), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go129(p, octet, e, h)

def go127(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 127n+n : Nat}, h: MNat.le(127n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 127, Lemmas.u32_to_nat_inj(octet, 127, Equal.trans(Nat, U32.to_nat(octet), 127n, U32.to_nat(127), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go128(p, octet, e, h)

def go126(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 126n+n : Nat}, h: MNat.le(126n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 126, Lemmas.u32_to_nat_inj(octet, 126, Equal.trans(Nat, U32.to_nat(octet), 126n, U32.to_nat(126), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go127(p, octet, e, h)

def go125(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 125n+n : Nat}, h: MNat.le(125n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 125, Lemmas.u32_to_nat_inj(octet, 125, Equal.trans(Nat, U32.to_nat(octet), 125n, U32.to_nat(125), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go126(p, octet, e, h)

def go124(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 124n+n : Nat}, h: MNat.le(124n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 124, Lemmas.u32_to_nat_inj(octet, 124, Equal.trans(Nat, U32.to_nat(octet), 124n, U32.to_nat(124), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go125(p, octet, e, h)

def go123(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 123n+n : Nat}, h: MNat.le(123n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 123, Lemmas.u32_to_nat_inj(octet, 123, Equal.trans(Nat, U32.to_nat(octet), 123n, U32.to_nat(123), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go124(p, octet, e, h)

def go122(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 122n+n : Nat}, h: MNat.le(122n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 122, Lemmas.u32_to_nat_inj(octet, 122, Equal.trans(Nat, U32.to_nat(octet), 122n, U32.to_nat(122), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go123(p, octet, e, h)

def go121(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 121n+n : Nat}, h: MNat.le(121n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 121, Lemmas.u32_to_nat_inj(octet, 121, Equal.trans(Nat, U32.to_nat(octet), 121n, U32.to_nat(121), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go122(p, octet, e, h)

def go120(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 120n+n : Nat}, h: MNat.le(120n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 120, Lemmas.u32_to_nat_inj(octet, 120, Equal.trans(Nat, U32.to_nat(octet), 120n, U32.to_nat(120), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go121(p, octet, e, h)

def go119(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 119n+n : Nat}, h: MNat.le(119n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 119, Lemmas.u32_to_nat_inj(octet, 119, Equal.trans(Nat, U32.to_nat(octet), 119n, U32.to_nat(119), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go120(p, octet, e, h)

def go118(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 118n+n : Nat}, h: MNat.le(118n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 118, Lemmas.u32_to_nat_inj(octet, 118, Equal.trans(Nat, U32.to_nat(octet), 118n, U32.to_nat(118), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go119(p, octet, e, h)

def go117(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 117n+n : Nat}, h: MNat.le(117n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 117, Lemmas.u32_to_nat_inj(octet, 117, Equal.trans(Nat, U32.to_nat(octet), 117n, U32.to_nat(117), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go118(p, octet, e, h)

def go116(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 116n+n : Nat}, h: MNat.le(116n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 116, Lemmas.u32_to_nat_inj(octet, 116, Equal.trans(Nat, U32.to_nat(octet), 116n, U32.to_nat(116), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go117(p, octet, e, h)

def go115(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 115n+n : Nat}, h: MNat.le(115n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 115, Lemmas.u32_to_nat_inj(octet, 115, Equal.trans(Nat, U32.to_nat(octet), 115n, U32.to_nat(115), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go116(p, octet, e, h)

def go114(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 114n+n : Nat}, h: MNat.le(114n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 114, Lemmas.u32_to_nat_inj(octet, 114, Equal.trans(Nat, U32.to_nat(octet), 114n, U32.to_nat(114), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go115(p, octet, e, h)

def go113(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 113n+n : Nat}, h: MNat.le(113n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 113, Lemmas.u32_to_nat_inj(octet, 113, Equal.trans(Nat, U32.to_nat(octet), 113n, U32.to_nat(113), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go114(p, octet, e, h)

def go112(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 112n+n : Nat}, h: MNat.le(112n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 112, Lemmas.u32_to_nat_inj(octet, 112, Equal.trans(Nat, U32.to_nat(octet), 112n, U32.to_nat(112), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go113(p, octet, e, h)

def go111(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 111n+n : Nat}, h: MNat.le(111n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 111, Lemmas.u32_to_nat_inj(octet, 111, Equal.trans(Nat, U32.to_nat(octet), 111n, U32.to_nat(111), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go112(p, octet, e, h)

def go110(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 110n+n : Nat}, h: MNat.le(110n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 110, Lemmas.u32_to_nat_inj(octet, 110, Equal.trans(Nat, U32.to_nat(octet), 110n, U32.to_nat(110), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go111(p, octet, e, h)

def go109(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 109n+n : Nat}, h: MNat.le(109n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 109, Lemmas.u32_to_nat_inj(octet, 109, Equal.trans(Nat, U32.to_nat(octet), 109n, U32.to_nat(109), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go110(p, octet, e, h)

def go108(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 108n+n : Nat}, h: MNat.le(108n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 108, Lemmas.u32_to_nat_inj(octet, 108, Equal.trans(Nat, U32.to_nat(octet), 108n, U32.to_nat(108), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go109(p, octet, e, h)

def go107(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 107n+n : Nat}, h: MNat.le(107n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 107, Lemmas.u32_to_nat_inj(octet, 107, Equal.trans(Nat, U32.to_nat(octet), 107n, U32.to_nat(107), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go108(p, octet, e, h)

def go106(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 106n+n : Nat}, h: MNat.le(106n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 106, Lemmas.u32_to_nat_inj(octet, 106, Equal.trans(Nat, U32.to_nat(octet), 106n, U32.to_nat(106), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go107(p, octet, e, h)

def go105(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 105n+n : Nat}, h: MNat.le(105n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 105, Lemmas.u32_to_nat_inj(octet, 105, Equal.trans(Nat, U32.to_nat(octet), 105n, U32.to_nat(105), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go106(p, octet, e, h)

def go104(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 104n+n : Nat}, h: MNat.le(104n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 104, Lemmas.u32_to_nat_inj(octet, 104, Equal.trans(Nat, U32.to_nat(octet), 104n, U32.to_nat(104), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go105(p, octet, e, h)

def go103(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 103n+n : Nat}, h: MNat.le(103n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 103, Lemmas.u32_to_nat_inj(octet, 103, Equal.trans(Nat, U32.to_nat(octet), 103n, U32.to_nat(103), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go104(p, octet, e, h)

def go102(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 102n+n : Nat}, h: MNat.le(102n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 102, Lemmas.u32_to_nat_inj(octet, 102, Equal.trans(Nat, U32.to_nat(octet), 102n, U32.to_nat(102), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go103(p, octet, e, h)

def go101(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 101n+n : Nat}, h: MNat.le(101n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 101, Lemmas.u32_to_nat_inj(octet, 101, Equal.trans(Nat, U32.to_nat(octet), 101n, U32.to_nat(101), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go102(p, octet, e, h)

def go100(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 100n+n : Nat}, h: MNat.le(100n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 100, Lemmas.u32_to_nat_inj(octet, 100, Equal.trans(Nat, U32.to_nat(octet), 100n, U32.to_nat(100), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go101(p, octet, e, h)

def go99(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 99n+n : Nat}, h: MNat.le(99n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 99, Lemmas.u32_to_nat_inj(octet, 99, Equal.trans(Nat, U32.to_nat(octet), 99n, U32.to_nat(99), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go100(p, octet, e, h)

def go98(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 98n+n : Nat}, h: MNat.le(98n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 98, Lemmas.u32_to_nat_inj(octet, 98, Equal.trans(Nat, U32.to_nat(octet), 98n, U32.to_nat(98), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go99(p, octet, e, h)

def go97(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 97n+n : Nat}, h: MNat.le(97n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 97, Lemmas.u32_to_nat_inj(octet, 97, Equal.trans(Nat, U32.to_nat(octet), 97n, U32.to_nat(97), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go98(p, octet, e, h)

def go96(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 96n+n : Nat}, h: MNat.le(96n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 96, Lemmas.u32_to_nat_inj(octet, 96, Equal.trans(Nat, U32.to_nat(octet), 96n, U32.to_nat(96), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go97(p, octet, e, h)

def go95(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 95n+n : Nat}, h: MNat.le(95n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 95, Lemmas.u32_to_nat_inj(octet, 95, Equal.trans(Nat, U32.to_nat(octet), 95n, U32.to_nat(95), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go96(p, octet, e, h)

def go94(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 94n+n : Nat}, h: MNat.le(94n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 94, Lemmas.u32_to_nat_inj(octet, 94, Equal.trans(Nat, U32.to_nat(octet), 94n, U32.to_nat(94), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go95(p, octet, e, h)

def go93(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 93n+n : Nat}, h: MNat.le(93n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 93, Lemmas.u32_to_nat_inj(octet, 93, Equal.trans(Nat, U32.to_nat(octet), 93n, U32.to_nat(93), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go94(p, octet, e, h)

def go92(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 92n+n : Nat}, h: MNat.le(92n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 92, Lemmas.u32_to_nat_inj(octet, 92, Equal.trans(Nat, U32.to_nat(octet), 92n, U32.to_nat(92), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go93(p, octet, e, h)

def go91(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 91n+n : Nat}, h: MNat.le(91n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 91, Lemmas.u32_to_nat_inj(octet, 91, Equal.trans(Nat, U32.to_nat(octet), 91n, U32.to_nat(91), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go92(p, octet, e, h)

def go90(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 90n+n : Nat}, h: MNat.le(90n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 90, Lemmas.u32_to_nat_inj(octet, 90, Equal.trans(Nat, U32.to_nat(octet), 90n, U32.to_nat(90), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go91(p, octet, e, h)

def go89(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 89n+n : Nat}, h: MNat.le(89n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 89, Lemmas.u32_to_nat_inj(octet, 89, Equal.trans(Nat, U32.to_nat(octet), 89n, U32.to_nat(89), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go90(p, octet, e, h)

def go88(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 88n+n : Nat}, h: MNat.le(88n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 88, Lemmas.u32_to_nat_inj(octet, 88, Equal.trans(Nat, U32.to_nat(octet), 88n, U32.to_nat(88), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go89(p, octet, e, h)

def go87(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 87n+n : Nat}, h: MNat.le(87n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 87, Lemmas.u32_to_nat_inj(octet, 87, Equal.trans(Nat, U32.to_nat(octet), 87n, U32.to_nat(87), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go88(p, octet, e, h)

def go86(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 86n+n : Nat}, h: MNat.le(86n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 86, Lemmas.u32_to_nat_inj(octet, 86, Equal.trans(Nat, U32.to_nat(octet), 86n, U32.to_nat(86), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go87(p, octet, e, h)

def go85(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 85n+n : Nat}, h: MNat.le(85n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 85, Lemmas.u32_to_nat_inj(octet, 85, Equal.trans(Nat, U32.to_nat(octet), 85n, U32.to_nat(85), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go86(p, octet, e, h)

def go84(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 84n+n : Nat}, h: MNat.le(84n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 84, Lemmas.u32_to_nat_inj(octet, 84, Equal.trans(Nat, U32.to_nat(octet), 84n, U32.to_nat(84), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go85(p, octet, e, h)

def go83(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 83n+n : Nat}, h: MNat.le(83n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 83, Lemmas.u32_to_nat_inj(octet, 83, Equal.trans(Nat, U32.to_nat(octet), 83n, U32.to_nat(83), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go84(p, octet, e, h)

def go82(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 82n+n : Nat}, h: MNat.le(82n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 82, Lemmas.u32_to_nat_inj(octet, 82, Equal.trans(Nat, U32.to_nat(octet), 82n, U32.to_nat(82), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go83(p, octet, e, h)

def go81(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 81n+n : Nat}, h: MNat.le(81n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 81, Lemmas.u32_to_nat_inj(octet, 81, Equal.trans(Nat, U32.to_nat(octet), 81n, U32.to_nat(81), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go82(p, octet, e, h)

def go80(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 80n+n : Nat}, h: MNat.le(80n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 80, Lemmas.u32_to_nat_inj(octet, 80, Equal.trans(Nat, U32.to_nat(octet), 80n, U32.to_nat(80), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go81(p, octet, e, h)

def go79(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 79n+n : Nat}, h: MNat.le(79n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 79, Lemmas.u32_to_nat_inj(octet, 79, Equal.trans(Nat, U32.to_nat(octet), 79n, U32.to_nat(79), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go80(p, octet, e, h)

def go78(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 78n+n : Nat}, h: MNat.le(78n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 78, Lemmas.u32_to_nat_inj(octet, 78, Equal.trans(Nat, U32.to_nat(octet), 78n, U32.to_nat(78), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go79(p, octet, e, h)

def go77(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 77n+n : Nat}, h: MNat.le(77n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 77, Lemmas.u32_to_nat_inj(octet, 77, Equal.trans(Nat, U32.to_nat(octet), 77n, U32.to_nat(77), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go78(p, octet, e, h)

def go76(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 76n+n : Nat}, h: MNat.le(76n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 76, Lemmas.u32_to_nat_inj(octet, 76, Equal.trans(Nat, U32.to_nat(octet), 76n, U32.to_nat(76), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go77(p, octet, e, h)

def go75(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 75n+n : Nat}, h: MNat.le(75n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 75, Lemmas.u32_to_nat_inj(octet, 75, Equal.trans(Nat, U32.to_nat(octet), 75n, U32.to_nat(75), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go76(p, octet, e, h)

def go74(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 74n+n : Nat}, h: MNat.le(74n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 74, Lemmas.u32_to_nat_inj(octet, 74, Equal.trans(Nat, U32.to_nat(octet), 74n, U32.to_nat(74), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go75(p, octet, e, h)

def go73(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 73n+n : Nat}, h: MNat.le(73n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 73, Lemmas.u32_to_nat_inj(octet, 73, Equal.trans(Nat, U32.to_nat(octet), 73n, U32.to_nat(73), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go74(p, octet, e, h)

def go72(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 72n+n : Nat}, h: MNat.le(72n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 72, Lemmas.u32_to_nat_inj(octet, 72, Equal.trans(Nat, U32.to_nat(octet), 72n, U32.to_nat(72), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go73(p, octet, e, h)

def go71(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 71n+n : Nat}, h: MNat.le(71n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 71, Lemmas.u32_to_nat_inj(octet, 71, Equal.trans(Nat, U32.to_nat(octet), 71n, U32.to_nat(71), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go72(p, octet, e, h)

def go70(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 70n+n : Nat}, h: MNat.le(70n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 70, Lemmas.u32_to_nat_inj(octet, 70, Equal.trans(Nat, U32.to_nat(octet), 70n, U32.to_nat(70), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go71(p, octet, e, h)

def go69(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 69n+n : Nat}, h: MNat.le(69n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 69, Lemmas.u32_to_nat_inj(octet, 69, Equal.trans(Nat, U32.to_nat(octet), 69n, U32.to_nat(69), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go70(p, octet, e, h)

def go68(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 68n+n : Nat}, h: MNat.le(68n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 68, Lemmas.u32_to_nat_inj(octet, 68, Equal.trans(Nat, U32.to_nat(octet), 68n, U32.to_nat(68), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go69(p, octet, e, h)

def go67(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 67n+n : Nat}, h: MNat.le(67n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 67, Lemmas.u32_to_nat_inj(octet, 67, Equal.trans(Nat, U32.to_nat(octet), 67n, U32.to_nat(67), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go68(p, octet, e, h)

def go66(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 66n+n : Nat}, h: MNat.le(66n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 66, Lemmas.u32_to_nat_inj(octet, 66, Equal.trans(Nat, U32.to_nat(octet), 66n, U32.to_nat(66), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go67(p, octet, e, h)

def go65(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 65n+n : Nat}, h: MNat.le(65n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 65, Lemmas.u32_to_nat_inj(octet, 65, Equal.trans(Nat, U32.to_nat(octet), 65n, U32.to_nat(65), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go66(p, octet, e, h)

def go64(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 64n+n : Nat}, h: MNat.le(64n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 64, Lemmas.u32_to_nat_inj(octet, 64, Equal.trans(Nat, U32.to_nat(octet), 64n, U32.to_nat(64), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go65(p, octet, e, h)

def go63(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 63n+n : Nat}, h: MNat.le(63n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 63, Lemmas.u32_to_nat_inj(octet, 63, Equal.trans(Nat, U32.to_nat(octet), 63n, U32.to_nat(63), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go64(p, octet, e, h)

def go62(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 62n+n : Nat}, h: MNat.le(62n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 62, Lemmas.u32_to_nat_inj(octet, 62, Equal.trans(Nat, U32.to_nat(octet), 62n, U32.to_nat(62), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go63(p, octet, e, h)

def go61(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 61n+n : Nat}, h: MNat.le(61n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 61, Lemmas.u32_to_nat_inj(octet, 61, Equal.trans(Nat, U32.to_nat(octet), 61n, U32.to_nat(61), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go62(p, octet, e, h)

def go60(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 60n+n : Nat}, h: MNat.le(60n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 60, Lemmas.u32_to_nat_inj(octet, 60, Equal.trans(Nat, U32.to_nat(octet), 60n, U32.to_nat(60), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go61(p, octet, e, h)

def go59(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 59n+n : Nat}, h: MNat.le(59n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 59, Lemmas.u32_to_nat_inj(octet, 59, Equal.trans(Nat, U32.to_nat(octet), 59n, U32.to_nat(59), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go60(p, octet, e, h)

def go58(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 58n+n : Nat}, h: MNat.le(58n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 58, Lemmas.u32_to_nat_inj(octet, 58, Equal.trans(Nat, U32.to_nat(octet), 58n, U32.to_nat(58), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go59(p, octet, e, h)

def go57(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 57n+n : Nat}, h: MNat.le(57n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 57, Lemmas.u32_to_nat_inj(octet, 57, Equal.trans(Nat, U32.to_nat(octet), 57n, U32.to_nat(57), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go58(p, octet, e, h)

def go56(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 56n+n : Nat}, h: MNat.le(56n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 56, Lemmas.u32_to_nat_inj(octet, 56, Equal.trans(Nat, U32.to_nat(octet), 56n, U32.to_nat(56), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go57(p, octet, e, h)

def go55(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 55n+n : Nat}, h: MNat.le(55n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 55, Lemmas.u32_to_nat_inj(octet, 55, Equal.trans(Nat, U32.to_nat(octet), 55n, U32.to_nat(55), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go56(p, octet, e, h)

def go54(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 54n+n : Nat}, h: MNat.le(54n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 54, Lemmas.u32_to_nat_inj(octet, 54, Equal.trans(Nat, U32.to_nat(octet), 54n, U32.to_nat(54), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go55(p, octet, e, h)

def go53(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 53n+n : Nat}, h: MNat.le(53n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 53, Lemmas.u32_to_nat_inj(octet, 53, Equal.trans(Nat, U32.to_nat(octet), 53n, U32.to_nat(53), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go54(p, octet, e, h)

def go52(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 52n+n : Nat}, h: MNat.le(52n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 52, Lemmas.u32_to_nat_inj(octet, 52, Equal.trans(Nat, U32.to_nat(octet), 52n, U32.to_nat(52), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go53(p, octet, e, h)

def go51(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 51n+n : Nat}, h: MNat.le(51n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 51, Lemmas.u32_to_nat_inj(octet, 51, Equal.trans(Nat, U32.to_nat(octet), 51n, U32.to_nat(51), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go52(p, octet, e, h)

def go50(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 50n+n : Nat}, h: MNat.le(50n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 50, Lemmas.u32_to_nat_inj(octet, 50, Equal.trans(Nat, U32.to_nat(octet), 50n, U32.to_nat(50), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go51(p, octet, e, h)

def go49(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 49n+n : Nat}, h: MNat.le(49n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 49, Lemmas.u32_to_nat_inj(octet, 49, Equal.trans(Nat, U32.to_nat(octet), 49n, U32.to_nat(49), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go50(p, octet, e, h)

def go48(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 48n+n : Nat}, h: MNat.le(48n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 48, Lemmas.u32_to_nat_inj(octet, 48, Equal.trans(Nat, U32.to_nat(octet), 48n, U32.to_nat(48), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go49(p, octet, e, h)

def go47(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 47n+n : Nat}, h: MNat.le(47n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 47, Lemmas.u32_to_nat_inj(octet, 47, Equal.trans(Nat, U32.to_nat(octet), 47n, U32.to_nat(47), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go48(p, octet, e, h)

def go46(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 46n+n : Nat}, h: MNat.le(46n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 46, Lemmas.u32_to_nat_inj(octet, 46, Equal.trans(Nat, U32.to_nat(octet), 46n, U32.to_nat(46), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go47(p, octet, e, h)

def go45(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 45n+n : Nat}, h: MNat.le(45n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 45, Lemmas.u32_to_nat_inj(octet, 45, Equal.trans(Nat, U32.to_nat(octet), 45n, U32.to_nat(45), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go46(p, octet, e, h)

def go44(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 44n+n : Nat}, h: MNat.le(44n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 44, Lemmas.u32_to_nat_inj(octet, 44, Equal.trans(Nat, U32.to_nat(octet), 44n, U32.to_nat(44), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go45(p, octet, e, h)

def go43(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 43n+n : Nat}, h: MNat.le(43n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 43, Lemmas.u32_to_nat_inj(octet, 43, Equal.trans(Nat, U32.to_nat(octet), 43n, U32.to_nat(43), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go44(p, octet, e, h)

def go42(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 42n+n : Nat}, h: MNat.le(42n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 42, Lemmas.u32_to_nat_inj(octet, 42, Equal.trans(Nat, U32.to_nat(octet), 42n, U32.to_nat(42), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go43(p, octet, e, h)

def go41(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 41n+n : Nat}, h: MNat.le(41n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 41, Lemmas.u32_to_nat_inj(octet, 41, Equal.trans(Nat, U32.to_nat(octet), 41n, U32.to_nat(41), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go42(p, octet, e, h)

def go40(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 40n+n : Nat}, h: MNat.le(40n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 40, Lemmas.u32_to_nat_inj(octet, 40, Equal.trans(Nat, U32.to_nat(octet), 40n, U32.to_nat(40), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go41(p, octet, e, h)

def go39(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 39n+n : Nat}, h: MNat.le(39n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 39, Lemmas.u32_to_nat_inj(octet, 39, Equal.trans(Nat, U32.to_nat(octet), 39n, U32.to_nat(39), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go40(p, octet, e, h)

def go38(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 38n+n : Nat}, h: MNat.le(38n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 38, Lemmas.u32_to_nat_inj(octet, 38, Equal.trans(Nat, U32.to_nat(octet), 38n, U32.to_nat(38), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go39(p, octet, e, h)

def go37(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 37n+n : Nat}, h: MNat.le(37n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 37, Lemmas.u32_to_nat_inj(octet, 37, Equal.trans(Nat, U32.to_nat(octet), 37n, U32.to_nat(37), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go38(p, octet, e, h)

def go36(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 36n+n : Nat}, h: MNat.le(36n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 36, Lemmas.u32_to_nat_inj(octet, 36, Equal.trans(Nat, U32.to_nat(octet), 36n, U32.to_nat(36), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go37(p, octet, e, h)

def go35(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 35n+n : Nat}, h: MNat.le(35n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 35, Lemmas.u32_to_nat_inj(octet, 35, Equal.trans(Nat, U32.to_nat(octet), 35n, U32.to_nat(35), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go36(p, octet, e, h)

def go34(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 34n+n : Nat}, h: MNat.le(34n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 34, Lemmas.u32_to_nat_inj(octet, 34, Equal.trans(Nat, U32.to_nat(octet), 34n, U32.to_nat(34), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go35(p, octet, e, h)

def go33(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 33n+n : Nat}, h: MNat.le(33n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 33, Lemmas.u32_to_nat_inj(octet, 33, Equal.trans(Nat, U32.to_nat(octet), 33n, U32.to_nat(33), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go34(p, octet, e, h)

def go32(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 32n+n : Nat}, h: MNat.le(32n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 32, Lemmas.u32_to_nat_inj(octet, 32, Equal.trans(Nat, U32.to_nat(octet), 32n, U32.to_nat(32), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go33(p, octet, e, h)

def go31(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 31n+n : Nat}, h: MNat.le(31n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 31, Lemmas.u32_to_nat_inj(octet, 31, Equal.trans(Nat, U32.to_nat(octet), 31n, U32.to_nat(31), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go32(p, octet, e, h)

def go30(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 30n+n : Nat}, h: MNat.le(30n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 30, Lemmas.u32_to_nat_inj(octet, 30, Equal.trans(Nat, U32.to_nat(octet), 30n, U32.to_nat(30), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go31(p, octet, e, h)

def go29(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 29n+n : Nat}, h: MNat.le(29n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 29, Lemmas.u32_to_nat_inj(octet, 29, Equal.trans(Nat, U32.to_nat(octet), 29n, U32.to_nat(29), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go30(p, octet, e, h)

def go28(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 28n+n : Nat}, h: MNat.le(28n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 28, Lemmas.u32_to_nat_inj(octet, 28, Equal.trans(Nat, U32.to_nat(octet), 28n, U32.to_nat(28), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go29(p, octet, e, h)

def go27(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 27n+n : Nat}, h: MNat.le(27n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 27, Lemmas.u32_to_nat_inj(octet, 27, Equal.trans(Nat, U32.to_nat(octet), 27n, U32.to_nat(27), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go28(p, octet, e, h)

def go26(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 26n+n : Nat}, h: MNat.le(26n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 26, Lemmas.u32_to_nat_inj(octet, 26, Equal.trans(Nat, U32.to_nat(octet), 26n, U32.to_nat(26), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go27(p, octet, e, h)

def go25(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 25n+n : Nat}, h: MNat.le(25n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 25, Lemmas.u32_to_nat_inj(octet, 25, Equal.trans(Nat, U32.to_nat(octet), 25n, U32.to_nat(25), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go26(p, octet, e, h)

def go24(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 24n+n : Nat}, h: MNat.le(24n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 24, Lemmas.u32_to_nat_inj(octet, 24, Equal.trans(Nat, U32.to_nat(octet), 24n, U32.to_nat(24), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go25(p, octet, e, h)

def go23(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 23n+n : Nat}, h: MNat.le(23n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 23, Lemmas.u32_to_nat_inj(octet, 23, Equal.trans(Nat, U32.to_nat(octet), 23n, U32.to_nat(23), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go24(p, octet, e, h)

def go22(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 22n+n : Nat}, h: MNat.le(22n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 22, Lemmas.u32_to_nat_inj(octet, 22, Equal.trans(Nat, U32.to_nat(octet), 22n, U32.to_nat(22), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go23(p, octet, e, h)

def go21(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 21n+n : Nat}, h: MNat.le(21n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 21, Lemmas.u32_to_nat_inj(octet, 21, Equal.trans(Nat, U32.to_nat(octet), 21n, U32.to_nat(21), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go22(p, octet, e, h)

def go20(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 20n+n : Nat}, h: MNat.le(20n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 20, Lemmas.u32_to_nat_inj(octet, 20, Equal.trans(Nat, U32.to_nat(octet), 20n, U32.to_nat(20), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go21(p, octet, e, h)

def go19(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 19n+n : Nat}, h: MNat.le(19n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 19, Lemmas.u32_to_nat_inj(octet, 19, Equal.trans(Nat, U32.to_nat(octet), 19n, U32.to_nat(19), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go20(p, octet, e, h)

def go18(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 18n+n : Nat}, h: MNat.le(18n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 18, Lemmas.u32_to_nat_inj(octet, 18, Equal.trans(Nat, U32.to_nat(octet), 18n, U32.to_nat(18), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go19(p, octet, e, h)

def go17(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 17n+n : Nat}, h: MNat.le(17n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 17, Lemmas.u32_to_nat_inj(octet, 17, Equal.trans(Nat, U32.to_nat(octet), 17n, U32.to_nat(17), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go18(p, octet, e, h)

def go16(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 16n+n : Nat}, h: MNat.le(16n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 16, Lemmas.u32_to_nat_inj(octet, 16, Equal.trans(Nat, U32.to_nat(octet), 16n, U32.to_nat(16), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go17(p, octet, e, h)

def go15(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 15n+n : Nat}, h: MNat.le(15n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 15, Lemmas.u32_to_nat_inj(octet, 15, Equal.trans(Nat, U32.to_nat(octet), 15n, U32.to_nat(15), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go16(p, octet, e, h)

def go14(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 14n+n : Nat}, h: MNat.le(14n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 14, Lemmas.u32_to_nat_inj(octet, 14, Equal.trans(Nat, U32.to_nat(octet), 14n, U32.to_nat(14), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go15(p, octet, e, h)

def go13(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 13n+n : Nat}, h: MNat.le(13n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 13, Lemmas.u32_to_nat_inj(octet, 13, Equal.trans(Nat, U32.to_nat(octet), 13n, U32.to_nat(13), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go14(p, octet, e, h)

def go12(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 12n+n : Nat}, h: MNat.le(12n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 12, Lemmas.u32_to_nat_inj(octet, 12, Equal.trans(Nat, U32.to_nat(octet), 12n, U32.to_nat(12), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go13(p, octet, e, h)

def go11(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 11n+n : Nat}, h: MNat.le(11n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 11, Lemmas.u32_to_nat_inj(octet, 11, Equal.trans(Nat, U32.to_nat(octet), 11n, U32.to_nat(11), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go12(p, octet, e, h)

def go10(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 10n+n : Nat}, h: MNat.le(10n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 10, Lemmas.u32_to_nat_inj(octet, 10, Equal.trans(Nat, U32.to_nat(octet), 10n, U32.to_nat(10), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go11(p, octet, e, h)

def go9(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 9n+n : Nat}, h: MNat.le(9n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 9, Lemmas.u32_to_nat_inj(octet, 9, Equal.trans(Nat, U32.to_nat(octet), 9n, U32.to_nat(9), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go10(p, octet, e, h)

def go8(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 8n+n : Nat}, h: MNat.le(8n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 8, Lemmas.u32_to_nat_inj(octet, 8, Equal.trans(Nat, U32.to_nat(octet), 8n, U32.to_nat(8), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go9(p, octet, e, h)

def go7(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 7n+n : Nat}, h: MNat.le(7n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 7, Lemmas.u32_to_nat_inj(octet, 7, Equal.trans(Nat, U32.to_nat(octet), 7n, U32.to_nat(7), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go8(p, octet, e, h)

def go6(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 6n+n : Nat}, h: MNat.le(6n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 6, Lemmas.u32_to_nat_inj(octet, 6, Equal.trans(Nat, U32.to_nat(octet), 6n, U32.to_nat(6), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go7(p, octet, e, h)

def go5(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 5n+n : Nat}, h: MNat.le(5n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 5, Lemmas.u32_to_nat_inj(octet, 5, Equal.trans(Nat, U32.to_nat(octet), 5n, U32.to_nat(5), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go6(p, octet, e, h)

def go4(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 4n+n : Nat}, h: MNat.le(4n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 4, Lemmas.u32_to_nat_inj(octet, 4, Equal.trans(Nat, U32.to_nat(octet), 4n, U32.to_nat(4), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go5(p, octet, e, h)

def go3(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 3n+n : Nat}, h: MNat.le(3n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 3, Lemmas.u32_to_nat_inj(octet, 3, Equal.trans(Nat, U32.to_nat(octet), 3n, U32.to_nat(3), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go4(p, octet, e, h)

def go2(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 2n+n : Nat}, h: MNat.le(2n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 2, Lemmas.u32_to_nat_inj(octet, 2, Equal.trans(Nat, U32.to_nat(octet), 2n, U32.to_nat(2), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go3(p, octet, e, h)

def go1(n: Nat, +octet: U32, e: {U32.to_nat(octet) == 1n+n : Nat}, h: MNat.le(1n+n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 1, Lemmas.u32_to_nat_inj(octet, 1, Equal.trans(Nat, U32.to_nat(octet), 1n, U32.to_nat(1), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go2(p, octet, e, h)

def go0(n: Nat, +octet: U32, e: {U32.to_nat(octet) == n : Nat}, h: MNat.le(n, 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  match n:
    case 0n:
      %Equal.sym(U32, octet, 0, Lemmas.u32_to_nat_inj(octet, 0, Equal.trans(Nat, U32.to_nat(octet), 0n, U32.to_nat(0), e, {==}))) : {symbol_of(H.code(_)) == Some{_} : Maybe<&2, U32>}
      {==}
    case 1n+p:
      go1(p, octet, e, h)

def symbol_octet(+octet: U32, h: MNat.le(U32.to_nat(octet), 255n)) ->
    {symbol_of(H.code(octet)) == Some{octet} : Maybe<&2, U32>}:
  go0(U32.to_nat(octet), octet, {==}, h)
