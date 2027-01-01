import Base
import ./regex.bend as R
import ./byte-literal-proof.bend as Lit
import ./utf8-input-proof.bend as Input
import ./literal-spell-proof.bend as Spell
import ./utf8-cursor-proof.bend as Read
import ../bytes/append-proof.bend as Pack
import ../bytes/canonical-model.bend as B
import ../encoding/utf8-arithmetic-proof.bend as A
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def tail(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{_, t}:
      t

def unmask(pre: String, +s: String, all: {Pack.mask(pre ++ s) == pre ++ s : String}) -> {Pack.mask(s) == s : String}:
  match pre:
    case SNil{}:
      all
    case SCon{Chr{_}, +p}:
      unmask(p, s, Equal.cong(String, String, tail, Pack.mask(pre ++ s), pre ++ s, all))

def within(+n: Nat, +i: Nat, +len: Nat, sum: {Nat.add(1n+n, i) == len : Nat}) -> N.lt(i, len):
  %sum : N.lt(i, _)
  N.lt_succ_of_le(i, Nat.add(n, i), N.le_add_left(i, n))

def step.count(+n: Nat, +i: Nat, +j: Nat, +len: Nat, eq: {j == 1n+i : Nat}, sum: {Nat.add(1n+n, i) == len : Nat}) ->
    {Nat.add(n, j) == len : Nat}:
  %Equal.sym(Nat, j, 1n+i, eq) : {Nat.add(n, _) == len : Nat}
  %Equal.sym(Nat, Nat.add(n, 1n+i), 1n+Nat.add(n, i), N.add_succ(n, i)) : {_ == len : Nat}
  sum

def word.next(+i: U32, +len: U32, +hi: Nat, eq: {hi == L.pow2(32n) : Nat}, live: N.lt(U32.to_nat(i), U32.to_nat(len)),
    bound: N.lt(U32.to_nat(len), hi)) -> {U32.to_nat((i + 1 : U32)) == 1n+U32.to_nat(i) : Nat}:
  +p = U32.to_nat(i)
  +k = U32.to_nat(len)
  +le = N.succ_le_of_lt(p, k, live)
  +fit = N.lt_of_le_of_lt(1n+p, k, hi, le, bound)
  Pack.add_one_nat(i, (%eq : N.lt(1n+p, _); fit))

def next(+i: U32, +len: U32, live: N.lt(U32.to_nat(i), U32.to_nat(len))) -> {U32.to_nat((i + 1 : U32)) == 1n+U32.to_nat(i) : Nat}:
  word.next(i, len, L.pow2(32n), {==}, live, L.u32_to_nat_lt(len))

def spells(lit: Lit.Literal(), +s: String, +t: T.Tree<U32>, +i: U32, +len: U32,
    +size: {Nat.add(String.length(s), U32.to_nat(i)) == U32.to_nat(len) : Nat},
    reads: Pack.Reads(s, t, i), +matches: Spell.Starts(lit, s)) -> {Lit.spells(lit, t, len, i) == True{} : Bool}:
  match lit s:
    case Nil{} _:
      {==}
    case Con{+h, +r} SNil{}:
      Empty.absurd({Lit.spells(h <> r, t, len, i) == True{} : Bool}, Spell.impossible(h, r, matches))
    case Con{+h, +r} SCon{Chr{+c}, +rest}:
      (+same, more) = reads
      +z = String.length(rest)
      +live = within(z, U32.to_nat(i), U32.to_nat(len), size)
      +room = A.u32.lt(i, len, live)
      +byte = Read.read(t, len, i)
      +head = R.pts.has(h, c)
      +tail = R.lit.at(r, rest)
      %Equal.sym(Bool, U32.is_lt(i, len), True{}, room) : {(_ && R.pts.has(h, byte)) && Lit.spells(r, t, len, (i + 1 : U32)) == True{} : Bool}
      %Equal.sym(U32, byte, Pack.peek(t, i), Read.read.in(t, len, i, room)) : {R.pts.has(h, _) && Lit.spells(r, t, len, (i + 1 : U32)) == True{} : Bool}
      %Equal.sym(U32, Pack.peek(t, i), c, same) : {R.pts.has(h, _) && Lit.spells(r, t, len, (i + 1 : U32)) == True{} : Bool}
      %Equal.sym(Bool, head, True{}, B.and_left(head, tail, matches)) : {_ && Lit.spells(r, t, len, (i + 1 : U32)) == True{} : Bool}
      spells(r, rest, t, (i + 1 : U32), len, step.count(z, U32.to_nat(i), U32.to_nat((i + 1 : U32)), U32.to_nat(len), next(i, len, live), size), more,
        B.and_right(head, tail, matches))

def offset(+pre: String) -> U32:
  Pack.advance(String.length(pre), 0)

def offset.nat(+pre: String, +s: String, +limit: Nat, top: N.le(limit, L.pow2(32n)), fit: N.lt(String.length(pre ++ s), limit)) ->
    {U32.to_nat(offset(pre)) == String.length(pre) : Nat}:
  Input.cursor.nat(String.length(pre), limit, top, Input.bound.prefix(pre, s, limit, fit))

def payload(+s: String, +limit: Nat, cap: N.lt(Nat.add(String.length(s), 3n), limit)) -> N.lt(String.length(s), limit):
  +n = String.length(s)
  N.lt_of_le_of_lt(n, Nat.add(n, 3n), limit, N.le_add_right(n, 3n), cap)

def packed(+l: Lit.Literal(), +pre: String, +s: String, +limit: Nat, +top: N.le(limit, L.pow2(32n)),
    +cap: N.lt(Nat.add(String.length(pre ++ s), 3n), limit), mask: {Pack.mask(pre ++ s) == pre ++ s : String},
    held: Spell.Starts(l, s)) -> {Lit.spells(l, Pack.from_string(pre ++ s), Local.count(pre ++ s, 0), offset(pre)) == True{} : Bool}:
  +whole = pre ++ s
  +t = Pack.from_string(whole)
  +i = offset(pre)
  +len = Local.count(whole, 0)
  +p = String.length(pre)
  +n = String.length(s)
  +pos = offset.nat(pre, s, limit, top, payload(whole, limit, cap))
  +length_eq = Pack.canonical_length(whole, limit, cap, top)
  +size : {Nat.add(n, U32.to_nat(i)) == U32.to_nat(len) : Nat} = (
    %Equal.sym(Nat, U32.to_nat(i), p, pos) : {Nat.add(n, _) == U32.to_nat(len) : Nat}
    %Equal.sym(Nat, U32.to_nat(len), String.length(whole), length_eq) : {Nat.add(n, p) == _ : Nat}
    %Equal.sym(Nat, Nat.add(n, p), Nat.add(p, n), N.add_comm(n, p)) : {_ == String.length(whole) : Nat}
    Equal.sym(Nat, String.length(whole), Nat.add(p, n), Pack.length_append(pre, s)))
  reads : Pack.Reads(s, t, i) = (
    %unmask(pre, s, mask) : Pack.Reads(_, t, i)
    Pack.canonical_reads(s, pre, limit, cap, top))
  spells(l, s, t, i, len, size, reads, held)
