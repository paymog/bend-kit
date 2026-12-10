import Base
import ./regex.bend as R
import ./ast-required-end-proof.bend as End
import ./byte-required-find-proof.bend as Find
import ./byte-literal-spelling-proof.bend as Offset
import ./utf8-aligned-proof.bend as Align
import ../bytes/append-proof.bend as Pack
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../bits/field-proof.bend as Field
import ../encoding/utf8-arithmetic-proof.bend as A
import ../encoding/utf8-spec.bend as Utf8
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def ascii(+c: U32, +s: String, h: {U32.is_lt(c, 128) == True{} : Bool}) ->
    {Utf8.encode(SCon{Chr{c}, s}) == SCon{Chr{c}, Utf8.encode(s)} : String}:
  %Equal.sym(Bool, U32.is_lt(c, 128), True{}, h) : {Utf8.point(_, c, Utf8.encode(s)) == SCon{Chr{c}, Utf8.encode(s)} : String}
  {==}

def append.ascii(+whole: String, +pre: String, +c: U32, +rest: String, h: {U32.is_lt(c, 128) == True{} : Bool},
    split: {whole == pre ++ SCon{Chr{c}, rest} : String}) ->
    {Utf8.encode(whole) == Utf8.encode(pre) ++ SCon{Chr{c}, Utf8.encode(rest)} : String}:
  %ascii(c, rest, h) : {Utf8.encode(whole) == Utf8.encode(pre) ++ _ : String}
  Align.encode.split(whole, pre, SCon{Chr{c}, rest}, split)

def in.payload(+pre: String, +rest: String, +c: U32) -> N.lt(String.length(pre), String.length(pre ++ SCon{Chr{c}, rest})):
  +p = String.length(pre)
  +r = String.length(rest)
  %Equal.sym(Nat, String.length(pre ++ SCon{Chr{c}, rest}), Nat.add(p, 1n+r), Pack.length_append(pre, SCon{Chr{c}, rest})) : N.lt(p, _)
  %Equal.sym(Nat, Nat.add(p, 1n+r), 1n+Nat.add(p, r), N.add_succ(p, r)) : N.lt(p, _)
  N.lt_succ_of_le(p, Nat.add(p, r), N.le_add_right(p, r))

def At(+s: String, +pre: String, +c: U32) -> Data:
  +w = Offset.offset(pre)
  +t = Pack.from_string(s)
  +len = Local.count(s, 0)
  +Sigma<N.lt(U32.to_nat(w), U32.to_nat(len)), _ => {Hub.find_match(Find.needle(c), t, w) == True{} : Bool}>

def packed(+pre: String, +rest: String, +c: U32, +limit: Nat, +top: N.le(limit, L.pow2(32n)),
    +cap: N.lt(Nat.add(String.length(pre ++ SCon{Chr{c}, rest}), 3n), limit), h: {U32.is_lt(c, 128) == True{} : Bool}) ->
    At(pre ++ SCon{Chr{c}, rest}, pre, c):
  +r : String = SCon{Chr{c}, rest}
  +s = pre ++ r
  +w = Offset.offset(pre)
  +t = Pack.from_string(s)
  +len = Local.count(s, 0)
  +p = String.length(pre)
  +n = String.length(s)
  +pos = Offset.offset.nat(pre, r, limit, top, Offset.payload(s, limit, cap))
  +len_eq = Pack.canonical_length(s, limit, cap, top)
  in_range : N.lt(U32.to_nat(w), U32.to_nat(len)) = (
    %Equal.sym(Nat, U32.to_nat(w), p, pos) : N.lt(_, U32.to_nat(len))
    %Equal.sym(Nat, U32.to_nat(len), n, len_eq) : N.lt(p, _)
    in.payload(pre, rest, c))
  +octet = A.le.under(c, 128, 256, A.lt.le(c, 128, h), {==})
  byte : {Pack.peek(t, w) == c : U32} = (
    %Field.and_mask_small(c, 8, {==}, A.lt.nat(c, 256, octet)) : {Pack.peek(t, w) == _ : U32}
    Pack.canonical_at(pre, rest, c, limit, cap, top))
  (in_range, Find.matches(t, c, w, byte))

def encoded(+whole: String, +pre: String, +c: U32, +rest: String, +limit: Nat, top: N.le(limit, L.pow2(32n)),
    cap: N.lt(Nat.add(String.length(Utf8.encode(whole)), 3n), limit), +h: {U32.is_lt(c, 128) == True{} : Bool},
    split: {whole == pre ++ SCon{Chr{c}, rest} : String}) -> At(Utf8.encode(whole), Utf8.encode(pre), c):
  +p = Utf8.encode(pre)
  +r = Utf8.encode(rest)
  +s = p ++ SCon{Chr{c}, r}
  +eq = append.ascii(whole, pre, c, rest, h, split)
  %Equal.sym(String, Utf8.encode(whole), s, eq) : At(_, p, c)
  packed(p, r, c, limit, top, (%eq : N.lt(Nat.add(String.length(_), 3n), limit); cap), h)

def prefix.le(+pre: String, +lead: String, +tail: String, +c: U32, +limit: Nat, +top: N.le(limit, L.pow2(32n)),
    +fit: N.lt(String.length((pre ++ lead) ++ SCon{Chr{c}, tail}), limit)) ->
    N.le(U32.to_nat(Offset.offset(pre)), U32.to_nat(Offset.offset(pre ++ lead))):
  +p = String.length(pre)
  +l = String.length(lead)
  +pair = pre ++ lead
  +rest : String = SCon{Chr{c}, tail}
  +pre_fit : N.lt(String.length(pre ++ (lead ++ rest)), limit) = (%Pack.append_assoc(pre, lead, rest) : N.lt(String.length(_), limit); fit)
  %Equal.sym(Nat, U32.to_nat(Offset.offset(pre)), p, Offset.offset.nat(pre, lead ++ rest, limit, top, pre_fit)) : N.le(_, U32.to_nat(Offset.offset(pair)))
  %Equal.sym(Nat, U32.to_nat(Offset.offset(pair)), String.length(pair), Offset.offset.nat(pair, rest, limit, top, fit)) : N.le(p, _)
  %Equal.sym(Nat, String.length(pair), Nat.add(p, l), Pack.length_append(pre, lead)) : N.le(p, _)
  N.le_add_right(p, l)

def root.split(+whole: String, +pre: String, +suffix: String, +lead: String, +rest: String, +c: U32,
    full: {whole == pre ++ suffix : String}, anchor: {suffix == lead ++ SCon{Chr{c}, rest} : String}) ->
    {whole == (pre ++ lead) ++ SCon{Chr{c}, rest} : String}:
  +r : String = SCon{Chr{c}, rest}
  %Equal.sym(String, (pre ++ lead) ++ r, pre ++ (lead ++ r), Pack.append_assoc(pre, lead, r)) : {whole == _ : String}
  %anchor : {whole == pre ++ _ : String}
  full

def OffsetAt(+whole: String, +pre: String, +lead: String, +c: U32) -> Data:
  +Sigma<At(Utf8.encode(whole), Utf8.encode(pre ++ lead), c), _ =>
    N.le(U32.to_nat(Offset.offset(Utf8.encode(pre))), U32.to_nat(Offset.offset(Utf8.encode(pre ++ lead))))>

def placed(+whole: String, +pre: String, +lead: String, +rest: String, +c: U32, +limit: Nat, +top: N.le(limit, L.pow2(32n)),
    +cap: N.lt(Nat.add(String.length(Utf8.encode(whole)), 3n), limit), +h: {U32.is_lt(c, 128) == True{} : Bool},
    +split: {whole == (pre ++ lead) ++ SCon{Chr{c}, rest} : String}) -> OffsetAt(whole, pre, lead, c):
  +p = Utf8.encode(pre)
  +l = Utf8.encode(lead)
  +t = Utf8.encode(rest)
  +enc = Utf8.encode(whole)
  +x = Utf8.encode(pre ++ lead)
  +eq = Align.encode.split(pre ++ lead, pre, lead, {==})
  +ascii_eq = append.ascii(whole, pre ++ lead, c, rest, h, split)
  +fit : N.lt(String.length((p ++ l) ++ SCon{Chr{c}, t}), limit) = (
    %eq : N.lt(String.length(_ ++ SCon{Chr{c}, t}), limit)
    %ascii_eq : N.lt(String.length(_), limit)
    Offset.payload(enc, limit, cap))
  (encoded(whole, pre ++ lead, c, rest, limit, top, cap, h, split),
    (%Equal.sym(String, x, p ++ l, eq) : N.le(U32.to_nat(Offset.offset(p)), U32.to_nat(Offset.offset(_)))
      prefix.le(p, l, t, c, limit, top, fit)))

def Occurs(+suffix: String, +c: U32) -> Data:
  +Sigma<String, lead => +Sigma<String, rest => +Sigma<{U32.is_lt(c, 128) == True{} : Bool}, _ =>
    {suffix == lead ++ SCon{Chr{c}, rest} : String}>>>

def occurs(+n: R.Node, +f: Nat, +suffix: String, +prev: Maybe<&2, Char>, +c: U32, witness: End.Witness(n, f, suffix, prev, c)) ->
    Occurs(suffix, c):
  (_, (+hit, (+rest, (_, (ascii, (part, (_, (+lead, ending)))))))) = witness
  +last : String = SCon{Chr{c}, SNil{}}
  (lead, (rest, (ascii, Equal.trans(String, suffix, (lead ++ last) ++ rest, lead ++ SCon{Chr{c}, rest},
    Equal.trans(String, suffix, hit ++ rest, (lead ++ last) ++ rest, part,
      Equal.cong(String, String, p => p ++ rest, hit, lead ++ last, ending)),
    Pack.append_assoc(lead, last, rest)))))
