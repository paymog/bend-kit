import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../bits/field-proof.bend as Field
import ./encoding.bend as Enc
import ./utf8-spec.bend as Spec
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub

# The high 24 bits disappear when the octet enters the pending word.
def shifted(+c: U32) -> {U32.shln(Bytes.b8(c), 24n) == U32.shln(c, 24n) : U32}:
  +w = Field.word(c)
  +lo = Field.low(32n, 8n, w)
  +hi = Field.wshl(24n, 32n, w)
  %Equal.sym(U32, Bytes.b8(c), U32{lo}, Field.and_mask_word(c, 8)) : {U32.shln(_, 24n) == U32.shln(c, 24n) : U32}
  %Equal.sym(U32, U32.shln(U32{lo}, 24n), U32{Field.wshl(24n, 32n, lo)}, Field.shln_word(24n, U32{lo})) : {_ == U32.shln(c, 24n) : U32}
  %Field.low_wshl(24n, 32n, 8n, w) : {U32{_} == U32.shln(c, 24n) : U32}
  %Equal.sym(Word(32n), Field.low(32n, 32n, hi), hi, Field.low_all(32n, hi)) : {U32{_} == U32.shln(c, 24n) : U32}
  Equal.sym(U32, U32.shln(c, 24n), U32{hi}, Field.shln_word(24n, c))

def packed(+s: String, o: Enc.Out) -> Bytes.Bytes:
  Enc.Out{a, +n, w} = o
  Bytes.Bytes{Bytes.count(s, n), Bytes.from.go(s, a, n, w)}

def word(+c: U32, +w: U32) -> U32:
  ((w >> 8n) .|. (c << 24n) : U32)

def full(n: U32) -> Bool:
  U32.is_eq((n .&. 3 : U32), 3)

def prepend(+c: U32, +s: String, -a: Array<U32>, +n: U32, +w: U32) ->
    {packed(Spec.emit(c, s), Enc.Out{a, n, w}) == packed(s, Enc.put(Enc.Out{a, n, w}, c)) : Bytes.Bytes}:
  %Equal.sym(U32, U32.shln(Bytes.b8(c), 24n), U32.shln(c, 24n), shifted(c)) :
    {Bytes.Bytes{Bytes.count(Spec.emit(c, s), n),
      Bytes.from.go(s, Bytes.flush(full(n), a, (n >> 2n : U32), ((w >> 8n) .|. _ : U32)),
        (n + 1 : U32), Bool.pick(U32, full(n), 0, ((w >> 8n) .|. _ : U32)))} == packed(s, Enc.put(Enc.Out{a, n, w}, c)) : Bytes.Bytes}
  {==}

def write(s: String, o: Enc.Out) -> Enc.Out:
  match s:
    case SNil{}:
      o
    case SCon{Chr{c}, t}:
      write(t, Enc.put(o, c))

def prefix(+p: String, +t: String, -a: Array<U32>, +n: U32, +w: U32) ->
    {packed(p ++ t, Enc.Out{a, n, w}) == packed(t, write(p, Enc.Out{a, n, w})) : Bytes.Bytes}:
  match p:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +rest}:
      %Equal.sym(Bytes.Bytes, packed(Spec.emit(c, rest ++ t), Enc.Out{a, n, w}), packed(rest ++ t, Enc.put(Enc.Out{a, n, w}, c)), prepend(c, rest ++ t, a, n, w)) :
        {_ == packed(t, write(p, Enc.Out{a, n, w})) : Bytes.Bytes}
      prefix(rest, t, Bytes.flush(full(n), a, (n >> 2n : U32), word(c, w)), (n + 1 : U32), Bool.pick(U32, full(n), 0, word(c, w)))

def point.three(small: Bool, +c: U32, +t: String, -a: Array<U32>, +n: U32, +w: U32) ->
    {packed(Spec.point.three(small, c, t), Enc.Out{a, n, w}) == packed(t, Enc.utf8.push3(c, Enc.Out{a, n, w}, small)) : Bytes.Bytes}:
  match small:
    case True{}:
      prefix(Spec.three(c, SNil{}), t, a, n, w)
    case False{}:
      prefix(Spec.four(c, SNil{}), t, a, n, w)

def point.two(small: Bool, +c: U32, +t: String, -a: Array<U32>, +n: U32, +w: U32) ->
    {packed(Spec.point.two(small, c, t), Enc.Out{a, n, w}) == packed(t, Enc.utf8.push2(c, Enc.Out{a, n, w}, small)) : Bytes.Bytes}:
  match small:
    case True{}:
      prefix(Spec.two(c, SNil{}), t, a, n, w)
    case False{}:
      point.three(U32.is_lt(c, 65536), c, t, a, n, w)

def point(ascii: Bool, +c: U32, +t: String, -a: Array<U32>, +n: U32, +w: U32) ->
    {packed(Spec.point(ascii, c, t), Enc.Out{a, n, w}) == packed(t, Enc.utf8.push(c, Enc.Out{a, n, w}, ascii)) : Bytes.Bytes}:
  match ascii:
    case True{}:
      prepend(c, t, a, n, w)
    case False{}:
      point.two(U32.is_lt(c, 2048), c, t, a, n, w)

def go(+s: String, o: Enc.Out) -> {packed(Spec.encode(s), o) == Enc.done(Enc.utf8.encode.go(s, o)) : Bytes.Bytes}:
  match s o:
    case SNil{} Enc.Out{a, n, w}:
      {==}
    case SCon{Chr{+c}, +t} Enc.Out{a, +n, +w}:
      +ascii = U32.is_lt(c, 128)
      %Equal.sym(Bytes.Bytes, packed(Spec.point(ascii, c, Spec.encode(t)), Enc.Out{a, n, w}), packed(Spec.encode(t), Enc.utf8.push(c, Enc.Out{a, n, w}, ascii)), point(ascii, c, Spec.encode(t), a, n, w)) :
        {_ == Enc.done(Enc.utf8.encode.go(t, Enc.utf8.push(c, Enc.Out{a, n, w}, ascii))) : Bytes.Bytes}
      go(t, Enc.utf8.push(c, Enc.Out{a, n, w}, ascii))

def length.three(small: Bool, +c: U32, +s: String) ->
    {String.length(Spec.point.three(small, c, s)) == Nat.add(U32.to_nat(Bool.pick(U32, small, 3, 4)), String.length(s)) : Nat}:
  match small:
    case True{}:
      {==}
    case False{}:
      {==}

def length.two(small: Bool, +c: U32, +s: String) ->
    {String.length(Spec.point.two(small, c, s)) == Nat.add(U32.to_nat(Bool.pick(U32, small, 2, Bool.pick(U32, U32.is_lt(c, 65536), 3, 4))), String.length(s)) : Nat}:
  match small:
    case True{}:
      {==}
    case False{}:
      length.three(U32.is_lt(c, 65536), c, s)

def length(ascii: Bool, +c: U32, +s: String) ->
    {String.length(Spec.point(ascii, c, s)) == Nat.add(U32.to_nat(Bool.pick(U32, ascii, 1, Bool.pick(U32, U32.is_lt(c, 2048), 2, Bool.pick(U32, U32.is_lt(c, 65536), 3, 4)))), String.length(s)) : Nat}:
  match ascii:
    case True{}:
      {==}
    case False{}:
      length.two(U32.is_lt(c, 2048), c, s)

def length.sum(+c: U32, +s: String, +n: Nat) ->
    {Nat.add(String.length(Spec.encode(SCon{Chr{c}, s})), n) ==
      Nat.add(String.length(Spec.encode(s)), Nat.add(n, U32.to_nat(Enc.utf8.width(c)))) : Nat}:
  +k = U32.to_nat(Enc.utf8.width(c))
  +l = String.length(Spec.encode(s))
  %Equal.sym(Nat, String.length(Spec.point(U32.is_lt(c, 128), c, Spec.encode(s))), Nat.add(k, l), length(U32.is_lt(c, 128), c, Spec.encode(s))) :
    {Nat.add(_, n) == Nat.add(l, Nat.add(n, k)) : Nat}
  %N.add_comm(l, k) : {Nat.add(_, n) == Nat.add(l, Nat.add(n, k)) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(l, k), n), Nat.add(l, Nat.add(k, n)), N.add_assoc(l, k, n)) : {_ == Nat.add(l, Nat.add(n, k)) : Nat}
  Equal.cong(Nat, Nat, q => Nat.add(l, q), Nat.add(k, n), Nat.add(n, k), N.add_comm(k, n))

# Keep 2^32 folded in proof goals (bendlang/bend#1071).
def add.bounded(+n: U32, +k: U32, +cap: Nat, eq: {cap == Lemmas.pow2(32n) : Nat},
    h: N.lt(Nat.add(U32.to_nat(n), U32.to_nat(k)), cap)) ->
    {U32.to_nat(U32.add(n, k)) == Nat.add(U32.to_nat(n), U32.to_nat(k)) : Nat}:
  Lemmas.u32_add_nat(n, k, (%eq : N.lt(Nat.add(U32.to_nat(n), U32.to_nat(k)), _); h))

def size(+s: String, +n: U32, +limit: Nat, +cap: Nat, +ec: {cap == Lemmas.pow2(32n) : Nat}, +fit: N.le(limit, cap),
    +bound: N.lt(Nat.add(String.length(Spec.encode(s)), U32.to_nat(n)), limit)) ->
    {U32.to_nat(Enc.utf8.size(s, n)) == Nat.add(String.length(Spec.encode(s)), U32.to_nat(n)) : Nat}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +k = Enc.utf8.width(c)
      +l = String.length(Spec.encode(t))
      +x = Nat.add(U32.to_nat(n), U32.to_nat(k))
      +sum = length.sum(c, t, U32.to_nat(n))
      +step : N.lt(Nat.add(l, x), limit) = (%sum : N.lt(_, limit); bound)
      +short = N.lt_of_le_of_lt(x, Nat.add(l, x), limit, Packed.le_add_left(x, l), step)
      +add = add.bounded(n, k, cap, ec, N.lt_of_lt_of_le(x, limit, cap, short, fit))
      +next : N.lt(Nat.add(l, U32.to_nat(U32.add(n, k))), limit) = (
        %Equal.sym(Nat, U32.to_nat(U32.add(n, k)), x, add) : N.lt(Nat.add(l, _), limit)
        step)
      %Equal.sym(Nat, Nat.add(String.length(Spec.encode(SCon{Chr{c}, t})), U32.to_nat(n)), Nat.add(l, x), sum) :
        {U32.to_nat(Enc.utf8.size(t, U32.add(n, k))) == _ : Nat}
      %add : {U32.to_nat(Enc.utf8.size(t, U32.add(n, k))) == Nat.add(l, _) : Nat}
      size(t, U32.add(n, k), limit, cap, ec, fit, next)

def count(+s: String, +limit: Nat, +cap: Nat, +ec: {cap == Lemmas.pow2(32n) : Nat}, +fit: N.le(limit, cap),
    +bound: N.lt(Nat.add(String.length(Spec.encode(s)), 0n), limit)) ->
    {Enc.utf8.size(s, 0) == Bytes.count(Spec.encode(s), 0) : U32}:
  Lemmas.u32_to_nat_inj(Enc.utf8.size(s, 0), Bytes.count(Spec.encode(s), 0),
    (%Hub.count(Spec.encode(s), 0) :
      {U32.to_nat(Enc.utf8.size(s, 0)) == U32.to_nat(_) : Nat}
     Equal.trans(Nat, U32.to_nat(Enc.utf8.size(s, 0)), Nat.add(String.length(Spec.encode(s)), 0n), U32.to_nat(Local.count(Spec.encode(s), 0)),
       size(s, 0, limit, cap, ec, fit, bound),
       Equal.sym(Nat, U32.to_nat(Local.count(Spec.encode(s), 0)), Nat.add(String.length(Spec.encode(s)), 0n),
         Packed.count_nat(Spec.encode(s), 0, limit, (%ec : N.le(limit, _); fit), bound)))))

def agrees(+s: String, +limit: Nat, +fit: N.le(limit, Lemmas.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(Spec.encode(s)), 0n), limit)) ->
    {Enc.utf8.encode(s) == Bytes.from_string(Spec.encode(s)) : Bytes.Bytes}:
  +a = Enc.utf8.size(s, 0)
  +b = Bytes.count(Spec.encode(s), 0)
  Equal.trans(Bytes.Bytes, Enc.utf8.encode(s), packed(Spec.encode(s), Enc.Out{Bytes.alloc(a), 0, 0}), Bytes.from_string(Spec.encode(s)),
    Equal.sym(Bytes.Bytes, packed(Spec.encode(s), Enc.Out{Bytes.alloc(a), 0, 0}), Enc.utf8.encode(s), go(s, Enc.Out{Bytes.alloc(a), 0, 0})),
    Equal.cong(U32, Bytes.Bytes, n => packed(Spec.encode(s), Enc.Out{Bytes.alloc(n), 0, 0}), a, b, count(s, limit, Lemmas.pow2(32n), {==}, fit, bound)))
