import Base
import ./regex.bend as R
import ./capture-proof.bend as Capture
import ./utf8-input-proof.bend as Input
import ./utf8-run-proof.bend as Run
import ../encoding/encoding.bend as E
import ../encoding/utf8-spec.bend as S
import ../encoding/utf8-arithmetic-proof.bend as Arith
import ../encoding/utf8-encode-proof.bend as Encode
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

# String and byte coordinates are the lengths of the same source prefix.
def byte.pos(pre: String) -> U32:
  U32.from_nat(String.length(S.encode(pre)))

def prefix.next(+pre: String, +c: U32, +tail: String, +s: String,
    eq: {s == pre ++ SCon{Chr{c}, tail} : String}) ->
    {s == (pre ++ SCon{Chr{c}, SNil{}}) ++ tail : String}:
  Equal.trans(String, s, pre ++ SCon{Chr{c}, tail}, (pre ++ SCon{Chr{c}, SNil{}}) ++ tail, eq,
    Equal.sym(String, (pre ++ SCon{Chr{c}, SNil{}}) ++ tail, pre ++ SCon{Chr{c}, tail},
      Packed.append_assoc(pre, SCon{Chr{c}, SNil{}}, tail)))

def encode.split(+s: String, +pre: String, +tail: String, eq: {s == pre ++ tail : String}) ->
    {S.encode(s) == S.encode(pre) ++ S.encode(tail) : String}:
  %Equal.sym(String, s, pre ++ tail, eq) : {S.encode(_) == S.encode(pre) ++ S.encode(tail) : String}
  Input.encode.append(pre, tail)

def bound.prefix(+s: String, +pre: String, +tail: String, +limit: Nat,
    eq: {s == pre ++ tail : String}, h: N.lt(Nat.add(String.length(S.encode(s)), 3n), limit)) ->
    N.lt(String.length(S.encode(pre)), limit):
  +n = String.length(S.encode(s))
  +short = N.lt_of_le_of_lt(n, Nat.add(n, 3n), limit, N.le_add_right(n, 3n), h)
  +split = encode.split(s, pre, tail, eq)
  +bound : N.lt(String.length(S.encode(pre) ++ S.encode(tail)), limit) = (
    %split : N.lt(String.length(_), limit)
    short)
  Input.bound.prefix(S.encode(pre), S.encode(tail), limit, bound)

def encoded.empty(+s: String, +pre: String, +limit: Nat, fit: N.le(limit, L.pow2(32n)),
    bound: N.lt(Nat.add(String.length(S.encode(s)), 3n), limit), eq: {s == pre ++ SNil{} : String}) ->
    {Input.decoder(byte.pos(pre), E.utf8.encode(s)) == (E.utf8.encode(s), R.DEnd{}) : Bytes.Bytes & R.Dc}:
  +end = Input.encoded.end(s, limit, fit, bound)
  +ep = Equal.cong(String, U32, byte.pos, s, pre, Equal.trans(String, s, pre ++ SNil{}, pre, eq, Packed.append_nil(pre)))
  %ep : {Input.decoder(_, E.utf8.encode(s)) == (E.utf8.encode(s), R.DEnd{}) : Bytes.Bytes & R.Dc}
  end

def unpack(r: Bytes.Bytes & R.Dc) -> Array<U32> & R.Dc:
  (Bytes.Bytes{_, a}, d) = r
  (a, d)

def unpack.fin(+n: U32, r: Array<U32> & R.Dc) -> {unpack(Input.decoder.fin(n, r)) == r : Array<U32> & R.Dc}:
  (a, d) = r
  {==}

def read.array(+i: U32, +n: U32, +t: Tree.Tree<U32>, +d: R.Dc, -b: Bytes.Bytes,
    packed: {b == Bytes.Bytes{n, Tree.reify(U32, t)} : Bytes.Bytes}, read: {Input.decoder(i, b) == (b, d) : Bytes.Bytes & R.Dc}) ->
    {R.dec(Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), d) : Array<U32> & R.Dc}:
  -a = Tree.reify(U32, t)
  -buf = {Bytes.Bytes{n, a} : Bytes.Bytes}
  -res = R.dec(a, n, i)
  +proof : {Input.decoder.fin(n, res) == (buf, d) : Bytes.Bytes & R.Dc} = (
    %packed : {Input.decoder(i, _) == (_, d) : Bytes.Bytes & R.Dc}
    read)
  Equal.trans(Array<U32> & R.Dc, res, unpack(Input.decoder.fin(n, res)), (a, d),
    Equal.sym(Array<U32> & R.Dc, unpack(Input.decoder.fin(n, res)), res, unpack.fin(n, R.dec(Tree.reify(U32, t), n, i))),
    Equal.cong(Bytes.Bytes & R.Dc, Array<U32> & R.Dc, unpack, Input.decoder.fin(n, res), (buf, d), proof))

def code.step(+p: U32, +pre: String, +c: U32, +limit: Nat, +cap: Nat,
    eqcap: {cap == L.pow2(32n) : Nat}, fit: N.le(limit, cap),
    place: {U32.to_nat(p) == String.length(pre) : Nat},
    bound: N.lt(String.length(pre ++ SCon{Chr{c}, SNil{}}), limit)) ->
    {U32.to_nat((p + 1 : U32)) == String.length(pre ++ SCon{Chr{c}, SNil{}}) : Nat}:
  +plen = String.length(pre)
  +len = String.length(pre ++ SCon{Chr{c}, SNil{}})
  +sum = Packed.length_append(pre, SCon{Chr{c}, SNil{}})
  +step : {len == Nat.add(U32.to_nat(p), 1n) : Nat} = (
    %Equal.sym(Nat, U32.to_nat(p), plen, place) : {len == Nat.add(_, 1n) : Nat}
    sum)
  +bounded : N.lt(Nat.add(U32.to_nat(p), 1n), cap) = (
    %step : N.lt(_, cap)
    N.lt_of_lt_of_le(len, limit, cap, bound, fit))
  Equal.trans(Nat, U32.to_nat((p + 1 : U32)), Nat.add(U32.to_nat(p), 1n), len, Arith.add.bounded(p, 1, cap, eqcap, bounded),
    Equal.sym(Nat, len, Nat.add(U32.to_nat(p), 1n), step))

def read.at(+i: U32, +pre: String, +n: U32, +t: Tree.Tree<U32>, +d: R.Dc, -b: Bytes.Bytes,
    packed: {b == Bytes.Bytes{n, Tree.reify(U32, t)} : Bytes.Bytes},
    place: {i == byte.pos(pre) : U32},
    read: {Input.decoder(byte.pos(pre), b) == (b, d) : Bytes.Bytes & R.Dc}) ->
    {R.dec(Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), d) : Array<U32> & R.Dc}:
  %Equal.sym(U32, i, byte.pos(pre), place) : {R.dec(Tree.reify(U32, t), n, _) == (Tree.reify(U32, t), d) : Array<U32> & R.Dc}
  read.array(byte.pos(pre), n, t, d, b, packed, read)

def Ready(+whole: String, +s: String, -a: Array<U32>, +len: U32, +p: U32, +i: U32) -> Type:
  &d: R.Dc -> {R.dec(a, len, i) == (a, d) : Array<U32> & R.Dc} &
    {R.Dc.char(d) == String.get(s, 0n) : Maybe<&2, Char>} &
    Run.Cursor(whole, s, a, len, p, i, d)

def ready.cons(+whole: String, +c: U32, +s: String, -a: Array<U32>, +len: U32, +p: U32, +i: U32, +w: U32,
    read: {R.dec(a, len, i) == (a, R.Dc{c, w}) : Array<U32> & R.Dc},
    cursor: {(i + w : U32) == Capture.offset(whole, (p + 1 : U32)) : U32},
    rest: Ready(whole, s, a, len, (p + 1 : U32), (i + w : U32))) ->
    Ready(whole, SCon{Chr{c}, s}, a, len, p, i):
  (R.Dc{c, w}, (read, ({==}, (w, ({==}, (cursor, rest))))))

def encoded.read(+whole: String, +pre: String, +c: U32, +tail: String, +limit: Nat,
    +fit: N.le(limit, L.pow2(32n)), +eq: {whole == pre ++ SCon{Chr{c}, tail} : String},
    +bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    +valid: S.scalar(c), tail_ok: S.scalars(tail)) ->
    {Input.decoder(byte.pos(pre), E.utf8.encode(whole)) ==
      (E.utf8.encode(whole), R.Dc{c, R.u8w(c)}) : Bytes.Bytes & R.Dc}:
  +i = byte.pos(pre)
  -b = E.utf8.encode(whole)
  %Equal.sym(U32, R.u8w(c), byte.pos(SCon{Chr{c}, SNil{}}), Input.width.one(U32.is_lt(c, 128), c)) :
    {Input.decoder(i, b) == (b, R.Dc{c, _}) : Bytes.Bytes & R.Dc}
  Input.encoded.scalar(whole, S.encode(pre), c, tail, limit, fit, encode.split(whole, pre, SCon{Chr{c}, tail}, eq), bound, valid, tail_ok)

def ready.nil(+whole: String, +pre: String, +t: Tree.Tree<U32>, +len: U32, +p: U32, +i: U32,
    +limit: Nat, fit: N.le(limit, L.pow2(32n)), bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    packed: {E.utf8.encode(whole) == Bytes.Bytes{len, Tree.reify(U32, t)} : Bytes.Bytes},
    split: {whole == pre ++ SNil{} : String}, place: {i == byte.pos(pre) : U32}) ->
    Ready(whole, SNil{}, Tree.reify(U32, t), len, p, i):
  +read = encoded.empty(whole, pre, limit, fit, bound, split)
  (R.DEnd{}, (read.at(i, pre, len, t, R.DEnd{}, E.utf8.encode(whole), packed, place, read), ({==}, {==})))

# Induct on the remaining source, keeping the packed tree and total length fixed.
def ready(+s: String, +whole: String, +pre: String, +t: Tree.Tree<U32>, +len: U32, +p: U32, +i: U32,
    +limit: Nat, +fit: N.le(limit, L.pow2(32n)),
    +byte_bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    +code_bound: N.lt(String.length(whole), limit),
    +packed: {E.utf8.encode(whole) == Bytes.Bytes{len, Tree.reify(U32, t)} : Bytes.Bytes},
    +split: {whole == pre ++ s : String}, place: {U32.to_nat(p) == String.length(pre) : Nat},
    +byte_place: {i == byte.pos(pre) : U32}, valid: S.scalars(s)) ->
    Ready(whole, s, Tree.reify(U32, t), len, p, i):
  match s:
    case SNil{}:
      ready.nil(whole, pre, t, len, p, i, limit, fit, byte_bound, packed, split, byte_place)
    case SCon{Chr{+c}, +tail}:
      (+scalar, +rest) = valid
      +pre2 = pre ++ SCon{Chr{c}, SNil{}}
      +split2 = prefix.next(pre, c, tail, whole, split)
      +cb : N.lt(String.length(pre2 ++ tail), limit) = (%split2 : N.lt(String.length(_), limit); code_bound)
      +p2 = (p + 1 : U32)
      +cp = code.step(p, pre, c, limit, L.pow2(32n), {==}, fit, place, Input.bound.prefix(pre2, tail, limit, cb))
      +w = R.u8w(c)
      +i2 = (i + w : U32)
      +bp : {i2 == byte.pos(pre2) : U32} = (
        %Equal.sym(U32, i, byte.pos(pre), byte_place) : {(_ + w : U32) == byte.pos(pre2) : U32}
        Input.offset.next(pre, c, limit, fit, bound.prefix(whole, pre2, tail, limit, split2, byte_bound)))
      +off = Equal.trans(U32, i2, byte.pos(pre2), Capture.offset(whole, p2), bp,
        Equal.sym(U32, Capture.offset(whole, p2), byte.pos(pre2), Input.offset.at(whole, pre2, tail, p2, split2, cp)))
      +read = encoded.read(whole, pre, c, tail, limit, fit, split, byte_bound, scalar, rest)
      ready.cons(whole, c, tail, Tree.reify(U32, t), len, p, i, w,
        read.at(i, pre, len, t, R.Dc{c, w}, E.utf8.encode(whole), packed, byte_place, read), off,
        ready(tail, whole, pre2, t, len, p2, i2, limit, fit, byte_bound, code_bound, packed, split2, cp, bp, rest))

def packed.source(+s: String, +limit: Nat, fit: N.le(limit, L.pow2(32n)),
    bound: N.lt(Nat.add(String.length(S.encode(s)), 3n), limit)) ->
    {E.utf8.encode(s) == Bytes.Bytes{Local.count(S.encode(s), 0), Tree.reify(U32, Packed.from_string(S.encode(s)))} : Bytes.Bytes}:
  +encoded = S.encode(s)
  Equal.trans(Bytes.Bytes, E.utf8.encode(s), Bytes.from_string(encoded),
    Bytes.Bytes{Local.count(encoded, 0), Tree.reify(U32, Packed.from_string(encoded))},
    Encode.agrees(s, limit, fit, Input.bound.trim(String.length(encoded), limit, bound)), Hub.from_string.tree(encoded))

# With no idle skip, one round per scalar and one EOF round suffice.
def fuel.string(+s: String, +fuel: Nat, +prog: R.Trie<R.Inst>, +cfuel: Nat,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    +any: Bool, +pos: U32, st: R.Vm, enough: N.le(1n+String.length(s), fuel)) ->
    {R.run(fuel, s, prog, cfuel, init, start, None{}, None{}, any, pos, st) ==
      R.run(1n+String.length(s), s, prog, cfuel, init, start, None{}, None{}, any, pos, st) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  match s fuel:
    case SNil{} 0n:
      Empty.absurd({R.run(0n, SNil{}, prog, cfuel, init, start, None{}, None{}, any, pos, st) ==
        R.run(1n, SNil{}, prog, cfuel, init, start, None{}, None{}, any, pos, st) : Maybe<&2, List<&2, Maybe<&2, U32>>>},
        B.false_ne_true()(enough))
    case SNil{} 1n+f:
      R.Vm{_, _} = st
      {==}
    case SCon{+c, +t} 0n:
      Empty.absurd({R.run(0n, SCon{c, t}, prog, cfuel, init, start, None{}, None{}, any, pos, st) ==
        R.run(2n+String.length(t), SCon{c, t}, prog, cfuel, init, start, None{}, None{}, any, pos, st) : Maybe<&2, List<&2, Maybe<&2, U32>>>},
        B.false_ne_true()(enough))
    case SCon{Chr{+c}, +t} 1n+f:
      match st:
        case R.Vm{Nil{}, Some{_}}:
          {==}
        case R.Vm{Nil{}, None{}}:
          +p = ((pos + 1 : U32) + 0 : U32)
          fuel.string(t, f, prog, cfuel, init, start, any, p,
            R.run.close(R.Sc{Nil{}, None{}, False{}}, prog, cfuel, init, start, p, Some{Chr{c}}, String.get(t, 0n)), enough)
        case R.Vm{Con{+h, +xs}, +m}:
          +p = (pos + 1 : U32)
          fuel.string(t, f, prog, cfuel, init, start, any, p,
            R.run.step(R.Vm{Con{h, xs}, m}, prog, cfuel, init, start, any, p, Chr{c}, String.get(t, 0n)), enough)

def point.lower.three(small: Bool, +c: U32, +s: String) ->
    N.le(1n+String.length(s), String.length(S.point.three(small, c, s))):
  match small:
    case True{}:
      Packed.le_add_left(1n+String.length(s), 2n)
    case False{}:
      Packed.le_add_left(1n+String.length(s), 3n)

def point.lower.two(small: Bool, +c: U32, +s: String) ->
    N.le(1n+String.length(s), String.length(S.point.two(small, c, s))):
  match small:
    case True{}:
      Packed.le_add_left(1n+String.length(s), 1n)
    case False{}:
      point.lower.three(U32.is_lt(c, 65536), c, s)

def point.lower(ascii: Bool, +c: U32, +s: String) ->
    N.le(1n+String.length(s), String.length(S.point(ascii, c, s))):
  match ascii:
    case True{}:
      N.le_refl(1n+String.length(s))
    case False{}:
      point.lower.two(U32.is_lt(c, 2048), c, s)

def length.lower(s: String) -> N.le(String.length(s), String.length(S.encode(s))):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +encoded = S.encode(t)
      N.le_trans(1n+String.length(t), 1n+String.length(encoded), String.length(S.point(U32.is_lt(c, 128), c, encoded)),
        length.lower(t), point.lower(U32.is_lt(c, 128), c, encoded))

def sub.zero.nat(+v: U32) -> {U32.to_nat((v - 0 : U32)) == U32.to_nat(v) : Nat}:
  +z : N.le(0n, U32.to_nat(v)) = (
    %N.add_zero(U32.to_nat(v)) : N.le(0n, _)
    Packed.le_add_left(0n, U32.to_nat(v)))
  Equal.trans(Nat, U32.to_nat((v - 0 : U32)), Nat.sub(U32.to_nat(v), 0n), U32.to_nat(v),
    L.u32_sub_nat(v, 0, z), N.sub_zero(U32.to_nat(v)))

def fuel.byte(+s: String, +n: U32, size: {U32.to_nat(n) == String.length(S.encode(s)) : Nat}) ->
    N.le(1n+String.length(s), Nat.add(U32.to_nat((n - 0 : U32)), 2n)):
  %Equal.sym(Nat, U32.to_nat((n - 0 : U32)), U32.to_nat(n), sub.zero.nat(n)) :
    N.le(1n+String.length(s), Nat.add(_, 2n))
  %Equal.sym(Nat, U32.to_nat(n), String.length(S.encode(s)), size) :
    N.le(1n+String.length(s), Nat.add(_, 2n))
  +chars = String.length(s)
  +octets = String.length(S.encode(s))
  %Equal.sym(Nat, Nat.add(octets, 2n), 1n+Nat.add(octets, 1n), N.add_succ(octets, 1n)) : N.le(1n+chars, _)
  N.le_trans(chars, octets, Nat.add(octets, 1n), length.lower(s), N.le_add_right(octets, 1n))

def offset.zero(s: String) -> {Capture.offset(s, 0) == 0 : U32}:
  match s:
    case SNil{}:
      {==}
    case SCon{_, _}:
      {==}

def seed.string(+s: String, +prog: R.Trie<R.Inst>, +cfuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>) -> R.Vm:
  R.run.close(R.Sc{Nil{}, None{}, False{}}, prog, cfuel, init, start, 0, None{}, String.get(s, 0n))

def seed.agrees(+s: String, +d: R.Dc, +prog: R.Trie<R.Inst>, +cfuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, head: {R.Dc.char(d) == String.get(s, 0n) : Maybe<&2, Char>}) ->
    {Capture.vm.state(Capture.Utf8Offsets{s}, seed.string(s, prog, cfuel, init, start)) ==
      R.run.close(R.Sc{Nil{}, None{}, False{}}, prog, cfuel, Capture.offsets(s, init), start, 0, None{}, R.Dc.char(d)) : R.Vm}:
  %Equal.sym(Maybe<&2, Char>, R.Dc.char(d), String.get(s, 0n), head) :
    {Capture.vm.state(Capture.Utf8Offsets{s}, seed.string(s, prog, cfuel, init, start)) ==
      R.run.close(R.Sc{Nil{}, None{}, False{}}, prog, cfuel, Capture.offsets(s, init), start, 0, None{}, _) : R.Vm}
  %offset.zero(s) :
    {Capture.vm.state(Capture.Utf8Offsets{s}, seed.string(s, prog, cfuel, init, start)) ==
      R.run.close(R.Sc{Nil{}, None{}, False{}}, prog, cfuel, Capture.offsets(s, init), start, _, None{}, String.get(s, 0n)) : R.Vm}
  Capture.run.close(Capture.Utf8Offsets{s}, R.Sc{Nil{}, None{}, False{}}, prog, cfuel, init, start, 0, 0, None{}, String.get(s, 0n))

def run.seeded(+s: String, -a: Array<U32>, +len: U32, +fuel: Nat, +prog: R.Trie<R.Inst>, +cfuel: Nat,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool,
    initial: Ready(s, s, a, len, 0, 0)) ->
    {R.runb(fuel, R.rb.seed(R.dec(a, len, 0), 0, prog, cfuel, Capture.offsets(s, init), start),
        len, prog, cfuel, Capture.offsets(s, init), start, None{}, any) ==
      (a, Capture.best(Capture.Utf8Offsets{s},
        R.run(fuel, s, prog, cfuel, init, start, None{}, None{}, any, 0, seed.string(s, prog, cfuel, init, start)))) :
      Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  (+d, (read, (head, cursor))) = initial
  +bi = Capture.offsets(s, init)
  +st = seed.string(s, prog, cfuel, init, start)
  +answer = Capture.best(Capture.Utf8Offsets{s}, R.run(fuel, s, prog, cfuel, init, start, None{}, None{}, any, 0, st))
  %Equal.sym(Array<U32> & R.Dc, R.dec(a, len, 0), (a, d), read) :
    {R.runb(fuel, R.rb.seed(_, 0, prog, cfuel, bi, start), len, prog, cfuel, bi, start, None{}, any) ==
      (a, answer) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}
  %seed.agrees(s, d, prog, cfuel, init, start, head) :
    {R.runb(fuel, R.Rb{a, 0, d, _}, len, prog, cfuel, bi, start, None{}, any) ==
      (a, answer) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}
  Run.run(fuel, s, s, a, len, 0, 0, d, prog, cfuel, init, start, any, st, cursor)

def run.pike(+s: String, +prog: R.Trie<R.Inst>, +cfuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool, bound: N.lt(String.length(s), L.pow2(32n))) ->
    {R.exec.pike(s, 0, U32.from_nat(String.length(s)), prog, cfuel, init, start, None{}, None{}, any) ==
      R.run(1n+String.length(s), s, prog, cfuel, init, start, None{}, None{}, any, 0, seed.string(s, prog, cfuel, init, start)) :
      Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  +size = String.length(s)
  +total = U32.from_nat(size)
  +st = seed.string(s, prog, cfuel, init, start)
  +eq = Equal.trans(Nat, U32.to_nat((total - 0 : U32)), U32.to_nat(total), size, sub.zero.nat(total), L.u32_to_from_nat(size, bound))
  Equal.cong(Nat, Maybe<&2, List<&2, Maybe<&2, U32>>>, f => R.run(f, s, prog, cfuel, init, start, None{}, None{}, any, 0, st),
    Nat.add(U32.to_nat((total - 0 : U32)), 1n), 1n+size,
    Equal.trans(Nat, Nat.add(U32.to_nat((total - 0 : U32)), 1n), Nat.add(size, 1n), 1n+size,
      Equal.cong(Nat, Nat, n => Nat.add(n, 1n), U32.to_nat((total - 0 : U32)), size, eq), N.add_comm(size, 1n)))

def run.plain(+s: String, -a: Array<U32>, +len: U32, +prog: R.Trie<R.Inst>, +cfuel: Nat,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool,
    initial: Ready(s, s, a, len, 0, 0), size: {U32.to_nat(len) == String.length(S.encode(s)) : Nat},
    bound: N.lt(String.length(s), L.pow2(32n))) ->
    {R.exec.bytes.go.if(False{}, len, 0, a, prog, cfuel, Capture.offsets(s, init), start, None{}, any, 0n) ==
      (a, Capture.best(Capture.Utf8Offsets{s},
        R.exec.pike(s, 0, U32.from_nat(String.length(s)), prog, cfuel, init, start, None{}, None{}, any))) :
      Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  +fuel = Nat.add(U32.to_nat((len - 0 : U32)), 2n)
  +st = seed.string(s, prog, cfuel, init, start)
  +bi = Capture.offsets(s, init)
  +pr = {Capture.Utf8Offsets{s} : Capture.Projection}
  +m = R.run(1n+String.length(s), s, prog, cfuel, init, start, None{}, None{}, any, 0, st)
  +pike = R.exec.pike(s, 0, U32.from_nat(String.length(s)), prog, cfuel, init, start, None{}, None{}, any)
  -res = R.exec.bytes.go.if(False{}, len, 0, a, prog, cfuel, bi, start, None{}, any, 0n)
  %Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, pike, m, run.pike(s, prog, cfuel, init, start, any, bound)) :
    {res == (a, Capture.best(pr, _)) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}
  %fuel.string(s, fuel, prog, cfuel, init, start, any, 0, st, fuel.byte(s, len, size)) :
    {res == (a, Capture.best(pr, _)) : Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}
  run.seeded(s, a, len, fuel, prog, cfuel, init, start, any, initial)

def bound.code(+s: String, +limit: Nat, bound: N.lt(Nat.add(String.length(S.encode(s)), 3n), limit)) ->
    N.lt(String.length(s), limit):
  +chars = String.length(s)
  +octets = String.length(S.encode(s))
  N.lt_of_le_of_lt(chars, octets, limit, length.lower(s),
    N.lt_of_le_of_lt(octets, Nat.add(octets, 3n), limit, N.le_add_right(octets, 3n), bound))

def plain.pack(+s: String, +len: U32, +t: Tree.Tree<U32>, +prog: R.Trie<R.Inst>, +cfuel: Nat,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool, +limit: Nat,
    +fit: N.le(limit, L.pow2(32n)), +bound: N.lt(Nat.add(String.length(S.encode(s)), 3n), limit),
    +packed: {E.utf8.encode(s) == Bytes.Bytes{len, Tree.reify(U32, t)} : Bytes.Bytes},
    size: {U32.to_nat(len) == String.length(S.encode(s)) : Nat}, valid: S.scalars(s)) ->
    {R.exec.bytes.fin(len, R.exec.bytes.go.if(False{}, len, 0, Tree.reify(U32, t), prog, cfuel,
        Capture.offsets(s, init), start, None{}, any, 0n)) ==
      (E.utf8.encode(s), Capture.best(Capture.Utf8Offsets{s},
        R.exec.pike(s, 0, U32.from_nat(String.length(s)), prog, cfuel, init, start, None{}, None{}, any))) :
      Bytes.Bytes & Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  +code = bound.code(s, limit, bound)
  -a = Tree.reify(U32, t)
  +m = Capture.best(Capture.Utf8Offsets{s}, R.exec.pike(s, 0, U32.from_nat(String.length(s)), prog, cfuel, init, start, None{}, None{}, any))
  -res = R.exec.bytes.go.if(False{}, len, 0, a, prog, cfuel, Capture.offsets(s, init), start, None{}, any, 0n)
  %Equal.sym(Bytes.Bytes, E.utf8.encode(s), Bytes.Bytes{len, a}, packed) :
    {R.exec.bytes.fin(len, res) == (_, m) : Bytes.Bytes & Maybe<&2, List<&2, Maybe<&2, U32>>>}
  Equal.cong(Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>, Bytes.Bytes & Maybe<&2, List<&2, Maybe<&2, U32>>>,
    r => R.exec.bytes.fin(len, r), res, (a, m),
    run.plain(s, a, len, prog, cfuel, init, start, any,
      ready(s, s, SNil{}, t, len, 0, 0, limit, fit, bound, code, packed, {==}, {==}, {==}, valid), size,
      N.lt_of_lt_of_le(String.length(s), limit, L.pow2(32n), code, fit)))

def plain.bytes(b: Bytes.Bytes, +prog: R.Trie<R.Inst>, +cfuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool) -> Bytes.Bytes & Maybe<&2, List<&2, Maybe<&2, U32>>>:
  Bytes.Bytes{+len, a} = b
  R.exec.bytes.fin(len, R.exec.bytes.go.if(False{}, len, 0, a, prog, cfuel, init, start, None{}, any, 0n))

# The unskipped Pike entry points agree from the start of actual encoded
# Unicode text, with their respective production fuel and mapped captures.
def plain.agrees(+s: String, +prog: R.Trie<R.Inst>, +cfuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool, +limit: Nat,
    +fit: N.le(limit, L.pow2(32n)), +bound: N.lt(Nat.add(String.length(S.encode(s)), 3n), limit), valid: S.scalars(s)) ->
    {plain.bytes(E.utf8.encode(s), prog, cfuel, Capture.offsets(s, init), start, any) ==
      (E.utf8.encode(s), Capture.best(Capture.Utf8Offsets{s},
        R.exec.pike(s, 0, U32.from_nat(String.length(s)), prog, cfuel, init, start, None{}, None{}, any))) :
      Bytes.Bytes & Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  +encoded = S.encode(s)
  +len = Local.count(encoded, 0)
  +t = Packed.from_string(encoded)
  +packed = packed.source(s, limit, fit, bound)
  +m = Capture.best(Capture.Utf8Offsets{s}, R.exec.pike(s, 0, U32.from_nat(String.length(s)), prog, cfuel, init, start, None{}, None{}, any))
  %Equal.sym(Bytes.Bytes, E.utf8.encode(s), Bytes.Bytes{len, Tree.reify(U32, t)}, packed) :
    {plain.bytes(_, prog, cfuel, Capture.offsets(s, init), start, any) == (E.utf8.encode(s), m) :
      Bytes.Bytes & Maybe<&2, List<&2, Maybe<&2, U32>>>}
  plain.pack(s, len, t, prog, cfuel, init, start, any, limit, fit, bound, packed,
    Packed.canonical_length(encoded, limit, bound, fit), valid)
