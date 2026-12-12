import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./bits.bend as B
import ./LAWS.bend as Laws
import ./array-proof.bend as A
import ./writer-proof.bend as W
import ./position-proof.bend as Pos
import ./huff-assign-proof.bend as Assign
import ./huff-look-proof.bend as Look
import ./huff-decode-proof.bend as Decode

def span(es: List<&2, B.Encoding>) -> Nat:
  match es:
    case Nil{}: 0n
    case Con{B.Encoding{s, len, code}, tail}: Nat.add(U32.to_nat(len), span(tail))

def outputs(es: List<&2, B.Encoding>, acc: List<&2, Maybe<&2, U32>>) -> List<&2, Maybe<&2, U32>>:
  match es:
    case Nil{}: List.reverse(&2, Maybe<&2, U32>, acc)
    case Con{B.Encoding{s, len, code}, tail}: outputs(tail, Con{Some{s}, acc})

def Ready(+msb: Bool, +max: U32, +buf: A.Tree, +root: A.Tree, +sub: A.Tree, +p: Nat, es: List<&2, B.Encoding>) -> Type:
  match es:
    case Nil{}: Unit
    case Con{B.Encoding{+sym, +len, code}, tail}:
      ({Look.entry(msb, max, W.window(msb, buf, p), root, sub) == Assign.pack(sym, len) : U32} &
        (N.lt(U32.to_nat(len), 32n) & ({U32.and(sym, B.mask(27)) == sym : U32} & {U32.is_ne(len, 0) == True{} : Bool}))) &
      Ready(msb, max, buf, root, sub, Nat.add(p, U32.to_nat(len)), tail)

def box(+msb: Bool, +max: U32, +root: A.Tree, +sub: A.Tree) -> B.Huff:
  B.Huff{msb, max, A.build(root), A.build(sub)}

def left_after(+p: Nat, +len: Nat, +rest: Nat, +total: Nat, e: {Nat.add(p, Nat.add(len, rest)) == total : Nat}) ->
    {Nat.add(Nat.add(p, len), rest) == total : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(p, len), rest), Nat.add(p, Nat.add(len, rest)), N.add_assoc(p, len, rest)) : {_ == total : Nat}
  e

def position(+p: Nat, +rest: Nat, +total: Nat, e: {Nat.add(p, rest) == total : Nat}) -> {Nat.sub(total, rest) == p : Nat}:
  %e : {Nat.sub(_, rest) == p : Nat}
  N.add_sub_cancel(p, rest)

def consume(+l: Nat, +rest: Nat, +left: Nat, e: {Nat.add(l, rest) == left : Nat}) -> {Nat.sub(left, l) == rest : Nat}:
  %e : {Nat.sub(_, l) == rest : Nat}
  %Equal.sym(Nat, Nat.add(l, rest), Nat.add(rest, l), N.add_comm(l, rest)) : {Nat.sub(_, l) == rest : Nat}
  N.add_sub_cancel(rest, l)

def advance(+start: Bool, +msb: Bool, +max: U32, +total: Nat, +pos: Nat, +l: U32, +sym: U32, +rest: Nat,
    +buf: A.Tree, +root: A.Tree, +sub: A.Tree, +acc: List<&2, Maybe<&2, U32>>, relation: {Nat.add(pos, Nat.add(U32.to_nat(l), rest)) == total : Nat},
    entry: {Look.entry(msb, max, W.window(msb, buf, pos), root, sub) == Assign.pack(sym, l) : U32},
    w: N.lt(U32.to_nat(l), 32n), sym_fit: {U32.and(sym, B.mask(27)) == sym : U32}, nz: {U32.is_ne(l, 0) == True{} : Bool}) ->
    {Laws.dec.step((box(msb, max, root, sub), B.Reader{A.build(buf), total, Nat.add(U32.to_nat(l), rest), Decode.order(start, msb)}, acc)) ==
      (box(msb, max, root, sub), B.Reader{A.build(buf), total, rest, Some{msb}}, Con{Some{sym}, acc}) : B.Huff & B.Reader & List<&2, Maybe<&2, U32>>}:
  +n = U32.to_nat(l)
  +left = Nat.add(n, rest)
  -b = box(msb, max, root, sub)
  -r : B.Reader = B.Reader{A.build(buf), total, left, Decode.order(start, msb)}
  found : {Look.entry(msb, max, W.window(msb, buf, Nat.sub(total, left)), root, sub) == Assign.pack(sym, l) : U32} =
    (%Equal.sym(Nat, Nat.sub(total, left), pos, position(pos, left, total, relation)) : {Look.entry(msb, max, W.window(msb, buf, _), root, sub) == Assign.pack(sym, l) : U32}; entry)
  %Equal.sym(B.Huff & B.Reader & Maybe<&2, U32>, B.Huff.decode(b, r),
    (b, B.Reader{A.build(buf), total, Nat.sub(left, n), Some{msb}}, Some{sym}), Decode.packed(start, msb, max, total, left, buf, root, sub, l, sym, found, w, sym_fit, nz, N.le_add_right(n, rest))) :
    {Laws.dec.push(acc, _) == (b, B.Reader{A.build(buf), total, rest, Some{msb}}, Con{Some{sym}, acc}) : B.Huff & B.Reader & List<&2, Maybe<&2, U32>>}
  %consume(n, rest, left, {==}) :
    {(b, B.Reader{A.build(buf), total, Nat.sub(left, n), Some{msb}}, Con{Some{sym}, acc}) == (b, B.Reader{A.build(buf), total, _, Some{msb}}, Con{Some{sym}, acc}) : B.Huff & B.Reader & List<&2, Maybe<&2, U32>>}
  {==}

def step(+start: Bool, +msb: Bool, +max: U32, +total: Nat, +pos: Nat, +len: U32, +sym: U32, +tail: List<&2, B.Encoding>, +pad: Nat,
    +buf: A.Tree, +root: A.Tree, +sub: A.Tree, +acc: List<&2, Maybe<&2, U32>>, relation: {Nat.add(pos, Nat.add(Nat.add(U32.to_nat(len), span(tail)), pad)) == total : Nat},
    head: {Look.entry(msb, max, W.window(msb, buf, pos), root, sub) == Assign.pack(sym, len) : U32} &
      (N.lt(U32.to_nat(len), 32n) & ({U32.and(sym, B.mask(27)) == sym : U32} & {U32.is_ne(len, 0) == True{} : Bool})),
    recurse: {Nat.add(Nat.add(pos, U32.to_nat(len)), Nat.add(span(tail), pad)) == total : Nat} ->
      {Laws.dec.go(List.length(&2, B.Encoding, tail), (box(msb, max, root, sub), B.Reader{A.build(buf), total, Nat.add(span(tail), pad), Some{msb}}, Con{Some{sym}, acc})) ==
      outputs(tail, Con{Some{sym}, acc}) : List<&2, Maybe<&2, U32>>}) ->
    {Laws.dec.go(1n+List.length(&2, B.Encoding, tail), (box(msb, max, root, sub), B.Reader{A.build(buf), total, Nat.add(Nat.add(U32.to_nat(len), span(tail)), pad), Decode.order(start, msb)}, acc)) ==
      outputs(tail, Con{Some{sym}, acc}) : List<&2, Maybe<&2, U32>>}:
  (entry, other) = head
  (width, facts) = other
  (sym_fit, nz) = facts
  +l = U32.to_nat(len)
  +rem = Nat.add(span(tail), pad)
  +m : Nat = List.length(&2, B.Encoding, tail)
  -b = box(msb, max, root, sub)
  +out = outputs(tail, Con{Some{sym}, acc})
  +left = Nat.add(Nat.add(l, span(tail)), pad)
  +rel = N.add_assoc(l, span(tail), pad)
  %Equal.sym(Nat, left, Nat.add(l, rem), rel) :
    {Laws.dec.go(m, Laws.dec.step((b, B.Reader{A.build(buf), total, _, Decode.order(start, msb)}, acc))) == out : List<&2, Maybe<&2, U32>>}
  +valid : {Nat.add(pos, Nat.add(l, rem)) == total : Nat} = (%rel : {Nat.add(pos, _) == total : Nat}; relation)
  %Equal.sym(B.Huff & B.Reader & List<&2, Maybe<&2, U32>>,
    Laws.dec.step((b, B.Reader{A.build(buf), total, Nat.add(l, rem), Decode.order(start, msb)}, acc)),
    (b, B.Reader{A.build(buf), total, rem, Some{msb}}, Con{Some{sym}, acc}), advance(start, msb, max, total, pos, len, sym, rem, buf, root, sub, acc, valid, entry, width, sym_fit, nz)) :
    {Laws.dec.go(m, _) == out : List<&2, Maybe<&2, U32>>}
  recurse(left_after(pos, l, rem, total, valid))

def run(es: List<&2, B.Encoding>, +start: Bool, +msb: Bool, +max: U32, +total: Nat, +pos: Nat, +pad: Nat, +buf: A.Tree, +root: A.Tree, +sub: A.Tree,
    +acc: List<&2, Maybe<&2, U32>>, relation: {Nat.add(pos, Nat.add(span(es), pad)) == total : Nat}, ready: Ready(msb, max, buf, root, sub, pos, es)) ->
    {Laws.dec.go(List.length(&2, B.Encoding, es), (box(msb, max, root, sub), B.Reader{A.build(buf), total, Nat.add(span(es), pad), Decode.order(start, msb)}, acc)) ==
      outputs(es, acc) : List<&2, Maybe<&2, U32>>}:
  match es:
    case Nil{}: {==}
    case Con{B.Encoding{+sym, +len, code}, +tail}:
      (head, rest) = ready
      step(start, msb, max, total, pos, len, sym, tail, pad, buf, root, sub, acc, relation, head,
        e => run(tail, False{}, msb, max, total, Nat.add(pos, U32.to_nat(len)), pad, buf, root, sub, Con{Some{sym}, acc}, e, rest))

def finish_go(+es: List<&2, B.Encoding>, +msb: Bool, +max: U32, +buf: A.Tree, +root: A.Tree, +sub: A.Tree, +pad: Nat,
    +sum: {Nat.add(span(es), pad) == Pos.finish_bits(span(es)) : Nat}, ready: Ready(msb, max, buf, root, sub, 0n, es)) ->
    {Laws.dec(List.length(&2, B.Encoding, es), Some{box(msb, max, root, sub)}, Bytes.Bytes{Pos.finish_bytes(span(es)), A.build(buf)}) == outputs(es, Nil{}) :
      List<&2, Maybe<&2, U32>>}:
  +total = Pos.finish_bits(span(es))
  -b = box(msb, max, root, sub)
  %sum : {Laws.dec.go(List.length(&2, B.Encoding, es), (b, B.Reader{A.build(buf), total, _, None{}}, Nil{})) == outputs(es, Nil{}) : List<&2, Maybe<&2, U32>>}
  run(es, True{}, msb, max, total, 0n, pad, buf, root, sub, Nil{}, sum, ready)

def finish(+es: List<&2, B.Encoding>, +msb: Bool, +max: U32, +buf: A.Tree, +root: A.Tree, +sub: A.Tree,
    representable: N.lt(Nat.add(span(es), 7n), L.pow2(35n)), ready: Ready(msb, max, buf, root, sub, 0n, es)) ->
    {Laws.dec(List.length(&2, B.Encoding, es), Some{box(msb, max, root, sub)}, Bytes.Bytes{Pos.finish_bytes(span(es)), A.build(buf)}) == outputs(es, Nil{}) :
      List<&2, Maybe<&2, U32>>}:
  +n = span(es)
  +total = Pos.finish_bits(n)
  enough : N.le(n, total) = (%Equal.sym(Nat, total, Pos.rounded(n), Pos.finish_bits_nat(n, representable)) : N.le(n, _); Pos.rounded_lower(n))
  finish_go(es, msb, max, buf, root, sub, Nat.sub(total, n), N.add_sub_of_le(n, total, enough), ready)
