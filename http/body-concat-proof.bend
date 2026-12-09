import Base
import ./pure.bend as Http
import ./chunk-proof.bend as Chunk
import ./chunk-view-proof.bend as View
import ./head-resume-proof.bend as Head
import ./packed-input-proof.bend as Input
import ../bytes/bytes.bend as Local
import ../bytes/LAWS.bend as ByteLaws
import ../bytes/PROOF.bend as ByteProof
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-proof.bend as Buffer
import ../bytes/hub-proof.bend as Hub
import ../bytes/reverse-proof.bend as Reverse
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def Pieces() -> Data:
  List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>

def buffers(+xs: Pieces()) -> List<&1, Bytes.Bytes>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Tuple{n, t}, rest}:
      Con{Bytes.Bytes{n, Tree.reify(U32, t)}, buffers(rest)}

def text(+xs: Pieces()) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{Tuple{n, t}, rest}:
      Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t)}) ++ text(rest)

def text_same(+xs: Pieces()) -> {text(xs) == ByteLaws.cat(Buffer.rl(xs)) : String}:
  match xs:
    case Nil{}:
      {==}
    case Con{Tuple{+n, +t}, +rest}:
      %Equal.sym(String, Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t)}), Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}), Hub.to_string.same(n, t)) :
        {_ ++ text(rest) == Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}) ++ ByteLaws.cat(Buffer.rl(rest)) : String}
      Equal.cong(String, String, s => Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}) ++ s, text(rest), ByteLaws.cat(Buffer.rl(rest)), text_same(rest))

def total(+xs: Pieces(), +n: U32) ->
    {Bytes.concat.total(buffers(xs), n) == (buffers(xs), Buffer.tsum(xs, n)) : List<&1, Bytes.Bytes> & U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{Tuple{+l, +t}, +rest}:
      %Equal.sym(List<&1, Bytes.Bytes> & U32, Bytes.concat.total(buffers(rest), U32.add(n, l)),
        (buffers(rest), Buffer.tsum(rest, U32.add(n, l))), total(rest, U32.add(n, l))) :
        {Bytes.concat.total.con(Bytes.Bytes{l, Tree.reify(U32, t)}, _) == (buffers(xs), Buffer.tsum(xs, n)) : List<&1, Bytes.Bytes> & U32}
      {==}

def go(+xs: Pieces(), +dst: Tree.Tree<U32>, +at: U32) -> Tree.Tree<U32>:
  match xs:
    case Nil{}:
      dst
    case Con{Tuple{+l, src}, rest}:
      go(rest, Packed.copy(l, src, dst, 0, at), U32.add(at, l))

def go_linked(+xs: Pieces(), +dst: Tree.Tree<U32>, +at: U32) ->
    {Bytes.concat.go(buffers(xs), Tree.reify(U32, dst), at) == Tree.reify(U32, go(xs, dst, at)) : Array<U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Tuple{+l, +src}, +rest}:
      +write = Packed.copy(l, src, dst, 0, at)
      %Equal.sym(Array<U32> & Array<U32>, Bytes.copy(l, Tree.reify(U32, src), Tree.reify(U32, dst), 0, at),
          (Tree.reify(U32, src), Tree.reify(U32, write)), Hub.copy_bridge(l, src, dst, 0, at)) :
        {Bytes.concat.go(buffers(rest), Bytes.dst(_), U32.add(at, l)) == Tree.reify(U32, go(rest, write, U32.add(at, l))) : Array<U32>}
      go_linked(rest, write, U32.add(at, l))

def go_local(+xs: Pieces(), +dst: Tree.Tree<U32>, +at: U32) ->
    {Local.concat.go(Buffer.rl(xs), Tree.reify(U32, dst), at) == Tree.reify(U32, go(xs, dst, at)) : Array<U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Tuple{+l, +src}, +rest}:
      +write = Packed.copy(l, src, dst, 0, at)
      %Equal.sym(Array<U32> & Array<U32>, Local.copy(l, Tree.reify(U32, src), Tree.reify(U32, dst), 0, at),
          (Tree.reify(U32, src), Tree.reify(U32, write)), Packed.copy_bridge(l, src, dst, 0, at)) :
        {Local.concat.go(Buffer.rl(rest), Local.dst(_), U32.add(at, l)) == Tree.reify(U32, go(rest, write, U32.add(at, l))) : Array<U32>}
      go_local(rest, write, U32.add(at, l))

def linked_tree(+xs: Pieces()) ->
    {Bytes.concat(buffers(xs)) == Bytes.Bytes{Buffer.tsum(xs, 0), Tree.reify(U32, go(xs, Packed.alloc(Buffer.tsum(xs, 0)), 0))} : Bytes.Bytes}:
  +n = Buffer.tsum(xs, 0)
  +t = Packed.alloc(n)
  %Equal.sym(List<&1, Bytes.Bytes> & U32, Bytes.concat.total(buffers(xs), 0), (buffers(xs), n), total(xs, 0)) :
    {Bytes.concat.of(_) == Bytes.Bytes{n, Tree.reify(U32, go(xs, t, 0))} : Bytes.Bytes}
  %Hub.alloc.model(n) : {Bytes.Bytes{n, Bytes.concat.go(buffers(xs), _, 0)} == Bytes.Bytes{n, Tree.reify(U32, go(xs, t, 0))} : Bytes.Bytes}
  Equal.cong(Array<U32>, Bytes.Bytes, a => Bytes.Bytes{n, a}, Bytes.concat.go(buffers(xs), Tree.reify(U32, t), 0), Tree.reify(U32, go(xs, t, 0)), go_linked(xs, t, 0))

def local_tree(+xs: Pieces()) ->
    {Local.concat(Buffer.rl(xs)) == Local.Bytes{Buffer.tsum(xs, 0), Tree.reify(U32, go(xs, Packed.alloc(Buffer.tsum(xs, 0)), 0))} : Local.Bytes}:
  +n = Buffer.tsum(xs, 0)
  +t = Packed.alloc(n)
  %Equal.sym(List<&1, Local.Bytes> & U32, Local.concat.total(Buffer.rl(xs), 0), (Buffer.rl(xs), n), Buffer.concat_total(xs, 0)) :
    {Local.concat.of(_) == Local.Bytes{n, Tree.reify(U32, go(xs, t, 0))} : Local.Bytes}
  %Packed.fresh_bridge(Local.depth(Local.words(n))) : {Local.Bytes{n, Local.concat.go(Buffer.rl(xs), _, 0)} == Local.Bytes{n, Tree.reify(U32, go(xs, t, 0))} : Local.Bytes}
  Equal.cong(Array<U32>, Local.Bytes, a => Local.Bytes{n, a}, Local.concat.go(Buffer.rl(xs), Tree.reify(U32, t), 0), Tree.reify(U32, go(xs, t, 0)), go_local(xs, t, 0))

def concat_text_of(+xs: Pieces(), local: {Local.to_string(Local.concat(Buffer.rl(xs))) == ByteLaws.cat(Buffer.rl(xs)) : String}) ->
    {Bytes.to_string(Bytes.concat(buffers(xs))) == text(xs) : String}:
  +n = Buffer.tsum(xs, 0)
  +t = go(xs, Packed.alloc(n), 0)
  %Equal.sym(Bytes.Bytes, Bytes.concat(buffers(xs)), Bytes.Bytes{n, Tree.reify(U32, t)}, linked_tree(xs)) :
    {Bytes.to_string(_) == text(xs) : String}
  %Equal.sym(String, Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t)}), Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}), Hub.to_string.same(n, t)) :
    {_ == text(xs) : String}
  %local_tree(xs) : {Local.to_string(_) == text(xs) : String}
  %Equal.sym(String, text(xs), ByteLaws.cat(Buffer.rl(xs)), text_same(xs)) :
    {Local.to_string(Local.concat(Buffer.rl(xs))) == _ : String}
  local

def concat_text(+xs: Pieces(), +limit: Nat, canon: ByteLaws.all_canonical(Buffer.rl(xs)),
    size: MNat.lt(Nat.add(ByteLaws.total(Buffer.rl(xs)), 3n), limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.to_string(Bytes.concat(buffers(xs))) == text(xs) : String}:
  concat_text_of(xs, Buffer.concat_model(Buffer.rl(xs), canon, limit, size, fits))

def reverse_buffers(+xs: Pieces(), +acc: Pieces()) ->
    {List.reverse.go(&1, Bytes.Bytes, buffers(xs), buffers(acc)) ==
      buffers(List.reverse.go(&2, +Sigma<U32, _ => Tree.Tree<U32>>, xs, acc)) : List<&1, Bytes.Bytes>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Tuple{n, t}, rest}:
      reverse_buffers(rest, Con{(n, t), acc})

def reverse_text_go(+xs: Pieces(), +acc: Pieces()) ->
    {text(List.reverse.go(&2, +Sigma<U32, _ => Tree.Tree<U32>>, xs, acc)) ==
      String.reverse.go(View.body_rev(buffers(xs)), text(acc)) : String}:
  match xs:
    case Nil{}:
      {==}
    case Con{Tuple{+n, +t}, +rest}:
      +s = Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t)})
      +rev = View.body_rev(buffers(rest))
      %Equal.sym(String, String.reverse.go(String.reverse.go(s, rev), text(acc)), String.reverse.go(rev, s ++ text(acc)), Chunk.rev_go(s, rev, text(acc))) :
        {text(List.reverse.go(&2, +Sigma<U32, _ => Tree.Tree<U32>>, rest, Con{(n, t), acc})) == _ : String}
      reverse_text_go(rest, Con{(n, t), acc})

def reversed(xs: Pieces()) -> Pieces():
  List.reverse(&2, +Sigma<U32, _ => Tree.Tree<U32>>, xs)

def body_text(+xs: Pieces(), +limit: Nat, canon: ByteLaws.all_canonical(Buffer.rl(reversed(xs))),
    size: MNat.lt(Nat.add(ByteLaws.total(Buffer.rl(reversed(xs))), 3n), limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.to_string(Http.rb.body(buffers(xs))) == String.reverse(View.body_rev(buffers(xs))) : String}:
  %Equal.sym(List<&1, Bytes.Bytes>, List.reverse(&1, Bytes.Bytes, buffers(xs)), buffers(reversed(xs)), reverse_buffers(xs, Nil{})) :
    {Bytes.to_string(Bytes.concat(_)) == String.reverse(View.body_rev(buffers(xs))) : String}
  Equal.trans(String, Bytes.to_string(Bytes.concat(buffers(reversed(xs)))), text(reversed(xs)), String.reverse(View.body_rev(buffers(xs))),
    concat_text(reversed(xs), limit, canon, size, fits), reverse_text_go(xs, Nil{}))

def concat_repack_of(+xs: Pieces(), +limit: Nat, +size: Head.Bounded(Buffer.tsum(xs, 0), limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)), proof_text: {Bytes.to_string(Bytes.concat(buffers(xs))) == text(xs) : String},
    canon: {Local.canonical(Local.concat(Buffer.rl(xs))) == True{} : Bool}) ->
    {Bytes.concat(buffers(xs)) == Bytes.from_string(text(xs)) : Bytes.Bytes}:
  +n = Buffer.tsum(xs, 0)
  +t = go(xs, Packed.alloc(n), 0)
  +cl : Head.Canon(n, t) = (%local_tree(xs) : {Local.canonical(_) == True{} : Bool}; canon)
  +e : {text(xs) == Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}) : String} = (
    %Hub.to_string.same(n, t) : {text(xs) == _ : String}
    %linked_tree(xs) : {text(xs) == Bytes.to_string(_) : String}
    Equal.sym(String, Bytes.to_string(Bytes.concat(buffers(xs))), text(xs), proof_text))
  %Equal.sym(Bytes.Bytes, Bytes.concat(buffers(xs)), Head.Buf(n, t), linked_tree(xs)) : {_ == Bytes.from_string(text(xs)) : Bytes.Bytes}
  Equal.sym(Bytes.Bytes, Bytes.from_string(text(xs)), Head.Buf(n, t),
    Input.repack_from(n, t, text(xs), Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}), e, Reverse.reverse.tree(n, t, cl, limit, size, fits)))

def concat_repack_facts(+xs: Pieces(), +limit: Nat,
    +size: MNat.lt(Nat.add(ByteLaws.total(Buffer.rl(xs)), 3n), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    p: {Local.to_string(Local.concat(Buffer.rl(xs))) == ByteLaws.cat(Buffer.rl(xs)) : String} &
      {Local.canonical(Local.concat(Buffer.rl(xs))) == True{} : Bool}) ->
    {Bytes.concat(buffers(xs)) == Bytes.from_string(text(xs)) : Bytes.Bytes}:
  (txt, canon) = p
  +n = ByteLaws.total(Buffer.rl(xs))
  +small = MNat.lt_of_le_of_lt(n, Nat.add(n, 3n), limit, MNat.le_add_right(n, 3n), size)
  +ln = Buffer.tsum_nat(xs, 0, limit, fits, small)
  concat_repack_of(xs, limit,
    (%Equal.sym(Nat, U32.to_nat(Buffer.tsum(xs, 0)), n, ln) : MNat.lt(Nat.add(_, 3n), limit); size),
    fits, concat_text_of(xs, txt), canon)

def concat_repack(+xs: Pieces(), +limit: Nat, canon: ByteLaws.all_canonical(Buffer.rl(xs)),
    +size: MNat.lt(Nat.add(ByteLaws.total(Buffer.rl(xs)), 3n), limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.concat(buffers(xs)) == Bytes.from_string(text(xs)) : Bytes.Bytes}:
  concat_repack_facts(xs, limit, size, fits, Buffer.concat_tree(xs, limit, canon, size, fits))

def body_repack(+xs: Pieces(), +limit: Nat, canon: ByteLaws.all_canonical(Buffer.rl(reversed(xs))),
    size: MNat.lt(Nat.add(ByteLaws.total(Buffer.rl(reversed(xs))), 3n), limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Http.rb.body(buffers(xs)) == Bytes.from_string(String.reverse(View.body_rev(buffers(xs)))) : Bytes.Bytes}:
  %Equal.sym(List<&1, Bytes.Bytes>, List.reverse(&1, Bytes.Bytes, buffers(xs)), buffers(reversed(xs)), reverse_buffers(xs, Nil{})) :
    {Bytes.concat(_) == Bytes.from_string(String.reverse(View.body_rev(buffers(xs)))) : Bytes.Bytes}
  %reverse_text_go(xs, Nil{}) :
    {Bytes.concat(buffers(reversed(xs))) == Bytes.from_string(_) : Bytes.Bytes}
  concat_repack(reversed(xs), limit, canon, size, fits)
