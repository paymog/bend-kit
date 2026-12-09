import Base
import ./hpack-concat-layout.bend as Layout
import ./hpack-concat-reads.bend as Reads
import ../bytes/LAWS.bend as Laws
import ../bytes/PROOF.bend as ByteProof
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-proof.bend as Buffer
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def write.local(+xs: Layout.Pieces(), +dst: Tree.Tree<U32>, +at: U32) ->
    {Local.concat.go(Buffer.rl(xs), Tree.reify(U32, dst), at) == Tree.reify(U32, Layout.write(xs, dst, at)) : Array<U32>}:
  match xs:
    case Nil{}: {==}
    case Con{Tuple{+len, +src}, +tail}:
      %Equal.sym(Array<U32> & Array<U32>, Local.copy(len, Tree.reify(U32, src), Tree.reify(U32, dst), 0, at),
        (Tree.reify(U32, src), Tree.reify(U32, Packed.copy(len, src, dst, 0, at))), Packed.copy_bridge(len, src, dst, 0, at)) :
        {Local.concat.go(Buffer.rl(tail), Local.dst(_), U32.add(at, len)) ==
          Tree.reify(U32, Layout.write(tail, Packed.copy(len, src, dst, 0, at), U32.add(at, len))) : Array<U32>}
      write.local(tail, Packed.copy(len, src, dst, 0, at), U32.add(at, len))

def total.local(+xs: Layout.Pieces(), +at: U32) -> {Buffer.tsum(xs, at) == Layout.total(xs, at) : U32}:
  match xs:
    case Nil{}: {==}
    case Con{Tuple{+len, src}, tail}: total.local(tail, U32.add(at, len))

def local.result(+xs: Layout.Pieces(), +n: U32) -> Local.Bytes:
  Local.Bytes{n, Tree.reify(U32, Layout.write(xs, Packed.alloc(n), 0))}

def local.of(+xs: Layout.Pieces(), +n: U32,
    alloc: {Tree.reify(U32, Packed.alloc(n)) == Local.alloc(n) : Array<U32>},
    written: {Local.concat.go(Buffer.rl(xs), Tree.reify(U32, Packed.alloc(n)), 0) ==
      Tree.reify(U32, Layout.write(xs, Packed.alloc(n), 0)) : Array<U32>}) ->
    {Local.concat.of((Buffer.rl(xs), n)) == local.result(xs, n) : Local.Bytes}:
  %alloc : {Local.Bytes{n, Local.concat.go(Buffer.rl(xs), _, 0)} == local.result(xs, n) : Local.Bytes}
  %written : {Local.Bytes{n, Local.concat.go(Buffer.rl(xs), Tree.reify(U32, Packed.alloc(n)), 0)} == Local.Bytes{n, _} : Local.Bytes}
  {==}

def local(+xs: Layout.Pieces()) -> {Local.concat(Buffer.rl(xs)) == local.result(xs, Layout.total(xs, 0)) : Local.Bytes}:
  +n = Layout.total(xs, 0)
  %Equal.sym(List<&1, Local.Bytes> & U32, Local.concat.total(Buffer.rl(xs), 0), (Buffer.rl(xs), Buffer.tsum(xs, 0)), Buffer.concat_total(xs, 0)) :
    {Local.concat.of(_) == local.result(xs, n) : Local.Bytes}
  %Equal.sym(U32, Buffer.tsum(xs, 0), n, total.local(xs, 0)) : {Local.concat.of((Buffer.rl(xs), _)) == local.result(xs, n) : Local.Bytes}
  local.of(xs, n, Packed.fresh_bridge(Local.depth(Local.words(n))), write.local(xs, Packed.alloc(n), 0))

def text(xs: Layout.Pieces()) -> String:
  match xs:
    case Nil{}: SNil{}
    case Con{Tuple{len, tree}, tail}: Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, tree)}) ++ text(tail)

def text.same(+xs: Layout.Pieces()) -> {text(xs) == Laws.cat(Buffer.rl(xs)) : String}:
  match xs:
    case Nil{}: {==}
    case Con{Tuple{+len, +tree}, +tail}:
      %Hub.to_string.same(len, tree) : {Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, tree)}) ++ text(tail) == _ ++ Laws.cat(Buffer.rl(tail)) : String}
      %text.same(tail) : {Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, tree)}) ++ text(tail) == Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, tree)}) ++ _ : String}
      {==}

def result.text(+xs: Layout.Pieces(), +n: U32) ->
    {Bytes.to_string(Layout.result(xs, n)) == Local.to_string(local.result(xs, n)) : String}:
  Hub.to_string.same(n, Layout.write(xs, Packed.alloc(n), 0))

def model.apply(+xs: Layout.Pieces(),
    +out: {Local.concat(Buffer.rl(xs)) == local.result(xs, Layout.total(xs, 0)) : Local.Bytes},
    observed: {Bytes.to_string(Layout.result(xs, Layout.total(xs, 0))) == Local.to_string(local.result(xs, Layout.total(xs, 0))) : String},
    cat: {text(xs) == Laws.cat(Buffer.rl(xs)) : String},
    facts: {Local.to_string(Local.concat(Buffer.rl(xs))) == Laws.cat(Buffer.rl(xs)) : String} &
      {Local.canonical(Local.concat(Buffer.rl(xs))) == True{} : Bool}) ->
    {Bytes.to_string(Layout.result(xs, Layout.total(xs, 0))) == text(xs) : String} &
    {Local.canonical(local.result(xs, Layout.total(xs, 0))) == True{} : Bool}:
  (p, canonical) = facts
  ((%Equal.sym(String, text(xs), Laws.cat(Buffer.rl(xs)), cat) : {Bytes.to_string(Layout.result(xs, Layout.total(xs, 0))) == _ : String}
    %Equal.sym(String, Bytes.to_string(Layout.result(xs, Layout.total(xs, 0))), Local.to_string(local.result(xs, Layout.total(xs, 0))), observed) : {_ == Laws.cat(Buffer.rl(xs)) : String}
    %out : {Local.to_string(_) == Laws.cat(Buffer.rl(xs)) : String}
    p),
   (%out : {Local.canonical(_) == True{} : Bool}; canonical))

def model(+xs: Layout.Pieces(), +limit: Nat, valid: Laws.all_canonical(Buffer.rl(xs)),
    bound: MNat.lt(Nat.add(Laws.total(Buffer.rl(xs)), 3n), limit), width: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.to_string(Layout.result(xs, Layout.total(xs, 0))) == text(xs) : String} &
    {Local.canonical(local.result(xs, Layout.total(xs, 0))) == True{} : Bool}:
  model.apply(xs, local(xs), result.text(xs, Layout.total(xs, 0)), text.same(xs), Buffer.concat_tree(xs, limit, valid, bound, width))

def size.nat(+xs: Layout.Pieces(), +limit: Nat,
    +bound: MNat.lt(Nat.add(Laws.total(Buffer.rl(xs)), 3n), limit), width: MNat.le(limit, Lemmas.pow2(32n))) ->
    {U32.to_nat(Layout.total(xs, 0)) == Laws.total(Buffer.rl(xs)) : Nat}:
  +n = Laws.total(Buffer.rl(xs))
  %total.local(xs, 0) : {U32.to_nat(_) == n : Nat}
  Buffer.tsum_nat(xs, 0, limit, width, MNat.lt_of_le_of_lt(n, Nat.add(n, 3n), limit, MNat.le_add_right(n, 3n), bound))

def Wire(+xs: Layout.Pieces()) -> Type:
  +n = Layout.total(xs, 0)
  +t = Layout.write(xs, Packed.alloc(n), 0)
  {String.length(text(xs)) == U32.to_nat(n) : Nat} &
  ({Local.canonical(local.result(xs, n)) == True{} : Bool} & Packed.Reads(text(xs), t, 0))

def wire.result(+xs: Layout.Pieces(), +limit: Nat, width: MNat.le(limit, Lemmas.pow2(32n)),
    bound: MNat.lt(U32.to_nat(Layout.total(xs, 0)), limit),
    facts: {Bytes.to_string(Layout.result(xs, Layout.total(xs, 0))) == text(xs) : String} &
      {Local.canonical(local.result(xs, Layout.total(xs, 0))) == True{} : Bool},
    length: {String.length(Bytes.to_string(Layout.result(xs, Layout.total(xs, 0)))) == U32.to_nat(Layout.total(xs, 0)) : Nat}) -> Wire(xs):
  (+observed, canonical) = facts
  +n = Layout.total(xs, 0)
  +t = Layout.write(xs, Packed.alloc(n), 0)
  +count : {String.length(text(xs)) == U32.to_nat(n) : Nat} = (%observed : {String.length(_) == U32.to_nat(n) : Nat}; length)
  (count, (canonical, Reads.reads(text(xs), t, n, limit,
    Equal.sym(Nat, String.length(text(xs)), U32.to_nat(n), count), bound, width, observed)))

def wire(+xs: Layout.Pieces(), +limit: Nat, valid: Laws.all_canonical(Buffer.rl(xs)),
    +bound: MNat.lt(Nat.add(Laws.total(Buffer.rl(xs)), 3n), limit), +width: MNat.le(limit, Lemmas.pow2(32n))) -> Wire(xs):
  +n = Layout.total(xs, 0)
  +total = Laws.total(Buffer.rl(xs))
  +ok : MNat.lt(U32.to_nat(n), limit) = (
    %Equal.sym(Nat, U32.to_nat(n), total, size.nat(xs, limit, bound, width)) : MNat.lt(_, limit)
    MNat.lt_of_le_of_lt(total, Nat.add(total, 3n), limit, MNat.le_add_right(total, 3n), bound))
  wire.result(xs, limit, width, ok, model(xs, limit, valid, bound, width),
    Reads.length(n, Layout.write(xs, Packed.alloc(n), 0), Hub.to_string.tree(n, Layout.write(xs, Packed.alloc(n), 0))))
