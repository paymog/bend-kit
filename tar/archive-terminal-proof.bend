import Base
import ./archive-bounds-proof.bend as Bounds
import ./archive-end-geometry-proof.bend as Geo
import ./archive-end-layout-proof.bend as End
import ./archive-end-replay-proof.bend as Read
import ./archive-entries-proof.bend as Entry
import ./archive-grow-proof.bend as Grow
import ./archive-run-replay-proof.bend as Run
import ./archive-terminal-positions-proof.bend as Pos
import ./archive-writer-proof.bend as Writer
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def placed(+o: U32, +a: Tree.Tree<U32>, +acc: List<&2, Entry.Entry>, +q: Nat, +k: Nat, +f: Nat, +lim: Nat, +max_blocks: Nat, +cap: U32,
    +scale: {512n == 1n+k : Nat}, +hf: {f == 128n : Nat}, +fb: {512n == Nat.mul(f, 4n) : Nat}, +full: {lim == L.pow2(32n) : Nat},
    +mult: {lim == Nat.mul(max_blocks, 512n) : Nat},
    +c: {Grow.Canon(o, a) == True{} : Bool}, +aligned: {U32.to_nat(o) == Nat.mul(q, 512n) : Nat},
    +reserve: N.le(Nat.add(U32.to_nat(o), 1024n), U32.to_nat(cap)),
    spans: {U32.to_nat(U32.add(o, 512)) == Nat.add(U32.to_nat(o), 512n) : Nat} &
      {U32.to_nat(U32.add(o, 1024)) == Nat.add(U32.to_nat(U32.add(o, 512)), 512n) : Nat}) -> Run.View(Nil{}, acc, Writer.Buf{o, a}, Writer.end(o, a)):
  (+head, +tail) = spans
  +p = U32.add(o, 512)
  +n = U32.add(o, 1024)
  +all = Bounds.exact(o, 1024, cap, reserve)
  +next = Pos.advance(o, p, q, 512n, aligned, head)
  +final = Geo.factor(q, 512n, U32.to_nat(n), U32.to_nat(o), 1024n, aligned, {==}, all)
  +room = Geo.room(n, 2n+q, 512n, lim, max_blocks, full, mult, final, {==})
  +ge : N.le(U32.to_nat(o), U32.to_nat(n)) =
    (%Equal.sym(Nat, U32.to_nat(n), Nat.add(U32.to_nat(o), 1024n), all) : N.le(U32.to_nat(o), _); N.le_add_right(U32.to_nat(o), 1024n))
  +hu : N.le(lim, L.pow2(32n)) = (%full : N.le(lim, _); N.le_refl(lim))
  +before : {U32.to_nat(o) == Nat.mul(q, 1n+k) : Nat} = (%scale : {U32.to_nat(o) == Nat.mul(q, _) : Nat}; aligned)
  +after : {U32.to_nat(n) == Nat.mul(2n+q, 1n+k) : Nat} = (%scale : {U32.to_nat(n) == Nat.mul(2n+q, _) : Nat}; final)
  Read.build(o, a, lim, f, acc, c, room, full, ge, head, tail,
    Pos.word_index(o, q, 512n, f, aligned, fb), Pos.word_index(p, 1n+q, 512n, f, next, fb),
    Pos.word_index(n, 2n+q, 512n, f, final, fb), hf, fb, Pos.count(o, n, q, k, scale, before, after),
    End.ending(o, a, lim, c, room, hu, ge))
def shipped(+o: U32, +a: Tree.Tree<U32>, +acc: List<&2, Entry.Entry>, +q: Nat, +k: Nat, +f: Nat, +lim: Nat, +max_blocks: Nat, +cap: U32,
    +scale: {512n == 1n+k : Nat}, +hf: {f == 128n : Nat}, +fb: {512n == Nat.mul(f, 4n) : Nat}, +full: {lim == L.pow2(32n) : Nat},
    +mult: {lim == Nat.mul(max_blocks, 512n) : Nat},
    +c: {Grow.Canon(o, a) == True{} : Bool}, +aligned: {U32.to_nat(o) == Nat.mul(q, 512n) : Nat},
    +reserve: N.le(Nat.add(U32.to_nat(o), 1024n), U32.to_nat(cap))) -> Run.View(Nil{}, acc, Writer.Buf{o, a}, Writer.end(o, a)):
  placed(o, a, acc, q, k, f, lim, max_blocks, cap, scale, hf, fb, full, mult, c, aligned, reserve, Geo.join_bounds(o, 512, 1024, cap, {==}, reserve))


def done(+b: Writer.Buffer, +fin: Writer.Buffer, +acc: List<&2, Entry.Entry>, +lim: Nat, +max_blocks: Nat, +cap: U32,
    +full: {lim == L.pow2(32n) : Nat}, +multiple: {lim == Nat.mul(max_blocks, 512n) : Nat},
    g: Run.Good(b, cap), end: {Writer.end(Run.len(b), Run.tree(b)) == fin : Writer.Buffer}) -> Run.View(Nil{}, acc, b, fin):
  match b g:
    case Writer.Buf{+o, +a} Tuple{+c, Tuple{+q, Tuple{+align, +reserve}}}:
      %end : Run.View(Nil{}, acc, Writer.Buf{o, a}, _)
      %Equal.sym(Writer.Buffer, Writer.end(Run.len(Writer.Buf{o, a}), Run.tree(Writer.Buf{o, a})), Writer.end(o, a), {==}) :
        Run.View(Nil{}, acc, Writer.Buf{o, a}, _)
      shipped(o, a, acc, q, 511n, 128n, lim, max_blocks, cap, {==}, {==}, {==}, full, multiple, c, align, reserve)
