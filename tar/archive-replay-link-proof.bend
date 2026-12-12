import Base
import ./archive-entries-proof.bend as Entry
import ./archive-frame-prefix-proof.bend as Prefix
import ./archive-grow-proof.bend as G
import ./archive-replay-steps-proof.bend as Step
import ./archive-run-replay-proof.bend as Run
import ./archive-writer-proof.bend as Writer
import ./cursor-source-proof.bend as C
import ./tar.bend as Tar
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def one_more(+a: Nat, +b: Nat, +f: Nat, +max: Nat, h: N.le(1n+a, b), tail: N.le(Nat.add(b, f), max)) -> N.le(Nat.add(a, 1n+f), max):
  %Equal.sym(Nat, Nat.add(a, 1n+f), 1n+Nat.add(a, f), N.add_succ(a, f)) : N.le(_, max)
  N.le_trans(Nat.add(1n+a, f), Nat.add(b, f), max, N.add_le_add_right(1n+a, b, f, h), tail)

def two_more(+a: Nat, +b: Nat, +c: Nat, +f: Nat, +max: Nat,
    one: N.le(1n+a, b), two: N.le(1n+b, c), tail: N.le(Nat.add(c, f), max)) -> N.le(Nat.add(a, 2n+f), max):
  one_more(a, b, 1n+f, max, one, one_more(b, c, f, max, two, tail))

def ExactStep(+a: Writer.Buffer, +b: Writer.Buffer, +fin: Writer.Buffer, +e: Entry.Entry, +acc: List<&2, Entry.Entry>, -pax: Tar.Pax) -> Data:
  +n = Run.len(fin)
  +t = Run.tree(fin)
  {Tar.step(C.cursor(n, t, Run.len(a), 0, n), pax, Entry.entries(acc)) ==
      (C.cursor(n, t, Run.len(b), 0, n), Tar.SHead{Step.blank(), Entry.entries(Con{e, acc})}) : Bytes.Cursor & Tar.St}

def single(+a: Writer.Buffer, +b: Writer.Buffer, +fin: Writer.Buffer, +e: Entry.Entry, +acc: List<&2, Entry.Entry>, +tail: List<&2, Entry.Entry>,
    +advance: N.le(1n+Run.blocks(a), Run.blocks(b)), ab: Prefix.Prefix(Run.content(a), Run.content(b)),
    next: Run.View(tail, Con{e, acc}, b, fin),
    prove: @+cf: {G.Canon(Run.len(fin), Run.tree(fin)) == True{} : Bool} -> @+room: Run.Room(fin, L.pow2(32n)) ->
      Prefix.Prefix(Run.content(b), Run.content(fin)) -> ExactStep(a, b, fin, e, acc, Step.blank())) -> Run.View(Con{e, tail}, acc, a, fin):
  (+c, +room, (+s, +link, _), (+f, bound, replay)) = next
  (c, room, Prefix.concat(Run.content(a), Run.content(b), Run.content(fin), ab, (s, link, Unit{})),
    (1n+f, one_more(Run.blocks(a), Run.blocks(b), f, Run.blocks(fin), advance, bound),
     Step.entry(f, Run.len(fin), Run.tree(fin), Run.len(a), Run.len(b), Step.blank(), e, acc, Run.result(Con{e, tail}, acc), prove(c, room, (s, link, Unit{})), replay)))

def ExactPax(+a: Writer.Buffer, +b: Writer.Buffer, +fin: Writer.Buffer, +nl: U32, +name: Tree.Tree<U32>, +acc: List<&2, Entry.Entry>) -> Data:
  +n = Run.len(fin)
  +t = Run.tree(fin)
  {Tar.step(C.cursor(n, t, Run.len(a), 0, n), Step.blank(), Entry.entries(acc)) ==
      (C.cursor(n, t, Run.len(b), 0, n), Tar.SHead{Step.path(nl, name), Entry.entries(acc)}) : Bytes.Cursor & Tar.St}

def pax(+a: Writer.Buffer, +b: Writer.Buffer, +p: Writer.Buffer, +fin: Writer.Buffer, +e: Entry.Entry, +acc: List<&2, Entry.Entry>, +tail: List<&2, Entry.Entry>,
    +nl: U32, +name: Tree.Tree<U32>,
    +advance1: N.le(1n+Run.blocks(a), Run.blocks(b)), +advance2: N.le(1n+Run.blocks(b), Run.blocks(p)),
    ab: Prefix.Prefix(Run.content(a), Run.content(b)), bp: Prefix.Prefix(Run.content(b), Run.content(p)),
    next: Run.View(tail, Con{e, acc}, p, fin),
    prove_ext: @+cf: {G.Canon(Run.len(fin), Run.tree(fin)) == True{} : Bool} -> @+room: Run.Room(fin, L.pow2(32n)) -> Prefix.Prefix(Run.content(b), Run.content(fin)) -> ExactPax(a, b, fin, nl, name, acc),
    prove_main: @+cf: {G.Canon(Run.len(fin), Run.tree(fin)) == True{} : Bool} -> @+room: Run.Room(fin, L.pow2(32n)) ->
      Prefix.Prefix(Run.content(p), Run.content(fin)) -> ExactStep(b, p, fin, e, acc, Step.path(nl, name))) -> Run.View(Con{e, tail}, acc, a, fin):
  match bp next:
    case Tuple{+t, Tuple{+intermediate, _}} Tuple{+c, Tuple{+room, Tuple{Tuple{+s, Tuple{+link, _}}, Tuple{+f, Tuple{bound, trace}}}}}:
      (c, room, Prefix.concat(Run.content(a), Run.content(b), Run.content(fin), ab,
        Prefix.concat(Run.content(b), Run.content(p), Run.content(fin), (t, intermediate, Unit{}), (s, link, Unit{}))),
        (2n+f, two_more(Run.blocks(a), Run.blocks(b), Run.blocks(p), f, Run.blocks(fin), advance1, advance2, bound),
         Step.pax_entry(f, Run.len(fin), Run.tree(fin), Run.len(a), Run.len(b), Run.len(p), nl, name, e, acc, Run.result(Con{e, tail}, acc),
           prove_ext(c, room, Prefix.concat(Run.content(b), Run.content(p), Run.content(fin), (t, intermediate, Unit{}), (s, link, Unit{}))),
           prove_main(c, room, (s, link, Unit{})), trace)))
