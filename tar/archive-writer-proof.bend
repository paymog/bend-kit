import Base
import ./archive-entries-proof.bend as Entry
import ./encoder-frame-proof.bend as Frame
import ./encoder-step-proof.bend as Step
import ./encoder-success-proof.bend as Success
import ./frame-write-proof.bend as F
import ./tar.bend as Tar
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

type Buffer is Data:
  Buf{len: U32, tree: Tree.Tree<U32>}

def bytes(b: Buffer) -> Bytes.Bytes:
  match b:
    case Buf{+n, +t}: F.packed(n, t)

def optional(b: Maybe<&2, Buffer>) -> Maybe<&1, Bytes.Bytes>:
  match b:
    case None{}: None{}
    case Some{v}: Some{bytes(v)}

def written(long: Bool, +ol: U32, +ob: Tree.Tree<U32>, +nl: U32, +nb: Tree.Tree<U32>, +dl: U32, +db: Tree.Tree<U32>, +tag: U32, +mode: U32) -> Buffer:
  match long:
    case False{}: Buf{Frame.next(ol, dl), Frame.main_tree(ol, ob, nl, nb, tag, mode, dl, db)}
    case True{}:
      +rl = Tar.rec.len(nl)
      +p = Frame.next(ol, rl)
      +a = Frame.pax_tree(ol, ob, nl, nb)
      Buf{Frame.next(p, dl), Frame.main_tree(p, a, nl, nb, tag, mode, dl, db)}

def written_main(+o: U32, +a: Tree.Tree<U32>, +n: U32, +s: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>, +kind: U32, +mode: U32) ->
    {Buf{Frame.next(o, d), Frame.main_tree(o, a, n, s, kind, mode, d, b)} == written(False{}, o, a, n, s, d, b, kind, mode) : Buffer}:
  {==}

def written_pax(+o: U32, +a: Tree.Tree<U32>, +n: U32, +s: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>, +kind: U32, +mode: U32) ->
    {Buf{Frame.next(Frame.next(o, Tar.rec.len(n)), d), Frame.main_tree(Frame.next(o, Tar.rec.len(n)), Frame.pax_tree(o, a, n, s), n, s, kind, mode, d, b)} ==
      written(True{}, o, a, n, s, d, b, kind, mode) : Buffer}:
  {==}

def written_bridge(long: Bool, +ol: U32, +ob: Tree.Tree<U32>, +nl: U32, +nb: Tree.Tree<U32>, +dl: U32, +db: Tree.Tree<U32>, +tag: U32, +mode: U32) ->
    {Success.result(long, ol, dl, nl, ob, nb, db, tag, mode) == bytes(written(long, ol, ob, nl, nb, dl, db, tag, mode)) : Bytes.Bytes}:
  match long:
    case False{}: {==}
    case True{}: {==}

def selected(ok: Bool, +b: Buffer) -> Maybe<&2, Buffer>:
  match ok:
    case False{}: None{}
    case True{}: Some{b}

def selected_bridge(ok: Bool, +p: Buffer, -b: Bytes.Bytes, e: {b == bytes(p) : Bytes.Bytes}) ->
    {Step.yield_write(ok, b) == optional(selected(ok, p)) : Maybe<&1, Bytes.Bytes>}:
  match ok:
    case False{}: {==}
    case True{}: Equal.cong(Bytes.Bytes, Maybe<&1, Bytes.Bytes>, x => Some{x}, b, bytes(p), e)

def write(+ol: U32, +ob: Tree.Tree<U32>, e: Entry.Entry) -> Maybe<&2, Buffer>:
  match e:
    case Entry.File{+nl, +nb, +dl, +db}:
      selected(Step.good(ol, dl, nl, nb), written(U32.is_lt(100, nl), ol, ob, nl, nb, dl, db, 48, 420))
    case Entry.Dir{+nl, +nb}:
      selected(Step.good(ol, 0, nl, nb), written(U32.is_lt(100, nl), ol, ob, nl, nb, 0, Packed.alloc(0), 53, 493))

def fields(+ol: U32, +ob: Tree.Tree<U32>, +nl: U32, +nb: Tree.Tree<U32>, +dl: U32, +db: Tree.Tree<U32>, +tag: U32, +mode: U32) ->
    {Step.yield_write(Step.good(ol, dl, nl, nb), Success.wanted(ol, dl, nl, ob, nb, db, tag, mode)) ==
      optional(selected(Step.good(ol, dl, nl, nb), written(U32.is_lt(100, nl), ol, ob, nl, nb, dl, db, tag, mode))) : Maybe<&1, Bytes.Bytes>}:
  +long = U32.is_lt(100, nl)
  selected_bridge(Step.good(ol, dl, nl, nb), written(long, ol, ob, nl, nb, dl, db, tag, mode), Success.wanted(ol, dl, nl, ob, nb, db, tag, mode),
    written_bridge(long, ol, ob, nl, nb, dl, db, tag, mode))

def step_bridge(+ol: U32, +ob: Tree.Tree<U32>, e: Entry.Entry) -> {Step.step(ol, ob, e) == optional(write(ol, ob, e)) : Maybe<&1, Bytes.Bytes>}:
  match e:
    case Entry.File{+nl, +nb, +dl, +db}: fields(ol, ob, nl, nb, dl, db, 48, 420)
    case Entry.Dir{+nl, +nb}: fields(ol, ob, nl, nb, 0, Packed.alloc(0), 53, 493)

def end(+n: U32, +t: Tree.Tree<U32>) -> Buffer:
  +next = U32.add(n, 1024)
  Buf{next, Packed.grow(n, t, next)}

def run(es: List<&2, Entry.Entry>, b: Maybe<&2, Buffer>) -> Maybe<&2, Buffer>:
  match es b:
    case _ None{}: None{}
    case Nil{} Some{Buf{+n, +t}}: Some{end(n, t)}
    case Con{+h, +tail} Some{Buf{+n, +t}}: run(tail, write(n, t, h))

def run_bridge(es: List<&2, Entry.Entry>, b: Maybe<&2, Buffer>) ->
    {Tar.enc.go(Entry.entries(es), optional(b)) == optional(run(es, b)) : Maybe<&1, Bytes.Bytes>}:
  match es b:
    case Nil{} None{}: {==}
    case Con{_, _} None{}: {==}
    case Nil{} Some{Buf{+n, +t}}:
      Equal.cong(Bytes.Bytes, Maybe<&1, Bytes.Bytes>, x => Some{x}, Tar.zeros(F.packed(n, t), 1024), bytes(end(n, t)), F.terminator(n, t))
    case Con{+h, +tail} Some{Buf{+n, +t}}:
      r = Tar.enc(Entry.entry(h), F.packed(n, t))
      %Equal.sym(Maybe<&1, Bytes.Bytes>, r, Step.step(n, t, h), Step.bridge(n, t, h)) :
        {Tar.enc.go(Entry.entries(tail), _) == optional(run(tail, write(n, t, h))) : Maybe<&1, Bytes.Bytes>}
      %Equal.sym(Maybe<&1, Bytes.Bytes>, Step.step(n, t, h), optional(write(n, t, h)), step_bridge(n, t, h)) :
        {Tar.enc.go(Entry.entries(tail), _) == optional(run(tail, write(n, t, h))) : Maybe<&1, Bytes.Bytes>}
      run_bridge(tail, write(n, t, h))

def archive(+es: List<&2, Entry.Entry>) -> Maybe<&2, Buffer>:
  run(es, Some{Buf{0, Packed.alloc(0)}})

def encode_bridge(+es: List<&2, Entry.Entry>) -> {Tar.encode(Entry.entries(es)) == optional(archive(es)) : Maybe<&1, Bytes.Bytes>}:
  %Hub.alloc.model(0) : {Tar.enc.go(Entry.entries(es), Some{Bytes.Bytes{0, _}}) == optional(archive(es)) : Maybe<&1, Bytes.Bytes>}
  run_bridge(es, Some{Buf{0, Packed.alloc(0)}})
