import Base
import ./tar.bend as Tar
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

type Entry is Data:
  File{nl: U32, nt: Tree.Tree<U32>, dl: U32, dt: Tree.Tree<U32>}
  Dir{nl: U32, nt: Tree.Tree<U32>}

def bytes(+len: U32, +t: Tree.Tree<U32>) -> Bytes.Bytes:
  Bytes.Bytes{len, Tree.reify(U32, t)}

def entry(e: Entry) -> Tar.Entry:
  match e:
    case File{nl, nt, dl, dt}: Tar.File{bytes(nl, nt), bytes(dl, dt)}
    case Dir{nl, nt}: Tar.Dir{bytes(nl, nt)}

def entries(es: List<&2, Entry>) -> List<&1, Tar.Entry>:
  match es:
    case Nil{}: Nil{}
    case Con{h, t}: Con{entry(h), entries(t)}

def Snapshot(-es: List<&1, Tar.Entry>) -> Type:
  &xs: List<&2, Entry> -> {entries(xs) == es : List<&1, Tar.Entry>} & Unit

def SnapEntry(-e: Tar.Entry) -> Type:
  &x: Entry -> {entry(x) == e : Tar.Entry} & Unit

def file(+nl: U32, -nb: Array<U32>, s: Tree.Snapshot(U32, nb), +dl: U32, -db: Array<U32>, t: Tree.Snapshot(U32, db)) ->
    SnapEntry(Tar.File{Bytes.Bytes{nl, nb}, Bytes.Bytes{dl, db}}):
  match s t:
    case Tuple{+nt, Tuple{+en, _}} Tuple{+dt, Tuple{+ed, _}}:
      (File{nl, nt, dl, dt},
       (%en : {Tar.File{Bytes.Bytes{nl, Tree.reify(U32, nt)}, Bytes.Bytes{dl, Tree.reify(U32, dt)}} == Tar.File{Bytes.Bytes{nl, _}, Bytes.Bytes{dl, db}} : Tar.Entry};
        %ed : {Tar.File{Bytes.Bytes{nl, Tree.reify(U32, nt)}, Bytes.Bytes{dl, Tree.reify(U32, dt)}} == Tar.File{Bytes.Bytes{nl, Tree.reify(U32, nt)}, Bytes.Bytes{dl, _}} : Tar.Entry}; {==}), Unit{})

def dir(+nl: U32, -nb: Array<U32>, s: Tree.Snapshot(U32, nb)) -> SnapEntry(Tar.Dir{Bytes.Bytes{nl, nb}}):
  (+nt, +en, _) = s
  (Dir{nl, nt}, (%en : {Tar.Dir{Bytes.Bytes{nl, Tree.reify(U32, nt)}} == Tar.Dir{Bytes.Bytes{nl, _}} : Tar.Entry}; {==}), Unit{})

def snapshot_entry(e: Tar.Entry) -> SnapEntry(e):
  match e:
    case Tar.File{Bytes.Bytes{+nl, nb}, Bytes.Bytes{+dl, db}}: file(nl, nb, Tree.snapshot(U32, nb), dl, db, Tree.snapshot(U32, db))
    case Tar.Dir{Bytes.Bytes{+nl, nb}}: dir(nl, nb, Tree.snapshot(U32, nb))

def prepend(-e: Tar.Entry, -es: List<&1, Tar.Entry>, h: SnapEntry(e), t: Snapshot(es)) -> Snapshot(Con{e, es}):
  match h t:
    case Tuple{+x, Tuple{+ex, _}} Tuple{+xs, Tuple{+tail_eq, _}}:
      (Con{x, xs},
       (%ex : {Con{entry(x), entries(xs)} == Con{_, es} : List<&1, Tar.Entry>};
        %tail_eq : {Con{entry(x), entries(xs)} == Con{entry(x), _} : List<&1, Tar.Entry>}; {==}), Unit{})

def snapshot(es: List<&1, Tar.Entry>) -> Snapshot(es):
  match es:
    case Nil{}: (Nil{}, {==}, Unit{})
    case Con{h, t}: prepend(h, t, snapshot_entry(h), snapshot(t))
