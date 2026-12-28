# Pure storage model, digest ordering, and canonical encoding.
import Base
import bend-kit-bytes@0.4.1.0/bytes.bend as Bytes
import bend-kit-collections@0.3.0.0/omap.bend as OMap
import bend-kit-collections@0.3.0.0/order.bend as Order

# The content: a file, or a directory as a chain of named entries that ends in End.
type Tree<-B: Data> is Data:
  TFile{data: B}
  TEnd{}
  TItem{name: String, child: Tree<B>, rest: Tree<B>}

# One stored object. An OItem names its child and the rest of its directory by digest.
type Obj<-D: Data, -B: Data> is Data:
  OFile{data: B}
  OEnd{}
  OItem{name: String, child: D, rest: D}

# Objects by digest, as a list: the model the laws reason about. get answers the first
# entry whose digest eq accepts. Index below answers the same in O(log n) comparisons.
type Store<-D: Data, -B: Data> is Data:
  StNil{}
  StCon{key: D, obj: Obj<D, B>, rest: Store<D, B>}

def Store.new(-D: Data, -B: Data) -> Store<D, B>:
  StNil{}

# eq(d, first key), or False when s is empty.
def Store.head(~D: Data, ~B: Data, ~eq: D -> D -> Bool, s: Store<D, B>, +d: D) -> Bool:
  match s:
    case StNil{}:
      False{}
    case StCon{k, o, r}:
      eq(d, k)

# hit is Store.head(s, d), so the walk stops at the first match.
def Store.get.go(~D: Data, ~B: Data, ~eq: D -> D -> Bool, s: Store<D, B>, +d: D, hit: Bool) -> Maybe<&2, Obj<D, B>>:
  match s hit:
    case StNil{} _:
      None{}
    case StCon{k, o, r} True{}:
      Some{o}
    case StCon{k, o, +r} False{}:
      Store.get.go(~D, ~B, ~eq, r, d, Store.head(~D, ~B, ~eq, r, d))

def Store.get(~D: Data, ~B: Data, ~eq: D -> D -> Bool, +s: Store<D, B>, +d: D) -> Maybe<&2, Obj<D, B>>:
  Store.get.go(~D, ~B, ~eq, s, d, Store.head(~D, ~B, ~eq, s, d))

def Store.has(~D: Data, ~B: Data, ~eq: D -> D -> Bool, +s: Store<D, B>, +d: D) -> Bool:
  Maybe.is_some(&2, Obj<D, B>, Store.get(~D, ~B, ~eq, s, d))

def Store.put.if(-D: Data, -B: Data, found: Bool, s: Store<D, B>, d: D, o: Obj<D, B>) -> Store<D, B>:
  match found:
    case True{}:
      s
    case False{}:
      StCon{d, o, s}

# Adds o under d unless d is present. The first object under a digest stays.
def Store.put(~D: Data, ~B: Data, ~eq: D -> D -> Bool, +s: Store<D, B>, +d: D, o: Obj<D, B>) -> Store<D, B>:
  Store.put.if(D, B, Store.has(~D, ~B, ~eq, s, d), s, d, o)

# Puts each (digest, object) in order.
def Store.apply(~D: Data, ~B: Data, ~eq: D -> D -> Bool, xs: Store<D, B>, +s: Store<D, B>) -> Store<D, B>:
  match xs:
    case StNil{}:
      s
    case StCon{d, o, t}:
      Store.apply(~D, ~B, ~eq, t, Store.put(~D, ~B, ~eq, s, d, o))

def Store.size(-D: Data, -B: Data, s: Store<D, B>) -> U32:
  match s:
    case StNil{}:
      0
    case StCon{k, o, r}:
      (1 + Store.size(D, B, r) : U32)

# xs, then ys.
def Store.cat(-D: Data, -B: Data, xs: Store<D, B>, ys: Store<D, B>) -> Store<D, B>:
  match xs:
    case StNil{}:
      ys
    case StCon{k, o, r}:
      StCon{k, o, Store.cat(D, B, r, ys)}

# Some only when both halves loaded.
# xs in reverse, then ys.
def Store.onto(-D: Data, -B: Data, xs: Store<D, B>, ys: Store<D, B>) -> Store<D, B>:
  match xs:
    case StNil{}:
      ys
    case StCon{k, o, r}:
      Store.onto(D, B, r, StCon{k, o, ys})

def Tree.item(-B: Data, n: String, c: Maybe<&2, Tree<B>>, r: Maybe<&2, Tree<B>>) -> Maybe<&2, Tree<B>>:
  match c r:
    case Some{x} Some{y}:
      Some{TItem{n, x, y}}
    case Some{x} None{}:
      None{}
    case None{} r:
      None{}

# m is the object under the digest being loaded.
def load.go(~D: Data, ~B: Data, ~eq: D -> D -> Bool, fuel: Nat, +s: Store<D, B>, m: Maybe<&2, Obj<D, B>>) -> Maybe<&2, Tree<B>>:
  match fuel m:
    case 0n _:
      None{}
    case 1n+p None{}:
      None{}
    case 1n+p Some{OFile{b}}:
      Some{TFile{b}}
    case 1n+p Some{OEnd{}}:
      Some{TEnd{}}
    case 1n+(+p) Some{OItem{n, c, r}}:
      Tree.item(B, n, load.go(~D, ~B, ~eq, p, s, Store.get(~D, ~B, ~eq, s, c)), load.go(~D, ~B, ~eq, p, s, Store.get(~D, ~B, ~eq, s, r)))

# The tree under d, or None when an object is missing or the tree is deeper than fuel.
def load(~D: Data, ~B: Data, ~eq: D -> D -> Bool, fuel: Nat, +s: Store<D, B>, +d: D) -> Maybe<&2, Tree<B>>:
  load.go(~D, ~B, ~eq, fuel, s, Store.get(~D, ~B, ~eq, s, d))

def closure.item(-D: Data, -B: Data, d: D, o: Obj<D, B>, c: Maybe<&2, Store<D, B>>, r: Maybe<&2, Store<D, B>>) -> Maybe<&2, Store<D, B>>:
  match c r:
    case Some{xs} Some{ys}:
      Some{StCon{d, o, Store.cat(D, B, xs, ys)}}
    case Some{xs} None{}:
      None{}
    case None{} r:
      None{}

def closure.go(~D: Data, ~B: Data, ~eq: D -> D -> Bool, fuel: Nat, +s: Store<D, B>, +d: D, m: Maybe<&2, Obj<D, B>>) -> Maybe<&2, Store<D, B>>:
  match fuel m:
    case 0n _:
      None{}
    case 1n+p None{}:
      None{}
    case 1n+p Some{OFile{b}}:
      Some{StCon{d, OFile{b}, StNil{}}}
    case 1n+p Some{OEnd{}}:
      Some{StCon{d, OEnd{}, StNil{}}}
    case 1n+(+p) Some{OItem{n, +c, +r}}:
      closure.item(D, B, d, OItem{n, c, r},
        closure.go(~D, ~B, ~eq, p, s, c, Store.get(~D, ~B, ~eq, s, c)),
        closure.go(~D, ~B, ~eq, p, s, r, Store.get(~D, ~B, ~eq, s, r)))

# Every object that load(fuel, s, d) reads, parents first, or None when load fails.
def closure(~D: Data, ~B: Data, ~eq: D -> D -> Bool, fuel: Nat, +s: Store<D, B>, +d: D) -> Maybe<&2, Store<D, B>>:
  closure.go(~D, ~B, ~eq, fuel, s, d, Store.get(~D, ~B, ~eq, s, d))

# Store.has(t, first digest of xs), or False when xs is empty.
def need.head(~D: Data, ~B: Data, ~eq: D -> D -> Bool, +t: Store<D, B>, xs: Store<D, B>) -> Bool:
  match xs:
    case StNil{}:
      False{}
    case StCon{d, o, rest}:
      Store.has(~D, ~B, ~eq, t, d)

# found is need.head(t, xs), so only the taken branch recurses.
def need.go(~D: Data, ~B: Data, ~eq: D -> D -> Bool, xs: Store<D, B>, +t: Store<D, B>, found: Bool) -> Store<D, B>:
  match xs found:
    case StNil{} _:
      StNil{}
    case StCon{d, o, +rest} True{}:
      need.go(~D, ~B, ~eq, rest, t, need.head(~D, ~B, ~eq, t, rest))
    case StCon{+d, +o, +rest} False{}:
      +u = Store.put(~D, ~B, ~eq, t, d, o)
      StCon{d, o, need.go(~D, ~B, ~eq, rest, u, need.head(~D, ~B, ~eq, u, rest))}

# The entries of xs whose digest t lacks, each digest once. t grows as entries are taken.
def need(~D: Data, ~B: Data, ~eq: D -> D -> Bool, +xs: Store<D, B>, +t: Store<D, B>) -> Store<D, B>:
  need.go(~D, ~B, ~eq, xs, t, need.head(~D, ~B, ~eq, t, xs))

def plan.of(~D: Data, ~B: Data, ~eq: D -> D -> Bool, +dst: Store<D, B>, m: Maybe<&2, Store<D, B>>) -> Maybe<&2, Store<D, B>>:
  match m:
    case None{}:
      None{}
    case Some{xs}:
      Some{need(~D, ~B, ~eq, xs, dst)}

# The objects dst needs to load root as src does, or None when src cannot load root.
def plan(~D: Data, ~B: Data, ~eq: D -> D -> Bool, fuel: Nat, +src: Store<D, B>, +dst: Store<D, B>, +root: D) -> Maybe<&2, Store<D, B>>:
  plan.of(~D, ~B, ~eq, dst, closure(~D, ~B, ~eq, fuel, src, root))

def live.cat(-D: Data, -B: Data, a: Maybe<&2, Store<D, B>>, b: Maybe<&2, Store<D, B>>) -> Maybe<&2, Store<D, B>>:
  match a b:
    case Some{xs} Some{ys}:
      Some{Store.cat(D, B, xs, ys)}
    case Some{xs} None{}:
      None{}
    case None{} b:
      None{}

# The closures of every root, or None when one root does not load.
def live(~D: Data, ~B: Data, ~eq: D -> D -> Bool, +fuel: Nat, +s: Store<D, B>, roots: List<&2, D>) -> Maybe<&2, Store<D, B>>:
  match roots:
    case Nil{}:
      Some{StNil{}}
    case Con{r, t}:
      live.cat(D, B, closure(~D, ~B, ~eq, fuel, s, r), live(~D, ~B, ~eq, fuel, s, t))

# eq(d, k) for some entry (k, o) of ls.
def mem(~D: Data, ~B: Data, ~eq: D -> D -> Bool, ls: Store<D, B>, +d: D) -> Bool:
  match ls:
    case StNil{}:
      False{}
    case StCon{k, o, t}:
      Bool.or(eq(d, k), mem(~D, ~B, ~eq, t, d))

def keep.if(-D: Data, -B: Data, live: Bool, k: D, o: Obj<D, B>, r: Store<D, B>) -> Store<D, B>:
  match live:
    case True{}:
      StCon{k, o, r}
    case False{}:
      r

# The entries of s whose digest is in ls.
def keep(~D: Data, ~B: Data, ~eq: D -> D -> Bool, s: Store<D, B>, +ls: Store<D, B>) -> Store<D, B>:
  match s:
    case StNil{}:
      StNil{}
    case StCon{+k, o, r}:
      keep.if(D, B, mem(~D, ~B, ~eq, ls, k), k, o, keep(~D, ~B, ~eq, r, ls))

def gc.of(~D: Data, ~B: Data, ~eq: D -> D -> Bool, s: Store<D, B>, m: Maybe<&2, Store<D, B>>) -> Maybe<&2, Store<D, B>>:
  match m:
    case None{}:
      None{}
    case Some{ls}:
      Some{keep(~D, ~B, ~eq, s, ls)}

# s without the objects that no retained root reaches, or None when a root does not load.
def gc(~D: Data, ~B: Data, ~eq: D -> D -> Bool, fuel: Nat, +s: Store<D, B>, +roots: List<&2, D>) -> Maybe<&2, Store<D, B>>:
  gc.of(~D, ~B, ~eq, s, live(~D, ~B, ~eq, fuel, s, roots))

def admit.if(-D: Data, -B: Data, ok: Bool, s: Store<D, B>, keep: Store<D, B>) -> Maybe<&2, Store<D, B>>:
  match ok:
    case True{}:
      Some{s}
    case False{}:
      None{}

# Ingress: computed is the digest of o's encoding. None when it is not the claimed digest.
def admit(~D: Data, ~B: Data, ~eq: D -> D -> Bool, +s: Store<D, B>, +claimed: D, +computed: D, o: Obj<D, B>) -> Maybe<&2, Store<D, B>>:
  admit.if(D, B, eq(claimed, computed), Store.put(~D, ~B, ~eq, s, claimed, o), s)

# The Merkle digest of t under the object hash H.
def hash(~D: Data, ~B: Data, ~H: Obj<D, B> -> D, t: Tree<B>) -> D:
  match t:
    case TFile{b}:
      H(OFile{b})
    case TEnd{}:
      H(OEnd{})
    case TItem{n, c, r}:
      H(OItem{n, hash(~D, ~B, ~H, c), hash(~D, ~B, ~H, r)})

# The objects of t with their digests, children before parents; hash(t) is the last digest.
def objects(~D: Data, ~B: Data, ~H: Obj<D, B> -> D, t: Tree<B>) -> Store<D, B>:
  match t:
    case TFile{+b}:
      StCon{H(OFile{b}), OFile{b}, StNil{}}
    case TEnd{}:
      StCon{H(OEnd{}), OEnd{}, StNil{}}
    case TItem{+n, +c, +r}:
      +o = {OItem{n, hash(~D, ~B, ~H, c), hash(~D, ~B, ~H, r)} : Obj<D, B>}
      Store.cat(D, B, objects(~D, ~B, ~H, c),
        Store.cat(D, B, objects(~D, ~B, ~H, r), StCon{H(o), o, StNil{}}))

# True when load with this fuel reaches every node of t.
def fits(-B: Data, fuel: Nat, t: Tree<B>) -> Bool:
  match fuel t:
    case 0n _:
      False{}
    case 1n+p TFile{b}:
      True{}
    case 1n+p TEnd{}:
      True{}
    case 1n+(+p) TItem{n, c, r}:
      Bool.and(fits(B, p, c), fits(B, p, r))

# True when every entry (k, o) has eq(k, H(o)).
def valid(~D: Data, ~B: Data, ~H: Obj<D, B> -> D, ~eq: D -> D -> Bool, s: Store<D, B>) -> Bool:
  match s:
    case StNil{}:
      True{}
    case StCon{k, +o, r}:
      Bool.and(eq(k, H(o)), valid(~D, ~B, ~H, ~eq, r))

# ---- Index: objects by digest in an ordered map under cmp. Index.of(xs) answers every
# get, load, plan, and live as Store.apply(xs, Store.new) does under eq (the index_ laws).

def Index(-D: Data, -B: Data) -> Data:
  OMap.OMap<D, Obj<D, B>>

def Index.new(-D: Data, -B: Data) -> Index(D, B):
  OMap.OTip{}

def Index.size(-D: Data, -B: Data, m: Index(D, B)) -> U32:
  OMap.OMap.size(D, Obj<D, B>, m)

def Index.get(~D: Data, ~B: Data, ~cmp: D -> D -> Cmp, m: Index(D, B), +d: D) -> Maybe<&2, Obj<D, B>>:
  OMap.OMap.get(~D, ~Obj<D, B>, ~cmp, m, d)

def Index.has(~D: Data, ~B: Data, ~cmp: D -> D -> Cmp, m: Index(D, B), +d: D) -> Bool:
  Maybe.is_some(&2, Obj<D, B>, Index.get(~D, ~B, ~cmp, m, d))

def Index.put.if(~D: Data, ~B: Data, ~cmp: D -> D -> Cmp, found: Bool, m: Index(D, B), +d: D, o: Obj<D, B>) -> Index(D, B):
  match found:
    case True{}:
      m
    case False{}:
      OMap.OMap.put(~D, ~Obj<D, B>, ~cmp, m, d, o)

# Adds o under d unless d is present, as Store.put does.
def Index.put(~D: Data, ~B: Data, ~cmp: D -> D -> Cmp, +m: Index(D, B), +d: D, o: Obj<D, B>) -> Index(D, B):
  Index.put.if(~D, ~B, ~cmp, Index.has(~D, ~B, ~cmp, m, d), m, d, o)

# Puts each (digest, object) in order.
def Index.apply(~D: Data, ~B: Data, ~cmp: D -> D -> Cmp, xs: Store<D, B>, +m: Index(D, B)) -> Index(D, B):
  match xs:
    case StNil{}:
      m
    case StCon{d, o, t}:
      Index.apply(~D, ~B, ~cmp, t, Index.put(~D, ~B, ~cmp, m, d, o))

def Index.of(~D: Data, ~B: Data, ~cmp: D -> D -> Cmp, xs: Store<D, B>) -> Index(D, B):
  Index.apply(~D, ~B, ~cmp, xs, Index.new(D, B))

def Index.load.go(~D: Data, ~B: Data, ~cmp: D -> D -> Cmp, fuel: Nat, +s: Index(D, B), m: Maybe<&2, Obj<D, B>>) -> Maybe<&2, Tree<B>>:
  match fuel m:
    case 0n _:
      None{}
    case 1n+p None{}:
      None{}
    case 1n+p Some{OFile{b}}:
      Some{TFile{b}}
    case 1n+p Some{OEnd{}}:
      Some{TEnd{}}
    case 1n+(+p) Some{OItem{n, c, r}}:
      Tree.item(B, n, Index.load.go(~D, ~B, ~cmp, p, s, Index.get(~D, ~B, ~cmp, s, c)), Index.load.go(~D, ~B, ~cmp, p, s, Index.get(~D, ~B, ~cmp, s, r)))

def Index.load(~D: Data, ~B: Data, ~cmp: D -> D -> Cmp, fuel: Nat, +s: Index(D, B), +d: D) -> Maybe<&2, Tree<B>>:
  Index.load.go(~D, ~B, ~cmp, fuel, s, Index.get(~D, ~B, ~cmp, s, d))

def Index.closure.go(~D: Data, ~B: Data, ~cmp: D -> D -> Cmp, fuel: Nat, +s: Index(D, B), +d: D, m: Maybe<&2, Obj<D, B>>) -> Maybe<&2, Store<D, B>>:
  match fuel m:
    case 0n _:
      None{}
    case 1n+p None{}:
      None{}
    case 1n+p Some{OFile{b}}:
      Some{StCon{d, OFile{b}, StNil{}}}
    case 1n+p Some{OEnd{}}:
      Some{StCon{d, OEnd{}, StNil{}}}
    case 1n+(+p) Some{OItem{n, +c, +r}}:
      closure.item(D, B, d, OItem{n, c, r},
        Index.closure.go(~D, ~B, ~cmp, p, s, c, Index.get(~D, ~B, ~cmp, s, c)),
        Index.closure.go(~D, ~B, ~cmp, p, s, r, Index.get(~D, ~B, ~cmp, s, r)))

def Index.closure(~D: Data, ~B: Data, ~cmp: D -> D -> Cmp, fuel: Nat, +s: Index(D, B), +d: D) -> Maybe<&2, Store<D, B>>:
  Index.closure.go(~D, ~B, ~cmp, fuel, s, d, Index.get(~D, ~B, ~cmp, s, d))

def Index.need.head(~D: Data, ~B: Data, ~cmp: D -> D -> Cmp, +t: Index(D, B), xs: Store<D, B>) -> Bool:
  match xs:
    case StNil{}:
      False{}
    case StCon{d, o, rest}:
      Index.has(~D, ~B, ~cmp, t, d)

def Index.need.go(~D: Data, ~B: Data, ~cmp: D -> D -> Cmp, xs: Store<D, B>, +t: Index(D, B), found: Bool) -> Store<D, B>:
  match xs found:
    case StNil{} _:
      StNil{}
    case StCon{d, o, +rest} True{}:
      Index.need.go(~D, ~B, ~cmp, rest, t, Index.need.head(~D, ~B, ~cmp, t, rest))
    case StCon{+d, +o, +rest} False{}:
      +u = Index.put(~D, ~B, ~cmp, t, d, o)
      StCon{d, o, Index.need.go(~D, ~B, ~cmp, rest, u, Index.need.head(~D, ~B, ~cmp, u, rest))}

def Index.need(~D: Data, ~B: Data, ~cmp: D -> D -> Cmp, +xs: Store<D, B>, +t: Index(D, B)) -> Store<D, B>:
  Index.need.go(~D, ~B, ~cmp, xs, t, Index.need.head(~D, ~B, ~cmp, t, xs))

def Index.plan.of(~D: Data, ~B: Data, ~cmp: D -> D -> Cmp, +dst: Index(D, B), m: Maybe<&2, Store<D, B>>) -> Maybe<&2, Store<D, B>>:
  match m:
    case None{}:
      None{}
    case Some{xs}:
      Some{Index.need(~D, ~B, ~cmp, xs, dst)}

def Index.plan(~D: Data, ~B: Data, ~cmp: D -> D -> Cmp, fuel: Nat, +src: Index(D, B), +dst: Index(D, B), +root: D) -> Maybe<&2, Store<D, B>>:
  Index.plan.of(~D, ~B, ~cmp, dst, Index.closure(~D, ~B, ~cmp, fuel, src, root))

def Index.live(~D: Data, ~B: Data, ~cmp: D -> D -> Cmp, +fuel: Nat, +s: Index(D, B), roots: List<&2, D>) -> Maybe<&2, Store<D, B>>:
  match roots:
    case Nil{}:
      Some{StNil{}}
    case Con{r, t}:
      live.cat(D, B, Index.closure(~D, ~B, ~cmp, fuel, s, r), Index.live(~D, ~B, ~cmp, fuel, s, t))

def Index.admit.if(-D: Data, -B: Data, ok: Bool, s: Index(D, B)) -> Maybe<&2, Index(D, B)>:
  match ok:
    case True{}:
      Some{s}
    case False{}:
      None{}

# admit on an index: None when claimed is not computed.
def Index.admit(~D: Data, ~B: Data, ~cmp: D -> D -> Cmp, +s: Index(D, B), +claimed: D, +computed: D, o: Obj<D, B>) -> Maybe<&2, Index(D, B)>:
  Index.admit.if(D, B, Cmp.is_eq(cmp(claimed, computed)), Index.put(~D, ~B, ~cmp, s, claimed, o))

# ---- SHA-256 content addressing on disk

# Words in order. Fifteen share a node: with the rest, they fill a 16-slot block.
type Words is Data:
  WsNil{}
  WsOne{word: U32, rest: Words}
  WsMany{w0: U32, w1: U32, w2: U32, w3: U32, w4: U32, w5: U32, w6: U32, w7: U32, w8: U32, w9: U32, w10: U32, w11: U32, w12: U32, w13: U32, w14: U32, rest: Words}

# File octets and the SHA-256 of their canonical file encoding.
type Blob is Data:
  Blob{len: U32, words: Words, digest: Digest}

# r is the array beside the word read at i - 1.
def Blob.read(n: Nat, r: Array<U32> & U32, +i: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      List.reverse(&2, U32, acc)
    case 1n+p:
      (a, w) = r
      Blob.read(p, Array.get(U32, a, i), (i + 1 : U32), Con{w, acc})

# The words before index i, last first; r is the array beside the word at i - 1.
def Words.ones(n: Nat, r: Array<U32> & U32, +i: U32, acc: Words) -> (Array<U32> & U32) & Words:
  match n:
    case 0n:
      (r, acc)
    case 1n+p:
      (a, w) = r
      Words.ones(p, Array.get(U32, a, (i - 2 : U32)), (i - 1 : U32), WsOne{w, acc})

# k words before index i into one group; each word read moves the others up one place.
def Words.many(k: Nat, r: Array<U32> & U32, +i: U32, w0: U32, w1: U32, w2: U32, w3: U32, w4: U32, w5: U32, w6: U32, w7: U32, w8: U32, w9: U32, w10: U32, w11: U32, w12: U32, w13: U32, w14: U32, acc: Words) -> (Array<U32> & U32) & Words:
  match k:
    case 0n:
      (r, WsMany{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, acc})
    case 1n+p:
      (x, w) = r
      Words.many(p, Array.get(U32, x, (i - 2 : U32)), (i - 1 : U32), w, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, acc)

# The n groups of 15 words before index i; r is the array beside the word at i - 1.
def Words.groups(n: Nat, +i: U32, s: (Array<U32> & U32) & Words) -> Words:
  match n:
    case 0n:
      (r, acc) = s
      acc
    case 1n+p:
      (r, acc) = s
      Words.groups(p, (i - 15 : U32), Words.many(15n, r, i, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, acc))

def Blob.pack(d: Digest, b: Bytes.Bytes) -> Blob:
  Bytes.Bytes{+len, buf} = b
  +n = ((len + 3) / 4 : U32)
  +q = (n / 15 : U32)
  +full = (q * 15 : U32)
  Blob{len, Words.groups(U32.to_nat(q), full, Words.ones(U32.to_nat((n - full : U32)), Array.get(U32, buf, (n - 1 : U32)), n, WsNil{})), d}

def Blob.write(ws: List<&2, U32>, a: Array<U32>, +i: U32) -> Array<U32>:
  match ws:
    case Nil{}:
      a
    case Con{w, t}:
      Blob.write(t, Array.set(U32, a, i, w), (i + 1 : U32))

def Words.write(ws: Words, a: Array<U32>, +i: U32) -> Array<U32>:
  match ws:
    case WsNil{}:
      a
    case WsOne{w, t}:
      Words.write(t, Array.set(U32, a, i, w), (i + 1 : U32))
    case WsMany{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, t}:
      a1 = Array.set(U32, a, (i + 0 : U32), w0)
      a2 = Array.set(U32, a1, (i + 1 : U32), w1)
      a3 = Array.set(U32, a2, (i + 2 : U32), w2)
      a4 = Array.set(U32, a3, (i + 3 : U32), w3)
      a5 = Array.set(U32, a4, (i + 4 : U32), w4)
      a6 = Array.set(U32, a5, (i + 5 : U32), w5)
      a7 = Array.set(U32, a6, (i + 6 : U32), w6)
      a8 = Array.set(U32, a7, (i + 7 : U32), w7)
      a9 = Array.set(U32, a8, (i + 8 : U32), w8)
      a10 = Array.set(U32, a9, (i + 9 : U32), w9)
      a11 = Array.set(U32, a10, (i + 10 : U32), w10)
      a12 = Array.set(U32, a11, (i + 11 : U32), w11)
      a13 = Array.set(U32, a12, (i + 12 : U32), w12)
      a14 = Array.set(U32, a13, (i + 13 : U32), w13)
      a15 = Array.set(U32, a14, (i + 14 : U32), w14)
      Words.write(t, a15, (i + 15 : U32))

def Blob.bytes(x: Blob) -> Bytes.Bytes:
  Blob{+len, ws, d} = x
  Bytes.Bytes{len, Words.write(ws, Bytes.alloc(len), 0)}

# A zero last carry may lie past the array, where a write would wrap to word 0.
def Blob.write.last(zero: Bool, a: Array<U32>, +j: U32, +carry: U32) -> Array<U32>:
  match zero:
    case True{}:
      a
    case False{}:
      Array.set(U32, a, j, carry)

# Writes ws from octet 4 * j + lo / 8 on; carry holds the octets of word j below lo.
def Words.write.shift(ws: Words, a: Array<U32>, +j: U32, +lo: Nat, +hi: Nat, +carry: U32) -> Array<U32>:
  match ws:
    case WsNil{}:
      Blob.write.last(U32.is_eq(carry, 0), a, j, carry)
    case WsOne{+w, t}:
      Words.write.shift(t, Array.set(U32, a, j, (carry .|. U32.shln(w, lo) : U32)), (j + 1 : U32), lo, hi, U32.shrn(w, hi))
    case WsMany{+w0, +w1, +w2, +w3, +w4, +w5, +w6, +w7, +w8, +w9, +w10, +w11, +w12, +w13, +w14, t}:
      a1 = Array.set(U32, a, (j + 0 : U32), (carry .|. U32.shln(w0, lo) : U32))
      a2 = Array.set(U32, a1, (j + 1 : U32), (U32.shrn(w0, hi) .|. U32.shln(w1, lo) : U32))
      a3 = Array.set(U32, a2, (j + 2 : U32), (U32.shrn(w1, hi) .|. U32.shln(w2, lo) : U32))
      a4 = Array.set(U32, a3, (j + 3 : U32), (U32.shrn(w2, hi) .|. U32.shln(w3, lo) : U32))
      a5 = Array.set(U32, a4, (j + 4 : U32), (U32.shrn(w3, hi) .|. U32.shln(w4, lo) : U32))
      a6 = Array.set(U32, a5, (j + 5 : U32), (U32.shrn(w4, hi) .|. U32.shln(w5, lo) : U32))
      a7 = Array.set(U32, a6, (j + 6 : U32), (U32.shrn(w5, hi) .|. U32.shln(w6, lo) : U32))
      a8 = Array.set(U32, a7, (j + 7 : U32), (U32.shrn(w6, hi) .|. U32.shln(w7, lo) : U32))
      a9 = Array.set(U32, a8, (j + 8 : U32), (U32.shrn(w7, hi) .|. U32.shln(w8, lo) : U32))
      a10 = Array.set(U32, a9, (j + 9 : U32), (U32.shrn(w8, hi) .|. U32.shln(w9, lo) : U32))
      a11 = Array.set(U32, a10, (j + 10 : U32), (U32.shrn(w9, hi) .|. U32.shln(w10, lo) : U32))
      a12 = Array.set(U32, a11, (j + 11 : U32), (U32.shrn(w10, hi) .|. U32.shln(w11, lo) : U32))
      a13 = Array.set(U32, a12, (j + 12 : U32), (U32.shrn(w11, hi) .|. U32.shln(w12, lo) : U32))
      a14 = Array.set(U32, a13, (j + 13 : U32), (U32.shrn(w12, hi) .|. U32.shln(w13, lo) : U32))
      a15 = Array.set(U32, a14, (j + 14 : U32), (U32.shrn(w13, hi) .|. U32.shln(w14, lo) : U32))
      Words.write.shift(t, a15, (j + 15 : U32), lo, hi, U32.shrn(w14, hi))


# Loads and collections give up past this many levels. Each directory entry is one level.
def limit() -> Nat:
  U32.to_nat(1048576)

def char.ok(+c: U32) -> Bool:
  Bool.and(U32.is_lt(c, 256), Bool.and(U32.is_ne(c, 0), Bool.and(U32.is_ne(c, 10), U32.is_ne(c, 47))))

def chars.ok(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+c}, t}:
      Bool.and(char.ok(c), chars.ok(t))

# A directory entry name: one to 255 octets, not "." or "..", with no NUL, newline, or "/".
def name.ok(+n: String) -> Bool:
  +k = String.length(n)
  Bool.and(Nat.is_lt(0n, k), Bool.and(Nat.is_le(k, 255n), Bool.and(Bool.not(String.eq(n, ".")),
    Bool.and(Bool.not(String.eq(n, "..")), chars.ok(n)))))

# A SHA-256 digest: its 32 octets packed four to a U32, low octet first, as Bytes packs them.
type Digest is Data:
  Digest{words: List<&2, U32>}

# c is the order of the words before a and b; the first difference decides.
def Digest.order.go(a: List<&2, U32>, b: List<&2, U32>, c: Cmp) -> Cmp:
  match a b c:
    case _ _ LT{}:
      LT{}
    case _ _ GT{}:
      GT{}
    case Nil{} Nil{} EQ{}:
      EQ{}
    case Nil{} Con{y, t} EQ{}:
      LT{}
    case Con{x, s} Nil{} EQ{}:
      GT{}
    case Con{+x, s} Con{+y, t} EQ{}:
      Digest.order.go(s, t, U32.cmp(x, y))

def Digest.order(a: List<&2, U32>, b: List<&2, U32>) -> Cmp:
  Digest.order.go(a, b, EQ{})

# A total order on digests (the digest_cmp_ laws). It is not hex order.
def Digest.cmp(a: Digest, b: Digest) -> Cmp:
  match a b:
    case Digest{x} Digest{y}:
      Digest.order(x, y)

def Digest.hex(d: Digest) -> String:
  match d:
    case Digest{ws}:
      Bytes.to_hex(Bytes.Bytes{32, Blob.write(ws, Bytes.alloc(32), 0)})

# The value of a lowercase hex digit, or 16.
def nibble(+c: U32) -> U32:
  Bool.pick(U32, U32.is_lt((c - 48 : U32), 10), (c - 48 : U32), Bool.pick(U32, U32.is_lt((c - 97 : U32), 6), (c - 87 : U32), 16))

def Digest.when(ok: Bool, ws: List<&2, U32>) -> Maybe<&2, Digest>:
  match ok:
    case True{}:
      Some{Digest{List.reverse(&2, U32, ws)}}
    case False{}:
      None{}

# Eight digits per word; bit 4 of bad is set once a digit is not lowercase hex.
def Digest.read.go(n: Nat, s: String, +bad: U32, ws: List<&2, U32>) -> Maybe<&2, Digest>:
  match n s:
    case 0n SNil{}:
      Digest.when(U32.is_lt(bad, 16), ws)
    case 1n+p SCon{Chr{+c0}, SCon{Chr{+c1}, SCon{Chr{+c2}, SCon{Chr{+c3}, SCon{Chr{+c4}, SCon{Chr{+c5}, SCon{Chr{+c6}, SCon{Chr{+c7}, t}}}}}}}}:
      +a = nibble(c0)
      +b = nibble(c1)
      +c = nibble(c2)
      +d = nibble(c3)
      +e = nibble(c4)
      +f = nibble(c5)
      +g = nibble(c6)
      +h = nibble(c7)
      Digest.read.go(p, t, (bad .|. a .|. b .|. c .|. d .|. e .|. f .|. g .|. h : U32),
        Con{((a << 4n) .|. b .|. (c << 12n) .|. (d << 8n) .|. (e << 20n) .|. (f << 16n) .|. (g << 28n) .|. (h << 24n) : U32), ws})
    case _ _:
      None{}

# The digest that 64 lowercase hex characters name, or None.
def Digest.read(s: String) -> Maybe<&2, Digest>:
  Digest.read.go(8n, s, 0, Nil{})

def encode.file.at(+len: U32, ws: Words, +hl: U32, r: Array<U32> & U32) -> Bytes.Bytes:
  (a, c) = r
  +lo = ((hl .&. 3 : U32) * 8 : U32)
  Bytes.Bytes{(hl + len : U32), Words.write.shift(ws, a, (hl >> 2n : U32), U32.to_nat(lo), U32.to_nat((32 - lo : U32)), c)}

def encode.file.pick(aligned: Bool, +len: U32, ws: Words, +hl: U32, a: Array<U32>) -> Bytes.Bytes:
  match aligned:
    case True{}:
      Bytes.Bytes{(hl + len : U32), Words.write(ws, a, (hl >> 2n : U32))}
    case False{}:
      encode.file.at(len, ws, hl, Array.get(U32, a, (hl >> 2n : U32)))

# The header h, then the words of a Blob of len octets, written once without a byte loop.
def encode.file(+len: U32, ws: Words, h: Bytes.Bytes) -> Bytes.Bytes:
  Bytes.Bytes{+hl, hb} = h
  encode.file.pick(U32.is_eq((hl .&. 3 : U32), 0), len, ws, hl, Bytes.grow(hl, hb, (hl + len : U32)))

# The four lowercase hex digits of the low two octets of x, as a word.
def hex.quad(+x: U32) -> U32:
  +v = (((x >> 4n) .&. 15) .|. ((x .&. 15) << 8n) .|. (((x >> 12n) .&. 15) << 16n) .|. (((x >> 8n) .&. 15) << 24n) : U32)
  (v + 808464432 + ((((v + 101058054) >> 4n) .&. 16843009) * 39) : U32)

# Writes the hex of n words from octet 4 * j + lo / 8 on; carry holds the octets of word j below lo.
def Digest.write(n: Nat, ws: List<&2, U32>, a: Array<U32>, +j: U32, +lo: Nat, +hi: Nat, +carry: U32) -> Array<U32> & U32:
  match n ws:
    case 0n _:
      (a, carry)
    case 1n+p Nil{}:
      Digest.write(p, Nil{}, Array.set(U32, Array.set(U32, a, j, (carry .|. U32.shln(808464432, lo) : U32)), (j + 1 : U32),
        (U32.shrn(808464432, hi) .|. U32.shln(808464432, lo) : U32)), (j + 2 : U32), lo, hi, U32.shrn(808464432, hi))
    case 1n+p Con{+w, t}:
      +x = hex.quad(w)
      +y = hex.quad((w >> 16n : U32))
      Digest.write(p, t, Array.set(U32, Array.set(U32, a, j, (carry .|. U32.shln(x, lo) : U32)), (j + 1 : U32),
        (U32.shrn(x, hi) .|. U32.shln(y, lo) : U32)), (j + 2 : U32), lo, hi, U32.shrn(y, hi))

# Writes n and a newline; word j has room for k octets after the next one, and acc holds its others on top.
def encode.name(n: String, k: Nat, a: Array<U32>, +j: U32, +acc: U32) -> Array<U32>:
  match n k:
    case SNil{} +k:
      Array.set(U32, a, j, U32.shrn(((acc >> 8n) .|. 167772160 : U32), Nat.mul(8n, k)))
    case SCon{Chr{c}, t} 0n:
      encode.name(t, 3n, Array.set(U32, a, j, ((acc >> 8n) .|. (c << 24n) : U32)), (j + 1 : U32), 0)
    case SCon{Chr{c}, t} 1n+p:
      encode.name(t, p, a, j, ((acc >> 8n) .|. (c << 24n) : U32))

def encode.item.rest(+len: U32, n: String, x: Array<U32> & U32) -> Bytes.Bytes:
  (a, c) = x
  Bytes.Bytes{len, encode.name(n, 0n, a, 33, ((c .|. 2097152) << 8n : U32))}

def encode.item.child(+len: U32, n: String, r: List<&2, U32>, x: Array<U32> & U32) -> Bytes.Bytes:
  (a, c) = x
  encode.item.rest(len, n, Digest.write(8n, r, a, 17, 16n, 16n, (c .|. 8192 : U32)))

# "item <child> <rest> <name>\n" in words: child starts at octet 5, rest at 70, and name at 135.
def encode.item(+n: String, c: Digest, r: Digest) -> Bytes.Bytes:
  match c r:
    case Digest{x} Digest{y}:
      +len = (136 + U32.from_nat(String.length(n)) : U32)
      encode.item.child(len, n, y, Digest.write(8n, x, Array.set(U32, Bytes.alloc(len), 0, 1835365481), 1, 8n, 24n, 32))

# The canonical encoding: "file <len>\n" and the octets, "end\n", or "item <child> <rest> <name>\n".
def encode(o: Obj<Digest, Blob>) -> Bytes.Bytes:
  match o:
    case OFile{b}:
      Blob{+len, ws, d} = b
      encode.file(len, ws, Bytes.from_string("file " ++ U32.show(len) ++ "\n"))
    case OEnd{}:
      Bytes.from_string("end\n")
    case OItem{n, c, r}:
      encode.item(n, c, r)


def digest.of(r: U32 & Array<U32>) -> Digest:
  (n, a) = r
  Digest{Blob.read(8n, Array.get(U32, a, 0), 1, Nil{})}

def decode.when(ok: Bool, o: Obj<Digest, Blob>) -> Maybe<&2, Obj<Digest, Blob>>:
  match ok:
    case True{}:
      Some{o}
    case False{}:
      None{}

type Digits is Data:
  Digits{digest: List<&2, U32>, bad: U32, last: U32, rest: List<&2, U32>}

# The values of four hex digits, one per octet. A letter has bit 6 set.
def quad(+x: U32) -> U32:
  ((x .&. 252645135) + ((x >> 6n) .&. 16843009) * 9 : U32)

# Zero only when the four octets of x are lowercase hex digits with the values v.
def quad.bad(+x: U32, +v: U32) -> U32:
  ((v .&. 269488144) .|. (x .^. (v + 808464432 + (((v + 101058054 : U32) >> 4n) .&. 16843009) * 39 : U32)) : U32)

# The two octets that four digit values spell.
def quad.pair(+v: U32) -> U32:
  +h = (((v .&. 983055) << 4n) .|. ((v >> 8n) .&. 983055) : U32)
  ((h .&. 255) .|. ((h >> 8n) .&. 65280) : U32)

# 8 digits per step from words that hold them l bits late; prev is the word before ws, and r is 32 - l.
def digits(n: Nat, ws: List<&2, U32>, +prev: U32, +l: Nat, +r: Nat, +bad: U32, acc: List<&2, U32>) -> Digits:
  match n ws:
    case 1n+p Con{+x, Con{+y, t}}:
      +a = (U32.shrn(prev, l) .|. U32.shln(x, r) : U32)
      +b = (U32.shrn(x, l) .|. U32.shln(y, r) : U32)
      +u = quad(a)
      +v = quad(b)
      digits(p, t, y, l, r, (bad .|. quad.bad(a, u) .|. quad.bad(b, v) : U32), Con{(quad.pair(u) .|. (quad.pair(v) << 16n) : U32), acc})
    case _ rest:
      Digits{List.reverse(&2, U32, acc), bad, prev, rest}

def decode.item.of(ok: Bool, n: String, child: List<&2, U32>, rest: List<&2, U32>) -> Maybe<&2, Obj<Digest, Blob>>:
  match ok:
    case True{}:
      Some{OItem{n, Digest{child}, Digest{rest}}}
    case False{}:
      None{}

def octet.is(+w: U32, k: Nat, c: U32) -> Bool:
  U32.is_eq((U32.shrn(w, k) .&. 255 : U32), c)

def decode.item.rest(+n: String, child: List<&2, U32>, x: Digits) -> Maybe<&2, Obj<Digest, Blob>>:
  Digits{rest, bad, last, t} = x
  decode.item.of(Bool.and(U32.is_eq(bad, 0), Bool.and(octet.is(last, 16n, 32), name.ok(n))), n, child, rest)

def decode.item.child(n: String, x: Digits) -> Maybe<&2, Obj<Digest, Blob>>:
  Digits{child, bad, +last, t} = x
  decode.item.rest(n, child, digits(8n, t, last, 16n, 16n, (bad .|. (((last >> 8n) .&. 255) .^. 32) : U32), Nil{}))

def decode.item.words(n: String, ws: List<&2, U32>) -> Maybe<&2, Obj<Digest, Blob>>:
  match ws:
    case Con{+tag, Con{+w, t}}:
      decode.item.child(n, digits(8n, t, w, 8n, 24n, ((tag .^. 1835365481) .|. ((w .&. 255) .^. 32) : U32), Nil{}))
    case _:
      None{}

def decode.item.cut(r: Bytes.Bytes & Bytes.Bytes) -> Maybe<&2, Obj<Digest, Blob>>:
  (b, n) = r
  Bytes.Bytes{len, a} = b
  decode.item.words(Bytes.to_string(n), Blob.read(34n, Array.get(U32, a, 0), 1, Nil{}))

def decode.item.end(ok: Bool, +len: U32, a: Array<U32>) -> Maybe<&2, Obj<Digest, Blob>>:
  match ok:
    case True{}:
      decode.item.cut(Bytes.slice(Bytes.Bytes{len, a}, 135, (len - 136 : U32)))
    case False{}:
      None{}

def decode.item.last(r: Bytes.Bytes & Maybe<&2, U32>) -> Maybe<&2, Obj<Digest, Blob>>:
  (b, c) = r
  Bytes.Bytes{+len, a} = b
  decode.item.end(U32.is_eq(Maybe.default(&2, U32, c, 0), 10), len, a)

# "item <child> <rest> <name>\n": the name starts at octet 135 and has at most 255 octets.
def decode.item(fits: Bool, +len: U32, a: Array<U32>) -> Maybe<&2, Obj<Digest, Blob>>:
  match fits:
    case True{}:
      decode.item.last(Bytes.get(Bytes.Bytes{len, a}, (len - 1 : U32)))
    case False{}:
      None{}

def decode.file(m: Maybe<&2, U32>, d: Digest, +digits: String, +at: U32, b: Bytes.Bytes) -> Maybe<&2, Obj<Digest, Blob>>:
  match m:
    case None{}:
      None{}
    case Some{+n}:
      Bytes.Bytes{+len, buf} = b
      decode.when(Bool.and(String.eq(U32.show(n), digits), U32.is_eq((len - at : U32), n)),
        OFile{Blob.pack(d, Bytes.snd(Bytes.slice(Bytes.Bytes{len, buf}, at, n)))})

def decode.head(d: Digest, +head: String, +at: U32, b: Bytes.Bytes) -> Maybe<&2, Obj<Digest, Blob>>:
  Bytes.Bytes{+len, buf} = b
  +whole = U32.is_eq(len, at)
  Bool.pick(Maybe<&2, Obj<Digest, Blob>>, String.starts_with(head, "file "),
    decode.file(U32.read(String.drop(head, 5n)), d, String.drop(head, 5n), at, Bytes.Bytes{len, buf}),
  Bool.pick(Maybe<&2, Obj<Digest, Blob>>, Bool.and(whole, String.eq(head, "end")), Some{OEnd{}},
    None{}))

def decode.cut(d: Digest, +at: U32, r: Bytes.Bytes & Bytes.Bytes) -> Maybe<&2, Obj<Digest, Blob>>:
  (b, head) = r
  decode.head(d, Bytes.to_string(head), at, b)

def decode.at(d: Digest, r: Bytes.Bytes & Maybe<&2, U32>) -> Maybe<&2, Obj<Digest, Blob>>:
  match r:
    case (b, None{}):
      None{}
    case (b, Some{+i}):
      decode.cut(d, (i + 1 : U32), Bytes.slice(b, 0, i))

def decode.kind(item: Bool, d: Digest, +len: U32, a: Array<U32>) -> Maybe<&2, Obj<Digest, Blob>>:
  match item:
    case True{}:
      decode.item(Bool.and(U32.is_le(137, len), U32.is_le(len, 391)), len, a)
    case False{}:
      decode.at(d, Bytes.find(Bytes.Bytes{len, a}, "\n"))

def decode.tagged(d: Digest, r: Bytes.Bytes & Maybe<&2, U32>) -> Maybe<&2, Obj<Digest, Blob>>:
  (b, tag) = r
  Bytes.Bytes{+len, a} = b
  decode.kind(U32.is_eq(Maybe.default(&2, U32, tag, 0), 1835365481), d, len, a)

def decode.hashed(d: Digest, b: Bytes.Bytes) -> Maybe<&2, Obj<Digest, Blob>>:
  decode.tagged(d, Bytes.get.u32le(b, 0))

def digests.add(m: Maybe<&2, Digest>, ds: List<&2, Digest>) -> List<&2, Digest>:
  match m:
    case Some{d}:
      Con{d, ds}
    case None{}:
      ds

# The digests that names name. Other names are left out.
def digests(names: List<&2, String>) -> List<&2, Digest>:
  match names:
    case Nil{}:
      Nil{}
    case Con{+n, t}:
      digests.add(Digest.read(n), digests(t))

