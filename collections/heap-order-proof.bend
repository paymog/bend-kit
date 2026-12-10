import Base
import ./heap.bend as H
import ./heap-inventory-proof.bend as I

def Trans(~A: Data, ~le: A -> A -> Bool) -> Type:
  @x: A -> @y: A -> @z: A -> {le(x, y) == True{} : Bool} -> {le(y, z) == True{} : Bool} -> {le(x, z) == True{} : Bool}

def Total(~A: Data, ~le: A -> A -> Bool) -> Type:
  @x: A -> @y: A -> {le(x, y) == False{} : Bool} -> {le(y, x) == True{} : Bool}

def all_heap(-A: Data, -P: A -> Data, h: H.Heap<A>) -> Data:
  match h:
    case H.HLeaf{}:
      Unit
    case H.HNode{n, t, l, r}:
      I.Both<P(t), I.Both<all_heap(A, P, l), all_heap(A, P, r)>>

def bound(~A: Data, ~le: A -> A -> Bool, x: A, t: A) -> Data:
  {le(x, t) == True{} : Bool}

def below(~A: Data, ~le: A -> A -> Bool, h: H.Heap<A>, x: A) -> Data:
  all_heap(A, bound(~A, ~le, x), h)

def ordered(~A: Data, ~le: A -> A -> Bool, h: H.Heap<A>) -> Data:
  match h:
    case H.HLeaf{}:
      Unit
    case H.HNode{n, +x, +l, +r}:
      I.Both<I.Both<below(~A, ~le, l, x), below(~A, ~le, r, x)>, I.Both<ordered(~A, ~le, l), ordered(~A, ~le, r)>>

def split(-P: Bool -> Type, b: Bool, yes: {b == True{} : Bool} -> P(True{}), no: {b == False{} : Bool} -> P(False{})) -> P(b):
  match b:
    case True{}:
      yes({==})
    case False{}:
      no({==})

# Merging cannot introduce an element that violates any predicate P. Fuel zero
# returns the left heap, so this lemma does not trust cached heap sizes.
def merge_all(~A: Data, ~le: A -> A -> Bool, -P: A -> Data, +fuel: Nat, +a: H.Heap<A>, +b: H.Heap<A>, +ea: all_heap(A, P, a), +eb: all_heap(A, P, b)) -> all_heap(A, P, H.Heap.merge.go(~A, ~le, fuel, a, b)):
  match fuel:
    case 0n:
      ea
    case 1n+f:
      match a b:
        case H.HLeaf{} H.HLeaf{}:
          Unit{}
        case H.HLeaf{} H.HNode{nb, y, bl, br}:
          eb
        case H.HNode{na, x, al, ar} H.HLeaf{}:
          ea
        case H.HNode{na, x, al, ar} H.HNode{nb, y, bl, br}:
          I.Both{ex, I.Both{eal, ear}} = ea
          I.Both{ey, I.Both{ebl, ebr}} = eb
          split(c => all_heap(A, P, H.HNode{Nat.add(na, nb), Bool.pick(A, c, x, y), H.Heap.merge.go(~A, ~le, f, Bool.pick(H.Heap<A>, c, ar, br), Bool.pick(H.Heap<A>, c, H.HNode{nb, y, bl, br}, H.HNode{na, x, al, ar})), Bool.pick(H.Heap<A>, c, al, bl)}), le(x, y),
            e => I.Both{ex, I.Both{merge_all(~A, ~le, P, f, ar, H.HNode{nb, y, bl, br}, ear, I.Both{ey, I.Both{ebl, ebr}}), eal}},
            e => I.Both{ey, I.Both{merge_all(~A, ~le, P, f, br, H.HNode{na, x, al, ar}, ebr, I.Both{ex, I.Both{eal, ear}}), ebl}})

def merge_all.full(~A: Data, ~le: A -> A -> Bool, -P: A -> Data, +a: H.Heap<A>, +b: H.Heap<A>, ea: all_heap(A, P, a), eb: all_heap(A, P, b)) -> all_heap(A, P, H.Heap.merge(~A, ~le, a, b)):
  merge_all(~A, ~le, P, Nat.add(H.Heap.size(A, a), H.Heap.size(A, b)), a, b, ea, eb)

def below_trans(~A: Data, ~le: A -> A -> Bool, ~trans: Trans(~A, ~le), h: H.Heap<A>, +a: A, +b: A, e: {le(a, b) == True{} : Bool}, eh: below(~A, ~le, h, b)) -> below(~A, ~le, h, a):
  match h:
    case H.HLeaf{}:
      Unit{}
    case H.HNode{n, t, l, r}:
      I.Both{et, I.Both{el, er}} = eh
      +e = e
      I.Both{trans( a, b, t, e, et), I.Both{below_trans(~A, ~le, ~trans, l, a, b, e, el), below_trans(~A, ~le, ~trans, r, a, b, e, er)}}

def merge_ordered(~A: Data, ~le: A -> A -> Bool, ~trans: Trans(~A, ~le), ~total: Total(~A, ~le), +fuel: Nat, +a: H.Heap<A>, +b: H.Heap<A>, +ea: ordered(~A, ~le, a), +eb: ordered(~A, ~le, b)) -> ordered(~A, ~le, H.Heap.merge.go(~A, ~le, fuel, a, b)):
  match fuel:
    case 0n:
      ea
    case 1n+f:
      match a b:
        case H.HLeaf{} H.HLeaf{}:
          Unit{}
        case H.HLeaf{} H.HNode{nb, y, bl, br}:
          eb
        case H.HNode{na, x, al, ar} H.HLeaf{}:
          ea
        case H.HNode{na, x, al, ar} H.HNode{nb, y, bl, br}:
          I.Both{I.Both{xal, xar}, I.Both{oal, oar}} = ea
          I.Both{I.Both{ybl, ybr}, I.Both{obl, obr}} = eb
          split(c => ordered(~A, ~le, H.HNode{Nat.add(na, nb), Bool.pick(A, c, x, y), H.Heap.merge.go(~A, ~le, f, Bool.pick(H.Heap<A>, c, ar, br), Bool.pick(H.Heap<A>, c, H.HNode{nb, y, bl, br}, H.HNode{na, x, al, ar})), Bool.pick(H.Heap<A>, c, al, bl)}), le(x, y),
            +e => I.Both{I.Both{merge_all(~A, ~le, bound(~A, ~le, x), f, ar, H.HNode{nb, y, bl, br}, xar, I.Both{e, I.Both{below_trans(~A, ~le, ~trans, bl, x, y, e, ybl), below_trans(~A, ~le, ~trans, br, x, y, e, ybr)}}), xal}, I.Both{merge_ordered(~A, ~le, ~trans, ~total, f, ar, H.HNode{nb, y, bl, br}, oar, I.Both{I.Both{ybl, ybr}, I.Both{obl, obr}}), oal}},
            e => (
              +e = total( x, y, e)
              I.Both{I.Both{merge_all(~A, ~le, bound(~A, ~le, y), f, br, H.HNode{na, x, al, ar}, ybr, I.Both{e, I.Both{below_trans(~A, ~le, ~trans, al, y, x, e, xal), below_trans(~A, ~le, ~trans, ar, y, x, e, xar)}}), ybl}, I.Both{merge_ordered(~A, ~le, ~trans, ~total, f, br, H.HNode{na, x, al, ar}, obr, I.Both{I.Both{xal, xar}, I.Both{oal, oar}}), obl}}))

def merge_ordered.full(~A: Data, ~le: A -> A -> Bool, ~trans: Trans(~A, ~le), ~total: Total(~A, ~le), +a: H.Heap<A>, +b: H.Heap<A>, ea: ordered(~A, ~le, a), eb: ordered(~A, ~le, b)) -> ordered(~A, ~le, H.Heap.merge(~A, ~le, a, b)):
  merge_ordered(~A, ~le, ~trans, ~total, Nat.add(H.Heap.size(A, a), H.Heap.size(A, b)), a, b, ea, eb)


def all_list(-A: Data, -P: A -> Data, xs: List<&2, A>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, t}:
      I.Both<P(x), all_list(A, P, t)>

def sorted(~A: Data, ~le: A -> A -> Bool, xs: List<&2, A>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, +t}:
      I.Both<all_list(A, bound(~A, ~le, x), t), sorted(~A, ~le, t)>

def all_extract(~A: Data, ~le: A -> A -> Bool, -P: A -> Data, fuel: Nat, +h: H.Heap<A>, e: all_heap(A, P, h)) ->
    all_list(A, P, H.Heap.to_list.go(~A, ~le, fuel, h)):
  match fuel h:
    case 0n _:
      Unit{}
    case 1n+f H.HLeaf{}:
      Unit{}
    case 1n+f H.HNode{n, x, +l, +r}:
      I.Both{ex, I.Both{el, er}} = e
      I.Both{ex, all_extract(~A, ~le, P, f, H.Heap.merge(~A, ~le, l, r), merge_all.full(~A, ~le, P, l, r, el, er))}
