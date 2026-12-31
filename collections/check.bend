import Base
import ./omap.bend as O
import ./hmap.bend as M
import ./vec.bend as V
import ./hmap_check.bend as HCheck
import ./aheap.bend as A

def scmp.fin(r: (String & String) & Cmp) -> Cmp:
  (ab, c) = r
  c

def scmp(a: String, b: String) -> Cmp:
  scmp.fin(String.cmp(a, b))

def quote(s: String) -> String:
  "\"" ++ s ++ "\""

def identity(k: U32) -> U32:
  k

def same_list(a: List<&2, U32>, b: List<&2, U32>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, xs} Con{y, ys}:
      Bool.and(U32.is_eq(x, y), same_list(xs, ys))
    case _ _:
      False{}

def vec_pop_check(r: V.Vec<U32> & Maybe<&2, U32>) -> IO(Unit):
  (rest, item) = r
  HCheck.ok("vector pop returns the last element and retains the prefix",
    Bool.and(HCheck.same(item, Some{5}), same_list(V.Vec.to_list(~U32, rest), [1, 9, 3, 4])))

def vec_check() -> IO(Unit):
  do IO<Unit>:
    HCheck.ok("vector push and list conversion agree",
      same_list(V.Vec.to_list(~U32, V.Vec.push(~U32, V.Vec.from_list(~U32, [1, 2]), 3)), [1, 2, 3]))
    HCheck.ok("empty vector pop returns no element",
      HCheck.same(Pair.snd(V.Vec<U32>, Maybe<&2, U32>, V.Vec.pop(~U32, V.Vec.new(~U32))), None{}))
    vec_pop_check(V.Vec.pop(~U32, V.Vec.set(~U32, V.Vec.from_list(~U32, [1, 2, 3, 4, 5]), 1, 9)))

def heap_check(r: A.AHeap<U32> & Maybe<&2, U32>) -> IO(Unit):
  (h, top) = r
  do IO<Unit>:
    HCheck.ok("pop removes only the minimum", HCheck.same(top, Some{1}))
    HCheck.ok("interleaved push preserves duplicates and order",
      same_list(A.to_list(~U32, ~U32.is_le, A.push(~U32, ~U32.is_le, h, 0)), [0, 2, 2, 3, 4, 5, 6, 9]))

def main() -> IO(Unit):
  +m = O.OMap.put(~String, ~U32, ~scmp,
    O.OMap.put(~String, ~U32, ~scmp, O.OMap.new(String, U32), "b", 2), "a", 1)
  do IO<Unit>:
    IO.print(List.show(~&2, ~String, ~quote, O.OMap.keys(String, U32, m)))
    IO.print(Maybe.show(~&2, ~U32, ~U32.show, O.OMap.get(~String, ~U32, ~scmp, m, "b")))
    IO.print(Maybe.show(~&2, ~U32, ~U32.show,
      M.HMap.get(~U32, ~U32, ~identity, ~U32.is_eq,
        M.HMap.put(~U32, ~U32, ~identity, ~U32.is_eq,
          M.HMap.put(~U32, ~U32, ~identity, ~U32.is_eq, M.HMap.new(U32, U32), 0, 10),
          2147483648, 20), 0)))
    vec_check()
    heap_check(A.pop(~U32, ~U32.is_le, A.from_list(~U32, ~U32.is_le, [9, 6, 4, 2, 5, 1, 3, 2])))
    HCheck.ok("heap sort follows the supplied order", same_list(A.sort(~U32, ~U32.is_ge, [2, 4, 1, 3]), [4, 3, 2, 1]))
    HCheck.ok("peek on an empty heap", HCheck.same(Pair.snd(A.AHeap<U32>, Maybe<&2, U32>, A.peek(~U32, A.new(~U32))), None{}))
    HCheck.run()
