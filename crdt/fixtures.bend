# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import bend-kit-cbor@0.3.0.3/cbor.bend as Cbor
import ./crdt.bend as Crdt

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def uint(n: U32) -> Cbor.Val:
  Cbor.UInt{Cbor.W64{0, n}}

def kc(+id: U32, +n: U32, r: Crdt.KCounter<U32>) -> Crdt.KCounter<U32>:
  Crdt.KCon{id, n, r}

def k0() -> Crdt.KCounter<U32>:
  Crdt.KNil{}

def kv(+id: U32, +n: U32) -> Cbor.Val & Cbor.Val:
  (uint(id), uint(n))

def kdec(v: Cbor.Val) -> Maybe<&2, U32>:
  match v:
    case Cbor.UInt{w}:
      Cbor.W64{+hi, +lo} = w
      Bool.pick(Maybe<&2, U32>, U32.is_eq(hi, 0), Some{lo}, None{})
    case _:
      None{}

def kfrom(v: Cbor.Val, +cap: U32) -> Maybe<&2, Crdt.KCounter<U32>>:
  Crdt.KCounter.from_cbor(~U32, ~U32.cmp, ~kdec, v, cap)

def show.t2.go(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      U32.show(h) ++ " " ++ show.t2.go(t)

def show.t2(xs: List<&2, U32>) -> String:
  "[" ++ show.t2.go(xs)

def show.t1(m: Maybe<&2, List<&2, U32>>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t2(x) ++ "}"

def show.t4(v: Crdt.PNCounter) -> String:
  match v:
    case Crdt.PN{x0, x1}:
      "PN{" ++ show.t2(x0) ++ ", " ++ show.t2(x1) ++ "}"

def show.t3(m: Maybe<&2, Crdt.PNCounter>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t4(x) ++ "}"

def show.t6(v: Crdt.KCounter<U32>) -> String:
  match v:
    case Crdt.KNil{}:
      "KNil"
    case Crdt.KCon{x0, x1, x2}:
      "KCon{" ++ U32.show(x0) ++ ", " ++ U32.show(x1) ++ ", " ++ show.t6(x2) ++ "}"

def show.t5(m: Maybe<&2, Crdt.KCounter<U32>>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t6(x) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    fx("get_missing", U32.show(Crdt.GCounter.get([7], 3n)), U32.show(0))
    fx("from_cbor_accepts", show.t1(Crdt.GCounter.from_cbor(Cbor.Arr{[uint(3), uint(0), uint(5)]}, 3)), show.t1(Some{[3, 0, 5]}))
    fx("from_cbor_trailing_zero", show.t1(Crdt.GCounter.from_cbor(Cbor.Arr{[uint(3), uint(0)]}, 8)), show.t1(None{}))
    fx("from_cbor_over_cap", show.t1(Crdt.GCounter.from_cbor(Cbor.Arr{[uint(3), uint(0), uint(5)]}, 2)), show.t1(None{}))
    fx("from_cbor_wide", show.t1(Crdt.GCounter.from_cbor(Cbor.Arr{[Cbor.UInt{Cbor.W64{1, 0}}]}, 8)), show.t1(None{}))
    fx("from_cbor_negative", show.t1(Crdt.GCounter.from_cbor(Cbor.Arr{[Cbor.NInt{Cbor.W64{0, 0}}]}, 8)), show.t1(None{}))
    fx("from_cbor_not_array", show.t1(Crdt.GCounter.from_cbor(uint(3), 8)), show.t1(None{}))
    fx("pn_from_cbor_trailing_zero", show.t3(Crdt.PNCounter.from_cbor(Cbor.Arr{[Cbor.Arr{[uint(0)]}, Cbor.Arr{[]}]}, 8)), show.t3(None{}))
    fx("pn_from_cbor_negative", show.t3(Crdt.PNCounter.from_cbor(Cbor.Arr{[Cbor.Arr{[]}, Cbor.Arr{[Cbor.NInt{Cbor.W64{0, 0}}]}]}, 8)), show.t3(None{}))
    fx("pn_from_cbor_over_cap", show.t3(Crdt.PNCounter.from_cbor(Cbor.Arr{[Cbor.Arr{[]}, Cbor.Arr{[uint(1), uint(1)]}]}, 1)), show.t3(None{}))
    fx("k_get_missing", U32.show(Crdt.KCounter.get(~U32, ~U32.cmp, kc(7, 2, k0()), 8)), U32.show(0))
    fx("k_from_cbor_accepts", show.t5(kfrom(Cbor.Obj{[kv(3, 1), kv(900, 5)]}, 2)), show.t5(Some{kc(3, 1, kc(900, 5, k0()))}))
    fx("k_from_cbor_unsorted", show.t5(kfrom(Cbor.Obj{[kv(900, 5), kv(3, 1)]}, 8)), show.t5(None{}))
    fx("k_from_cbor_duplicate", show.t5(kfrom(Cbor.Obj{[kv(3, 1), kv(3, 2)]}, 8)), show.t5(None{}))
    fx("k_from_cbor_zero", show.t5(kfrom(Cbor.Obj{[kv(3, 0)]}, 8)), show.t5(None{}))
    fx("k_from_cbor_over_cap", show.t5(kfrom(Cbor.Obj{[kv(3, 1), kv(900, 5)]}, 1)), show.t5(None{}))
    fx("k_from_cbor_bad_id", show.t5(kfrom(Cbor.Obj{[(Cbor.NInt{Cbor.W64{0, 0}}, uint(1))]}, 8)), show.t5(None{}))
    fx("k_from_cbor_not_map", show.t5(kfrom(Cbor.Arr{[uint(3)]}, 8)), show.t5(None{}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 18 fixtures")
