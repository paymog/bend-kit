# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./pure.bend as S

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

# Fixtures: U32 digests and payloads, with a toy object hash.
def toy(o: S.Obj<U32, U32>) -> U32:
  match o:
    case S.OFile{b}:
      (b * 7 + 1 : U32)
    case S.OEnd{}:
      2
    case S.OItem{n, c, r}:
      (c * 1000 + r * 10 + 3 : U32)

# A directory with "a" holding a file of 5, and "b" holding an empty directory.
def tree() -> S.Tree<U32>:
  S.TItem{"a", S.TFile{5}, S.TItem{"b", S.TEnd{}, S.TEnd{}}}

def built() -> S.Store<U32, U32>:
  S.Store.apply(~U32, ~U32, ~U32.is_eq, S.objects(~U32, ~U32, ~toy, tree()), S.Store.new(U32, U32))

def root() -> U32:
  S.hash(~U32, ~U32, ~toy, tree())

def indexed() -> S.Index(U32, U32):
  S.Index.of(~U32, ~U32, ~U32.cmp, S.objects(~U32, ~U32, ~toy, tree()))

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.t2(v: S.Tree<U32>) -> String:
  match v:
    case S.TFile{x0}:
      "TFile{" ++ U32.show(x0) ++ "}"
    case S.TEnd{}:
      "TEnd"
    case S.TItem{x0, x1, x2}:
      "TItem{" ++ show.str(x0) ++ ", " ++ show.t2(x1) ++ ", " ++ show.t2(x2) ++ "}"

def show.t1(m: Maybe<&2, S.Tree<U32>>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t2(x) ++ "}"

def show.t5(v: S.Obj<U32, U32>) -> String:
  match v:
    case S.OFile{x0}:
      "OFile{" ++ U32.show(x0) ++ "}"
    case S.OEnd{}:
      "OEnd"
    case S.OItem{x0, x1, x2}:
      "OItem{" ++ show.str(x0) ++ ", " ++ U32.show(x1) ++ ", " ++ U32.show(x2) ++ "}"

def show.t4(v: S.Store<U32, U32>) -> String:
  match v:
    case S.StNil{}:
      "StNil"
    case S.StCon{x0, x1, x2}:
      "StCon{" ++ U32.show(x0) ++ ", " ++ show.t5(x1) ++ ", " ++ show.t4(x2) ++ "}"

def show.t3(m: Maybe<&2, S.Store<U32, U32>>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t4(x) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    fx("fixture_root", U32.show(root()), U32.show(56233))
    fx("fixture_build", show.t1(S.load(~U32, ~U32, ~U32.is_eq, 3n, built(), root())), show.t1(Some{tree()}))
    fx("fixture_fuel", show.t1(S.load(~U32, ~U32, ~U32.is_eq, 2n, built(), root())), show.t1(None{}))
    # The shared empty directory is stored once: four objects for five nodes.
    fx("fixture_dedup", U32.show(S.Store.size(U32, U32, built())), U32.show(4))
    # Without the file object, the root does not load.
    fx("fixture_missing", show.t1(S.load(~U32, ~U32, ~U32.is_eq, 3n, S.keep(~U32, ~U32, ~U32.is_eq, built(), S.StCon{2, S.OEnd{}, S.StCon{2023, S.OItem{"b", 2, 2}, S.StCon{root(), S.OItem{"a", 36, 2023}, S.StNil{}}}}), root())), show.t1(None{}))
    # A destination that holds the empty directory needs the other three objects.
    fx("fixture_plan", show.t3(S.plan(~U32, ~U32, ~U32.is_eq, 3n, built(), S.StCon{2, S.OEnd{}, S.StNil{}}, root())), show.t3(Some{S.StCon{root(), S.OItem{"a", 36, 2023}, S.StCon{36, S.OFile{5}, S.StCon{2023, S.OItem{"b", 2, 2}, S.StNil{}}}}}))
    fx("fixture_tamper", show.t3(S.admit(~U32, ~U32, ~U32.is_eq, S.Store.new(U32, U32), 36, toy(S.OFile{6}), S.OFile{6})), show.t3(None{}))
    # Retaining only the "b" subtree drops the file and the top directory.
    fx("fixture_gc", show.t3(S.gc(~U32, ~U32, ~U32.is_eq, 3n, built(), [2023])), show.t3(Some{S.StCon{2023, S.OItem{"b", 2, 2}, S.StCon{2, S.OEnd{}, S.StNil{}}}}))
    fx("fixture_index_build", show.t1(S.Index.load(~U32, ~U32, ~U32.cmp, 3n, indexed(), root())), show.t1(Some{tree()}))
    fx("fixture_index_dedup", U32.show(S.Index.size(U32, U32, indexed())), U32.show(4))
    fx("fixture_index_plan", show.t3(S.Index.plan(~U32, ~U32, ~U32.cmp, 3n, indexed(), S.Index.of(~U32, ~U32, ~U32.cmp, S.StCon{2, S.OEnd{}, S.StNil{}}), root())), show.t3(Some{S.StCon{root(), S.OItem{"a", 36, 2023}, S.StCon{36, S.OFile{5}, S.StCon{2023, S.OItem{"b", 2, 2}, S.StNil{}}}}}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 11 fixtures")
