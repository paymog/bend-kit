# Native only, run by scripts/native-check.sh: on Bun stmt.step.off holds the loop, as stmt.step does.
import Base
import ./sqlite.bend as Sqlite

def require(ok: Bool, message: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      IO.die(Unit, 1, message)

def failed(-A: Type, r: Result<&1, &1, U32 & String, A>, want: U32, why: String, message: String) -> IO(Unit):
  match r:
    case Fail{(code, got)}:
      require(U32.is_eq(code, want) && String.eq(got, why), message)
    case Done{_}:
      IO.die(Unit, 1, message)

def row(r: Maybe<&1, Result<&1, &1, U32 & String, Bool>>) -> IO(Unit):
  match r:
    case Some{Done{True{}}}:
      IO.pure(Unit, Unit{})
    case Some{_}:
      IO.die(Unit, 1, "the long step gave no row")
    case None{}:
      IO.die(Unit, 1, "the long step gave no answer")

# Runs a statement that returns no row.
def run(db: U32, sql: String) -> IO(Unit):
  do IO<Unit>:
    +st : U32 <- IO.try(U32, Sqlite.stmt.prepare(db, sql))
    held : Bool <- IO.try(Bool, Sqlite.stmt.step(st))
    require(Bool.not(held), "the statement returned a row")
    IO.try(Unit, Sqlite.stmt.finalize(st))

# Steps, one way or the other, a statement that the table's UNIQUE refuses.
def refused(db: U32, step: U32 -> IO(Result<&1, &1, U32 & String, Bool>)) -> IO(Unit):
  do IO<Unit>:
    +st : U32 <- IO.try(U32, Sqlite.stmt.prepare(db, "INSERT INTO t VALUES (1)"))
    r : Result<&1, &1, U32 & String, Bool> <- step(st)
    failed(Bool, r, 19, "UNIQUE constraint failed: t.x", "wrong error from a step")
    IO.try(Unit, Sqlite.stmt.finalize(st))

# The main fiber wakes from its sleep and is refused only if the step left the loop.
def meanwhile(+db: U32) -> IO(Unit):
  do IO<Unit>:
    +st : U32 <- IO.try(U32, Sqlite.stmt.prepare(db, "WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c WHERE x < 3000000) SELECT count(*) FROM c"))
    +answer : Chan(Result<&1, &1, U32 & String, Bool>) <- IO.fork(Result<&1, &1, U32 & String, Bool>, Sqlite.stmt.step.off(st))
    IO.sleep(50)
    finalized : Result<&1, &1, U32 & String, Unit> <- Sqlite.stmt.finalize(st)
    failed(Unit, finalized, 21, "bad handle", "finalized a running statement")
    reset : Result<&1, &1, U32 & String, Unit> <- Sqlite.stmt.reset(st)
    failed(Unit, reset, 21, "bad handle", "reset a running statement")
    bound : Result<&1, &1, U32 & String, Unit> <- Sqlite.stmt.bind.null(st, 1)
    failed(Unit, bound, 21, "bad handle", "bound a running statement")
    stepped : Result<&1, &1, U32 & String, Bool> <- Sqlite.stmt.step(st)
    failed(Bool, stepped, 21, "bad handle", "stepped a running statement")
    twice : Result<&1, &1, U32 & String, Bool> <- Sqlite.stmt.step.off(st)
    failed(Bool, twice, 21, "bad handle", "stepped a running statement off the loop")
    read : Result<&1, &1, U32 & String, U32> <- Sqlite.stmt.column.int(st, 0)
    failed(U32, read, 21, "bad handle", "read a running statement")
    closed : Result<&1, &1, U32 & String, Unit> <- Sqlite.db.close(db)
    failed(Unit, closed, 5, "database has open statements", "closed under a running statement")
    got : Maybe<&1, Result<&1, &1, U32 & String, Bool>> <- Chan.recv(Result<&1, &1, U32 & String, Bool>, answer)
    row(got)
    count : U32 <- IO.try(U32, Sqlite.stmt.column.int(st, 0))
    require(U32.is_eq(count, 3000000), "the long step counted wrong")
    IO.try(Unit, Sqlite.stmt.finalize(st))

def main() -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- IO.try(U32, Sqlite.db.open(":memory:"))
    run(db, "CREATE TABLE t (x INT UNIQUE)")
    run(db, "INSERT INTO t VALUES (1)")
    refused(db, st => Sqlite.stmt.step(st))
    refused(db, st => Sqlite.stmt.step.off(st))
    meanwhile(db)
    IO.try(Unit, Sqlite.db.close(db))
    IO.print("sqlite slow step ok")
