# SQLite

Prepared statements over the system `libsqlite3` on native and Bun targets. The library is loaded at run time. Set `BEND_LIBSQLITE` to a library path to override the system library. No SQLite code is bundled.

```bend
import Base
import bend-kit-sqlite@0.1.2.0/sqlite.bend as Sqlite

def main() -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- IO.try(U32, Sqlite.db.open(":memory:"))
    +statement : U32 <- IO.try(U32, Sqlite.stmt.prepare(db, "SELECT ?"))
    IO.try(Unit, Sqlite.stmt.bind.int(statement, 1, 42))
    row : Bool <- IO.try(Bool, Sqlite.stmt.step(statement))
    value : U32 <- IO.try(U32, Sqlite.stmt.column.int(statement, 0))
    IO.print(U32.show(value))
    IO.try(Unit, Sqlite.stmt.finalize(statement))
    IO.try(Unit, Sqlite.db.close(db))
```

`db.open` opens or creates a file; `":memory:"` creates an in-memory database. Prepare accepts exactly one SQL statement. Bind values with `stmt.bind.int`, `.text`, `.blob`, or `.null`; bind indexes start at 1. `stmt.step` returns `True` for a row and `False` when done. Read columns only on a row; column indexes start at 0. `stmt.column.kind` returns SQLite's kind codes: 1 integer, 2 float, 3 text, 4 blob, 5 null. Integer methods accept unsigned 32-bit values; read a wider or negative integer as text. Blob arguments and results use `(byte count, Array<U32>)`, four octets per word in little-endian order. `stmt.reset` retains bindings.

Database and statement IDs are opaque. They are given out in turn, and after 2^32 - 1 of them the count starts over, skipping the IDs still open. A closed or finalized ID is answered `bad handle` until the count reaches it again and gives it to a new handle, so do not keep one. An ID that was held for a long time can come back soon after it is closed. Finalize every statement before closing its database; closing with live statements returns `SQLITE_BUSY`. Every effect returns `Result` with a SQLite error code and message. Handles and SQLite's filesystem, transaction, and SQL semantics are foreign trust assumptions: Bend proofs cannot verify them. The smoke check covers parameter binding, a table insert and select, reset, column reads, invalid handles, and multiple-statement rejection.

## Slow queries

`stmt.step` runs on Bend's event loop, so a query of one second stops every timer, socket, and other fiber for one second. `stmt.step.off` answers the same, but on native targets it runs on a helper thread of Bend's runtime, so they go on meanwhile. The hand-off costs about 7 microseconds, so keep `stmt.step` for quick queries. On Bun, `stmt.step.off` runs on the loop too.

While a step runs off the loop:

- A transaction on its connection is not protected. Other fibers can run statements inside a transaction that waits for this step, and this step can run inside a transaction that another fiber opens with `stmt.step`. A rollback then undoes the work of both. Give work that uses `stmt.step.off` its own connection.
- Every other effect on its statement is refused with `bad handle`, and `db.close` on its database with `SQLITE_BUSY`.
- It holds its connection. Any other call that uses the same connection waits for it, on the event loop, so that call stops the other IO too.
- Another connection to the same file can run at the same time, so it can be refused with `database is locked` (`SQLITE_BUSY`), a read too. The package sets no busy timeout. Run `PRAGMA busy_timeout = <ms>` on each connection to make it wait instead; it waits on the event loop.

On a connection that only `stmt.step` steps, a fiber that runs `BEGIN` to `COMMIT` with no other waiting effect between them is never interrupted.

| def | result |
|---|---|
| `stmt.step.off(stmt: U32)` | `IO(Result<&1, &1, U32 & String, Bool>)`; `stmt.step`, off the event loop on native targets. |
| `stmt.column.text(stmt: U32, index: U32)` | `IO(Result<&1, &1, U32 & String, String>)`; reads a column as text. |

## Laws

Every def is a SQLite effect, so there is nothing pure to prove. `check.bend` tests binding, insert and select, column reads, reset, rejection of multiple statements and closed handles, rejection of close with a live statement, and that two fibers can each run whole transactions on one connection with `stmt.step`. On native, `slow-check.bend` tests that other effects run during a `stmt.step.off` and are refused for its statement, and the error text of a failed step.
