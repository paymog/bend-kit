# Wire

Byte-exact TCP, UDP, and TLS. Calls consume a socket or listener and return it beside the result. `connect` returns a new socket inside the `Result`. `tls.close` consumes the socket and does not return it.

```bend
import bend-kit-wire@0.4.10.0/wire.bend as Wire
```

`connect(host, port, ms)` opens TCP. `recv` and `send` move a byte `String`. The `.words` forms move packed `Array<U32>` buffers, four octets per word, and do not build a list cell per byte. `recv_from` and `send_to` are UDP. `ms` is a deadline in milliseconds. `0` means no deadline, except where a def says otherwise. `accept.deadline` rejects `0`. A miss is the host `ETIMEDOUT`: 60 on macOS, 110 on Linux.

`tls.connect` checks the certificate chain and the host name. `tls.connect.cert` adds a PEM client chain and key. `tls.connect.ca` trusts the PEM certificates in one file for that handshake, instead of the default verify paths. Verification stays on. `tls.connect.alpn` returns the selected protocol. `tls.connect.alpn.ca` does both. Set `BEND_LIBSSL` when OpenSSL 3 `libssl` is not on the default path. Proofs do not cover `effs/wire.c` and `effs/wire.js`.

`tls.close` attempts `close_notify`, shuts down TCP writes, and discards pending inbound records until EOF or one absolute 250 ms deadline. It then frees the TLS session and closes the socket. Both native and JS use this best-effort drain to avoid a TCP reset from unread TLS session tickets. It does not wait indefinitely for an unresponsive peer. Run `python3 -B wire/tls-close-check.py` and `python3 -B wire/tls-close-check.py js` to check exact sends, peer EOF, a stalled peer, and continuous inbound data.

`http`, `dns`, `stream`, `websocket`, `redis`, and `postgres` import this package. `Socket` and `Listener` come from Base, not from this package.

| Def | Result | Use |
|---|---|---|
| `listen(host: String, port: U32)` | `IO(Result<&1, &1, U32 & String, Listener & U32>)` | Listen on a numeric IPv4 or IPv6 address, nonblocking as Base `TCP.listen`. The result holds the bound port, so port 0 lets the OS pick a free one. |
| `idle(sock: Socket)` | `IO(Socket & Bool)` | `True` when no byte and no end of stream waits on the socket. It reads nothing. A connection pool calls it before it reuses an idle socket. |
| `tls.close(sock: Socket)` | `IO(Unit)` | End the TLS session and close the socket. |


## Deadline-bounded listener acceptance

`accept.deadline(listener, ms)` returns
`IO(Listener & Result<&1, &1, U32 & String, Socket>)`.

- `ms` must be 1 through 2147483647 milliseconds. Zero and larger budgets return EINVAL without accepting a connection.
- Every outcome returns the actual affine listener. Timeout and invalid input leave it usable for another accept; the caller must eventually call `Listener.close`.
- One absolute monotonic budget covers nonblocking accept, interrupted calls, and readiness retries. Expiry returns the host's ETIMEDOUT (60 on macOS, 110 on Linux), not a synthetic application code.
- Accepted sockets are nonblocking, as with Base `TCP.accept`. The caller owns and must close each successful socket. A failure while configuring an accepted descriptor closes that descriptor before returning the error and listener.
- No listener duplication, detached accept task, or `IO.within` cancellation is involved. A listener bound to port zero remains supported; shutdown does not depend on self-connecting to a guessed address.

This bounds IO waiting, not arbitrary CPU work or blocking effects. An expired budget is observed when the cooperative event loop can run the effect again. HTTP lifecycle changes belong to its separate consumer cutover.

Run `python3 -B wire/accept_deadline_check.py` from the repository root. The macOS harness requires `lsof` to discover each real port-zero listener. It runs native and JS sequentially with a 10 GiB disk floor and a 20 GiB aggregate descendant RSS ceiling. It checks accepted-socket EOF, explicit listener closure, immediate rebinding of the same address, process exit, and absence of observed child processes. Emitted and compiled programs are temporary.

### Observed accept acceptance (2026-10-04, macOS arm64)

All nine scenarios passed in each compiled lane. The small minimum/empty/queued cases ran first. The remaining cases used those same compiled programs, rather than rebuilding them. Every case bound port zero, explicitly closed its listener, and rebound the released address without retry. Successful accepted sockets were explicitly closed and the real peers observed EOF. All observed process IDs were gone after exit.

The durable run receipt is [accept_deadline_results.json](accept_deadline_results.json).

| Case | Native elapsed ms | JS elapsed ms | Outcome |
| --- | --- | --- | --- |
| Minimum 1 ms, empty | 1.408542 | 4.090750 | ETIMEDOUT |
| Empty, 40 ms | 45.058333 | 45.791750 | ETIMEDOUT |
| Queued before accept | 0.095000 | 0.627541 | Success |
| Connect 100 ms after BEGIN | 104.523917 | 103.820541 | Success |
| Two 40 ms expiries, then connect | 43.312167 / 42.699875 / 0.378125 | 45.928459 / 45.139125 / 0.438583 | ETIMEDOUT / ETIMEDOUT / success on returned listener |
| Budgets 0 / 2147483648 / 4294967295, then connect | 0.077500 / 0.047292 / 0.047875 / 0.450250 | 0.534042 / 0.073500 / 0.069084 / 0.859958 | EINVAL / EINVAL / EINVAL / success on returned listener |
| Maximum valid budget, queued | 0.094583 | 0.557209 | Success |
| Immediate accept on port-zero listener | 0.100667 | 2.386750 | Success |
| 40 ms accept alongside delayed 150 ms `Process.run` | 40.910666 | 175.105416 | ETIMEDOUT |

`Process.run` uses a helper thread natively but blocks the JS loop. The observed JS continuation arrived well after 40 ms; this is evidence against a hard delivery-time promise, not a failure of the absolute budget. Measurements span the call through its Bend continuation using `Time.mono`; they include scheduling and do not expose the internal timeout instant. The empty/repeated test allows 500 ms observation tolerance, not a production guarantee.

The installed emitted ABI was inspected before runtime: native `IoWork.hand` is preserved and `time` is u64; `io_wait_on` overwrites `word` with the fd and sets `time` to the same absolute deadline. JS preserves the absolute `at` with its callback. Recheck these internal ABI assumptions on compiler upgrades.

No pre-edit runtime failure was captured: the coordinator required source acceptance before the exclusive verification slot. No runtime attempt failed. Accepted-fd setup failure and EINTR retry behavior were source-inspected, not syscall-fault-injected. There are no Wire human-owned laws/proofs to modify; the package gate passed with **19 disclosed foreign-code exclusions**, including the new effect, plus the existing IPv6 TCP/UDP and live ALPN checks.

Peak aggregate RSS was 947184 KiB for the native smoke build, 48288 KiB across accept scenarios, 153824 KiB for the package gate, and 1000064 KiB for the unchanged write-deadline runner. Its eight scenarios passed in both lanes: exact 4099-byte success, empty success, EINVAL boundaries, EPIPE reset, and exact partial-prefix receipt after timeout. Native stall/trickle accepted 678428/939740 bytes at 103.191/103.697 ms; JS accepted the same byte counts at 104.610/101.783 ms. Both paced peers completed nine reads before failure.

The existing checksum benchmark ran once per variant, not a statistical performance study: C 57.3 ms, Rust 54.4 ms, Bun 446.5 ms, Node 102.5 ms, Python 3411.6 ms, Bend 494.8 ms. All agreed on checksum **3187671040**; peak aggregate RSS was 558176 KiB. Merge CI publishes the package.

## Deadline-bounded packed TCP writes

`send.words.deadline(socket, len, words, ms)` returns
`IO(Socket & (U32 & Result<&1, &1, U32 & String, Unit>))`.

- `words` packs four octets per U32, least-significant byte first. `len` may be zero but must not exceed the array's byte capacity.
- `ms` must be 1 through 2147483647 milliseconds. Zero is invalid, not an unlimited write. Invalid length or budget returns EINVAL with zero progress before sending.
- One monotonic deadline starts before unpacking. Partial sends, readiness wakeups, and interrupted system calls do not reset it. An IO stall returns ETIMEDOUT.
- The U32 beside the result counts bytes accepted by local `send`, on **every** outcome. Success means all `len` bytes were accepted locally, not that the peer received or processed them.
- The effect consumes the affine input array on every outcome. Native drops the Bend array after conversion and frees its host byte copy before returning; JS releases its array reference after conversion and its byte-copy reference before returning (physical reclamation follows host GC).
- The caller owns the returned socket on success, invalid input, timeout, or disconnect. The effect never closes it. Close it after timeout/disconnect: a prefix may already be committed, so replaying the original buffer can duplicate bytes. Invalid input does not send bytes or invalidate the socket.

This primitive bounds socket IO waiting, **not arbitrary Bend computation**. OS scheduling, event-loop starvation by other work, packed conversion, and result/buffer disposal can delay observation. The live acceptance fixture uses a 100 ms budget plus **150 ms host scheduling/cleanup tolerance**, on an otherwise cooperative loop. This is a test allowance, not a hard real-time promise. Dedicated-process supervision is still needed for uncooperative computation.

Existing `send.words` has its separate, unlimited-write contract. Consumers that require a total write budget must call the deadline primitive; no HTTP server cutover is included in this package change.

## Deadline-bounded packed TLS writes

`tls.send.words.deadline(socket, len, words, ms)` returns
`IO(Socket & (U32 & Result<&1, &1, U32 & String, Unit>))`.

- `words` and `ms` (`1..2147483647`) follow the same rules as `send.words.deadline`. Invalid length or budget returns `EINVAL` with zero progress before writing; a socket without an attached TLS session returns `EBADF` with zero progress.
- One monotonic deadline starts before unpacking and covers all `SSL_write` calls and `SSL_ERROR_WANT_READ`/`SSL_ERROR_WANT_WRITE` readiness retries. Each `SSL_write` is capped to one 16 KiB TLS plaintext record so progress advances at record granularity and the deadline is checked between records.
- On timeout (`ETIMEDOUT`) or write error (`EPIPE`), OpenSSL's write state may be half-flushed and non-resumable. The caller owns the returned socket and must close it with `tls.close`; do not call `tls.send*` again on that socket.
- Run `python3 -B wire/tls_deadline_check.py` from the repository root to verify all nine scenarios (`success`, `empty`, `length`, `zero-budget`, `large-budget`, `bad-fd`, `reset`, `stall`, `trickle`) in both native and JS compiled lanes.

## Live acceptance

Run `python3 -B wire/deadline_check.py` from the repository root. It compiles native and JS sequentially and uses actual loopback peers for exact binary success, empty success, peer reset, stalled reading with partial-progress accounting and exact prefix receipt, and invalid length/deadline boundaries. Each fixture explicitly closes its returned socket. Builds are RSS-limited to 20 GiB and the runner requires 10 GiB disk headroom; temporary binaries are removed.

Host effects are outside Bend's proof guarantees. `scripts/check.sh wire` permits the disclosed foreign-code proof exclusions while checking types and running existing checks. Pure laws do not attest socket IO, clocks, buffer cleanup, or scheduling. CI publishes the version in `VERSION`. Do not publish by hand.

`sh wire/ca-check.sh [native|js]` and `sh wire/mtls-check.sh [native|js]` require Python 3 and OpenSSL. Their TLS 1.2 servers bind `127.0.0.1:0` and pass the bound port to each client. The mTLS server requires a certificate signed by the test CA. `sh wire/mtls-check.sh linux` runs the JS check in Docker and installs Python 3 in the container.

Required ALPN acceptance runs in `ca-check.sh` in native and JS on Linux and macOS. The loopback server advertises `h2,http/1.1`; both the private-CA and default-store ALPN calls must select `h2`. The default-store check uses `SSL_CERT_FILE` for the fixture CA. Servers that select `http/1.1` or no protocol must fail the same assertion. No public DNS or remote TLS service is used. Without arguments, `check.bend` runs only local TCP and UDP checks.

Required TLS jobs set `WIRE_LOOPBACK_ONLY=1`. Each compiled native and JS client runs under a macOS network sandbox or temporary Linux IPv4/IPv6 firewall rules that reject non-loopback destinations from the root client. A compiled probe must receive EPERM, EACCES, or EHOSTUNREACH from a numeric public-IP connection in both lanes; a timeout or connection refusal does not pass. Builds, fixture servers, and process-tree RSS supervision stay outside the client restriction. Linux requires passwordless sudo and iptables; each client restores its firewall rules before returning.

Run `python3 -B wire/loopback-run-test.py` to check disabled-mode argument and environment forwarding, child status, and Linux rule rollback after setup or client failures. Add `--policy` to test real IPv4 and IPv6 policy errors on Linux or macOS. Required CA jobs run both checks before the compiled probes and local native/JS fixtures. The IPv6 probe uses a numeric documentation address; Linux adds and removes a host route through loopback so the test needs no public IPv6 route or remote reply.

### Observed acceptance (2026-10-03, macOS arm64)

`python3 -B wire/deadline_check.py` passed all eight scenarios in each compiled lane. Both peers received the exact 4099-byte binary success payload. Empty writes succeeded; oversize length, zero budget, and budget above INT32_MAX returned EINVAL with zero bytes. Real reset peers returned EPIPE with zero bytes in this run. Every returned socket was explicitly closed.

| 100 ms total budget | Native | JS |
| --- | --- | --- |
| No reads until failure | ETIMEDOUT, 653852 bytes, 104.755 ms | ETIMEDOUT, 621396 bytes, 106.072 ms |
| 8192-byte reads paced every 10 ms | ETIMEDOUT, 923824 bytes, 102.583 ms | ETIMEDOUT, 923720 bytes, 102.218 ms |

Each paced peer completed nine reads before the failure marker. More bytes progressed than in the stalled case, but the total budget still expired near 100 ms rather than restarting after progress. After explicit socket closure both peers drained exactly the reported accepted prefix, with exact binary contents. This controlled-peer observation is not a general peer-delivery guarantee.

The measured interval uses the published monotonic `Time.mono` clock immediately before the write and in its returned Bend continuation. It includes conversion, IO waiting, disposal, and continuation scheduling. It does not expose the internal timeout instant. The runner also retains parent-observed marker intervals separately; native buffered stdout can make those intervals shorter than the call interval. No claim is made about timely continuation scheduling during unrelated uncooperative work.

An initial native smoke caught incorrect deadline storage in `IoWork.word` (a u32 also overwritten with the parked fd). The corrected effect uses the runtime's u64 `IoWork.time`, which `io_wait_on` preserves as the same absolute deadline. This relies on the installed compiler ABI, as existing packed BUF access does; recheck it on compiler upgrades.

`scripts/check.sh wire` is the socket check. Wire has no human-owned laws. Proofs do not cover the effects.
