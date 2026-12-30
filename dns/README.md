# dns

A DNS codec and host lookup. `pure.bend` contains the codec and model helpers. `dns.bend` contains lookup IO.

```bend
import bend-kit-dns@0.9.3.0/pure.bend as Pure
import bend-kit-dns@0.9.3.0/dns.bend as Dns
```

`query(id, name)` builds a standard A query, or `None` for an empty label, a label longer than 63 bytes, a non-ASCII label, or a name longer than 255 bytes in wire form (RFC 1035 §2.3.4). A final dot is accepted. `answer(id, msg)` returns the first A record for that id, skipping CNAMEs before it.

`read_query(packet)` reads an uncompressed A/IN query in the format emitted by `query`, returning the transaction ID and host name without a final dot. `build_response(id, name, ip)` builds a matching response with one A/IN record from a packed IPv4 address. Use a 16-bit ID for exact round trips.

Use `Pure.query`, `Pure.answer`, `Pure.nameserver`, `Pure.nameservers`, `Pure.hosts`, and `Pure.resolve.literal` for pure operations. These definitions moved out of `dns.bend`. Resolver IO entry points stay in `dns.bend`.

`resolve(host)` returns the first address. `resolve.all(host)` returns every address in OS order, IPv6 and IPv4. A literal IP and `localhost` (`::1`, then `127.0.0.1`) do not call the OS. Other names use `getaddrinfo`.

`resolve.pure` and `resolve.all.pure` check `/etc/hosts`, then the first three nameservers in `/etc/resolv.conf`. `resolve.at(host, ns)` asks one server. A silent server is two attempts of 5 seconds, then the next server. The UDP path still asks for A records only.

This package imports `bend-kit-wire@0.4.10.0` and `bend-kit-bytes@0.4.4.0`.

The pure codec laws cover query admission, query and response round trips, response header validation, and bounded cursor reads. They do not cover the resolver IO in `effs/dns.c` or `effs/dns.js`.

`check.bend` checks packet parsing and resolves `0:0:0:0:0:0:0:1` through `resolve.all.os`. It requires the OS resolver to return `::1`. This bypasses the literal fast path and needs no public DNS service or IPv6 route.

CI compiles and runs this acceptance program as native code and JavaScript on Linux x64 and macOS arm64. Both lanes use the pinned Bend compiler. The JavaScript lane uses the workflow's pinned Bun.

| def | returns |
|---|---|
| `hosts.all(+name: String, text: String) -> List<&2, String>` | All matching addresses from hosts-file text, in file order. Pass a lowercase name. |
