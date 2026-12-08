# jwt

Compact JWS tokens. HS256, HS384, HS512, RS256, and ES256. Claim checks, and JWKS lookup over `hairpin`.

```bend
import bend-kit-jwt@0.18.0.0/jwt.bend as Jwt
import bend-kit-hairpin@0.19.1.1/hairpin.bend as Hairpin
import bend-kit-http@0.45.1.2/pure.bend as HttpPure
```

`jwt.bend` imports that HTTP model module and `bend-kit-crypto@0.2.2.2`. JWKS response boundaries use `HttpPure.Res`. JSON and bytes use the named versions in the entry file. Times in claims are Unix seconds as `U32`, through 2106.

`policy` pins one algorithm. `iss` and `aud` add the claims you require. `verify` rejects `alg` of `none` and any algorithm other than the pin. An HMAC secret must be at least as long as the digest. `sign` and `verify` are `IO` because the signature goes through libcrypto.

A header, claims object, or JWK that repeats a member name at any depth is rejected: `verify` fails with `Malformed`, `sign` with `BadClaim`, and `jwks.parse` skips that key. Names compare after JSON escapes are decoded.

`verify.jwks` fetches or reuses a JWKS document through the `Hairpin.Client` and returns that client beside the result. `jwks.parse` reads a JWKS body you already have.

`check.bend` verifies the RFC 7515 A.1 HS256 vector at time `1300819000`.

`pure.bend` holds the shared encoding, parsing, claim checks, and JWKS key selection. The laws import this module so the proof gate has no foreign effects. `jwt.bend` preserves the runtime API and maps its public types at the boundary.

## Laws

`LAWS.bend` states five universal laws, proved in `spec-proof.bend` and `b64u-proof.bend`:

- `alg_pinned`: when `inspect` passes a token, its header's `alg` is the pinned alg's name. No alg is named `none`, so an unsigned token never passes.
- `inspect_spec`: `inspect` passes exactly the tokens that parse and meet the RFC 7519 claim spec in `LAWS.bend`: exp, nbf, and iat compared as naturals with leeway, and iss and aud as the policy asks.
- `b64u_roundtrip`: `unb64u(b64u(b)) == Some{b}` for every canonical buffer whose base64 length fits a `U32`.
- `b64u_canonical`: what `unb64u` decodes encodes back to the same text, so it accepts only the text `b64u` makes.
- `b64u_alphabet`: `b64u` writes only the RFC 4648 §5 alphabet, with no `=` padding.

The proofs cover the pure half. Signatures go through libcrypto, which `check.bend` exercises.
