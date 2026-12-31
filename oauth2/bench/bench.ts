// OAuth2 benchmark in JavaScript (Bun and Node): node:crypto for PKCE, JSON.parse for the token response (see README.md).
import { createHash } from "node:crypto";

const N = 10_000;
if (process.argv[2] === "pkce") {
  let v = "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk";
  const t0 = performance.now();
  for (let i = 0; i < N; i++) v = createHash("sha256").update(v).digest("base64url");
  const t1 = performance.now();
  console.log(`pkce\t${(t1 - t0).toFixed(3)}\t${v}`);
} else {
  parse();
}

function parse() {
  type Token = { access_token: string; token_type: string; refresh_token: string; scope: string; expires_in: number };
  const op = process.argv[2];

  const body = new TextEncoder().encode(
    `{"access_token":"${"A".repeat(1024)}","token_type":"Bearer","expires_in":3600,` +
      `"refresh_token":"tGzv3JOkF0XG5Qx2TlKWIA","scope":"openid profile email"}`,
  );
  const dec = new TextDecoder();
  let good = 0;
  let last: Token | null = null;
  const t0 = performance.now();
  for (let i = 0; i < N; i++) {
    const t = JSON.parse(dec.decode(body)) as Token;
    if (!t.access_token) continue;
    if (op === "token") {
      if (t.token_type.toLowerCase() !== "bearer") continue;
      last = {
        access_token: t.access_token,
        token_type: t.token_type,
        refresh_token: t.refresh_token || "",
        scope: t.scope || "",
        expires_in: Number(t.expires_in),
      };
    } else {
      last = t;
    }
    good++;
  }
  const t1 = performance.now();
  if (!last) throw new Error("no token parsed");
  console.log(`${op}\t${(t1 - t0).toFixed(3)}\t${good} ${last.access_token.length} ${last.refresh_token} ${last.scope} ${last.expires_in}`);
}
