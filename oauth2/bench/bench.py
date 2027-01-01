"""OAuth2 benchmark in Python: hashlib + base64 for PKCE, json for the token response (see README.md)."""
import base64, hashlib, json, sys, time

N = 10_000
if sys.argv[1] == "pkce":
    v = b"dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk"
    t0 = time.perf_counter()
    for _ in range(N):
        v = base64.urlsafe_b64encode(hashlib.sha256(v).digest()).rstrip(b"=")
    t1 = time.perf_counter()
    print(f"pkce\t{(t1 - t0) * 1000:.3f}\t{v.decode()}")
    sys.exit()

body = ('{"access_token":"' + "A" * 1024 + '","token_type":"Bearer","expires_in":3600,'
        '"refresh_token":"tGzv3JOkF0XG5Qx2TlKWIA","scope":"openid profile email"}').encode()
op = sys.argv[1]
good, last = 0, None
t0 = time.perf_counter()
for _ in range(N):
    t = json.loads(body)
    if not t.get("access_token"):
        continue
    if op == "token":
        if t["token_type"].lower() != "bearer":
            continue
        t = dict(access_token=t["access_token"], token_type=t["token_type"],
                 refresh_token=t.get("refresh_token") or "", scope=t.get("scope", ""),
                 expires_in=int(t["expires_in"]))
    good, last = good + 1, t
t1 = time.perf_counter()
print(f"{op}\t{(t1 - t0) * 1000:.3f}\t{good} {len(last['access_token'])} {last['refresh_token']} {last['scope']} {last['expires_in']}")
