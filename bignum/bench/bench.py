import sys
import time

_, op, count, s, t = sys.argv
n, x, y = int(count), int(s), int(t)
chk = 0
t0 = time.perf_counter()
if op == "mul":
    for _ in range(n):
        chk += x * y % 10000
elif op == "div":
    for _ in range(n):
        q, r = divmod(x, y)
        chk += q % 10000 + r % 10000
elif op == "read":
    for _ in range(n):
        chk += int(s) % 10000
else:
    for _ in range(n):
        chk += ord(str(x)[0])
print(f"{op}\t{(time.perf_counter() - t0) * 1e3:.3f}\t{chk}")
