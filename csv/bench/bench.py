import csv, io, sys, time

op = sys.argv[1]
if op == "parse":
    data = open("out/doc.csv", "rb").read()
    start = time.perf_counter()
    rows = list(csv.reader(io.StringIO(data.decode("latin-1"), newline="")))
    elapsed = time.perf_counter() - start
    out = "".join("\x1f".join(r) + "\x1f\x1e" for r in rows).encode("latin-1")
else:
    data = open("out/rows", "rb").read().decode("latin-1")
    rows = [r.split("\x1f") for r in data.split("\x1e")]
    start = time.perf_counter()
    buf = io.StringIO(newline="")
    csv.writer(buf, lineterminator="\r\n").writerows(rows)
    out = buf.getvalue().encode("latin-1")
    elapsed = time.perf_counter() - start

h = 0
for c in out:
    h = (h * 31 + c) & 0xFFFFFFFF
print(f"{op}\t{elapsed * 1000:.3f}\t{h}")
