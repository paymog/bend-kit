# Hash benchmark in Python (see README.md). run.py sets PYTHONHASHSEED=0, which makes hash(bytes) SipHash-1-3 with a zero key.
import sys, time, zlib

op = sys.argv[1]


def run(name, width, f):
    t0 = time.perf_counter()
    h = f()
    t1 = time.perf_counter()
    print(f"{name}\t{(t1 - t0) * 1000:.3f}\t{h:0{width}x}")


def repeat_crc(data):
    h = 0
    for _ in range(100000):
        h = zlib.crc32(data)
    return h


if op != "matrix":
    n = 16 if op == "crc32_short" else 16777213
    buf = bytes(i % 251 for i in range(n))
    if op == "crc32":
        run(op, 8, lambda: zlib.crc32(buf))
    elif op == "crc32_short":
        run(op, 8, lambda: repeat_crc(buf))
    elif op == "adler32":
        run(op, 8, lambda: zlib.adler32(buf))
    elif op == "siphash13":
        run(op, 16, lambda: hash(buf) & (2**64 - 1))
    sys.exit()


for pattern in ("zero", "incrementing", "mixed"):
    for length in (0, 1, 3, 4, 7, 8, 15, 16, 17, 31, 32, 33):
        data = bytes(
            0 if pattern == "zero" else i if pattern == "incrementing"
            else ((i * 73 + 19) ^ (i * i * 11)) & 255
            for i in range(length)
        )
        run(f"crc32_{pattern}_{length}", 8, lambda: repeat_crc(data))
