"""Time benchmark: Python (see README.md)."""
import sys
import time
from datetime import datetime, timedelta, timezone

N = 4096
T0 = -2208988800
STEP = 3155761
EPOCH = datetime(1970, 1, 1, tzinfo=timezone.utc)


def stamp(t):
    return (EPOCH + timedelta(seconds=t)).strftime("%Y-%m-%dT%H:%M:%SZ")


seconds = range(T0, T0 + N * STEP, STEP)
if sys.argv[1] == "parse":
    inputs = [stamp(t) for t in seconds]
    start = time.perf_counter()
    chk = sum(int((datetime.fromisoformat(s) - EPOCH).total_seconds()) for s in inputs)
else:
    start = time.perf_counter()
    chk = sum(sum(stamp(t).encode()) for t in seconds)
ms = (time.perf_counter() - start) * 1000
print(f"{ms:.3f}\t{chk & 0xFFFFFFFF}")
