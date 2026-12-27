# Process benchmark

This package has no pure hot path. Process creation, the OS, and the child take most of the time. The one cost that the package controls is the move of stdin and output between Bend and the pipes, so this bench times that.

## Run

```sh
bend process/bench/bench.bend -o out && /usr/bin/time -l ./out   # -v on Linux
```

## Input

The program sends 1 MiB through `/bin/cat` with `run`, and sends the output again, 20 times. Then it prints the sum of the bytes: `133693440`. Other languages are left out, because a comparison would mainly measure the OS and `cat`.

## Results

M4 Pro, macOS arm64, 2026-12-27, Bend 2.0.40. Best of three runs. The machine was under load, so CPU cycles and user time are steadier than elapsed time. The figures leave out the time of the child.

| version | million cycles | user s | peak memory MB |
|---|---:|---:|---:|
| process 0.7.0.0 | 549.4 | 0.14 | 25.8 |
| process 0.8.0.0 | 129.7 | 0.02 | 8.8 |

Before 0.8.0.0, stdin and both outputs crossed the effect as a `String`, one list cell for each byte. Now they cross as packed words, four bytes to a word. Most of the time that is left is system time for the pipes.
