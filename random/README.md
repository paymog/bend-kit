# random

A seeded xoshiro128** generator. Unbiased ranges, `F32` in `[0, 1)`, and Fisher-Yates shuffles. Not for cryptography. Secrets use `crypto`'s `random.words`.

```bend
import bend-kit-random@0.2.0.0/random.bend as Rand
```

```bend
def show(r: U32 & Rand.Rng) -> IO(Unit):
  (n, next) = r
  IO.print(U32.show(n))

def main() -> IO(Unit):
  show(Rand.below(10, Rand.seed(42)))
```

`seed` builds an `Rng`. The state must not be all zeros. `next`, `below`, `range`, `unit`, and `shuffle` return the drawn value beside the next `Rng`. Pass that `Rng` on. The same seed draws the same stream. No OS entropy enters those functions.

`random.bend` contains the seeded generator. The laws and proofs import no OS effects.

To seed a generator from the OS, import `os.bend`:

```bend
import bend-kit-random@0.2.0.0/os.bend as RandomOs
```

`RandomOs.entropy` reads four `U32` words through `effs/random.c` or `effs/random.js`. The native effect uses `getentropy`. `RandomOs.from_os` uses these words to build a `Rand.Rng`. Proofs do not cover host code.

| def | result |
|---|---|
| `from_state(a: U32, b: U32, c: U32, d: U32)` | `Rng`; uses the supplied state, or `seed(0)` if all four words are zero. |
