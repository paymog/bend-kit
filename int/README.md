# int

Fixed-width integers: `U8`, `U16`, `U64`, `I32`, and `I64`. Each has wrapping, checked, and saturating arithmetic, and text in radix 2 to 36.

```bend
import bend-kit-int@0.3.3.0/int.bend as Int
```

`U8`, `U16`, and `I32` are wrappers over Base `U32` and run at native speed. `U64` and `I64` hold two `U32` halves, `W64{hi, lo}`, with the value `hi * 2^32 + lo`. Build one from its halves with `Int.U64{Int.W64{hi, lo}}`. Division uses native arithmetic for divisors that fit in 32 bits and 32 binary steps for larger divisors.

`U64.show` and `U64.read` use decimal text. `U32.show_radix` clamps the radix to 2..36. `U32.read_radix` rejects a radix outside that range. Checked division returns `None` for division by zero. The wrapping forms have neither `checked_` nor `saturating_` in their names.

`bytes` imports this package for `get.u64be` and `get.u64le`. When you read those values, import the same `int` version as your `bytes` release.

| def | result |
|---|---|
| `U64.checked_add(a: U64, b: U64)` | `Maybe<&2, U64>`; `None` if the sum overflows. |
| `I64.from_i32(a: I32)` | `I64`; the same value, sign-extended. |
