# Checker failures and fixes

These failures came from proving headline laws with Bend 2.0.40 and 2.0.41. A checker stack overflow is a known limit (bendlang/bend#1071). Fix the proof; a larger stack only moves the failure to CI.

## Find the failing def

1. **Prefix.** Check the file with every def after line N removed. Move N until you find the first def that fails.
2. **Probe arguments.** In that def, replace one argument at a time with `?TODO`. When the check passes, the replaced argument is the trigger.
3. **Minimize.** Cut the trigger down to a file of a few lines. For example, this overflows when `through` is the identity:

   ```
   def witness(+n: Nat, h: N.lt(through(n), L.pow2(35n))) -> N.lt(n, L.pow2(35n)): h
   ```

4. **Suspect the error message.** The checker can overflow while it prints an error whose context holds `2^15` or `2^32`. A wrong rewrite direction can look like a stack overflow. Stub the rest of the def to see the real error.

## Stack overflow: a large number unfolds

**Symptom:** "the machine stack overflowed", often only on Linux.

**Cause:** two terms are equal but written differently, and the checker unfolds a large `Nat` to compare them: `pow2(35n)`, `U32.to_nat(4294967295)`, `32768n`, a 5169-step `Nat` subtraction.

**Fixes,** in the order to try them:

1. Keep the bounded expression syntactically identical at the call site. Project the state, then transport the result by its reconstruction equality (bits, #1450).
2. Transport explicitly with `Equal.cong`, `Equal.trans`, or `N.zero_add`. Do not let the checker convert `Nat.add(0n, b)` to `b` (f64, #1901).
3. Make the constant a parameter: the radix, cap, modulus, or word bound. Specialize it outside the proof (bignum radix 10000, time radix 10^9, the f64 rank cap).
4. Write a term in the exact shape the code uses. `U32.to_nat(U.exp_word(t))` checked; the definitionally equal `M.exponent(t)` overflowed.
5. Prove a fact about a literal power at its exact shape, such as `pow2(21n)`. Then transport it through a helper that takes the exponent as a parameter.
6. Compare a word-level bound (a `U32` comparison) instead of its `Nat` image, so that the `U32` maximum does not unfold.

## Stack overflow: a large composition

**Symptom:** two lemmas check alone, but one def that calls both overflows.

**Fixes:**

- Give each fact its own small def. Pass equalities as parameters; do not recompute them.
- Split the dependent witness out of the large term.
- Apply a function inline instead of binding its result with an inferred `let`.
- Transport without an ascribed type, or give the rewrite a small explicit motive.

## A match does not reduce

**Symptom:** a goal is stuck at a `match` on a `U32` literal with a default branch, or at the catch-all of an imported function.

**Cause:** Bend does not reduce a default branch for a symbolic value, even when the proof matches on the same pattern.

**Fixes:** dispatch on `Bool` tests such as `U32.is_eq(c, 93)` in the shipped code, or split the cases explicitly in the proof. Put tag dispatch before body decoding, as postgres does.

## A check stalls

**Symptom:** a check runs for minutes and times out, for example while it normalizes `Div.go(68, ...)`.

**Fixes:** keep the computed value opaque. Carry the output plus an equality to the native loop in a certificate. If that fails, make the shipped call site the continuation that the proof dispatches on (a runtime change that keeps behavior, as in f64 #1887).

## Memory and kernel fuel

- **Large tables.** f64 certified 701 cache rows in ten files of 70 rows, each checked alone. Range lemmas then import one chunk each. The combined file passed in 184 s at 2.94 GiB.
- **Imports cost.** The kernel checks imported proofs again. A file that imports many heavy proofs costs their sum.
- **Out of kernel fuel at a fixture.** `--verdict` can stop at a large RFC vector that is not your proof. Check the law files separately.
- **Memory limit.** Stop a check that grows past the limit in AGENTS.md "Memory". Split the file before you run it again.

## Elaboration errors

- **Quantity mismatch, or a crash in `term_higher`.** Eta-expand a function that you pass where an affine function is expected: `n => max(last, top, n)`, or `Packed.parity` passed to `Equal.cong`.
- **"cannot infer" on a nested pattern over affine pairs.** Destructure one level per def.
- **Template binders.** `~` binders come first, and a template argument cannot depend on runtime values. Pass a `Data` environment instead of closing a template over runtime lists.
- **Erased values.** A live def cannot match an erased value. Keep the value live, or prove the claim over a copy.
- **Template aliases.** An alias of a template lambda can cause a mismatch between the TypeScript checker and BendTT. Write the exact lambda syntax.
- **Runtime-dependent templates.** BendTT has a known limit here (parse `bind_left_identity`), so an aggregate `--verdict` fails at that law. Check each law file with `--verdict` separately.
