---
name: headline-laws
description: Writes and proves headline laws for a bend-kit package. It finds counterexamples, picks the domain, layers the proof over the shipped code, and lands it. Use when you add or replace laws in a LAWS.bend, prove a law in PROOF.bend or a *-proof.bend file, or when the Bend checker overflows, stalls, or runs out of memory.
---

# Headline laws

AGENTS.md "Laws and proofs" says what a headline law is and which laws not to write. This skill says how to prove one and merge it. A headline law is usually many proof layers over several PRs, not one def. Plan for that from the start.

## Steps

### 1. Audit

- Read the issue, the package's `LAWS.bend`, and the shipped functions that the laws call.
- Put each existing law in one class: headline, spec vector, fixture, or fake (the "Do not write these laws" list in AGENTS.md).
- Pick one to three headline shapes from AGENTS.md. Write a draft statement for each that calls the shipped functions.

Done when every existing law has a class and each headline has a draft statement.

### 2. Break the statement before you prove it

A first draft is often false. In the December 2026 law work, 27 of 62 package issues needed a restricted domain or a corrected headline. Look for a counterexample first. It costs minutes. A proof of a false law costs days and then fails.

Check each candidate input as a concrete law with `bend --verdict` against the shipped code:

- **U32 wrap.** A list of 2^32 + 1 elements has U32 length 1, so the shuffle returned one element. 715827883 `\b` characters made the JSON writer's count wrap to 4.
- **Non-scalar text.** `Chr{55296}` (U+D800) is constructible, but it does not survive UTF-8.
- **Noncanonical buffers.** `Bytes.Bytes{0, ALeaf{1}}` decodes back as `Bytes.new(0)`.
- **Raw constructors the parser never makes.** `Num{"x"}`, a map not built by `Map.set`, `BigInt{True, []}`, a heap with a cached size of 0, a `Grant` that the pool did not issue.
- **Two values with one rendering.** `Str{"42"}` and `Num{42}` in logfmt. The varints `08 80 00` and `08 00` in protobuf.
- **Precision the format drops.** Fractional seconds in an HTTP date. `Rational{2,4}` reads back as `1/2`.
- **Edges.** Empty input, zero, the maximum, a power-of-two boundary. The f64 printer bug was at 2^-24.

When the law is false:

1. Post the checked counterexample on the issue. Put it in a comment beside the law.
2. Pick the smallest change that keeps the law useful:
   - **Restrict the domain** with a predicate that a caller can check: canonical `Bytes`, valid Unicode scalars (`scalars` in `encoding/utf8-spec.bend`), representable size (`len + 3 < 2^32` for a packed buffer), canonical maps, a wire-valid record, a regex that compiled.
   - **Weaken the conclusion** to what the code promises: compare projections or decoded values, not raw structure. State normalization, `decode(encode(decode(b))) == decode(b)`, not byte identity. Ignore diagnostic text.
   - **Fix the code** when the code is wrong, not the law. The f64 printer fix (#1886) came from a failed `read_show` proof.
3. Every hypothesis must hold for real inputs. A hypothesis that assumes the result, or that no input meets, makes the law vacuous.

Done when each headline has survived the inputs above and each restriction has a recorded counterexample.

### 3. Plan the layers

Prove bottom-up from what the shipped code does. The usual layers, in order:

1. **Primitives.** Packed word reads, cursor advance, slices, and the exact wire image that the encoder writes.
2. **One step.** Each branch of the loop or state machine, against the reference or model.
3. **Fuel.** Production fuel is enough: derive it from the input length and prove that each step makes strict progress. Extra fuel does not change a reached result.
4. **The whole run,** by induction on fuel or input.
5. **The public entry point,** with its real wrappers and dispatch.

Plans by shape:

- **Chunking.** Compare the incremental parser with itself on one joined input. Prove prefix stability (a delimiter found stays found after an append) and fuel independence once paused. Then fold over the reads.
- **Round trip.** Prove `decode(encode(v))` on the canonical, representable domain. Then prove that `decode` rejects or normalizes everything else.
- **Two implementations agree.** Walk both in lockstep with one fuel induction and one shared invariant.
- **Affine values observed twice** (arrays, buffers). Reify a copyable view with `lemmas/array.bend::snapshot`, prove the claim over the view, and transport it back.

Put each layer in its own `<pkg>/<topic>-proof.bend`. Each file must check alone.

Done when the plan names every file and the lemma that each file exports.

### 4. Prove one file at a time

- Check a file alone before another file imports it.
- While editing a layer, use `scripts/check-cached.sh <pkg>/<topic>-proof.bend`. It sets the stack limit, timeout, and Bend lock. Do not wrap it in another `flock`.
- Finish each layer with the uncached kernel check:

  ```bash
  (ulimit -s 6144; timeout 300 bend <pkg>/<topic>-proof.bend --verdict)
  ```

  When several agents share the machine, wrap the command in `flock /tmp/bend-kit-bend.lock`.
- A layer is done only when `--verdict` prints `ALL PROOFS CHECK`.
- When the checker overflows, stalls, or runs out of memory, read [checker.md](checker.md). Change the proof before you run the check again. A larger stack only moves the failure to CI.
- Commit and push each checked layer. Merge checked layers as proof-only PRs with `Refs #<issue>`, so that other work can import them.
- After each work session, post a checkpoint comment on the issue: what checks, the first failing def, and the next step.

Done when every planned file passes `--verdict` with the 6144 KiB stack.

### 5. Register and land

1. Add the law to `LAWS.bend` and its proof to `PROOF.bend`. The proof calls the top layer.
2. Delete each fixture that the law covers. Keep one copy of each RFC or spec vector, and keep the cases that the law does not reach, such as rejection and alternate syntax. The kept cases go in `fixtures.bend`. Move every-split and large vectors to `check.bend`.
3. Run `scripts/check.sh <pkg>`. It must print `ALL PROOFS CHECK`.
4. If you changed a published file, follow AGENTS.md: bench before and after, `VERSION`, `CHANGELOG.md`, pins, and the re-pin issue.
5. Open one PR per headline law. Merge it only when CI is green on that exact head. A red proof check is a real overflow near the stack limit: reproduce it with the 6144 KiB stack and fix it. A rerun that passes is luck, and `main` breaks later.

Done when the PR has merged. After the last headline, confirm that the issue closed.

## Reuse across packages

- Import a sibling's proof files by relative path, such as `../bytes/slice-proof.bend`. The hub refuses `../` imports, so a published file never imports them.
- A package whose public types come from the hub sees other types than the sibling's local proofs. Restate the laws you need in the sibling's hub mirror (`bytes/hub-proof.bend`, or the generated `json/hub-proof.bend`) and import that.
- When an import pulls in a whole `LAWS.bend`, move the model defs into a law-free module, as `bytes/buffer-model.bend` does, and import that module.

## When the proof needs a runtime change

Sometimes the checker cannot see through the shape of the shipped code. A change of shape is allowed when it keeps behavior, a bench shows no regression, and a checked proof shows that the change removes the blocker. Examples:

- f64 named its reader continuations, so the proof can dispatch on them (#1887, #1897).
- postgres moved its tag dispatch before body decoding.
- zlib replaced a `32768n` fuel literal with `n + 1`.
