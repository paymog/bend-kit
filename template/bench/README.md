# Mustache render benchmark

This times packed UTF-8 rendering on one parsed template against popular Mustache libraries in Rust, JavaScript, and Python.

## Run

```sh
python3 run.py      # 3 runs per variant, median
python3 run.py 5    # 5 runs
```

You need `bend`, `cargo`, `bun`, `node`, and `uv`. Cargo fetches `mustache`, `bun install` fetches `mustache.js`, and `uv` fetches `chevron` on the first run. Binaries go to `out/`, which git ignores. The run takes about 10 seconds. It exits non-zero if a build fails, or if two programs disagree on a checksum.

## The work

The template is a list with a nested section:

```mustache
<ul>
{{#items}}
  <li><a href="{{url}}">{{name}}</a>{{#tags}} [{{.}}]{{/tags}}</li>
{{/items}}
</ul>
```

The context has 200 items. Item `i` has the name `Item i & co`, the URL `/items/i?a=1&b="2"`, and the tags `new` and `<hot>` when `i` is even, or no tags when `i` is odd. Each program builds the context and parses the template before it starts the clock. Then it renders 100 times and sums the output lengths.

Each program prints FNV-1a over one output and the summed length. The checksum is `2909106112`, and the length is `1739100` bytes.

| language | call |
|---|---|
| Bend | `T.render_bytes` on the nodes from `T.parse` |
| Rust | `mustache` 0.9.0: `Template::render_data` on a `compile_str` template and a `MapBuilder` context |
| JavaScript | `mustache.js` 4.2.0: `Mustache.render`, which reuses the template that `Mustache.parse` cached |
| Python | `chevron` 0.14.0: `chevron.render` |

C is left out. It has no standard or very popular Mustache library.

## Results

M4 Pro, macOS, 2026-12-30. Bend 2.0.40, rustc 1.100.1, Bun 1.4.4, Node 24.22.1, Python 3.15.2. Times are medians of five runs from `python3 template/bench/run.py 5`, in ms for 100 renders.

| output | Rust | Bun | Node | Python | Bend |
|---|---:|---:|---:|---:|---:|
| Packed UTF-8 | 4.6 | 8.2 | 10.1 | 83.5 | 26.1 |

The previous packed renderer took 40.5 ms on this machine. The new renderer looks up each context key once and streams clean characters into the UTF-8 accumulator without counting the string first or building a string per character. All runs give checksum `2909106112` and summed length `1739100`. The checksum reads one rendered buffer outside the timer.

## Caveats

- `chevron.render` tokenizes the template on every call. The other libraries render a parsed template.
- `mustache.js` escapes `/`, `` ` ``, and `=` as well. `bench.ts` sets `Mustache.escape` to the same five characters as the others.
- Text nodes and values remain Unicode strings. Parsed line markers tell both renderers where partial indentation belongs. The packed path writes nested partials into the caller's buffer without a separate buffer or trailing-indentation trim. The fixed input has no partials, so these results do not measure partial-heavy workloads.
- Bend times itself with `Time.mono`, a nanosecond clock.
- One machine, one thread.

## Unicode partial workloads

Run `python3 partials.py 5` from this directory. Each workload and output mode runs in a separate process. The runner prints every timing, five-run medians, FNV-1a checksums, and summed UTF-8 lengths as JSON. It rejects missing fields and output that differs from the fixed expected checksums and lengths.

Both workloads render `{{#items}}\n  {{>p}}\n{{/items}}` 100 times. Each item has `x: true`. The outer context has `v: "é猫😀 & <"`.

- **Large:** 16 items. Partial `p` repeats `猫😀 {{v}}\n\n{{{v}}}\n` 128 times.
- **Nested:** 200 items. Partial `p` is `猫\n{{v}}\n\n  {{>q}}\n`. Partial `q` is `😀\n\n{{{v}}}\n`.

These inputs cover blank lines, trailing LF, escaped and raw non-ASCII variables, and composed indentation. Each blank line stays empty. The nested emoji line has four spaces, not six.

| workload | UTF-8 bytes per render | bytes over 100 renders | FNV-1a |
|---|---:|---:|---:|
| Large | 98,304 | 9,830,400 | 3491016133 |
| Nested | 11,600 | 1,160,000 | 715866821 |

Same machine and versions as above. JavaScript uses mustache.js 4.2.0. Python uses Pystache 0.6.8. Each cell is a five-run median in ms for 100 renders.

| workload | Bend packed | Bend text + UTF-8 | Bun | Node | Python |
|---|---:|---:|---:|---:|---:|
| Large | 97.07 | 177.85 | 54.03 | 75.32 | 637.00 |
| Nested | 17.41 | 23.67 | 11.35 | 17.31 | 189.36 |

With the same isolated runner, the previous packed renderer took 142.71 ms for large partials and 22.39 ms for nested partials. All runs match the checksums and UTF-8 lengths above.

### Partial benchmark limits

- All timed paths produce UTF-8 bytes. Bend text includes `Encoding.utf8.encode`; JavaScript includes `TextEncoder`; Python includes `.encode("utf-8")`. FNV-1a runs outside the timer.
- Bend parses all templates before timing. mustache.js caches the root and indented partial templates after the untimed checksum render. Pystache parses the root once but parses indented partials during rendering.
- Chevron 0.14.0 and Rust mustache 0.9.0 were tried, but disagree on these inputs. On the large workload, Chevron adds spaces to blank lines (102,400 bytes, checksum `3253865925`). Rust gives 90,160 bytes and checksum `3918734789`. They are excluded from this comparison, not normalized to hide the differences. The original benchmark still includes both.
- This measures the corrected renderer on one machine. It does not compare the old incorrect indentation algorithm.
