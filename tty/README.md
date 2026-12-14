# Terminal text

```bend
import bend-kit-tty@0.2.0.0/tty.bend as Tty
import bend-kit-tty@0.2.0.0/os.bend as TtyOs
import bend-kit-tty@0.2.0.0/text.bend as Text
```

`tty.bend` provides pure style, width, and padding functions. `text.bend` implements these functions and imports `bend-kit-unicode@0.1.0.0/unicode.bend` by name. The proofs import `tty.bend` and do not import `os.bend`.

`os.bend` contains the terminal effects. Use this import for `TtyOs.stdout_tty()`, `TtyOs.size()`, `TtyOs.color_enabled()`, and `TtyOs.auto_style()`.

`TtyOs.stdout_tty()` reports whether standard output is a terminal. `TtyOs.size()` returns `Some{(columns, rows)}` when it can read the size. Otherwise, it returns `None{}`. `TtyOs.color_enabled()` requires a terminal and no `NO_COLOR` variable. An empty `NO_COLOR` also disables automatic color.

`TtyOs.auto_style(31, "error")` applies red ANSI SGR when automatic color is enabled. `Tty.style(True{}, 1, text)` applies bold. `Tty.style(False{}, 1, text)` leaves the text unchanged. Pass an SGR code, not an escape string. Use `Tty.width(text)` and `Tty.pad_right(text, columns)` to align Unicode text by terminal columns.

The width table uses Unicode 17 East Asian Width and grapheme clusters. Ambiguous-width characters count as one column; terminals in CJK locales can render them as two. Tabs and other controls do not model cursor movement. Measure and pad text before applying ANSI styling: `width` does not strip escape sequences.

| Def | Result | Use |
|---|---|---|
| `TtyOs.auto_style(code: U32, text: String)` | `IO(String)` | Apply one SGR code when automatic color is enabled. |

`../scripts/check.sh tty` runs laws and basic runtime checks. `python3 effects_check.py` exercises both native and Bun effects using a redirected pipe, an 80×24 pseudo-terminal and `NO_COLOR`. Run `python3 bench/run.py` for the cross-language checksum and performance comparison.
