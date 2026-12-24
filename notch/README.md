# notch

Leveled logging. A logger holds a minimum level, logfmt or JSON-lines format, and contextual fields.

```bend
import bend-kit-notch@0.7.0.0/notch.bend as Notch
import bend-kit-notch@0.7.0.0/io.bend as Output
```

```bend
def main() -> IO(Unit):
  lg = Notch.with(Notch.text(Notch.Info{}), [Notch.str("svc", "api")])
  Output.info(lg, "up", [Notch.num("port", 8080)])
```

`notch.bend` defines logger types and renders log lines. `text` selects logfmt. `json` selects one JSON object per line. `with` appends fields to later lines. `str`, `num`, and `flag` build fields. `line` returns the text, or `None` when the level is below the minimum.

`io.bend` writes log lines. `debug`, `info`, `warn`, and `error` write to stderr. `file` writes to a `File` and returns the handle. Enabled lines get an RFC 3339 timestamp from the wall clock. A disabled level does not read the clock or render the line.

Import only `notch.bend` to render lines without reading the wall clock. `io.bend` imports `bend-kit-time@0.5.0.0`.

Fields stay in insertion order. Keys are not deduplicated. In JSON output, avoid `time`, `level`, and `msg` as field names. Those are the logger's own keys.
