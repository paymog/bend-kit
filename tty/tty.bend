# Terminal detection, dimensions, ANSI color and Unicode display-width text. Source: https://github.com/paymog/bend-kit/tree/main/tty
import Base
import ./text.bend as Text

# Apply one numeric ANSI SGR code and reset it, or leave the text unchanged.
def style(enabled: Bool, code: U32, text: String) -> String:
  Text.style(enabled, code, text)

# Display columns for Unicode text. Control characters are not terminal cursor movements.
def width(text: String) -> U32:
  Text.width(text)

# Append spaces until text occupies at least cols display columns.
def pad_right(text: String, cols: U32) -> String:
  Text.pad_right(text, cols)
