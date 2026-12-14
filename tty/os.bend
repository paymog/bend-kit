import Base
import ./tty.bend as Tty

# Standard output is a terminal.
def stdout_tty() -> IO(Bool):
  import "./effs/tty.c"
  import "./effs/tty.js"

# Terminal columns and rows; None when stdout is not a terminal or its size is unavailable.
def size() -> IO(Maybe<&1, U32 & U32>):
  import "./effs/tty.c"
  import "./effs/tty.js"

# Automatic styling is enabled only for a terminal without NO_COLOR.
def color_enabled() -> IO(Bool):
  import "./effs/tty.c"
  import "./effs/tty.js"

def auto_style(code: U32, text: String) -> IO(String):
  do IO<String>:
    enabled : Bool <- color_enabled()
    return Tty.style(enabled, code, text)
