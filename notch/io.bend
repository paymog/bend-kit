import Base
import ./notch.bend as Notch
import bend-kit-time@0.3.0.6/time.bend as Time

def stamp(lg: Notch.Logger, lvl: Notch.Level, msg: String, fs: List<&2, Notch.Field>) -> IO(String):
  do IO<String>:
    i : Time.Instant <- Time.now()
    return Notch.render(lg, Time.rfc3339(i), lvl, msg, fs)

def log.if(on: Bool, lg: Notch.Logger, lvl: Notch.Level, msg: String, fs: List<&2, Notch.Field>) -> IO(Unit):
  match on:
    case True{}:
      do IO<Unit>:
        s : String <- stamp(lg, lvl, msg, fs)
        IO.print_err(s)
    case False{}:
      IO.pure(Unit, Unit{})

# Writes the line to stderr, stamped with the wall clock in RFC 3339. Below the logger's level, it reads no clock.
def log(+lg: Notch.Logger, +lvl: Notch.Level, msg: String, fs: List<&2, Notch.Field>) -> IO(Unit):
  log.if(Notch.enabled(lg, lvl), lg, lvl, msg, fs)

# Write a stamped line and newline to a File; the returned handle must be kept or closed.
# Below the logger's level, returns the same handle and Done without a clock read or write.
def file.if(on: Bool, h: File, lg: Notch.Logger, lvl: Notch.Level, msg: String,
  fs: List<&2, Notch.Field>) -> IO(File & Result<&1, &1, U32 & String, Unit>):
  match on:
    case True{}:
      do IO<File & Result<&1, &1, U32 & String, Unit>>:
        s : String <- stamp(lg, lvl, msg, fs)
        File.write(h, s ++ "\n")
    case False{}:
      IO.pure(File & Result<&1, &1, U32 & String, Unit>, (h, Done{Unit{}}))

def file(h: File, +lg: Notch.Logger, +lvl: Notch.Level, msg: String,
  fs: List<&2, Notch.Field>) -> IO(File & Result<&1, &1, U32 & String, Unit>):
  file.if(Notch.enabled(lg, lvl), h, lg, lvl, msg, fs)

def debug(lg: Notch.Logger, msg: String, fs: List<&2, Notch.Field>) -> IO(Unit):
  log(lg, Notch.Debug{}, msg, fs)

def info(lg: Notch.Logger, msg: String, fs: List<&2, Notch.Field>) -> IO(Unit):
  log(lg, Notch.Info{}, msg, fs)

def warn(lg: Notch.Logger, msg: String, fs: List<&2, Notch.Field>) -> IO(Unit):
  log(lg, Notch.Warn{}, msg, fs)

def error(lg: Notch.Logger, msg: String, fs: List<&2, Notch.Field>) -> IO(Unit):
  log(lg, Notch.Error{}, msg, fs)
