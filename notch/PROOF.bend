import Base
import ./notch.bend as Notch
import ./LAWS.bend as Laws

import ./json-roundtrip-proof.bend as Roundtrip

def Laws.text_quote():
  {==}

def select(on: Bool, lg: Notch.Logger, t: Maybe<&2, String>, lvl: Notch.Level, msg: String, fields: List<&2, Notch.Field>) ->
    {Notch.line.if(on, lg, t, lvl, msg, fields) ==
      Bool.pick(Maybe<&2, String>, on, Some{Notch.render(lg, t, lvl, msg, fields)}, None{}) : Maybe<&2, String>}:
  match on:
    case False{}: {==}
    case True{}: {==}

def Laws.line_filter(lg, t, lvl, msg, fields):
  select(Notch.enabled(lg, lvl), lg, t, lvl, msg, fields)

def Laws.json_roundtrip(min, ctx, t, lvl, msg, fs, lim, upper, ht, hm, hf, size):
  Roundtrip.line(min, ctx, t, lvl, msg, fs, lim, upper, ht, hm, hf, size)
