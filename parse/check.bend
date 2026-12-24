import Base
import ./parse.bend as P
import ./json.bend as J
import bend-kit-json@0.8.0.0/json.bend as Json
import bend-kit-encoding@0.6.0.0/encoding.bend as Enc
import ./fixtures.bend as Fx

def show(r: P.Res<J.Val>) -> IO(Unit):
  match r:
    case P.Ok{v, c}:
      IO.print(Enc.utf8.decode(Json.encode.bytes(J.to_json(v))))
    case P.Err{o, w}:
      IO.print("expected " ++ w ++ " at " ++ U32.show(o))

def main() -> IO(Unit):
  do IO<Unit>:
    show(J.parse.res("null"))
    show(J.parse.res(" true "))
    show(J.parse.res("[]"))
    show(J.parse.res("{}"))
    show(J.parse.res("-12.5e+3"))
    show(J.parse.res("\"hi\\n\\u00e9\""))
    show(J.parse.res("null x"))
    show(J.parse.res("{\"b\":[1,{\"c\":null}],\"a\":true}"))
    show(J.parse.res("[1,]"))
    show(J.parse.res("{\"a\" 1}"))
    Fx.run()
