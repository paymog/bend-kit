# Observe bounded JSON batches beside ordinary HTTP and a real timed socket read.
import Base
import ./camber.bend as C
import ./json_progress_probe.bend as JsonProgress
import ./json_disposal_control.bend as JsonDisposal
import ./interface_check.bend as Registry
import ../http/http.bend as Http
import ../http/pure.bend as Pure
import ../http/context_probe.bend as Transport
import bend-kit-time@0.6.4.0/time.bend as Time
import bend-kit-wire@0.4.10.0/wire.bend as Wire
import ./probe_stdout.bend as Stdout

type Context is Data:
  Context{mode: String, ready: Chan(Unit), go: Chan(Unit)}

def work(mode: String, body: Pure.Body, started: Time.Duration) -> IO(Pure.Res):
  match mode:
    case "yield":
      do IO<Pure.Res>:
        IO.sleep(500)
        JsonProgress.result(True{}, started)
    case "json-dispose":
      JsonDisposal.work(body, started)
    case _:
      JsonProgress.work("json", body, started)

def run_work(context: Context, body: Pure.Body) -> IO(Pure.Res):
  Context{mode, ready, go} = context
  do IO<Pure.Res>:
    bodies0 : Chan(Pure.Body) <- Chan.new(Pure.Body, 1)
    +bodies : Chan(Pure.Body) = bodies0
    queued : Result<&1, &1, Pure.Body, Unit> <- Chan.send(Pure.Body, bodies, body)
    Registry.require(Result.is_done(&1, &1, Pure.Body, Unit, queued), "body queue closed")
    IO.print("CPU_ARMED")
    armed : Result<&1, &1, Unit, Unit> <- Chan.send(Unit, ready, Unit{})
    Registry.require(Result.is_done(&1, &1, Unit, Unit, armed), "ready queue closed")
    # IO.join closes its channel; every worker shares this gate.
    C.receive(Unit, go)
    IO.print("CPU_BEGIN")
    Stdout.flush()
    started : Time.Duration <- Time.mono()
    received : Pure.Body <- IO.join(Pure.Body, bodies)
    work(mode, received, started)

def handler(context: Context, request: Pure.Req) -> IO(Pure.Res):
  Pure.Req{method, path, headers, body} = request
  match path:
    case "/cpu":
      run_work(context, body)
    case _:
      do IO<Pure.Res>:
        IO.print("ORDINARY_HANDLED")
        return Pure.Res{200, Pure.empty(), Pure.from_string("ok")}

def wait_ready(count: Nat, +ready: Chan(Unit)) -> IO(Unit):
  match count:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+rest:
      do IO<Unit>:
        C.receive(Unit, ready)
        wait_ready(rest, ready)

def release(count: Nat, +go: Chan(Unit)) -> IO(Unit):
  match count:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+rest:
      do IO<Unit>:
        sent : Result<&1, &1, Unit, Unit> <- Chan.send(Unit, go, Unit{})
        Registry.require(Result.is_done(&1, &1, Unit, Unit, sent), "release queue closed")
        release(rest, go)

def start(mode: String, +count: Nat, +ready: Chan(Unit), +go: Chan(Unit), timer: Chan(Unit), setup: Listener & Chan(Unit)) -> IO(Unit):
  (listener, deadline_done) = setup
  do IO<Unit>:
    requests : List<Chan(Unit)> <- Transport.accept.configured(~Context, ~handler, Nat.add(count, 1n), Context{mode, ready, go},
      Pure.ServerConfig{"127.0.0.1", 0, 1048576, 65536, 128, 128, 128, 180000, 180000, 180000, 180000}, listener)
    wait_ready(count, ready)
    IO.print("BATCH_ARMED")
    timer_ready : Result<&1, &1, Unit, Unit> <- Chan.send(Unit, timer, Unit{})
    Registry.require(Result.is_done(&1, &1, Unit, Unit, timer_ready), "timer queue closed")
    IO.sleep(50)
    release(count, go)
    Transport.join(requests)
    IO.join(Unit, deadline_done)
    Chan.close(Unit, ready)
    Chan.close(Unit, go)
    IO.print("SERVER_DONE")

def listening(bound: Listener & U32, mode: String, count: Nat, ready: Chan(Unit), go: Chan(Unit), +timer: Chan(Unit)) -> IO(Unit):
  (listener, port) = bound
  do IO<Unit>:
    IO.print("READY " ++ U32.show(port))
    first : Listener & Result<&1, &1, U32 & String, Socket> <- TCP.accept(listener)
    setup : Listener & Chan(Unit) <- JsonProgress.accepted(first, timer)
    start(mode, count, ready, go, timer, setup)

def serve(mode: String, +count: U32, port: U32) -> IO(Unit):
  do IO<Unit>:
    Registry.require(U32.is_gt(count, 0) && U32.is_le(count, 126), "invalid batch count")
    ready0 : Chan(Unit) <- Chan.new(Unit, count)
    go0 : Chan(Unit) <- Chan.new(Unit, count)
    timer0 : Chan(Unit) <- Chan.new(Unit, 1)
    +ready : Chan(Unit) = ready0
    +go : Chan(Unit) = go0
    +timer : Chan(Unit) = timer0
    bound : Listener & U32 <- IO.try(Listener & U32, Wire.listen("127.0.0.1", port))
    listening(bound, mode, U32.to_nat(count), ready, go, timer)

def numbers(mode: String, count: Maybe<&2, U32>, port: Maybe<&2, U32>) -> IO(Unit):
  match count:
    case None{}:
      IO.die(Unit, 1, "invalid count")
    case Some{n}:
      match port:
        case None{}:
          IO.die(Unit, 1, "invalid port")
        case Some{p}:
          serve(mode, n, p)

def args(values: List<&1, String>) -> IO(Unit):
  match values:
    case program <> mode <> count <> port <> Nil{}:
      numbers(mode, U32.read(count), U32.read(port))
    case _:
      IO.die(Unit, 1, "usage: json_aggregate_probe <json|yield|json-dispose> <count> <port>")

def main() -> IO(Unit):
  do IO<Unit>:
    values : List<&1, String> <- IO.args()
    args(values)
