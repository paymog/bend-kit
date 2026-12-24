# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./pure.bend as Llm
import ./sse.bend as Sse
import bend-kit-json@0.8.0.0/json.bend as Json
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def show.err(e: Llm.Err) -> String:
  match e:
    case Llm.ErrApi{status, body}:
      "ErrApi " ++ U32.show(status) ++ " " ++ body
    case Llm.ErrReply{body}:
      "ErrReply " ++ body

def show.ev(e: Llm.Ev) -> String:
  match e:
    case Llm.EText{s}:
      "EText " ++ s
    case Llm.EEnd{}:
      "EEnd"
    case Llm.EFail{e}:
      "EFail " ++ show.err(e)
    case Llm.ESkip{}:
      "ESkip"

def show.reply(r: Result<&1, &1, Llm.Err, Llm.Reply>) -> String:
  match r:
    case Fail{e}:
      show.err(e)
    case Done{Llm.Reply{id, model, text, stop, input, output}}:
      "Reply " ++ id ++ "|" ++ model ++ "|" ++ text ++ "|" ++ stop ++ "|" ++ U32.show(input) ++ "|" ++ U32.show(output)

def show.strs(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{h, t}:
      "[" ++ h ++ "]" ++ show.strs(t)

def show.u32(m: Maybe<&2, U32>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some " ++ U32.show(x)

def show.json(v: Json.Val) -> String:
  Bytes.to_string(Json.encode.bytes(v))

def b(+s: String) -> Bytes.Bytes:
  Bytes.from_string(s)

# ---- SSE

# Pauses keep the pending event, so a zero budget cannot discard it.
def drain_step(r: (Sse.Reader & Sse.Next) & List<&1, Sse.Message>) ->
  (Sse.Reader & Sse.Next) & List<&1, Sse.Message>:
  ((rd, n), acc) = r
  match n:
    case Sse.Got{e}:
      (Sse.next(rd), Con{e, acc})
    case Sse.Want{}:
      ((rd, Sse.Want{}), acc)

def drain_resume(f: Nat, r: (Sse.Reader & Sse.Next) & List<&1, Sse.Message>) ->
  (Sse.Reader & Sse.Next) & List<&1, Sse.Message>:
  match f:
    case 0n:
      r
    case 1n+g:
      drain_resume(g, drain_step(r))

def drain_finish(r: (Sse.Reader & Sse.Next) & List<&1, Sse.Message>) ->
  Sse.Reader & List<&1, Sse.Message>:
  ((rd, n), acc) = r
  (rd, acc)

def drain(f: Nat, r: Sse.Reader & Sse.Next, acc: List<&1, Sse.Message>) -> Sse.Reader & List<&1, Sse.Message>:
  match f:
    case 0n:
      (rd, n) = r
      (rd, acc)
    case 1n+g:
      (rd, n) = r
      match n:
        case Sse.Got{e}:
          drain(g, Sse.next(rd), Con{e, acc})
        case Sse.Want{}:
          (rd, acc)

def feed_drain(r: Sse.Reader, acc: List<&1, Sse.Message>) -> Sse.Reader & List<&1, Sse.Message>:
  Sse.Reader{Bytes.Bytes{+n, a}, pos, seen, cr, st} = r
  drain(Nat.add(U32.to_nat(n), 1n), Sse.next(Sse.Reader{Bytes.Bytes{n, a}, pos, seen, cr, st}), acc)

def feed(pieces: List<&2, String>, r: Sse.Reader & List<&1, Sse.Message>) -> Sse.Reader & List<&1, Sse.Message>:
  match pieces:
    case Nil{}:
      r
    case Con{h, t}:
      (rd, acc) = r
      feed(t, feed_drain(Sse.feed(rd, b(h)), acc))

def got(r: Sse.Reader & List<&1, Sse.Message>) -> List<&1, Sse.Message>:
  (rd, acc) = r
  List.reverse(&1, Sse.Message, acc)

# The events the pieces give, fed one at a time.
def events(pieces: List<&2, String>) -> List<&1, Sse.Message>:
  got(feed(pieces, (Sse.reader(), Nil{})))

def show(xs: List<&1, Sse.Message>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Sse.Message{name, data, id}, t}:
      Con{name ++ "|" ++ Bytes.to_string(data) ++ "|" ++ id, show(t)}

def sse(pieces: List<&2, String>) -> List<&2, String>:
  show(events(pieces))

def retried.of(r: Sse.Reader & Maybe<&2, U32>) -> Maybe<&2, U32>:
  (rd, m) = r
  m

def retried(r: Sse.Reader & List<&1, Sse.Message>) -> Maybe<&2, U32>:
  (rd, acc) = r
  retried.of(Sse.retry(rd))

def ones(s: String) -> List<&2, String>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{c, t}:
      Con{SCon{c, SNil{}}, ones(t)}

def twos(s: String) -> List<&2, String>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{c, t}:
      match t:
        case SNil{}:
          [SCon{c, SNil{}}]
        case SCon{d, u}:
          Con{SCon{c, SCon{d, SNil{}}}, twos(u)}

def threes(s: String) -> List<&2, String>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{c, t}:
      match t:
        case SNil{}:
          [SCon{c, SNil{}}]
        case SCon{d, u}:
          match u:
            case SNil{}:
              [SCon{c, SCon{d, SNil{}}}]
            case SCon{e, v}:
              Con{SCon{c, SCon{d, SCon{e, SNil{}}}}, threes(v)}

# CRLF, LF, and CR line ends; a comment; a value with two spaces; a field with no colon; an event
# with no data; an id with no value; and a last event that no blank line ends.
def stream() -> String:
  ": hello\r\nevent: add\r\ndata: first\r\ndata:  second\r\nid: 42\r\n\r\nretry: 1500\ndata\n\nevent: gone\n\ndata: x\rid\r\rdata: tail"

def want() -> List<&2, String>:
  ["add|first\n second|42", "message||42", "message|x|"]

def drain_schedule(fs: List<&2, Nat>, r: (Sse.Reader & Sse.Next) & List<&1, Sse.Message>) ->
  (Sse.Reader & Sse.Next) & List<&1, Sse.Message>:
  match fs:
    case Nil{}:
      r
    case Con{f, rest}:
      drain_schedule(rest, drain_resume(f, r))

def feed_pending(chunk: String, r: Sse.Reader & List<&1, Sse.Message>) ->
  (Sse.Reader & Sse.Next) & List<&1, Sse.Message>:
  (rd, acc) = r
  (Sse.next(Sse.feed(rd, b(chunk))), acc)

def feed_scheduled(pieces: List<&2, +Sigma<String, _ => List<&2, Nat>>>,
  r: Sse.Reader & List<&1, Sse.Message>) -> Sse.Reader & List<&1, Sse.Message>:
  match pieces:
    case Nil{}:
      r
    case Con{(chunk, budgets), rest}:
      feed_scheduled(rest, drain_finish(drain_schedule(budgets, feed_pending(chunk, r))))

def repeated_events(n: Nat) -> String:
  match n:
    case 0n:
      ""
    case 1n+p:
      "data:x\n\n" ++ repeated_events(p)

# ---- replies

def anthropic.body() -> String:
  "{\"id\":\"msg_1\",\"type\":\"message\",\"role\":\"assistant\",\"model\":\"claude-x\",\"content\":[{\"type\":\"text\",\"text\":\"Hello \"},{\"type\":\"tool_use\",\"id\":\"t\",\"name\":\"f\",\"input\":{\"text\":\"no\"}},{\"type\":\"text\",\"text\":\"there\"}],\"stop_reason\":\"end_turn\",\"stop_sequence\":null,\"usage\":{\"input_tokens\":12,\"output_tokens\":7}}"

def openai.body() -> String:
  "{\"id\":\"chatcmpl-1\",\"object\":\"chat.completion\",\"model\":\"gpt-x\",\"choices\":[{\"index\":0,\"message\":{\"role\":\"assistant\",\"content\":\"Hi there\",\"refusal\":null},\"finish_reason\":\"stop\"}],\"usage\":{\"prompt_tokens\":11,\"completion_tokens\":3,\"total_tokens\":14}}"

# ---- stream events

def ev(api: Llm.Api, +name: String, +data: String) -> Llm.Ev:
  Llm.ev(api, Sse.Message{name, b(data), ""})

# ---- request bodies

def s(x: String) -> Json.Val:
  Json.Str{Json.utf8(x)}

def k(x: String, v: Json.Val) -> Bytes.Bytes & Json.Val:
  (Json.utf8(x), v)

def n(+x: String) -> Json.Val:
  Json.Num{b(x)}

def m(+role: String, +text: String) -> Json.Val:
  Json.Obj{[k("role", s(role)), k("content", s(text))]}

def req(+system: String) -> Llm.Req:
  Llm.Req{"m", system, [Llm.Msg{Llm.User{}, "hi"}, Llm.Msg{Llm.Assistant{}, "yo"}], 9}

def run.part0() -> IO(Unit):
  do IO<Unit>:
    fx("sse_whole", show.strs(sse([stream()])), show.strs(want()))
    # However the bytes are cut into pieces, the events are the same.
    fx("sse_ones", show.strs(sse(ones(stream()))), show.strs(want()))
    fx("sse_twos", show.strs(sse(twos(stream()))), show.strs(want()))
    fx("sse_threes", show.strs(sse(threes(stream()))), show.strs(want()))
    # A CR that ends one piece and an LF that starts the next make one line end.
    fx("sse_crlf_cut", show.strs(sse(["data: a\r", "\n", "\r", "\ndata: b\r\n\r\n"])), show.strs(["message|a|", "message|b|"]))
    fx("sse_cr_blank", show.strs(sse(["data: a\r\r"])), show.strs(["message|a|"]))
    fx("sse_retry", show.u32(retried(feed([stream()], (Sse.reader(), Nil{})))), show.u32(Some{1500}))
    fx("sse_retry_bad", show.u32(retried(feed(["retry: 15x\nretry: 7\nretry:\nretry: 1234567890\n"], (Sse.reader(), Nil{})))), show.u32(Some{7}))
    # Field names are exact; unknown fields are ignored.
    fx("sse_names", show.strs(sse(["datum: no\nDATA: no\ndata2: no\nfoo: bar\ndata: yes\n\n"])), show.strs(["message|yes|"]))
    # An id that holds NUL is ignored; an id persists to later events.
    fx("sse_id", show.strs(sse(["id: 1\ndata: a\n\nid: 2" ++ SCon{Chr{0}, "\ndata: b\n\n"}])), show.strs(["message|a|1", "message|b|1"]))
    fx("sse_event_drain_fixture", show.strs(show(got(feed_scheduled( [("id:7\r\ndata:a\r", [0n, 1n, 0n, 8n]), ("\n\r\n", [0n, 1n, 0n, 8n]), ("", [0n, 3n])], (Sse.reader(), Nil{}))))), show.strs(["message|a|7"]))
    # A single chunk must not discard the event after the old 64-event budget.
    fx("sse_large_chunk", Nat.show(List.length(&1, Sse.Message, events([repeated_events(65n)]))), Nat.show(65n))
    # The text blocks join; a tool's input is not text.
    fx("reply_anthropic", show.reply(Llm.reply(Llm.Anthropic{}, b(anthropic.body()))), show.reply(Done{Llm.Reply{"msg_1", "claude-x", "Hello there", "end_turn", 12, 7}}))
    fx("reply_openai", show.reply(Llm.reply(Llm.OpenAI{}, b(openai.body()))), show.reply(Done{Llm.Reply{"chatcmpl-1", "gpt-x", "Hi there", "stop", 11, 3}}))
    # Strings are decoded from UTF-8.
    fx("reply_utf8", show.reply(Llm.reply(Llm.OpenAI{}, b("{\"choices\":[{\"message\":{\"content\":\"" ++ SCon{Chr{195}, SCon{Chr{169}, "\"}}]}"}}))), show.reply(Done{Llm.Reply{"", "", "é", "", 0, 0}}))
    fx("reply_bad", show.reply(Llm.reply(Llm.Anthropic{}, b("<html>"))), show.reply(Fail{Llm.ErrReply{"<html>"}}))
    fx("ev_anthropic_text", show.ev(ev(Llm.Anthropic{}, "content_block_delta", "{\"type\":\"content_block_delta\",\"index\":0,\"delta\":{\"type\":\"text_delta\",\"text\":\"Hi\"}}")), show.ev(Llm.EText{"Hi"}))
    fx("ev_anthropic_tool", show.ev(ev(Llm.Anthropic{}, "content_block_delta", "{\"type\":\"content_block_delta\",\"index\":1,\"delta\":{\"type\":\"input_json_delta\",\"partial_json\":\"{\"}}")), show.ev(Llm.ESkip{}))
    fx("ev_anthropic_ping", show.ev(ev(Llm.Anthropic{}, "ping", "{\"type\":\"ping\"}")), show.ev(Llm.ESkip{}))
    fx("ev_anthropic_stop", show.ev(ev(Llm.Anthropic{}, "message_stop", "{\"type\":\"message_stop\"}")), show.ev(Llm.EEnd{}))
    fx("ev_anthropic_error", show.ev(ev(Llm.Anthropic{}, "error", "{\"type\":\"error\",\"error\":{\"type\":\"overloaded_error\",\"message\":\"Overloaded\"}}")), show.ev(Llm.EFail{Llm.ErrApi{200, "Overloaded"}}))
    fx("ev_openai_text", show.ev(ev(Llm.OpenAI{}, "message", "{\"choices\":[{\"index\":0,\"delta\":{\"content\":\"Hi\"}}]}")), show.ev(Llm.EText{"Hi"}))
    fx("ev_openai_role", show.ev(ev(Llm.OpenAI{}, "message", "{\"choices\":[{\"index\":0,\"delta\":{\"role\":\"assistant\",\"content\":\"\"}}]}")), show.ev(Llm.ESkip{}))
    fx("ev_openai_done", show.ev(ev(Llm.OpenAI{}, "message", "[DONE]")), show.ev(Llm.EEnd{}))
    fx("ev_openai_error", show.ev(ev(Llm.OpenAI{}, "message", "{\"error\":{\"message\":\"Rate limit\",\"type\":\"rate_limit_error\"}}")), show.ev(Llm.EFail{Llm.ErrApi{200, "Rate limit"}}))
    fx("body_anthropic", show.json(Llm.body(Llm.Anthropic{}, req("be brief"), True{})), show.json(Json.Obj{[k("model", s("m")), k("max_tokens", n("9")), k("system", s("be brief")), k("messages", Json.Arr{[m("user", "hi"), m("assistant", "yo")]}), k("stream", Json.Flag{True{}})]}))
    fx("body_anthropic_plain", show.json(Llm.body(Llm.Anthropic{}, req(""), False{})), show.json(Json.Obj{[k("model", s("m")), k("max_tokens", n("9")), k("messages", Json.Arr{[m("user", "hi"), m("assistant", "yo")]})]}))
    # OpenAI takes the system prompt as the first message.
    fx("body_openai", show.json(Llm.body(Llm.OpenAI{}, req("be brief"), True{})), show.json(Json.Obj{[k("model", s("m")), k("max_completion_tokens", n("9")), k("messages", Json.Arr{[m("system", "be brief"), m("user", "hi"), m("assistant", "yo")]}), k("stream", Json.Flag{True{}})]}))
    fx("body_openai_plain", show.json(Llm.body(Llm.OpenAI{}, req(""), False{})), show.json(Json.Obj{[k("model", s("m")), k("max_completion_tokens", n("9")), k("messages", Json.Arr{[m("user", "hi"), m("assistant", "yo")]})]}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 29 fixtures")
