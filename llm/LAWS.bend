import Base
import ./pure.bend as Llm
import ./sse.bend as Sse
import bend-kit-json@0.7.3.2/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../bytes/append-proof.bend as PackedModel
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ../bits/array-proof.bend as Bound
import ./sse-feed-proof.bend as Feed
import ../bytes/bytes.bend as LocalBytes
import ./sse-reader-proof.bend as Reader
import ./sse-boundary-proof.bend as Boundary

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

def drain_pause(f: Nat, r: Sse.Reader & Sse.Next, acc: List<&1, Sse.Message>) ->
  (Sse.Reader & Sse.Next) & List<&1, Sse.Message>:
  drain_resume(f, (r, acc))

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

def joined(pieces: List<&2, String>) -> String:
  match pieces:
    case Nil{}: ""
    case Con{h, Nil{}}: h
    case Con{h, Con{u, v}}: h ++ joined(Con{u, v})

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

law sse_whole:
  {sse([stream()]) == want() : List<&2, String>}

# However the bytes are cut into pieces, the events are the same.
law sse_ones:
  {sse(ones(stream())) == want() : List<&2, String>}

law sse_twos:
  {sse(twos(stream())) == want() : List<&2, String>}

law sse_threes:
  {sse(threes(stream())) == want() : List<&2, String>}

# A CR that ends one piece and an LF that starts the next make one line end.
law sse_crlf_cut:
  {sse(["data: a\r", "\n", "\r", "\ndata: b\r\n\r\n"]) == ["message|a|", "message|b|"] : List<&2, String>}

law sse_cr_blank:
  {sse(["data: a\r\r"]) == ["message|a|"] : List<&2, String>}

law sse_retry:
  {retried(feed([stream()], (Sse.reader(), Nil{}))) == Some{1500} : Maybe<&2, U32>}

law sse_retry_bad:
  {retried(feed(["retry: 15x\nretry: 7\nretry:\nretry: 1234567890\n"], (Sse.reader(), Nil{}))) == Some{7} : Maybe<&2, U32>}

# Field names are exact; unknown fields are ignored.
law sse_names:
  {sse(["datum: no\nDATA: no\ndata2: no\nfoo: bar\ndata: yes\n\n"]) == ["message|yes|"] : List<&2, String>}

# An id that holds NUL is ignored; an id persists to later events.
law sse_id:
  {sse(["id: 1\ndata: a\n\nid: 2" ++ SCon{Chr{0}, "\ndata: b\n\n"}]) == ["message|a|1", "message|b|1"] : List<&2, String>}

def drain_budget(fs: List<&2, Nat>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{f, rest}:
      Nat.add(f, drain_budget(rest))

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

def feed_uninterrupted(pieces: List<&2, +Sigma<String, _ => List<&2, Nat>>>,
  r: Sse.Reader & List<&1, Sse.Message>) -> Sse.Reader & List<&1, Sse.Message>:
  match pieces:
    case Nil{}:
      r
    case Con{(chunk, +budgets), rest}:
      feed_uninterrupted(rest, drain_finish(drain_resume(drain_budget(budgets), feed_pending(chunk, r))))

law sse_event_drain_fixture:
  {show(got(feed_scheduled(
    [("id:7\r\ndata:a\r", [0n, 1n, 0n, 8n]), ("\n\r\n", [0n, 1n, 0n, 8n]), ("", [0n, 3n])],
    (Sse.reader(), Nil{})))) == ["message|a|7"] : List<&2, String>}

# Keep line progress separate from conversion to Reader so fuel can be split.
def line_advance(f: Nat, l: Sse.Line, +len: U32) -> Sse.Line:
  match f:
    case 0n:
      l
    case 1n+p:
      match l:
        case Sse.LMore{a, +pos, cr, st}:
          line_advance(p, Sse.line(a, len, pos, pos, cr, st), len)
        case Sse.LWant{a, pos, cr, st}:
          Sse.LWant{a, pos, cr, st}
        case Sse.LGot{a, pos, cr, st, e}:
          Sse.LGot{a, pos, cr, st, e}

law sse_loop_compose:
  for f: Nat
  for g: Nat
  for l: Sse.Line
  for +len: U32
  {Sse.loop(Nat.add(f, g), l, len) == Sse.loop(g, line_advance(f, l, len), len) : Sse.Reader & Sse.Next}

law sse_crlf_skip:
  for +len: U32
  for +pos: U32
  for a: Array<U32>
  for b: Array<U32>
  for more: {U32.is_lt(pos, len) == True{} : Bool}
  for first: {Bytes.peek(a, pos) == (b, 10) : Array<U32> & U32}
  {Sse.skip(True{}, a, len, pos) == (b, (pos + 1 : U32), False{}) : Array<U32> & U32 & Bool}

# Adjacent runtime feeds compose without intervening next calls; backing storage may differ.
law sse_runtime_feed_composition:
  for +prefix: String
  for +tail: String
  for +a: String
  for +b: String
  for +len: U32
  for +src: Tree.Tree<U32>
  for +pos: U32
  for +seen: U32
  for +cr: Bool
  for -st: Sse.St
  for +la: U32
  for +left: Tree.Tree<U32>
  for +lb: U32
  for +right: Tree.Tree<U32>
  for +limit: Nat
  for +hu: MNat.le(limit, Lemmas.pow2(32n))
  for +ea: {U32.to_nat(la) == String.length(a) : Nat}
  for +eb: {U32.to_nat(lb) == String.length(b) : Nat}
  for ha: MNat.lt(Nat.add(Nat.add(U32.to_nat(Feed.input_length(U32.is_zero(pos), len, pos)), U32.to_nat(la)), 3n), limit)
  for hb: MNat.lt(Nat.add(Nat.add(U32.to_nat((Feed.input_length(U32.is_zero(pos), len, pos) + la : U32)), U32.to_nat(lb)), 3n), limit)
  for hab: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit)
  for hc: MNat.lt(Nat.add(Nat.add(U32.to_nat(Feed.input_length(U32.is_zero(pos), len, pos)), U32.to_nat((la + lb : U32))), 3n), limit)
  for shape: Bound.shape(LocalBytes.depth(LocalBytes.words(la)), PackedModel.as_bits(left))
  for ra: PackedModel.Reads(a, left, 0)
  for rb: PackedModel.Reads(b, right, 0)
  for valid: Reader.valid_buffer(prefix, tail, len, src, pos, seen, limit)
  {Boundary.view(Sse.feed(Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}, Bytes.Bytes{la, Tree.reify(U32, left)}), Bytes.Bytes{lb, Tree.reify(U32, right)})) ==
    Boundary.view(Sse.feed(Sse.Reader{Bytes.Bytes{len, Tree.reify(U32, src)}, pos, seen, cr, st}, Bytes.append(Bytes.Bytes{la, Tree.reify(U32, left)}, Bytes.Bytes{lb, Tree.reify(U32, right)}))) : Nat & String & U32 & U32 & Bool & Sse.St}

def repeated_events(n: Nat) -> String:
  match n:
    case 0n:
      ""
    case 1n+p:
      "data:x\n\n" ++ repeated_events(p)

# A single chunk must not discard the event after the old 64-event budget.
law sse_large_chunk:
  {List.length(&1, Sse.Message, events([repeated_events(65n)])) == 65n : Nat}

# ---- replies

def anthropic.body() -> String:
  "{\"id\":\"msg_1\",\"type\":\"message\",\"role\":\"assistant\",\"model\":\"claude-x\",\"content\":[{\"type\":\"text\",\"text\":\"Hello \"},{\"type\":\"tool_use\",\"id\":\"t\",\"name\":\"f\",\"input\":{\"text\":\"no\"}},{\"type\":\"text\",\"text\":\"there\"}],\"stop_reason\":\"end_turn\",\"stop_sequence\":null,\"usage\":{\"input_tokens\":12,\"output_tokens\":7}}"

# The text blocks join; a tool's input is not text.
law reply_anthropic:
  {Llm.reply(Llm.Anthropic{}, b(anthropic.body())) == Done{Llm.Reply{"msg_1", "claude-x", "Hello there", "end_turn", 12, 7}} : Result<&1, &1, Llm.Err, Llm.Reply>}

def openai.body() -> String:
  "{\"id\":\"chatcmpl-1\",\"object\":\"chat.completion\",\"model\":\"gpt-x\",\"choices\":[{\"index\":0,\"message\":{\"role\":\"assistant\",\"content\":\"Hi there\",\"refusal\":null},\"finish_reason\":\"stop\"}],\"usage\":{\"prompt_tokens\":11,\"completion_tokens\":3,\"total_tokens\":14}}"

law reply_openai:
  {Llm.reply(Llm.OpenAI{}, b(openai.body())) == Done{Llm.Reply{"chatcmpl-1", "gpt-x", "Hi there", "stop", 11, 3}} : Result<&1, &1, Llm.Err, Llm.Reply>}

# Strings are decoded from UTF-8.
law reply_utf8:
  {Llm.reply(Llm.OpenAI{}, b("{\"choices\":[{\"message\":{\"content\":\"" ++ SCon{Chr{195}, SCon{Chr{169}, "\"}}]}"}})) == Done{Llm.Reply{"", "", "é", "", 0, 0}} : Result<&1, &1, Llm.Err, Llm.Reply>}

law reply_bad:
  {Llm.reply(Llm.Anthropic{}, b("<html>")) == Fail{Llm.ErrReply{"<html>"}} : Result<&1, &1, Llm.Err, Llm.Reply>}

# ---- stream events

def ev(api: Llm.Api, +name: String, +data: String) -> Llm.Ev:
  Llm.ev(api, Sse.Message{name, b(data), ""})

law ev_anthropic_text:
  {ev(Llm.Anthropic{}, "content_block_delta", "{\"type\":\"content_block_delta\",\"index\":0,\"delta\":{\"type\":\"text_delta\",\"text\":\"Hi\"}}") == Llm.EText{"Hi"} : Llm.Ev}

law ev_anthropic_tool:
  {ev(Llm.Anthropic{}, "content_block_delta", "{\"type\":\"content_block_delta\",\"index\":1,\"delta\":{\"type\":\"input_json_delta\",\"partial_json\":\"{\"}}") == Llm.ESkip{} : Llm.Ev}

law ev_anthropic_ping:
  {ev(Llm.Anthropic{}, "ping", "{\"type\":\"ping\"}") == Llm.ESkip{} : Llm.Ev}

law ev_anthropic_stop:
  {ev(Llm.Anthropic{}, "message_stop", "{\"type\":\"message_stop\"}") == Llm.EEnd{} : Llm.Ev}

law ev_anthropic_error:
  {ev(Llm.Anthropic{}, "error", "{\"type\":\"error\",\"error\":{\"type\":\"overloaded_error\",\"message\":\"Overloaded\"}}") == Llm.EFail{Llm.ErrApi{200, "Overloaded"}} : Llm.Ev}

law ev_openai_text:
  {ev(Llm.OpenAI{}, "message", "{\"choices\":[{\"index\":0,\"delta\":{\"content\":\"Hi\"}}]}") == Llm.EText{"Hi"} : Llm.Ev}

law ev_openai_role:
  {ev(Llm.OpenAI{}, "message", "{\"choices\":[{\"index\":0,\"delta\":{\"role\":\"assistant\",\"content\":\"\"}}]}") == Llm.ESkip{} : Llm.Ev}

law ev_openai_done:
  {ev(Llm.OpenAI{}, "message", "[DONE]") == Llm.EEnd{} : Llm.Ev}

law ev_openai_error:
  {ev(Llm.OpenAI{}, "message", "{\"error\":{\"message\":\"Rate limit\",\"type\":\"rate_limit_error\"}}") == Llm.EFail{Llm.ErrApi{200, "Rate limit"}} : Llm.Ev}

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

law body_anthropic:
  {Llm.body(Llm.Anthropic{}, req("be brief"), True{}) == Json.Obj{[k("model", s("m")), k("max_tokens", n("9")), k("system", s("be brief")),
    k("messages", Json.Arr{[m("user", "hi"), m("assistant", "yo")]}), k("stream", Json.Flag{True{}})]} : Json.Val}

law body_anthropic_plain:
  {Llm.body(Llm.Anthropic{}, req(""), False{}) == Json.Obj{[k("model", s("m")), k("max_tokens", n("9")),
    k("messages", Json.Arr{[m("user", "hi"), m("assistant", "yo")]})]} : Json.Val}

# OpenAI takes the system prompt as the first message.
law body_openai:
  {Llm.body(Llm.OpenAI{}, req("be brief"), True{}) == Json.Obj{[k("model", s("m")), k("max_completion_tokens", n("9")),
    k("messages", Json.Arr{[m("system", "be brief"), m("user", "hi"), m("assistant", "yo")]}), k("stream", Json.Flag{True{}})]} : Json.Val}

law body_openai_plain:
  {Llm.body(Llm.OpenAI{}, req(""), False{}) == Json.Obj{[k("model", s("m")), k("max_completion_tokens", n("9")),
    k("messages", Json.Arr{[m("user", "hi"), m("assistant", "yo")]})]} : Json.Val}

