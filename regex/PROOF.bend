import Base
import ./regex.bend as R
import ./LAWS.bend as Laws
import ./syntax_model.bend as Syntax
import ./lexer-model.bend as Lex
import ./dfa-step-proof.bend as Dfa
import ./dfa-search-proof.bend as DfaSearch
import ./dfa-prefix-proof.bend as DfaPrefix
import ./dfa-cache-proof.bend as DfaCache
import ./dfa-init-proof.bend as DfaInit
import ./dfa-learn-proof.bend as DfaLearn
import ./dfa-table-proof.bend as DfaTable
import ./dfa-read-proof.bend as DfaRead
import ./dfa-read-refine-proof.bend as DfaReadRefine
import ./dfa-learn-round-proof.bend as DfaLearnRound
import ./dfa-learn-refine-proof.bend as DfaLearnRefine
import ./dfa-start-proof.bend as DfaStart
import ./dfa-skip-proof.bend as DfaSkip
import ./dfa-restart-proof.bend as DfaRestart
import ./dfa-skip-cursor-proof.bend as DfaSkipCursor
import ./dfa-str-start-proof.bend as DfaStr
import ./dfa-first-proof.bend as DfaFirst
import ./dfa-lead-proof.bend as DfaLead
import ./dfa-plain-trace-proof.bend as DfaPlainTrace
import ./utf8-input-proof.bend as Utf8
import ./literal-skip-proof.bend as Literal
import ./utf8-run-proof.bend as Utf8Run
import ./utf8-aligned-proof.bend as Utf8Aligned
import ./byte-skip-proof.bend as ByteSkip
import ./byte-skip-cursor-proof.bend as ByteSkipCursor
import ./byte-prior-proof.bend as BytePrior
import ./byte-pike-skip-proof.bend as BytePikeSkip
import ./byte-pike-idle-proof.bend as BytePikeIdle
import ./byte-pike-run-proof.bend as BytePikeRun
import ./byte-pike-restart-proof.bend as BytePikeRestart
import ./dfa-byte-read-proof.bend as DfaByteRead
import ./dfa-byte-learn-proof.bend as DfaByteLearn
import ./dfa-byte-skip-proof.bend as DfaByteSkip
import ./dfa-byte-idle-round-proof.bend as DfaByteIdleRound
import ./dfa-byte-fuel-proof.bend as DfaByteFuel
import ./dfa-byte-loop-proof.bend as DfaByteLoop
import ./dfa-byte-resume-proof.bend as DfaByteResume
import ./dfa-byte-drive-proof.bend as DfaByteDrive
import ./dfa-byte-advance-proof.bend as DfaByteAdvance
import ./dfa-byte-search-proof.bend as DfaByteSearch
import ./dfa-byte-start-proof.bend as DfaByteStart
import ./pike-dispatch-proof.bend as PikeDispatch
import ./bit-step-proof.bend as BitStep
import ./bit-projection-proof.bend as BitProjection
import ./bit-compile-proof.bend as BitCompile
import ./trie-lookup-proof.bend as TrieLookup
import ./trie-from-proof.bend as TrieFrom
import ./closure-graph-proof.bend as ClosureGraph
import ./closure-union-proof.bend as ClosureUnion
import ./closure-size-proof.bend as ClosureSize
import ./scan-successor-proof.bend as ScanSuccessor
import ./pike-frontier-bound-proof.bend as PikeFrontierBound
import ./pike-closure-project-proof.bend as PikeClosureProject
import ./pike-replay-proof.bend as PikeReplay
import ./pike-liveness-accept-proof.bend as PikeLivenessAccept
import ./pike-root-restart-proof.bend as PikeRootRestart
import ./capture-scalar-replay-proof.bend as CaptureScalarReplay
import ./capture-str-route-agreement-proof.bend as CaptureStrRouteAgreement
import ./capture-byte-scalar-proof.bend as CaptureByteScalar
import ./capture-public-agreement-proof.bend as CapturePublicAgreement
import ./capture-prefilter-proof.bend as Prefilter
import ./capture-backtrack-proof.bend as CaptureBacktrack
import ./capture-engine-agreement-proof.bend as CaptureEngineAgreement
import ../encoding/encoding.bend as Encoding
import ../encoding/utf8-spec.bend as UTF8
import ./capture-loop-compiled-proof.bend as ClosureFuel
import bend-mathlib@0.8.0.0/nat.bend as NatOrder
import ./capture-str-witness-proof.bend as CaptureWordCapacity
import ./closure-observe-proof.bend as ClosureObserve
import ./capture-same-proof.bend as CaptureSame
import ./capture-array-proof.bend as CaptureArray
import ./capture-saves-proof.bend as CaptureSaves
import ./capture-symbols-proof.bend as CaptureSymbols
import ./capture-close-proof.bend as CaptureClose
import ./capture-scan-proof.bend as CaptureScan
import ./capture-learn-proof.bend as CaptureLearn
import ./capture-fill-proof.bend as CaptureFill
import ./capture-origin-proof.bend as CaptureOrigin
import ./capture-buffer-proof.bend as CaptureBuffer
import ./capture-code-proof.bend as CaptureCode
import ./capture-identity-proof.bend as CaptureIdentity
import ./capture-spin-proof.bend as CaptureSpin
import ./capture-spin-cursor-proof.bend as CaptureSpinCursor
import ./capture-cache-cell-proof.bend as CaptureCacheCell
import ./capture-cache-table-proof.bend as CaptureCacheTable
import ./capture-cache-round-proof.bend as CaptureCacheRound
import ./capture-cache-hit-proof.bend as CaptureCacheHit
import ./capture-spin-refine-proof.bend as CaptureSpinRefine
import ./capture-reset-proof.bend as CaptureReset
import ./capture-warm-buffer-proof.bend as CaptureWarmBuffer
import ./capture-cache-capacity-proof.bend as CaptureCacheCapacity
import ./capture-frontier-proof.bend as CaptureFrontier
import ./capture-entry-proof.bend as CaptureEntry
import ./capture-cold-buffer-proof.bend as CaptureColdBuffer
import ./capture-first-proof.bend as CaptureFirst
import ./capture-pruned-capacity-proof.bend as CapturePrunedCapacity
import ./capture-cold-round-proof.bend as CaptureColdRound
import ./capture-cold-state-proof.bend as CaptureColdState
import ./capture-warm-state-proof.bend as CaptureWarmState
import ./capture-intern-proof.bend as CaptureIntern
import ./capture-idle-cache-proof.bend as CaptureIdleCache
import ./capture-qa-dispatch-proof.bend as CaptureQaDispatch
import ./capture-live-key-proof.bend as CaptureLiveKey
import ./capture-replay-offset-proof.bend as CaptureReplayOffset
import ./capture-spin-ready-proof.bend as CaptureSpinReady
import ./capture-exit-proof.bend as CaptureExit
import ./capture-round-answer-proof.bend as CaptureRoundAnswer
import ./capture-round-frame-proof.bend as CaptureRoundFrame
import ./capture-loop-exit-proof.bend as CaptureLoopExit
import ./capture-loop-idle-proof.bend as CaptureLoopIdle
import ./capture-loop-start-proof.bend as CaptureLoopStart
import ./capture-idle-step-proof.bend as CaptureIdleStep
import ./capture-live-warm-proof.bend as CaptureLiveWarm
import ./capture-live-cold-proof.bend as CaptureLiveCold
import ./capture-cold-offset-proof.bend as CaptureColdOffset
import ./capture-cold-resume-proof.bend as CaptureColdResume
import ./capture-real-offset-proof.bend as CaptureRealOffset
import ./capture-real-resume-proof.bend as CaptureRealResume
import ./capture-loop-state-proof.bend as CaptureLoopState
import ./capture-loop-terminal-proof.bend as CaptureLoopTerminal
import ./capture-loop-induct-proof.bend as CaptureLoopInduct
import ./capture-loop-dispatch-proof.bend as CaptureLoopDispatch
import ./capture-loop-resume-proof.bend as CaptureLoopResume
import ./capture-loop-idle-entry-proof.bend as CaptureLoopIdleEntry
import ./capture-loop-same-resume-proof.bend as CaptureLoopSameResume
import ./capture-loop-real-branch-proof.bend as CaptureLoopRealBranch
import ./capture-loop-warm-resume-proof.bend as CaptureLoopWarmResume
import ./capture-loop-cold-flag-proof.bend as CaptureLoopColdFlag
import ./capture-loop-cold-resume-proof.bend as CaptureLoopColdResume
import ./capture-loop-live-step-proof.bend as CaptureLoopLiveStep
import ./capture-loop-proof.bend as CaptureLoop
import ./capture-byte-restart-proof.bend as CaptureByteRestart
import ./capture-byte-go-proof.bend as CaptureByteGo
import ./capture-dfa-reset-proof.bend as CaptureDfaReset
import ./capture-dfa-advance-proof.bend as CaptureDfaAdvance
import ./capture-dfa-saved-proof.bend as CaptureDfaSaved
import ./capture-dfa-replay-proof.bend as CaptureDfaReplay
import ./capture-byte-entry-proof.bend as CaptureByteEntry
import ./capture-str-restart-proof.bend as CaptureStrRestart
import ./capture-str-literal-proof.bend as CaptureStrLiteral
import ./capture-str-witness-proof.bend as CaptureStrWitness
import ./capture-engine-agreement-proof.bend as CaptureEngines
import ./lex-token-proof.bend as LexTokens
import ./capture-seed-cover-proof.bend as CaptureSeedCover
import ./bit-round-proof.bend as BitRound
import ./scan-member-proof.bend as ScanMember
import ./bit-scan-proof.bend as BitScan
import ./bit-seed-order-proof.bend as BitSeedOrder
import ./bit-dfa-context-proof.bend as BitDfaContext
import ./bit-boundary-proof.bend as BitBoundary
import ./bit-idle-proof.bend as BitIdle
import ./bit-run-proof.bend as BitRun
import ./bit-start-proof.bend as BitStart
import ./literal-suffix-proof.bend as LiteralSuffix
import ./literal-spell-proof.bend as LiteralSpell
import ./literal-derivation-proof.bend as LiteralDerivation
import ./string-anchor-seek-proof.bend as StringAnchorSeek
import ./string-anchor-table-proof.bend as StringAnchorTable
import ./string-anchor-witness-proof.bend as StringAnchorWitness
import ./string-anchor-check-proof.bend as StringAnchorCheck
import ./byte-literal-proof.bend as ByteLiteral
import ./byte-mask-proof.bend as ByteMask
import ./byte-anchor-loop-proof.bend as ByteAnchorLoop
import ./byte-anchor-boundary-proof.bend as ByteAnchorBoundary
import ./byte-literal-route-proof.bend as ByteLiteralRoute
import ./byte-literal-range-proof.bend as ByteLiteralRange
import ./byte-anchor-witness-proof.bend as ByteAnchorWitness
import ./byte-anchor-retreat-proof.bend as ByteAnchorRetreat
import ./capture-byte-witness-proof.bend as CaptureByteWitness
import ./byte-reverse-frame-proof.bend as ByteReverseFrame
import ./byte-required-find-proof.bend as ByteRequiredFind
import ./byte-reverse-witness-proof.bend as ByteReverseWitness
import ./byte-reverse-packed-path-proof.bend as ByteReversePackedPath
import ./byte-reverse-derived-path-proof.bend as ByteReverseDerivedPath
import ./capture-byte-reverse-witness-proof.bend as CaptureByteReverseWitness
import ./emit-reverse-path-proof.bend as EmitReversePath
import ./capture-required-offset-proof.bend as CaptureRequiredOffset
import ./ast-required-proof.bend as AstRequired
import ./ast-required-end-proof.bend as AstRequiredEnd
import ./ast-reverse-proof.bend as AstReverse
import ./pike-path-text-proof.bend as PikePathText
import ./pike-path-decode-proof.bend as PikePathDecode
import ./pike-ast-fragment-proof.bend as PikeAstFragment
import ./pike-compiled-entry-proof.bend as PikeCompiledEntry
import ./pike-pc-bound-proof.bend as PikePcBound
import ./pike-ast-compiled-proof.bend as PikeAstCompiled
import ./pike-required-witness-proof.bend as PikeRequiredWitness
import ./pike-compile-witness-proof.bend as PikeCompileWitness
import ./emit-window-proof.bend as EmitWindow
import ./capture-byte-required-proof.bend as CaptureByteRequired
import ./byte-route-restart-proof.bend as ByteRouteRestart
import ./pike-restart-proof.bend as PikeRestart
import ./engine-agreement-proof.bend as Engines

def grammar.prev(repeated: Bool, cur: List<&2, R.Node>) -> Syntax.Prev:
  match repeated:
    case True{}:
      Syntax.Quantified{}
    case False{}:
      match cur:
        case Nil{}:
          Syntax.Start{}
        case Con{_, _}:
          Syntax.Atom{}

def grammar.observe(st: R.Ps) -> Syntax.State:
  match st:
    case R.PsFail{}:
      Syntax.Dead{}
    case R.Ps{_, rep, stack, _, cur}:
      Syntax.Live{List.length(&2, R.Frame, stack), grammar.prev(rep, cur)}

def grammar.rep(+ok: Bool, +rep: Bool, +cur: List<&2, R.Node>, +min: U32, +max: Maybe<&2, U32>, +g: Bool, +n: U32, +stack: List<&2, R.Frame>, +alts: List<&2, R.Node>) -> {grammar.observe(R.parse.rep(Bool.not(rep) && ok, cur, min, max, g, n, stack, alts)) == Syntax.quant(ok, grammar.prev(rep, cur), List.length(&2, R.Frame, stack)) : Syntax.State}:
  match ok rep cur:
    case True{} False{} Nil{}:
      {==}
    case True{} False{} Con{_, _}:
      {==}
    case True{} True{} _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} _:
      {==}

def grammar.close(+stack: List<&2, R.Frame>, +n: U32, +alts: List<&2, R.Node>, +cur: List<&2, R.Node>) -> {grammar.observe(R.parse.close(stack, n, alts, cur)) == Syntax.close(List.length(&2, R.Frame, stack)) : Syntax.State}:
  match stack:
    case Nil{}:
      {==}
    case Con{R.Frame{_, _, _}, _}:
      {==}

def grammar.counts(+min: U32, +max: Maybe<&2, U32>) -> {R.rep.ok(min, max) == Syntax.counts(min, max) : Bool}:
  match max:
    case None{}:
      {==}
    case Some{_}:
      {==}

def grammar.token(+tok: R.Tok, +n: U32, +rep: Bool, +stack: List<&2, R.Frame>, +alts: List<&2, R.Node>, +cur: List<&2, R.Node>) -> {grammar.observe(R.parse.tok(tok, n, rep, stack, alts, cur)) == Syntax.token(tok, List.length(&2, R.Frame, stack), grammar.prev(rep, cur)) : Syntax.State}:
  match tok:
    case R.TAtom{_}:
      {==}
    case R.TOpen{True{}}:
      {==}
    case R.TOpen{False{}}:
      {==}
    case R.TClose{}:
      grammar.close(stack, n, alts, cur)
    case R.TBar{}:
      {==}
    case R.TRep{+min, +max, g}:
      %grammar.counts(min, max) : {grammar.observe(R.parse.rep(Bool.not(rep) && R.rep.ok(min, max), cur, min, max, g, n, stack, alts)) == Syntax.quant(_, grammar.prev(rep, cur), List.length(&2, R.Frame, stack)) : Syntax.State}
      grammar.rep(R.rep.ok(min, max), rep, cur, min, max, g, n, stack, alts)

def grammar.step(+st: R.Ps, +tok: R.Tok) -> {grammar.observe(R.parse.step(st, tok)) == Syntax.step(grammar.observe(st), tok) : Syntax.State}:
  match st:
    case R.PsFail{}:
      {==}
    case R.Ps{n, rep, stack, alts, cur}:
      grammar.token(tok, n, rep, stack, alts, cur)

def grammar.scan(+ts: List<&2, R.Tok>, +st: R.Ps) -> {grammar.observe(R.parse(ts, st)) == Syntax.scan(ts, grammar.observe(st)) : Syntax.State}:
  match ts:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %grammar.step(st, h) : {grammar.observe(R.parse(t, R.parse.step(st, h))) == Syntax.scan(t, _) : Syntax.State}
      grammar.scan(t, R.parse.step(st, h))

def grammar.finish(+st: R.Ps) -> {Maybe.is_some(&2, R.Regex, R.compile.fin(st)) == Syntax.balanced(grammar.observe(st)) : Bool}:
  match st:
    case R.PsFail{}:
      {==}
    case R.Ps{_, _, Nil{}, _, _}:
      {==}
    case R.Ps{_, _, Con{_, _}, _, _}:
      {==}

def grammar.compile(+ts: Maybe<&2, List<&2, R.Tok>>) -> {Maybe.is_some(&2, R.Regex, R.compile.parse(ts)) == Syntax.accepts(ts) : Bool}:
  match ts:
    case None{}:
      {==}
    case Some{+toks}:
      %grammar.scan(toks, R.Ps{1, False{}, Nil{}, Nil{}, Nil{}}) : {Maybe.is_some(&2, R.Regex, R.compile.parse(Some{toks})) == Syntax.balanced(_) : Bool}
      grammar.finish(R.parse(toks, R.Ps{1, False{}, Nil{}, Nil{}, Nil{}}))

def Laws.string_engines_agree(pat, re, compiled, s, limit, capacity, fits):
  Engines.agree(pat, re, s, limit, fits, capacity, compiled)

def Laws.utf8_find_agrees(pat, re, compiled, s, valid, input_limit, input_capacity, input_fits, program_limit, program_capacity, pattern_fits, program_fits):
  CapturePublicAgreement.compiled(pat, re, s, program_limit, input_limit, compiled, valid,
    CapturePublicAgreement.FuelLimit{program_capacity}, CaptureWordCapacity.Limit{input_capacity}, input_fits, pattern_fits, program_fits)

def prefilter.string.bypass(re: R.Regex, +s: String) ->
    {CaptureStrLiteral.route(re, None{}, s) == R.exec(Laws.without_literal(re), s, False{}) : CaptureDfaAdvance.Answer()}:
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  {==}

def prefilter.byte.bypass(re: R.Regex, +s: String) ->
    {CaptureByteRequired.actual.must(re, Encoding.utf8.encode(s)) ==
      R.exec.bytes(Laws.without_literal(re), Encoding.utf8.encode(s), False{}) : CaptureByteRequired.Answer()}:
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  {==}

def prefilter.string.public(+pat: String, +re: R.Regex, compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, +s: String,
    +input_limit: Nat, input_capacity: CaptureWordCapacity.Limit<input_limit>, input_fits: NatOrder.lt(String.length(s), input_limit),
    +program_limit: Nat, program_capacity: CapturePublicAgreement.ProgramLimit<program_limit>, program_fits: NatOrder.lt(ClosureFuel.cfuel(re), program_limit)) ->
    {R.find(re, s) == R.find(Laws.without_literal(re), s) : Maybe<&2, List<&2, Maybe<&2, R.Span>>>}:
  +plain = CaptureStrLiteral.route(re, None{}, s)
  Equal.cong(CaptureDfaAdvance.Answer(), Maybe<&2, List<&2, Maybe<&2, R.Span>>>, R.find.spans,
    R.exec(re, s, False{}), R.exec(Laws.without_literal(re), s, False{}),
    Equal.trans(CaptureDfaAdvance.Answer(), R.exec(re, s, False{}), plain, R.exec(Laws.without_literal(re), s, False{}),
      Prefilter.string.compiled(pat, re, s, input_limit, program_limit, program_capacity, input_capacity, input_fits, compiled, program_fits),
      prefilter.string.bypass(re, s)))

def prefilter.byte.public(+pat: String, +re: R.Regex, compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, +s: String, valid: UTF8.scalars(s),
    +input_limit: Nat, input_capacity: CaptureWordCapacity.Limit<input_limit>, input_fits: NatOrder.lt(Nat.add(String.length(UTF8.encode(s)), 3n), input_limit),
    +program_limit: Nat, program_capacity: CapturePublicAgreement.ProgramLimit<program_limit>,
    pattern_fits: NatOrder.lt(Nat.add(Nat.add(String.length(pat), 2n), 1n), program_limit), program_fits: NatOrder.lt(ClosureFuel.cfuel(re), program_limit)) ->
    {R.find.bytes(re, Encoding.utf8.encode(s)) == R.find.bytes(Laws.without_literal(re), Encoding.utf8.encode(s)) : CaptureEngineAgreement.Spans()}:
  -b = Encoding.utf8.encode(s)
  -plain = CaptureByteRequired.actual.must(re, b)
  Equal.cong(CaptureByteRequired.Answer(), CaptureEngineAgreement.Spans(), R.find.bytes.fin,
    R.exec.bytes(re, b, False{}), R.exec.bytes(Laws.without_literal(re), b, False{}),
    Equal.trans(CaptureByteRequired.Answer(), R.exec.bytes(re, b, False{}), plain, R.exec.bytes(Laws.without_literal(re), b, False{}),
      Prefilter.bytes.compiled(pat, re, s, input_limit, program_limit, program_capacity, input_capacity, input_fits, valid, compiled, pattern_fits, program_fits),
      prefilter.byte.bypass(re, s)))

def Laws.string_literal_prefilter_invariant(pat, re, compiled, s, input_limit, input_capacity, input_fits, program_limit, program_capacity, program_fits):
  prefilter.string.public(pat, re, compiled, s, input_limit, CaptureWordCapacity.Limit{input_capacity}, input_fits,
    program_limit, CapturePublicAgreement.FuelLimit{program_capacity}, program_fits)

def Laws.utf8_literal_prefilter_invariant(pat, re, compiled, s, valid, input_limit, input_capacity, input_fits, program_limit, program_capacity, pattern_fits, program_fits):
  prefilter.byte.public(pat, re, compiled, s, valid, input_limit, CaptureWordCapacity.Limit{input_capacity}, input_fits,
    program_limit, CapturePublicAgreement.FuelLimit{program_capacity}, pattern_fits, program_fits)

def Laws.leftmost_first_captures(pat, re, compiled, s, input_limit, input_capacity, input_fits, program_limit, program_capacity, program_fits):
  CaptureBacktrack.compiled(pat, re, s, input_limit, program_limit, CapturePublicAgreement.FuelLimit{program_capacity},
    CaptureWordCapacity.Limit{input_capacity}, input_fits, compiled, program_fits)

def syntax.source(+pat: String) ->
    {Maybe.is_some(&2, R.Regex, R.compile(pat)) == Syntax.well_formed(pat) : Bool}:
  %Lex.agrees(pat) : {Maybe.is_some(&2, R.Regex, R.compile(pat)) == Syntax.accepts(_) : Bool}
  grammar.compile(R.lex.tokens(pat))

def Laws.lexer_tokens_agree(pat):
  Lex.agrees(pat)

def Laws.compile_accepts_syntax(pat):
  syntax.source(pat)

def Laws.literal():
  {==}

def Laws.no_match():
  {==}

def Laws.empty_pattern():
  {==}

def Laws.leftmost_first():
  {==}

def Laws.leftmost_start():
  {==}

def Laws.greedy_star():
  {==}

def Laws.lazy_star():
  {==}

def Laws.lazy_plus():
  {==}

def Laws.quest():
  {==}

def Laws.count_exact():
  {==}

def Laws.count_range():
  {==}

def Laws.count_open():
  {==}

def Laws.count_lazy():
  {==}

def Laws.brace_literal():
  {==}

def Laws.captures():
  {==}

def Laws.capture_unset():
  {==}

def Laws.capture_last_iteration():
  {==}

def Laws.capture_nested():
  {==}

def Laws.capture_alternatives():
  {==}

def Laws.noncapturing():
  {==}

def Laws.empty_loop():
  {==}

def Laws.anchor_start():
  {==}

def Laws.anchor_end():
  {==}

def Laws.anchor_text():
  {==}

def Laws.word_boundary():
  {==}

def Laws.not_word_boundary():
  {==}

def Laws.dot_no_newline():
  {==}

def Laws.escape_meta():
  {==}

def Laws.class_range():
  {==}

def Laws.class_negated():
  {==}

def Laws.class_bracket_dash():
  {==}

def Laws.perl_digit():
  {==}

def Laws.perl_word():
  {==}

def Laws.perl_in_class():
  {==}

def Laws.unicode_letter():
  {==}

def Laws.unicode_short():
  {==}

def Laws.unicode_negated():
  {==}

def Laws.unicode_in_class():
  {==}

def Laws.pathological():
  {==}

def Laws.pathological_hit():
  {==}

def Laws.is_match_hit():
  {==}

def Laws.is_match_miss():
  {==}

def Laws.literal_prefix():
  {==}

def Laws.literal_prefix_end():
  {==}

def Laws.negated_start():
  {==}

def Laws.empty_start():
  {==}

def Laws.bits_hit():
  {==}

def Laws.bits_miss():
  {==}

def Laws.bits_start():
  {==}

def Laws.bits_start_hit():
  {==}

def Laws.bits_end():
  {==}

def Laws.bits_end_miss():
  {==}

def Laws.bits_empty_text():
  {==}

def Laws.bits_empty_at_end():
  {==}

def Laws.bits_text_anchors():
  {==}

def Laws.bits_start_inside():
  {==}

def Laws.bits_loop():
  {==}

def Laws.bits_loop_miss():
  {==}

def Laws.bits_pathological():
  {==}

def Laws.bits_negated():
  {==}

def Laws.bits_unicode():
  {==}

def Laws.bits_word_boundary():
  {==}

def Laws.bits_large():
  {==}

def Laws.bytes_literal():
  {==}

def Laws.bytes_no_match():
  {==}

def Laws.bytes_utf8_offsets():
  {==}

def Laws.bytes_unicode_class():
  {==}

def Laws.bytes_dot_multibyte():
  {==}

def Laws.bytes_four_byte():
  {==}

def Laws.bytes_invalid():
  {==}

def Laws.bytes_truncated():
  {==}

def Laws.bytes_overlong():
  {==}

def Laws.bytes_captures():
  {==}

def Laws.bytes_leftmost_first():
  {==}

def Laws.bytes_literal_prefix():
  {==}

def Laws.bytes_skip_multibyte():
  {==}

def Laws.bytes_empty_start():
  {==}

def Laws.bytes_empty_text():
  {==}

def Laws.bytes_anchor_end():
  {==}

def Laws.bytes_word_boundary():
  {==}

def Laws.bytes_pathological():
  {==}

def Laws.bytes_bits_hit():
  {==}

def Laws.bytes_bits_miss():
  {==}

def Laws.bytes_bits_start():
  {==}

def Laws.bytes_bits_empty_at_end():
  {==}

def Laws.bytes_bits_empty_text():
  {==}

def Laws.bytes_bits_skip_miss():
  {==}

def Laws.bytes_bits_skip_hit():
  {==}

def Laws.bytes_bits_utf8():
  {==}

def Laws.bytes_bits_skip_multibyte():
  {==}

def Laws.bytes_bits_word_boundary():
  {==}

def Laws.dfa_captures_replay():
  {==}

def Laws.dfa_capture_alternatives():
  {==}

def Laws.dfa_capture_last_iteration():
  {==}

def Laws.dfa_capture_unset():
  {==}

def Laws.dfa_email():
  {==}

def Laws.dfa_lazy():
  {==}

def Laws.dfa_leftmost_first():
  {==}

def Laws.dfa_anchored():
  {==}

def Laws.dfa_anchored_miss():
  {==}

def Laws.dfa_empty_loop():
  {==}

def Laws.dfa_pathological_hit():
  {==}

def Laws.dfa_nested():
  {==}

def Laws.dfa_cache_full():
  {==}

def Laws.required_absent():
  {==}

def Laws.required_overlap():
  {==}

def Laws.required_repeated():
  {==}

def Laws.required_optional():
  {==}

def Laws.required_positive():
  {==}

def Laws.required_candidates():
  {==}

def Laws.required_alternatives():
  {==}

def Laws.required_priority():
  {==}


def Laws.required_non_ascii():
  {==}

def Laws.required_dense():
  {==}



def Laws.dfa_non_ascii():
  {==}

def Laws.dfa_same_run():
  {==}

def Laws.dfa_same_non_ascii():
  {==}

def Laws.dfa_same_last_byte():
  {==}

def Laws.dfa_any_large_hit():
  {==}

def Laws.dfa_any_large_miss():
  {==}

def Laws.bad_unclosed():
  {==}

def Laws.bad_close():
  {==}

def Laws.bad_repeat_nothing():
  {==}

def Laws.bad_repeat_repeat():
  {==}

def Laws.bad_class():
  {==}

def Laws.bad_posix_class():
  {==}

def Laws.class_literal_posix_prefix():
  {==}

def Laws.bad_range():
  {==}

def Laws.bad_escape():
  {==}

def Laws.bad_trailing_escape():
  {==}

def Laws.bad_property():
  {==}

def Laws.bad_count():
  {==}

def Laws.bad_count_order():
  {==}

def Laws.bad_flags():
  {==}

def Laws.flag_leading():
  {==}

def Laws.bad_flag_inside():
  {==}

def Laws.bad_flag_group():
  {==}

def Laws.bad_flag_twice():
  {==}

def Laws.fold_literal():
  {==}

def Laws.fold_off_by_default():
  {==}

def Laws.fold_empty():
  {==}

def Laws.fold_class_range():
  {==}

def Laws.fold_class_range_non_ascii():
  {==}

def Laws.fold_negated_class():
  {==}

def Laws.fold_negated_class_non_ascii():
  {==}

def Laws.fold_word():
  {==}

def Laws.word_no_fold():
  {==}

def Laws.fold_not_word():
  {==}

def Laws.fold_not_word_in_class():
  {==}

def Laws.fold_digit():
  {==}

def Laws.fold_upper():
  {==}

def Laws.fold_not_upper():
  {==}

def Laws.fold_kelvin():
  {==}

def Laws.fold_long_s():
  {==}

def Laws.fold_sigma():
  {==}

def Laws.fold_accent():
  {==}

def Laws.fold_simple_only():
  {==}

def Laws.fold_sharp_s():
  {==}

def Laws.fold_captures():
  {==}

def Laws.fold_word_boundary():
  {==}

def Laws.fold_bytes_kelvin():
  {==}

def Laws.fold_bytes_literal():
  {==}

def Laws.fold_bytes_not_word():
  {==}

def Laws.fold_bits():
  {==}

def Laws.fold_bits_not_word():
  {==}

def Laws.fold_bits_bytes():
  {==}

def Laws.lead_boundary():
  {==}

def Laws.lead_boundary_bytes():
  {==}

def Laws.lead_boundary_after_wide():
  {==}

def Laws.lead_boundary_after_wide_bytes():
  {==}

def Laws.lead_not_boundary():
  {==}

def Laws.lead_not_boundary_bytes():
  {==}

def Laws.lead_start():
  {==}

def Laws.lead_start_bytes():
  {==}

def Laws.lead_digits():
  {==}

def Laws.lead_digits_bytes():
  {==}

def Laws.lead_fold_boundary():
  {==}

def Laws.lead_fold_boundary_bytes():
  {==}

def Laws.dfa_full():
  {==}

def Laws.dfa_full_bytes():
  {==}

def Laws.dfa_full_none():
  {==}

def Laws.dfa_full_none_bytes():
  {==}

def Laws.dfa_idle_prev():
  {==}

def Laws.dfa_idle_prev_bytes():
  {==}

def Laws.dfa_wide():
  {==}

def Laws.dfa_wide_bytes():
  {==}

def Laws.dfa_wide_lit():
  {==}

def Laws.dfa_wide_lit_bytes():
  {==}

def Laws.dfa_groups():
  {==}

def Laws.dfa_groups_bytes():
  {==}

def Laws.dfa_end():
  {==}

def Laws.dfa_end_bytes():
  {==}

def Laws.dfa_empty_text():
  {==}

def Laws.dfa_empty_text_bytes():
  {==}

def Laws.dfa_fold_wide():
  {==}

def Laws.dfa_fold_wide_bytes():
  {==}

def Laws.dfa_hit_boundary():
  {==}

def Laws.dfa_hit_boundary_bytes():
  {==}

def Laws.dfa_miss_boundary():
  {==}

def Laws.dfa_miss_boundary_bytes():
  {==}

def Laws.need_absent():
  {==}

def Laws.need_absent_bytes():
  {==}

def Laws.need_absent_hit():
  {==}

def Laws.need_absent_hit_bytes():
  {==}

def Laws.need_no_match():
  {==}

def Laws.need_no_match_bytes():
  {==}

def Laws.need_late():
  {==}

def Laws.need_late_bytes():
  {==}

def Laws.need_far():
  {==}

def Laws.need_far_bytes():
  {==}

def Laws.need_distance():
  {==}

def Laws.need_distance_bytes():
  {==}

def Laws.need_landing_boundary():
  {==}

def Laws.need_landing_boundary_bytes():
  {==}

def Laws.need_landing_boundary_hit():
  {==}

def Laws.need_landing_boundary_hit_bytes():
  {==}

def Laws.need_landing_prev():
  {==}

def Laws.need_landing_prev_bytes():
  {==}

def Laws.need_landing_prev_hit():
  {==}

def Laws.need_landing_prev_hit_bytes():
  {==}

def Laws.need_landing_start():
  {==}

def Laws.need_landing_start_bytes():
  {==}

def Laws.need_fold_kelvin():
  {==}

def Laws.need_fold_kelvin_bytes():
  {==}

def Laws.need_fold_long_s():
  {==}

def Laws.need_fold_long_s_bytes():
  {==}

def Laws.need_fold_sigma():
  {==}

def Laws.need_fold_sigma_bytes():
  {==}

def Laws.need_fold_case():
  {==}

def Laws.need_fold_case_hit():
  {==}

def Laws.need_fold_case_hit_bytes():
  {==}

def Laws.need_wide_before():
  {==}

def Laws.need_wide_before_bytes():
  {==}

def Laws.need_wide_boundary():
  {==}

def Laws.need_wide_boundary_bytes():
  {==}

def Laws.need_wide_class():
  {==}

def Laws.need_wide_class_bytes():
  {==}

def Laws.need_wide_letters():
  {==}

def Laws.need_wide_letters_bytes():
  {==}

def Laws.need_wide_align_bytes():
  {==}

def Laws.need_wide_invalid_bytes():
  {==}

def Laws.need_alt():
  {==}

def Laws.need_alt_bytes():
  {==}

def Laws.need_alt_absent():
  {==}

def Laws.need_alt_absent_bytes():
  {==}

def Laws.need_alt_far():
  {==}

def Laws.need_alt_far_bytes():
  {==}

def Laws.need_alt_fold():
  {==}

def Laws.need_alt_fold_bytes():
  {==}

def Laws.need_unbounded():
  {==}

def Laws.need_unbounded_bytes():
  {==}
