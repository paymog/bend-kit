import Base
import ./router.bend as R
import ./target.bend as Target
import ./route-proof.bend as Route
import ./pattern-proof.bend as Pattern

# Method equality and a match of the decoded, non-star target against a
# well-formed pattern are necessary and sufficient for pairwise routing.
law route_matches:
  for +want: String
  for +method: String
  for +p: String
  for +path: String
  {Route.Present(Route.Captures,R.route(want,method,p,path)) == Route.Present(Route.Bindings,Route.expected(want,method,p,path)) : Bool}

# Build the map from exactly the parameter names paired with their path
# segments; literal segments contribute no bindings.
law route_binds_parameters:
  for +want: String
  for +method: String
  for +p: String
  for +path: String
  {R.route(want,method,p,path) == Route.result(Route.expected(want,method,p,path)) : Maybe<&2,Route.Captures>}

law route_literal_match_has_no_bindings:
  for +method: String
  for +p: String
  for +path: String
  for +segments: List<&2,String>
  for +query: List<&2,Target.Query>
  for +authority: Maybe<&2,String>
  for lit: {R.pattern(p) == Some{Route.literals(segments)} : Maybe<&2,List<&2,R.Segment>>}
  for parsed: {Target.parse(path,method) == Some{Target.Target{segments,query,authority,False{}}} : Maybe<&2,Target.Target>}
  {R.route(method,method,p,path) == Some{Map.new(&2,String)} : Maybe<&2,Route.Captures>}

# Only slash-prefixed patterns can register parameter names.
law pattern_rejects_bad_parameter_names:
  for +tail: String
  for bad: {Pattern.pattern.names.ok(tail) == False{} : Bool}
  {R.pattern(SCon{'/',tail}) == None{} : Maybe<&2,List<&2,R.Segment>>}
